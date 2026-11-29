module

public import EthLib.Base.List
public import Std.Data.TreeMap
public import EthLib.Networking.Libp2p.Mplex

/-!
# The streams of an mplex connection

Each side keeps a table of the streams on one connection, and checks each frame against it.

The rules are those of the section Protocol of [mplex][mplex].

The source fixes no reaction to an ID used again, nor to a frame on an unknown stream.

Each of these cases gets its own error.

A stream leaves the table once both directions are closed, and each side's IDs only grow.

[mplex]: https://github.com/libp2p/specs/blob/4facaf9876da1eb7d6e066982010c81495ebb965/mplex/README.md#protocol
-/

@[expose] public section

namespace EthLib.Networking.Libp2p.Mplex

/-- A stream on a connection: its ID, and whether this side opened it. -/
abbrev StreamKey := Nat × Bool

/-- How far a stream is closed, as this side sees it. -/
structure StreamState where
  /-- This side has closed the stream for its writing. -/
  localClosed : Bool := false
  /-- The other side has closed the stream for its writing. -/
  remoteClosed : Bool := false
  /-- This side has reset the stream. -/
  localReset : Bool := false
  /-- The other side has reset the stream. -/
  remoteReset : Bool := false
  deriving DecidableEq, Repr

/-- Why a side refuses a frame. -/
inductive MplexSessionError where
  /-- A NewStream on an ID below the next one of its opener; the source leaves the case open. -/
  | reusedId (id : Nat) (localOpened : Bool)
  /-- The frame is for a stream that is not in the table; the source fixes no reaction. -/
  | unknownStream (id : Nat) (localOpened : Bool)
  /-- This side writes on an ID below the next one of its opener that the table lacks. -/
  | closedStream (id : Nat) (localOpened : Bool)
  /-- The writer of the frame has closed the stream, or the stream was reset. -/
  | writeAfterClose (id : Nat) (localOpened : Bool)
  deriving DecidableEq, Repr

/-- The stable code of an error, one per constructor. -/
def MplexSessionError.code : MplexSessionError → UInt32
  | .reusedId _ _ => 101
  | .unknownStream _ _ => 102
  | .writeAfterClose _ _ => 103
  | .closedStream _ _ => 104

/-- Whether a frame of this flag is written by the side that opened its stream. -/
def Flag.initiator : Flag → Bool
  -- The party that opens a stream is the stream initiator, which writes NewStream.
  --
  -- MessageInitiator, CloseInitiator and ResetInitiator are the flags of its later frames.
  | .newStream | .messageInitiator | .closeInitiator | .resetInitiator => true
  | _ => false

/-- The stream of a frame, as seen by the side that wrote it, or by the side that received it. -/
def streamKey (remote : Bool) (frame : Frame) : StreamKey :=
  -- This side opened the stream when it writes an initiator flag or receives a receiver flag.
  (frame.streamId, frame.flag.initiator != remote)

/-- The open streams of one side, by opener and ID, with the next ID each side may open. -/
structure Streams where
  /-- The open streams that this side opened. -/
  ours : Std.TreeMap Nat StreamState := {}
  /-- The open streams that the other side opened. -/
  theirs : Std.TreeMap Nat StreamState := {}
  /-- Every ID below this one, this side has opened or passed over. -/
  ourNext : Nat := 0
  /-- Every ID below this one, the other side has opened or passed over. -/
  theirNext : Nat := 0

/-- The state of a stream, if the table has it. -/
def Streams.find? (streams : Streams) (key : StreamKey) : Option StreamState :=
  if key.2 then streams.ours[key.1]? else streams.theirs[key.1]?

/-- The next ID that the opener of a stream may open. -/
def Streams.next (streams : Streams) (opened : Bool) : Nat :=
  if opened then streams.ourNext else streams.theirNext

/-- Whether both directions of a stream are closed: by a close each way, or by a reset. -/
def StreamState.finished (s : StreamState) : Bool :=
  s.localReset || s.remoteReset || (s.localClosed && s.remoteClosed)

/-- The table with the state of a stream set, or without the stream once it is finished. -/
def Streams.set (streams : Streams) (key : StreamKey) (state : StreamState) : Streams :=
  let update (table : Std.TreeMap Nat StreamState) :=
    if state.finished then table.erase key.1 else table.insert key.1 state
  if key.2 then { streams with ours := update streams.ours }
  else { streams with theirs := update streams.theirs }

/-- The table after its opener opens the stream of a key, with every ID up to it used. -/
def Streams.start (streams : Streams) (key : StreamKey) : Streams :=
  let streams := if key.2 then { streams with ourNext := key.1 + 1 }
    else { streams with theirNext := key.1 + 1 }
  streams.set key {}

/-- Whether an ID is below the next of its opener and out of the table, closed or passed over. -/
def Streams.closed (streams : Streams) (key : StreamKey) : Bool :=
  (streams.find? key).isNone && key.1 < streams.next key.2

/-- The table after one frame, written by the other side or by this side.

The caller passes a frame that the decoder accepts, so its size and data are not checked here. -/
def step (remote : Bool) (streams : Streams) (frame : Frame) :
    Except MplexSessionError Streams :=
  -- Opening a new stream: both parties can open a stream with the same ID.
  --
  -- So a stream is known by its ID and by whether this side opened it, which the flag says.
  let key := streamKey remote frame
  -- Closing and Resetting a stream: writing after a close or a reset is a protocol violation.
  let refuse : Except MplexSessionError Streams := .error (.writeAfterClose key.1 key.2)
  match frame.flag, streams.find? key with
  -- Opening a new stream: NewStream with a newly allocated ID; the stream name is not read.
  --
  -- Not in the source, which says only that reusing an ID after a close may be undefined.
  --
  -- EthLib's choice: a new ID is at least the next one of its opener, so none opens twice.
  | .newStream, none =>
    if key.1 < streams.next key.2 then .error (.reusedId key.1 key.2) else .ok (streams.start key)
  -- A NewStream on an ID and opener already in the table is refused.
  | .newStream, some _ => .error (.reusedId key.1 key.2)
  | _, none =>
    -- A stream that its opener opened and that has left the table is closed both ways.
    --
    -- Not in the source: frames of the other side may cross a reset by this side.
    --
    -- So they are accepted and dropped, and this side writes nothing more on the stream.
    if key.1 < streams.next key.2 then
      if remote then .ok streams else .error (.closedStream key.1 key.2)
    -- Not in the source: a frame on a stream never opened is refused.
    else .error (.unknownStream key.1 key.2)
  -- A reset stream has left the table, so the reset tests below only guard a table built by hand.
  --
  -- Writing to a stream: MessageReceiver (1) or MessageInitiator (2); the table does not change.
  | .messageReceiver, some s | .messageInitiator, some s =>
    -- The other side writes nothing after its own close or its own reset.
    --
    -- Not in the source: its frames may cross a reset by this side.
    --
    -- So they are accepted and dropped.
    if remote then
      if s.remoteClosed || s.remoteReset then refuse else .ok streams
    -- This side writes nothing after its own close, its own reset, or a reset it received.
    else if s.localClosed || s.localReset || s.remoteReset then refuse else .ok streams
  -- Closing a stream: CloseReceiver (3) or CloseInitiator (4) closes it for writing by its writer.
  --
  -- Writing in the other direction goes on, as with a half-closed stream.
  | .closeReceiver, some s | .closeInitiator, some s =>
    -- A second close is a write after a close, and so is a close after a reset.
    if remote then
      if s.remoteClosed || s.remoteReset then refuse
      else .ok (streams.set key { s with remoteClosed := true })
    else if s.localClosed || s.localReset || s.remoteReset then refuse
    else .ok (streams.set key { s with localClosed := true })
  -- Resetting a stream: ResetReceiver (5) or ResetInitiator (6) closes both ends at once.
  | .resetReceiver, some s | .resetInitiator, some s =>
    -- Each side has its own reset, which may follow its own close.
    if remote then
      if s.remoteReset then refuse else .ok (streams.set key { s with remoteReset := true })
    -- This side also writes no reset after a reset it received.
    else if s.localReset || s.remoteReset then refuse
    else .ok (streams.set key { s with localReset := true })

/-- The table after a frame that this side received. -/
def receive (streams : Streams) (frame : Frame) : Except MplexSessionError Streams :=
  step true streams frame

/-- The table after a frame that this side sends. -/
def send (streams : Streams) (frame : Frame) : Except MplexSessionError Streams :=
  step false streams frame

/-- The table after frames in turn: a frame paired with true is received, else it is sent. -/
def run (streams : Streams) (events : List (Bool × Frame)) : Except MplexSessionError Streams :=
  events.foldlM (fun streams (remote, frame) => step remote streams frame) streams

end EthLib.Networking.Libp2p.Mplex
