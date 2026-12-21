module

public import Std.Data.TreeMap
public import EthLib.Networking.Libp2p.Yamux

/-!
# The streams of a yamux session

Each side keeps a table of the streams on one session, and checks each frame against it.

The rules are those of the section Message Flow of [yamux][flow].

The stream IDs follow the section StreamID Field of [yamux][ids].

The windows follow the section Flow Control of [yamux][window].

The bound on the streams that the peer opens follows the section ACK backlog of [yamux][backlog].

The cases that the source leaves open, and the choices made for them, are listed in SOUNDNESS.md.

[ids]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/yamux/README.md#streamid-field
[flow]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/yamux/README.md#message-flow
[window]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/yamux/README.md#flow-control
[backlog]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/yamux/README.md#ack-backlog--backpressure
-/

@[expose] public section

namespace EthLib.Networking.Libp2p.Yamux

/-- Whether a frame carries a flag. -/
def Frame.hasFlag (frame : Frame) (flag : UInt16) : Bool :=
  frame.flags &&& flag != 0

/-- One stream, as one side sees it. -/
structure Stream where
  /-- This side opened the stream. -/
  localOpened : Bool
  /-- The side that did not open the stream has sent its ACK. -/
  acked : Bool := false
  /-- This side has sent FIN. -/
  localClosed : Bool := false
  /-- This side has received FIN. -/
  remoteClosed : Bool := false
  /-- This side has sent RST. -/
  localReset : Bool := false
  /-- This side has received RST before it sent one. -/
  remoteReset : Bool := false
  /-- The bytes of data that this side may still send. -/
  sendWindow : Nat := initialWindow
  /-- The bytes of data that this side still accepts. -/
  recvWindow : Nat := initialWindow
  deriving DecidableEq, Repr

/-- The state of a stream, named by EthLib after the steps of the section Message Flow. -/
inductive StreamState where
  /-- This side opened the stream, and no ACK has arrived. -/
  | synSent
  /-- The peer opened the stream, and this side has not sent ACK. -/
  | synReceived
  /-- The stream is acknowledged and open in both directions. -/
  | established
  /-- This side has sent FIN, and the peer has not. -/
  | localClosed
  /-- The peer has sent FIN, and this side has not. -/
  | remoteClosed
  /-- Both sides have sent FIN; such a stream leaves the table at once. -/
  | closed
  /-- A side has sent RST; such a stream leaves the table at once. -/
  | reset
  deriving DecidableEq, Repr

/-- The state of a stream: a reset first, then the closes, then whether it is acknowledged. -/
def Stream.state (s : Stream) : StreamState :=
  -- RST closes the stream immediately, whatever FIN came before.
  if s.localReset || s.remoteReset then .reset
  -- Once both sides have closed the connection with FIN, the stream is closed.
  else if s.localClosed && s.remoteClosed then .closed
  else if s.localClosed then .localClosed
  else if s.remoteClosed then .remoteClosed
  -- The ACK of the side that did not open the stream accepts it.
  else if s.acked then .established
  else if s.localOpened then .synSent
  else .synReceived

/-- The streams of one side of a session. -/
structure Session where
  /-- This side is the client, which opens streams with odd IDs. -/
  isClient : Bool
  /-- The open streams by ID; a stream leaves once both of its directions are closed. -/
  streams : Std.TreeMap UInt32 Stream := {}
  /-- The highest ID of a stream that this side opened, or 0. -/
  localMax : UInt32 := 0
  /-- The highest ID of a stream that the peer opened, or 0. -/
  remoteMax : UInt32 := 0
  /-- The streams of the table that the peer opened and that wait for an answer. -/
  backlog : Nat := 0
  /-- This side has received Go Away; no rule reads it, so it informs the caller only. -/
  goneAway : Bool := false

/-- The stream of an ID, if the table has it. -/
def Session.find? (session : Session) (id : UInt32) : Option Stream :=
  session.streams[id]?

/-- The most streams that the peer may have opened and this side not yet answered.

It is the ACK backlog of 256 streams of [§ACK backlog & backpressure][backlog].

[backlog]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/yamux/README.md#ack-backlog--backpressure -/
def maxAckBacklog : Nat := 256

/-- Whether the peer opened the stream, and this side has answered it with neither ACK nor RST.

A stream that the peer has reset needs no answer. -/
def Stream.pending (s : Stream) : Bool :=
  !s.localOpened && !s.acked && !s.localReset && !s.remoteReset

/-- Whether both directions of a stream are closed: by FIN each way, or by a RST of either side. -/
def Stream.finished (s : Stream) : Bool :=
  s.localReset || s.remoteReset || (s.localClosed && s.remoteClosed)

/-- Whether this side refuses the stream that a received frame opens, past the ACK backlog.

A frame that also resets the stream opens nothing that waits for an answer. -/
def Session.refuses (session : Session) (frame : Frame) : Bool :=
  frame.hasFlag syn && !frame.hasFlag rst && maxAckBacklog ≤ session.backlog

/-- The session with a stream of an ID after a frame, `old` being the stream before it.

A finished stream leaves the table, and the backlog counts the change of the stream. -/
def Session.put (session : Session) (id : UInt32) (old : Option Stream) (s : Stream) :
    Session :=
  -- The backlog loses the stream as it was, and gains it as it is if it stays.
  let before := if (old.map Stream.pending).getD false then 1 else 0
  let after := if !s.finished && s.pending then 1 else 0
  let backlog := session.backlog - before + after
  -- EthLib's choice: a finished stream leaves the table, and its ID stays below the high mark.
  if s.finished then { session with streams := session.streams.erase id, backlog }
  else { session with streams := session.streams.insert id s, backlog }

/-- Whether this side opens the streams of an ID: odd IDs for the client, even for the server. -/
def Session.ownsId (session : Session) (id : UInt32) : Bool :=
  -- StreamID Field: the client side uses odd IDs, and the server even.
  (id.toNat % 2 == 1) == session.isClient

/-- The highest ID of a stream that the opener of an ID, by its parity, has opened. -/
def Session.mark (session : Session) (id : UInt32) : UInt32 :=
  if session.ownsId id then session.localMax else session.remoteMax

/-- Whether an ID is out of the table and at most the mark of its opener, so it can never open. -/
def Session.isClosedId (session : Session) (id : UInt32) : Bool :=
  id != 0 && !session.streams.contains id && id ≤ session.mark id

/-- Why a side refuses a frame. -/
inductive YamuxSessionError where
  /-- A Data or Window Update frame names stream 0, which the source reserves for the session. -/
  | sessionStream
  /-- A frame opens a stream whose ID has the parity of the other side. -/
  | wrongParity (id : UInt32)
  /-- A frame opens a stream whose ID is in the table, or not above every ID its writer opened. -/
  | reusedId (id : UInt32)
  /-- A frame without SYN names a stream that the table does not have. -/
  | unknownStream (id : UInt32)
  /-- An ACK from the side that opened the stream, or a second ACK. -/
  | unexpectedAck (id : UInt32)
  /-- A frame of the side that did not open the stream, with neither ACK nor RST, before its ACK. -/
  | missingAck (id : UInt32)
  /-- A frame from this side on an ID out of the table and at most the mark of its opener. -/
  | closedStream (id : UInt32)
  /-- Data or FIN from a side that has sent FIN. -/
  | afterFin (id : UInt32)
  /-- Data longer than the window of its direction; the source names no reaction. -/
  | windowExceeded (id : UInt32) (length window : Nat)
  deriving DecidableEq, Repr

/-- The stable code of an error, one per constructor, from 101. -/
def YamuxSessionError.code : YamuxSessionError → UInt32
  | .sessionStream => 101
  | .wrongParity _ => 102
  | .reusedId _ => 103
  | .unknownStream _ => 104
  | .unexpectedAck _ => 105
  | .closedStream _ => 110
  | .afterFin _ => 107
  | .windowExceeded _ _ _ => 108
  | .missingAck _ => 109

/-- The stream after the flags and the length of one Data or Window Update frame.

The frame was written by the other side when the first argument is true, else by this side.

ACK comes first, then the data or the window delta, then FIN, then RST. -/
def Stream.apply (remote : Bool) (id : UInt32) (s : Stream) (frame : Frame) :
    Except YamuxSessionError Stream := do
  -- Flag Field: the flags are 0x1, 0x2, 0x4 and 0x8.
  --
  -- Each of them may be sent with a data or window update message.
  --
  -- So EthLib reads the field as a mask: one frame may carry several flags.
  --
  -- The source fixes no order among them, and EthLib chooses one.
  --
  -- SYN, in `step`, opens the stream first; then ACK, then the data, then FIN, then RST.
  --
  -- So a frame with data and FIN is accepted with its data.
  --
  -- The data spends the window before FIN closes the direction.
  --
  -- Opening a stream: the receiver must reply with ACK to accept the stream or RST to reject it.
  --
  -- So until it has sent ACK, each frame of the side that did not open the stream carries one.
  --
  -- The opener may send data once SYN is sent, without waiting for the ACK.
  if !s.acked && s.localOpened == remote && !frame.hasFlag ack && !frame.hasFlag rst then
    throw (.missingAck id)
  -- ACK acknowledges the start of a stream, from the side that did not open it.
  --
  -- Not in the source: a second ACK is refused.
  let s ← if frame.hasFlag ack then
      if s.acked || s.localOpened != remote then throw (.unexpectedAck id)
      pure { s with acked := true }
    else pure s
  -- Closing a stream: FIN says that its sender will send no further data.
  let finSent := if remote then s.remoteClosed else s.localClosed
  let length := frame.length.toNat
  -- Length Field: the length of the data, or the delta of a window update.
  let s ← if frame.kind = .data then
      -- Nonempty data after the FIN of its writer is refused.
      if finSent && 0 < length then throw (.afterFin id)
      -- Flow Control: the bytes sent in Data frames spend the window of their direction.
      --
      -- Not in the source, which names no reaction: data beyond the window is refused.
      let window := if remote then s.recvWindow else s.sendWindow
      if window < length then throw (.windowExceeded id length window)
      pure (if remote then { s with recvWindow := window - length }
        else { s with sendWindow := window - length })
    -- Window Update with RST: the length contains an error code, and changes no window.
    else if frame.hasFlag rst then pure s
    -- Window Update: the delta adds to the receive window of the writer of the frame.
    --
    -- It is accepted after FIN, since the other direction may still be open.
    else
      pure (if remote then { s with sendWindow := s.sendWindow + length }
        else { s with recvWindow := s.recvWindow + length })
  -- FIN performs a half-close: the direction of its writer closes, once.
  let s ← if frame.hasFlag fin then
      if finSent then throw (.afterFin id)
      pure (if remote then { s with remoteClosed := true } else { s with localClosed := true })
    else pure s
  -- RST resets the stream immediately.
  return if frame.hasFlag rst then
      (if remote then { s with remoteReset := true } else { s with localReset := true })
    else s

/-- The session after one frame, written by the other side when the first argument is true.

The caller passes a frame that the decoder accepts, so its data is not checked here. -/
def step (remote : Bool) (session : Session) (frame : Frame) :
    Except YamuxSessionError Session := do
  -- StreamID Field: Ping and Go Away should use stream 0.
  --
  -- Not in the source: they are read the same on any stream.
  match frame.kind with
  -- Ping measures the round trip and changes no stream; the reply is computed apart.
  | .ping => return session
  -- Session termination: a Go Away from the other side marks the session.
  | .goAway => return if remote then { session with goneAway := true } else session
  | .data | .windowUpdate =>
    let id := frame.streamId
    -- StreamID Field: the 0 ID is reserved to represent the session.
    if id = 0 then throw .sessionStream
    match session.find? id with
    -- A stream in the table is open in at least one direction, and no side has reset it.
    | some s =>
      -- Opening a stream: SYN needs a new StreamID.
      if frame.hasFlag syn then throw (.reusedId id)
      return session.put id (some s) (← s.apply remote id frame)
    | none =>
      if frame.hasFlag syn then
        -- StreamID Field: the client side uses odd IDs and the server even, against collisions.
        if session.ownsId id == remote then throw (.wrongParity id)
        -- Not in the source: EthLib reads a new StreamID as one above every ID its writer opened.
        if id ≤ session.mark id then throw (.reusedId id)
        let session := if remote then { session with remoteMax := id }
          else { session with localMax := id }
        let s ← ({ localOpened := !remote } : Stream).apply remote id frame
        -- ACK backlog: an endpoint should at most allow a backlog of 256 streams.
        --
        -- So a new stream of the peer past it is reset, the reject of the section Opening a stream.
        --
        -- The frame is read as usual, then the stream leaves at once, as a reset one does.
        if remote && session.refuses frame then return session
        return session.put id none s
      -- An ID at or below the mark of its opener names a stream that has left the table.
      else if id ≤ session.mark id then
        -- Not in the source: frames of the peer may cross a RST of this side, so they are dropped.
        --
        -- This side writes nothing more on such a stream.
        if remote then return session else throw (.closedStream id)
      -- The source says only that SYN should be set; any other frame needs a stream in the table.
      else throw (.unknownStream id)

/-- The reply to a frame received in a session, before that frame.

A Ping with SYN gets a Ping with ACK and the same value, even with ACK set too.

A new stream past the ACK backlog gets a Window Update with RST. -/
def reply (session : Session) (frame : Frame) : List Frame :=
  -- Flag Field: SYN with a ping indicates outbound, and ACK a response.
  --
  -- Length Field: the opaque value of a Ping is echoed back, on stream 0.
  if frame.kind = .ping && frame.hasFlag syn then
    [{ kind := .ping, flags := ack, streamId := 0, length := frame.length, data := .empty }]
  -- Opening a stream: the receiver rejects the stream with RST.
  --
  -- A Window Update carries it, since it holds no data; its length is the error code.
  --
  -- The source defines no error code of a stream, and EthLib sends 0.
  else if (frame.kind = .data || frame.kind = .windowUpdate) && session.refuses frame then
    [{ kind := .windowUpdate, flags := rst, streamId := frame.streamId, length := 0,
       data := .empty }]
  else []

/-- The session after a frame that this side received, and the frames that it sends back.

An ACK in answer to a new stream is the choice of this side, so it is not among them.

Nor is a RST, but for a new stream past the ACK backlog. -/
def receive (session : Session) (frame : Frame) : Except YamuxSessionError (Session × List Frame) :=
  return (← step true session frame, reply session frame)

/-- The session after a frame that this side sends. -/
def send (session : Session) (frame : Frame) : Except YamuxSessionError Session :=
  step false session frame

/-- The session after frames in turn: a frame paired with true is received, else it is sent. -/
def run (session : Session) (events : List (Bool × Frame)) : Except YamuxSessionError Session :=
  events.foldlM (fun session (remote, frame) => step remote session frame) session

end EthLib.Networking.Libp2p.Yamux
