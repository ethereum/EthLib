module

public import EthLib.Base.Exports.PyValue
public import EthLib.Execution.Exports.Network
public import EthLib.Execution.Exports.Transactions
public import EthLib.Execution.Network.PooledDelivery
public import EthLib.Execution.Network.Snap
public import EthLib.Networking.Devp2p.Session
public import EthLib.Networking.Exports.Devp2p

/-!
# `Exports.Session`

C-ABI exports for the session of an RLPx connection, with the eth and snap capabilities.

The exports take the tuple of their arguments as typed Python values.

A capability crosses the boundary as its name and version.
-/

public section

namespace EthLib.Execution.Network.Exports

open EthLib.Networking.Devp2p
open EthLib.Exports (ExportError Result PyValue UnreadArgument pyExport rejectArgument toResult)

/-- A message for a rejected frame, phrased for someone reading a Python traceback. -/
def sessionMessage : SessionError → String
  | .beforeHello id => s!"message ID {id} came before the peer's Hello"
  | .secondHello => "a second Hello came in an active session"
  | .unknownId id => s!"message ID {id} belongs to no shared capability"
  | .closed => "a frame came after a Disconnect"
  | .tooLarge size => s!"message data has {size} bytes, more than {MAX_MESSAGE_SIZE}"
  | .message e => Networking.Devp2p.Exports.message e

/-- A rejected frame reaches Python with its code, and its message names the fault. -/
instance : ExportError SessionError where
  -- A rejected frame has the code of its session error.
  code := SessionError.code
  message := sessionMessage

/-- The capabilities of a list of names and versions. -/
def capabilitiesOf (capabilities : List (ByteArray × Nat)) : List Capability :=
  capabilities.map fun (name, version) => ⟨name, version⟩

/-- The shared capability that holds a message ID, given both lists of capabilities. -/
def routeOf (args : List (ByteArray × Nat) × List (ByteArray × Nat) × Nat) :
    Result (Option (ByteArray × Nat × Nat)) := do
  let (ours, theirs, id) := args
  -- An eth or snap capability takes the IDs its version needs, and any other capability takes none.
  let offsets := sharedMessageOffsets capabilityLength (capabilitiesOf ours) (capabilitiesOf theirs)
  return (route capabilityLength offsets id).map fun (capability, relativeId) =>
    (capability.name, capability.version, relativeId)

/-- The shared capability that holds a message ID, given both lists of capabilities.

It gives the name and version of the capability, and the ID relative to its first one.

`None` when no shared capability holds the ID. -/
@[export eth_devp2p_route]
def routeExport (args : PyValue) : Result PyValue := pyExport routeOf args

/-- The name of a phase. -/
def phaseName : Phase → String
  | .awaitHello _ => "await_hello"
  | .active .. => "active"
  | .closed _ => "closed"

/-- The reason of the Disconnect among the actions, if the session sends one. -/
def disconnectOf : List Action → Option Nat
  | [] => none
  | .sendDisconnect reason :: _ => some reason.toNat
  | .sendPong :: rest => disconnectOf rest

/-- One frame's outcome: the phase after it, what it carries, and what to send back.

A message of the "p2p" capability gives its ID and its RLP data, with an empty capability. -/
def outcomeOf (step : SessionStep) :
    Result (String × String × ByteArray × Nat × Nat × ByteArray × Bool × Option Nat) := do
  let phase := step.phase
  let pong := step.actions.contains .sendPong
  let disconnect := disconnectOf step.actions
  match step.event with
  | some (.p2p message) =>
    let data ← toResult none ((Serialization.Rlp.encode message.toItem).mapError fun _ =>
      UnreadArgument.mk "message does not encode")
    return (phaseName phase, "p2p", .empty, 0, message.id, data, pong, disconnect)
  | some (.capability capability relativeId data) =>
    return (phaseName phase, "capability", capability.name, capability.version, relativeId,
      data, pong, disconnect)
  | none => return (phaseName phase, "none", .empty, 0, 0, .empty, pong, disconnect)

/-- The outcomes of the frames a session receives in turn, from before the peer's Hello. -/
def sessionOf (args : ByteArray × ByteArray × List ByteArray) :
    Result (List (String × String × ByteArray × Nat × Nat × ByteArray × Bool × Option Nat)) := do
  let (helloData, remote, frames) := args
  -- A bad argument, such as our own Hello that does not decode, has code 0.
  let .hello ours ← toResult none ((decodeMessage false helloData).mapError fun e =>
      UnreadArgument.mk s!"our Hello: {Networking.Devp2p.Exports.message e}")
    | rejectArgument none "our Hello is another message"
  -- The peer's static key from the handshake, as the 64 bytes `x || y`.
  let some remote := Base.exactBytes? 64 remote
    | rejectArgument none s!"peer key has {remote.size} bytes, expected 64"
  let .ok remote := Networking.Rlpx.decodePublicKey remote
    | rejectArgument none "peer key is not a point of the curve"
  let mut phase := Phase.awaitHello remote
  let mut outcomes := #[]
  for (frame, index) in frames.zipIdx do
    let step ← toResult s!"frame {index}" (receiveFrame capabilityLength ours phase frame)
    phase := step.phase
    outcomes := outcomes.push (← outcomeOf step)
  return outcomes.toList

/-- The outcomes of the frames a session receives in turn, from before the peer's Hello.

Our Hello is given as its uncompressed frame data, and each frame as the data of a frame.

Between them comes the peer's static key from the RLPx handshake, as the 64 bytes `x || y`.

Each outcome first gives the phase after the frame, then `p2p` or `capability`.

Then come the capability's name and version, the message ID and the RLP data of the message.

For a capability message, the ID is relative to the capability's first ID.

Then comes whether to send a Pong.

Last comes the reason of the Disconnect to send, if any.

A rejected frame raises the error of the session, and names the index of the frame. -/
@[export eth_devp2p_session]
def sessionExport (args : PyValue) : Result PyValue := pyExport sessionOf args

/-- A message for a rejected eth message, phrased for someone reading a Python traceback. -/
def ethSessionMessage : EthSessionError → String
  | .beforeStatus id => s!"message ID {id} came before the peer's Status"
  | .badStatus e => statusMessage e
  | .secondStatus => "a second Status came in an active session"
  | .unsolicited i => s!"response with request ID {i} answers no pending request"
  | .badRange e l => s!"block range starts at {e}, after its end {l}"

/-- A rejected eth message reaches Python with its code, and its message names the fault. -/
instance : ExportError EthSessionError where
  -- A rejected eth message has the code of its message error or of its session error.
  code := EthSessionError.code
  message := ethSessionMessage

/-- Decode one event and give the session and verdict after it, keeping a refused send inert. -/
def ethStep (v : EthVersion) (s : ForkSchedule) (number timestamp : Nat) (fork : Base.Fork)
    (session : EthSession) (index : Nat) (event : Bool × Nat × ByteArray) :
    Result (EthSession × String) := do
  let (sent, id, data) := event
  let m ← toResult s!"event {index}" (Message.decode v id data)
  if sent then
    match sendEth fork session m with
    | some next => return (next, "sent")
    | none => return (session, "refused")
  else
    let (next, verdict) ←
      toResult s!"event {index}" (receiveEth s number timestamp fork session m)
    return (next, match verdict with | .accept => "accept" | .discard => "discard")

/-- The outcomes of the eth messages that a session on version `v` sends and receives in turn.

The node has the schedule `s`, and the caller gives the number, the time and the fork of its head.

The session starts in the state given.

The index given numbers the first event in the error messages.

Each event says whether this node sends it, then gives its message ID and its RLP data.

Each outcome is the verdict on the message and the number of pending requests after it. -/
def ethOutcomesFrom (v : EthVersion) (s : ForkSchedule) (number timestamp : Nat)
    (fork : Base.Fork) :
    EthSession → Nat → List (Bool × Nat × ByteArray) → Result (List (String × Nat))
  | _, _, [] => pure []
  | session, index, event :: events => do
    let (next, name) ← ethStep v s number timestamp fork session index event
    ((name, next.pendingRequests.length) :: ·) <$>
      ethOutcomesFrom v s number timestamp fork next (index + 1) events

/-- The negotiated version, schedule and fork at the head of an exported eth session. -/
def ethSessionHead (version : Nat) (forkSchedule : ByteArray) (number timestamp : Nat) :
    Result (EthVersion × ForkSchedule × Base.Fork) := do
  let some v := EthVersion.ofNumber? version
    | rejectArgument none s!"eth/{version} is not a version that EthLib specifies"
  let s ← Networking.Devp2p.Exports.readForkSchedule forkSchedule
  -- The fork of the head is the latest fork of the schedule that the head has reached.
  let some fork := s.config.activeFork number timestamp
    | rejectArgument none "the head reaches no fork of the schedule"
  -- PQ changes only the consensus layer, and the execution exports reject it.
  if fork = .pq then rejectArgument none s!"fork {fork.name} not yet specified"
  return (v, s, fork)

/-- The outcomes of the eth messages that a session sends and receives in turn.

The session runs at the fork of the head: the latest fork of the schedule that the head reaches.

Each event says whether this node sends it, then gives its message ID and its RLP data.

Each outcome is the verdict on the message and the number of pending requests after it. -/
def ethSessionOf (args : Nat × ByteArray × Nat × Nat × List (Bool × Nat × ByteArray)) :
    Result (List (String × Nat)) := do
  let (version, forkSchedule, number, timestamp, events) := args
  let (v, s, fork) ← ethSessionHead version forkSchedule number timestamp
  -- The eth session takes its messages as events, each sent or received, in order.
  ethOutcomesFrom v s number timestamp fork (EthSession.init v) 0 events

/-- The outcomes of the eth messages that a session sends and receives in turn.

The session runs on an eth version, for a node with a fork schedule and a head block.

Each event says whether this node sends it, then gives its message ID and its RLP data.

Each outcome gives the verdict and the number of requests still pending after the event.

A received message is accepted or discarded, and a sent one is sent or refused.

A message that does not decode, or that the session rejects, raises its error.

The error names the index of the event. -/
@[export eth_session]
def ethSessionExport (args : PyValue) : Result PyValue := pyExport ethSessionOf args

/-- Report a delivery failure separately from transaction admission. -/
instance : ExportError PooledDeliveryError where
  code := PooledDeliveryError.code
  message
    | .version => "pooled delivery requires eth/69"
    | .message e => ethMessage e
    | .session e => ethSessionMessage e
    | .pool e => poolMessage e
    | .encoding e => bodyMessage e
    | .form e => s!"pooled form: {Transactions.Exports.networkMessage e}"
    | .blobCount n => s!"invalid blob count {n} for pooled delivery"
    | .sidecar e => s!"sidecar: {Transactions.Exports.networkMessage e}"

/-- Replay the prior events and check the reply against the requests still pending. -/
def pooledDeliveryOf
    (args : Nat × ByteArray × Nat × Nat × List (Bool × Nat × ByteArray) × ByteArray) :
    Result (List ByteArray) := do
  let (version, forkSchedule, number, timestamp, events, data) := args
  let (v, s, fork) ← ethSessionHead version forkSchedule number timestamp
  -- Use the same send and receive steps as the session export.
  let session ← events.zipIdx.foldlM (init := EthSession.init v) fun session (event, index) =>
    Prod.fst <$> ethStep v s number timestamp fork session index event
  -- A failure to load the trusted setup is local to the node.
  let setup ← toResult none ((Cryptography.Kzg.Exports.embeddedSetup ()).mapError fun e =>
    UnreadArgument.mk s!"trusted setup: {e.message}")
  let hashes ← toResult none (session.checkPooledDelivery setup fork data)
  return hashes.map fun h => ⟨h.toArray⟩

/-- Return the payload hashes delivered by an eth/69 reply after the given session events.

The events end before the response, which must pass the full sidecar checks.

A delivery error does not establish that the transaction payload is invalid. -/
@[export eth_check_pooled_delivery]
def checkPooledDeliveryExport (args : PyValue) : Result PyValue := pyExport pooledDeliveryOf args

end EthLib.Execution.Network.Exports
