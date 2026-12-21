module

public import EthLib.Networking.Devp2p.P2p

/-!
# `Networking.Devp2p.Session`

The life of an RLPx session after the handshake, from the p2p capability of [`rlpx.md`][p2p].

[p2p]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/transport/rlpx.md#p2p-capability

The frame layer hands the session the data of each frame: the message ID, then the message.

The Snappy compression of the messages after Hello comes from [EIP-706][eip706].

[eip706]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-706.md#specification

The IDs from `0x10` on belong to the capabilities that both peers share.

[Message ID-based Multiplexing][mux] gives their order.

[mux]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/transport/rlpx.md#message-id-based-multiplexing

The source leaves three points open, and the comments of the session step say how EthLib reads them.
-/

@[expose] public section

namespace EthLib.Networking.Devp2p

/-- A reason of Disconnect, from the table of [Disconnect (0x01)][disc].

[disc]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/transport/rlpx.md#disconnect-0x01
-/
inductive DisconnectReason where
  /-- `0x00`: the disconnection was requested. -/
  | requested
  /-- `0x01`: an error of the TCP sub-system. -/
  | tcpError
  /-- `0x02`: a breach of protocol, such as a malformed message or bad RLP. -/
  | breachOfProtocol
  /-- `0x03`: the peer is useless. -/
  | uselessPeer
  /-- `0x04`: too many peers. -/
  | tooManyPeers
  /-- `0x05`: already connected. -/
  | alreadyConnected
  /-- `0x06`: an incompatible version of the p2p capability. -/
  | incompatibleVersion
  /-- `0x07`: a null node identity was received. -/
  | nullIdentity
  /-- `0x08`: the client is quitting. -/
  | clientQuitting
  /-- `0x09`: an unexpected identity in the handshake. -/
  | unexpectedIdentity
  /-- `0x0a`: the identity is that of this node, which is connected to itself. -/
  | sameIdentity
  /-- `0x0b`: a Ping timed out. -/
  | pingTimeout
  /-- `0x10`: some other reason, specific to a capability. -/
  | other
deriving DecidableEq, Repr

/-- The number of a reason, from the table of reasons of [§Disconnect (0x01)][disconnect].

[disconnect]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/transport/rlpx.md#disconnect-0x01 -/
def DisconnectReason.toNat : DisconnectReason → Nat
  | .requested => 0x00
  | .tcpError => 0x01
  | .breachOfProtocol => 0x02
  | .uselessPeer => 0x03
  | .tooManyPeers => 0x04
  | .alreadyConnected => 0x05
  | .incompatibleVersion => 0x06
  | .nullIdentity => 0x07
  | .clientQuitting => 0x08
  | .unexpectedIdentity => 0x09
  | .sameIdentity => 0x0a
  | .pingTimeout => 0x0b
  | .other => 0x10

/-- The reason of a number, if the table has one.

A Disconnect keeps its number, so a number that the table lacks still decodes. -/
def DisconnectReason.ofNat? : Nat → Option DisconnectReason
  | 0x00 => some .requested
  | 0x01 => some .tcpError
  | 0x02 => some .breachOfProtocol
  | 0x03 => some .uselessPeer
  | 0x04 => some .tooManyPeers
  | 0x05 => some .alreadyConnected
  | 0x06 => some .incompatibleVersion
  | 0x07 => some .nullIdentity
  | 0x08 => some .clientQuitting
  | 0x09 => some .unexpectedIdentity
  | 0x0a => some .sameIdentity
  | 0x0b => some .pingTimeout
  | 0x10 => some .other
  | _ => none

/-- The phase of a session. -/
inductive Phase where
  /-- No Hello has been received yet.

  The key is the peer's static public key from the RLPx handshake, which its Hello must name. -/
  | awaitHello (remote : Cryptography.Secp256k1.Point)
  /-- Both Hello messages have passed.

  The flag says whether later messages are compressed.

  The list gives the first ID of each shared capability. -/
  | active (ours theirs : Hello) (snappy : Bool) (offsets : List (Capability × Nat))
  /-- A Disconnect has been received or sent, with its reason if it had one. -/
  | closed (reason : Option Nat)

/-- The phase that the peer's Hello opens, given our own Hello and the IDs each capability takes. -/
def Phase.opened (length : Capability → Nat) (ours theirs : Hello) : Phase :=
  -- Upon receiving the Hello message a session is active.
  --
  -- Snappy when both versions are 5 or more: EIP-706 asks it of the remote one.
  --
  -- Both peers know the capabilities they share, and form the same message ID space from them.
  .active ours theirs (snappyEnabled ours.protocolVersion theirs.protocolVersion)
    (sharedMessageOffsets length ours.capabilities theirs.capabilities)

/-- The shared capability that holds a message ID, with the ID relative to its first one.

A capability with first ID `b` holds the IDs from `b` on, below `b` plus the number it needs. -/
def route (length : Capability → Nat) (offsets : List (Capability × Nat)) (id : Nat) :
    Option (Capability × Nat) :=
  -- Multiplexing relies purely on the message ID.
  --
  -- A capability with first ID `b` that needs `n` IDs holds each `id` with `b ≤ id < b + n`.
  --
  -- EthLib hands it the message as `id - b`, the ID within that capability.
  (offsets.find? fun entry => entry.2 ≤ id && id < entry.2 + length entry.1).map fun entry =>
    (entry.1, id - entry.2)

/-- What a received frame carries. -/
inductive Event where
  /-- A message of the p2p capability. -/
  | p2p (message : Message)
  /-- A message of a shared capability: its ID relative to the capability, and its data.

  The data is the RLP of the message, decompressed when the session uses Snappy. -/
  | capability (capability : Capability) (relativeId : Nat) (data : ByteArray)

/-- What the session sends back. -/
inductive Action where
  /-- A Pong, which a Ping asks for. -/
  | sendPong
  /-- A Disconnect with a reason, which closes the session. -/
  | sendDisconnect (reason : DisconnectReason)
deriving DecidableEq, Repr

/-- Every way the session rejects a frame. -/
inductive SessionError where
  /-- A message other than Hello or Disconnect came before the peer's Hello. -/
  | beforeHello (id : Nat)
  /-- A second Hello came in an active session. -/
  | secondHello
  /-- No message of the p2p capability or of a shared capability has the ID. -/
  | unknownId (id : Nat)
  /-- A frame came after a Disconnect. -/
  | closed
  /-- The data of a capability message has `size` bytes, more than 16 MiB. -/
  | tooLarge (size : Nat)
  /-- The frame data did not decode. -/
  | message (error : P2pError)
deriving Repr

/--
The stable code of an error, for the C exports.

A decoding error carries the code of its own error type, plus 10.
-/
def SessionError.code : SessionError → UInt32
  | .beforeHello _ => 1
  | .secondHello => 2
  | .unknownId _ => 3
  | .closed => 4
  | .tooLarge _ => 5
  | .message e => 10 + e.code

/-- One step of a session: its next phase, the event it reports and the actions it sends. -/
structure SessionStep where
  /-- The phase of the session after the frame. -/
  phase : Phase
  /-- What the frame carries, if the session passes anything on. -/
  event : Option Event
  /-- What the session sends back, in order. -/
  actions : List Action

/-- The session after one frame, with what the frame carries and what to send back. -/
def receiveFrame (length : Capability → Nat) (ours : Hello) (phase : Phase)
    (frameData : ByteArray) :
    Except SessionError SessionStep := do
  match phase with
  -- If a Disconnect is received, a peer should disconnect immediately.
  --
  -- So EthLib rejects every frame after it.
  | .closed _ => throw .closed
  | .awaitHello remote =>
    -- `frame-data = msg-id || msg-data`.
    let (id, rest) ← (splitFrame frameData).mapError .message
    -- Both sides must send either Hello or a Disconnect message first.
    --
    -- No other messages may be sent until a Hello is received.
    if id != 0x00 && id != 0x01 then throw (.beforeHello id)
    -- EIP-706: the handshake message is never compressed.
    --
    -- Open point: EthLib reads a Disconnect before Hello uncompressed, as it reads Hello.
    --
    -- No Hello has passed yet, so the peer's version is unknown.
    match ← (decodeBody false id rest).mapError .message with
    -- Upon receiving the Hello message a session is active.
    --
    -- Implementations must ignore any difference in protocol version, so no version fails.
    --
    -- Open point: EthLib never rejects a Hello for its version.
    --
    -- `nodeKey` is the secp256k1 public key corresponding to the node's private key.
    --
    -- It must equal the static key that the RLPx handshake authenticated.
    --
    -- A Hello that names another key gets a Disconnect for an unexpected identity, `0x09`.
    | .hello theirs =>
      if theirs.nodeId = Rlpx.encodePublicKey remote then
        return { phase := .opened length ours theirs, event := some (.p2p (.hello theirs)),
                 actions := [] }
      else
        let reason := DisconnectReason.unexpectedIdentity
        return { phase := .closed (some reason.toNat), event := none,
                 actions := [.sendDisconnect reason] }
    -- A Disconnect may come instead of Hello, and it closes the session.
    --
    -- Open point: EthLib does not check the identities that some reasons of Disconnect name.
    | .disconnect reason =>
      return { phase := .closed reason, event := some (.p2p (.disconnect reason)), actions := [] }
    -- Not reached, since the ID is that of Hello or of Disconnect.
    | _ => throw (.beforeHello id)
  | .active _ _ snappy offsets =>
    -- `frame-data = msg-id || msg-data`.
    let (id, rest) ← (splitFrame frameData).mapError .message
    -- The p2p capability holds the IDs `0x00` to `0x0f`, and defines messages at `0x00` to `0x03`.
    if id < 0x04 then
      -- With Snappy, every message after Hello is compressed, and Hello never is.
      match ← (decodeBody snappy id rest).mapError .message with
      -- Hello is sent once by both sides, so a second one fails.
      | .hello _ => throw .secondHello
      -- Ping requests an immediate reply of Pong from the peer.
      | .ping => return { phase, event := some (.p2p .ping), actions := [.sendPong] }
      -- At any time after protocol negotiation, a Disconnect message may be sent.
      --
      -- Open point: EthLib does not check the identities that some reasons of Disconnect name.
      | .disconnect reason =>
        return { phase := .closed reason, event := some (.p2p (.disconnect reason)), actions := [] }
      -- Pong is the reply to a Ping: EthLib keeps no record of the Pings it sent.
      | .pong => return { phase, event := some (.p2p .pong), actions := [] }
    -- The IDs `0x04` to `0x0f` are reserved for the p2p capability, with no message there.
    else if id < BASE_PROTOCOL_LENGTH then throw (.unknownId id)
    else
      -- The shared capability that holds the ID, by Message ID-based Multiplexing.
      --
      -- An ID that no shared capability holds fails.
      let some (capability, relativeId) := route length offsets id | throw (.unknownId id)
      -- With Snappy, the data is decompressed.
      --
      -- Compressed data that declares more than 16 MiB fails before it is decompressed.
      let data ← (messageData snappy rest).mapError .message
      -- Messages carrying uncompressed data larger than 16 MiB should be rejected.
      --
      -- The limit holds for every message, with or without Snappy.
      if MAX_MESSAGE_SIZE < data.size then throw (.tooLarge data.size)
      return { phase, event := some (.capability capability relativeId data), actions := [] }

end EthLib.Networking.Devp2p
