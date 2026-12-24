module

public import EthLib.Base.ByteOrder
public import EthLib.Networking.Discv5.Handshake
public import EthLib.Networking.Discv5.Session
public import EthLib.Networking.Enr.V4
public import Std.Data.TreeMap

/-!
# `Networking.Discv5.Node`

The session states of a discv5 node.

The sources are the sections Sessions to Session Cache of [the theory text], and [the wire text].

A challenge lasts the handshake timeout, and the node keeps a bounded number of challenges.

Its session cache is bounded too.

[the theory text]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv5/discv5-theory.md#sessions
[the wire text]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv5/discv5-wire.md#udp-communication
-/

@[expose] public section

namespace EthLib.Networking.Discv5

open EthLib.Cryptography
open EthLib.Cryptography.Secp256k1

/-- The UDP endpoint of a peer: its IP address and port. -/
structure Endpoint where
  /-- The IP address, 4 or 16 bytes. -/
  ip : ByteArray
  /-- The UDP port. -/
  port : UInt16
  deriving DecidableEq

/-- The order of endpoints that keys the stores of a node: by IP address, then by port. -/
instance : Ord Endpoint :=
  ⟨compareLex (compareOn fun e : Endpoint => e.ip.data.toList) (compareOn Endpoint.port)⟩

/-- The key of the session and challenge caches: the node ID of the peer and its endpoint.

The keys of a session are tied to the node ID and to the IP address and UDP port of the peer.

So keys from one endpoint never open a packet from another, and the peer must handshake again. -/
structure SessionCacheKey where
  /-- The node ID of the peer. -/
  nodeId : NodeId
  /-- The endpoint that the packets of the peer come from. -/
  endpoint : Endpoint
  deriving DecidableEq

/-- The order of the cache keys: by node ID, then by endpoint. -/
instance : Ord SessionCacheKey :=
  ⟨compareLex (compareOn SessionCacheKey.nodeId) (compareOn SessionCacheKey.endpoint)⟩

/-- An established session: its keys, which side this node took, and its outgoing counter. -/
structure Session where
  /-- The session keys of the handshake. -/
  keys : SessionKeys
  /-- Whether this node started the handshake, and so sends with the initiator key. -/
  initiator : Bool
  /-- The number of messages that this node has sealed in the session. -/
  counter : UInt32
  deriving DecidableEq

/-- The key with which this node seals its messages in a session. -/
def Session.outgoingKey (s : Session) : Aes.Key .aes128 :=
  -- Node A sends under `initiator-key` from step 3, and node B under `recipient-key` from step 4.
  sessionKey (if s.initiator then s.keys.initiatorKey else s.keys.recipientKey)

/-- The key with which this node opens the messages of its peer in a session. -/
def Session.incomingKey (s : Session) : Aes.Key .aes128 :=
  -- Each side opens under the key with which the other side sends.
  sessionKey (if s.initiator then s.keys.recipientKey else s.keys.initiatorKey)

/-- A WHOAREYOU challenge that this node sent: the packet, its challenge data and its time. -/
structure SentChallenge where
  /-- The WHOAREYOU packet, which this node sends again while the challenge is pending. -/
  packet : ByteArray
  /-- The challenge data, which the handshake of the peer signs. -/
  challengeData : ByteArray
  /-- The time at which this node sent the challenge, in milliseconds. -/
  sentAt : Nat
  deriving DecidableEq

/-- A request that this node sent and that no answer has met yet. -/
structure Request where
  /-- The node ID of the peer. -/
  id : NodeId
  /-- The nonce of its packet, which a WHOAREYOU mirrors. -/
  nonce : Vector UInt8 12
  /-- The plaintext of the message, which a handshake packet sends again. -/
  plaintext : ByteArray
  deriving DecidableEq

/-- What a node keeps: its sessions and challenges by session key, and its requests by endpoint.

A packet that cannot be read, or a step that fails, leaves the state as it is and sends nothing. -/
structure NodeState where
  /-- The session cache: each session with the time it was last used, in milliseconds. -/
  sessions : Std.TreeMap SessionCacheKey (Session × Nat)
  /-- The WHOAREYOU challenges that this node sent, by the node ID and endpoint of the peer. -/
  challenges : Std.TreeMap SessionCacheKey SentChallenge
  /-- The requests that this node sent, one per endpoint. -/
  requests : Std.TreeMap Endpoint Request

/-- The state of a node that has met no peer. -/
def NodeState.empty : NodeState := { sessions := ∅, challenges := ∅, requests := ∅ }

/-- How long a challenge lasts, in milliseconds: the handshake timeout of 1 second.

Step 2 of [§Handshake Steps][steps] keeps a challenge for a short duration, with no number.

The 1 s is the timeout for the handshake in [§UDP Communication][udp].

[steps]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv5/discv5-theory.md#step-2-node-b-responds-with-challenge
[udp]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv5/discv5-wire.md#udp-communication -/
def HANDSHAKE_TIMEOUT : Nat := 1000

/-- The most sessions that the session cache holds, an EthLib choice.

The text asks for a limited number of sessions in an LRU cache, with no number. -/
def MAX_SESSIONS : Nat := 1024

/-- The most challenges that a node keeps at once, an EthLib choice.

The text bounds a challenge by time only; a flood within one timeout needs a bound in number too. -/
def MAX_CHALLENGES : Nat := 1024

/-- Whether a challenge sent at a time is still pending at a later time. -/
def SentChallenge.live (now : Nat) (c : SentChallenge) : Bool :=
  -- Node B stores the challenge for a short duration: here, the handshake timeout.
  now < c.sentAt + HANDSHAKE_TIMEOUT

/-- The session of a peer at an endpoint, if the cache holds one. -/
def NodeState.session? (state : NodeState) (key : SessionCacheKey) : Option Session :=
  state.sessions[key]?.map (·.1)

/-- The challenge pending for a peer at an endpoint at a time, if one is. -/
def NodeState.challenge? (state : NodeState) (now : Nat) (key : SessionCacheKey) :
    Option SentChallenge :=
  match state.challenges[key]? with
  -- A challenge counts only until it expires.
  | some c => if c.live now then some c else none
  | none => none

/-- The older of an entry and the oldest entry so far, by their times. -/
def oldestStep {κ α : Type} (time : α → Nat) (best : Option (κ × Nat)) (key : κ) (value : α) :
    Option (κ × Nat) :=
  match best with
  -- The earlier key keeps its place on a tie, so the result is the first in key order.
  | some (_, t) => if time value < t then some (key, time value) else best
  | none => some (key, time value)

/-- The key of a map whose value has the smallest time, if the map holds any. -/
def oldest {κ α : Type} [Ord κ] (map : Std.TreeMap κ α) (time : α → Nat) : Option κ :=
  (map.foldl (oldestStep time) none).map (·.1)

/-- The cache with a session stored under a key, used at a time.

A new key in a full cache first evicts the least recently used session. -/
def putSession (sessions : Std.TreeMap SessionCacheKey (Session × Nat)) (now : Nat)
    (key : SessionCacheKey)
    (session : Session) : Std.TreeMap SessionCacheKey (Session × Nat) :=
  -- Session Cache: a limited number of sessions in an in-memory LRU cache.
  if key ∈ sessions ∨ sessions.size < MAX_SESSIONS then sessions.insert key (session, now)
  else
    match oldest sessions (·.2) with
    | some old => (sessions.erase old).insert key (session, now)
    | none => sessions.insert key (session, now)

/-- The challenges with a new one stored for a peer at an endpoint, sent at a time.

A new key in a full store first evicts the oldest challenge. -/
def putChallenge (challenges : Std.TreeMap SessionCacheKey SentChallenge) (key : SessionCacheKey)
    (challenge : SentChallenge) : Std.TreeMap SessionCacheKey SentChallenge :=
  -- Session Cache: the handshake is tied to the node ID and the IP address and port.
  --
  -- So a packet with a forged node ID neither replaces nor blocks the challenge of another peer.
  if key ∈ challenges ∨ challenges.size < MAX_CHALLENGES then challenges.insert key challenge
  else
    -- A full store evicts its oldest challenge, so a flood cannot shut a new peer out for long.
    match oldest challenges SentChallenge.sentAt with
    | some old => (challenges.erase old).insert key challenge
    | none => challenges.insert key challenge

/-- What a node knows of itself and of its peers. -/
structure LocalNode where
  /-- The static private key of the node. -/
  staticKey : Fn
  /-- The node ID of the node. -/
  nodeId : NodeId
  /-- The record of the node, sent in a handshake when the peer's copy is missing or older. -/
  record : ByteArray
  /-- The sequence number of the record of the node. -/
  enrSeq : UInt64
  /-- The public key of a peer, from its record, if the node has it. -/
  publicKeyOf : NodeId → Option Point
  /-- The sequence number of the record of a peer that the node has, or 0. -/
  knownSeq : NodeId → UInt64
  /-- The plaintext of the answer to a message, if the node answers it. -/
  answer : ByteArray → Option ByteArray

/-- The random values of one step, which the caller supplies.

They are the last 8 bytes of a nonce, the ID nonce, the masking IV and the ephemeral key. -/
structure Randoms where
  /-- The masking IV of a packet that the node sends. -/
  maskingIv : Vector UInt8 16
  /-- The last 8 bytes of a nonce. -/
  nonceTail : Vector UInt8 8
  /-- The ID nonce of a new WHOAREYOU. -/
  idNonce : Vector UInt8 16
  /-- The ephemeral private key of a handshake. -/
  ephemeralKey : Fn

/-- The nonce of the message numbered `counter`: the counter in 4 big-endian bytes, then 8 bytes.

The section Session Cache strongly recommends this layout, so that the nonces of a session differ.

The counter wraps after `2^32` messages, a bound that the text leaves to the node.

After a wrap, two nonces repeat only if their 8 random bytes repeat too.
-/
def counterNonce (counter : UInt32) (tail : Vector UInt8 8) : Vector UInt8 12 :=
  -- Session Cache: the outgoing message count in the first 32 bits of the 96-bit nonce.
  --
  -- The remaining 64 bits are random.
  --
  -- The nonce is a big-endian `uint96`, so its first 32 bits are its high bits.
  --
  -- So the counter is written big-endian.
  (Base.ByteOrder.toBE 4 counter.toNat : Vector UInt8 4)
    ++ tail

/-- An ordinary message packet sealed in a session, and the session with its counter raised. -/
def sealInSession (node : LocalNode) (rand : Randoms) (peer : NodeId) (session : Session)
    (plaintext : ByteArray) : Except SessionError (ByteArray × Session) := do
  -- Session Cache: the nonce encodes the count of outgoing messages of the session.
  let nonce := counterNonce session.counter rand.nonceTail
  -- An ordinary message packet, under the key with which this side of the session sends.
  let bytes ← sealMessage session.outgoingKey node.nodeId peer rand.maskingIv nonce plaintext
  -- The count grows by one per sealed message, so the nonces differ until it wraps.
  return (bytes, { session with counter := session.counter + 1 })

/-- The answer to a plaintext in a session, sealed, and the state with the raised counter.

Nothing is sent when the node does not answer, or when sealing fails. -/
def answerIn (node : LocalNode) (rand : Randoms) (now : Nat) (state : NodeState)
    (key : SessionCacheKey) (session : Session) (plaintext : ByteArray) :
    NodeState × List ByteArray :=
  match node.answer plaintext with
  -- A message that the node does not answer sends nothing.
  | none => (state, [])
  | some reply =>
    -- The response, sealed in the session; the session keeps its raised counter.
    match sealInSession node rand key.nodeId session reply with
    | .ok (bytes, session) =>
      ({ state with sessions := putSession state.sessions now key session }, [bytes])
    -- A response that cannot be sealed, such as one over 1280 bytes, is not sent.
    | .error _ => (state, [])

/-- The step for an ordinary message packet from a peer. -/
def receiveMessage (node : LocalNode) (rand : Randoms) (now : Nat) (state : NodeState)
    (key : SessionCacheKey) (nonce : Vector UInt8 12) (packet : Packet) :
    NodeState × List ByteArray :=
  -- Step 2: with session keys for the source node ID, node B tries to decrypt the message.
  --
  -- Session Cache: the keys are those of that node ID at that IP address and port.
  let opened := match state.session? key with
    | some session => (openPacket SessionError.packet SessionError.decryption
        session.incomingKey packet).toOption.map (session, ·)
    | none => none
  match opened with
  -- Step 2: decryption and authentication succeed, so node B responds to the message.
  | some (session, plaintext) =>
    -- An answer from the peer of a request of this node settles that request.
    --
    -- Not in the source: any message that opens from that peer settles it, not only the response.
    let settled := match state.requests[key.endpoint]? with
      | some request => decide (request.id = key.nodeId)
      | none => false
    let requests := if settled then state.requests.erase key.endpoint else state.requests
    -- The session was used now, which the LRU order of the cache records.
    let state := { state with
      sessions := putSession state.sessions now key session
      requests := requests }
    answerIn node rand now state key session plaintext
  | none =>
    match state.challenge? now key with
    -- Handshake Implementation Considerations: a message packet while a challenge is pending.
    --
    -- The node re-sends the challenge already in progress, instead of creating a new one.
    | some challenge => (state, [challenge.packet])
    | none =>
      -- Step 2: no keys, or no decryption, so node B sends a WHOAREYOU with a new `id-nonce`.
      --
      -- Its `enr-seq` is that of the record of A that node B has, or zero without one.
      --
      -- Its `nonce` is that of the message packet that caused it.
      match makeWhoareyou key.nodeId rand.maskingIv nonce rand.idNonce
        (node.knownSeq key.nodeId) with
      -- Step 2: node B stores the challenge for step 4, for a short duration.
      --
      -- The record of A stays among what the node knows of its peers, not in the challenge.
      | .ok (bytes, challengeData) =>
        let challenge : SentChallenge := { packet := bytes, challengeData, sentAt := now }
        ({ state with challenges := putChallenge state.challenges key challenge }, [bytes])
      | .error _ => (state, [])

/-- The step for a WHOAREYOU from an endpoint: a handshake packet for the request it mirrors. -/
def receiveWhoareyou (node : LocalNode) (rand : Randoms) (now : Nat) (state : NodeState)
    (endpoint : Endpoint) (bytes : ByteArray) : NodeState × List ByteArray :=
  -- Not in the source: EthLib keeps one pending request per endpoint, the last one sent.
  --
  -- So a WHOAREYOU for an earlier request is ignored, where the source re-sends that request.
  --
  -- A node with at most one request in flight per peer meets the source exactly.
  match state.requests[endpoint]?, readWhoareyou node.nodeId bytes with
  | some request, .ok challenge =>
    -- Step 3: the `nonce` of the WHOAREYOU mirrors the `nonce` of the request packet.
    if challenge.nonce = request.nonce then
      -- Step 1: node A must have a copy of the record of node B, here its public key.
      match node.publicKeyOf request.id with
      | some destKey =>
        -- A new session, whose count of outgoing messages starts at 0.
        let nonce := counterNonce 0 rand.nonceTail
        -- Step 3: node A includes its record when the challenge's `enr-seq` is below its own.
        --
        -- Handshake Message Packet: when `enr-seq` is zero, the record must be sent.
        --
        -- So the record goes with every challenge of `enr-seq` zero.
        --
        -- That holds even when the node's own record has sequence number 0.
        --
        -- The wire text allows no record only when `enr-seq` matches the node's own number.
        --
        -- So for an `enr-seq` higher than its own, the wire text requires the record.
        --
        -- Step 3 does not, and EthLib follows step 3 there.
        let record :=
          if challenge.enrSeq = 0 ∨ challenge.enrSeq < node.enrSeq then node.record else .empty
        -- Step 3: the request is re-sent as a handshake message packet, under `initiator-key`.
        match sealHandshake rand.ephemeralKey node.staticKey challenge.challengeData node.nodeId
            request.id destKey rand.maskingIv nonce record request.plaintext with
        | .ok (packet, keys) =>
          -- Session Cache: the session is tied to the node ID of B and to this endpoint.
          --
          -- The handshake message took nonce count 0, so the counter is 1.
          --
          -- The request keeps the new nonce, which the next WHOAREYOU would mirror.
          let key : SessionCacheKey := { nodeId := request.id, endpoint }
          ({ state with
              sessions :=
                putSession state.sessions now key { keys, initiator := true, counter := 1 }
              requests := state.requests.insert endpoint { request with nonce := nonce } },
            [packet])
        | .error _ => (state, [])
      | none => (state, [])
    -- A WHOAREYOU that mirrors no pending request is ignored.
    else (state, [])
  -- Handshake Implementation Considerations: with no request pending, the WHOAREYOU is ignored.
  --
  -- So is a packet that is not a WHOAREYOU addressed to this node.
  | _, _ => (state, [])

/-- The public key of a peer from the record in its handshake packet.

The record must verify, and its node ID must be the source ID of the packet. -/
def recordKey (srcId : NodeId) (record : ByteArray) : Option Point :=
  -- Step 4: node B must first validate the record, by checking its signature.
  match Enr.decode record with
  | .ok r =>
    match Enr.nodeId r with
    -- Not in step 4: the node ID of the record must be the `src-id` of the packet.
    | .ok id => if Enr.verifyV4 r && id == srcId then r.publicKeyV4.toOption else none
    | .error _ => none
  | .error _ => none

/-- The public key that a handshake packet from a peer is checked under.

A record in the packet must verify; with no record, the key is the one the node already holds. -/
def handshakeKey (node : LocalNode) (srcId : NodeId) (record : ByteArray) : Option Point :=
  -- Step 4: if the packet contains a node record, B must first validate it.
  --
  -- A record that fails validation fails the handshake, even when B already holds a key of A.
  --
  -- A record that verifies has node ID `src-id`, the Keccak-256 hash of its key.
  --
  -- EthLib does not check that this key equals the key that B holds.
  if record.isEmpty then node.publicKeyOf srcId else recordKey srcId record

/-- The step for a handshake packet from an endpoint, which answers a pending challenge. -/
def receiveHandshake (node : LocalNode) (rand : Randoms) (now : Nat) (state : NodeState)
    (key : SessionCacheKey) (record bytes : ByteArray) : NodeState × List ByteArray :=
  -- Step 4: node B loads the WHOAREYOU challenge that it stored, and the record of node A.
  --
  -- An expired challenge answers no handshake.
  --
  -- Without a record of A, the packet must contain one, and it must verify.
  --
  -- A record in the packet must verify too, and then B uses its key.
  match state.challenge? now key, handshakeKey node key.nodeId record with
  | some challenge, some srcKey =>
    -- Step 4: verify `id-signature`, derive the session keys, then decrypt the message.
    match openHandshake node.staticKey challenge.challengeData node.nodeId srcKey bytes with
    | .ok received =>
      -- Step 4: the message decrypts and authenticates, so the new session keys are valid.
      --
      -- Node B is the recipient of the handshake, and the answered challenge leaves the store.
      let session : Session := { keys := received.keys, initiator := false, counter := 0 }
      let state := { state with
        sessions := putSession state.sessions now key session
        challenges := state.challenges.erase key }
      -- Step 4: node B responds to the message, under `recipient-key`.
      answerIn node rand now state key session received.message
    | .error _ => (state, [])
  -- No pending challenge, or no public key of node A: the packet is ignored.
  | _, _ => (state, [])

/-- The state of a node after a packet from an endpoint at a time, and the packets it sends back.

The time is in milliseconds. -/
def receivePacket (node : LocalNode) (rand : Randoms) (now : Nat) (state : NodeState)
    (endpoint : Endpoint)
    (bytes : ByteArray) : NodeState × List ByteArray :=
  -- Protocol Header: the node unmasks the header under `dest-id[:16]`, with its own ID.
  match Packet.decode node.nodeId bytes with
  | .ok packet =>
    -- The `flag` identifies the kind of packet.
    match packet.header.authdata with
    -- Flag 0: an ordinary message packet, from `src-id` at this endpoint.
    | .message srcId =>
      receiveMessage node rand now state { nodeId := srcId, endpoint } packet.header.nonce packet
    -- Flag 1: a WHOAREYOU, matched to a pending request by its endpoint.
    | .whoareyou .. => receiveWhoareyou node rand now state endpoint bytes
    -- Flag 2: a handshake message packet, from `src-id` at this endpoint.
    | .handshake srcId _ _ record =>
      receiveHandshake node rand now state { nodeId := srcId, endpoint } record bytes
  -- A packet that cannot be read changes nothing, and gets no answer.
  | .error _ => (state, [])

/-- A request to a peer at a time: in its session if one exists, and otherwise as a sealed packet.

Without a session, the request is sealed under a key that the peer does not have. -/
def sendRequest (node : LocalNode) (rand : Randoms) (now : Nat) (state : NodeState)
    (key : SessionCacheKey) (unknownKey : Aes.Key .aes128) (plaintext : ByteArray) :
    NodeState × List ByteArray :=
  match state.session? key with
  -- Step 1: with session keys for node B, node A encrypts its request with those keys.
  | some session =>
    match sealInSession node rand key.nodeId session plaintext with
    | .ok (bytes, next) =>
      -- Handshake Implementation Considerations: the node keeps a reference to the sent request.
      --
      -- Its nonce is the one that a WHOAREYOU would mirror.
      ({ state with
          sessions := putSession state.sessions now key next
          requests := state.requests.insert key.endpoint
            { id := key.nodeId, nonce := counterNonce session.counter rand.nonceTail, plaintext } },
        [bytes])
    | .error _ => (state, [])
  -- Step 1: without keys, node A sends an ordinary message packet with random message content.
  --
  -- Here it is the request under a key that B does not have, as in the example of step 1.
  --
  -- Node B cannot open it, and answers with a WHOAREYOU that starts the handshake.
  | none =>
    let nonce := counterNonce 0 rand.nonceTail
    match sealMessage unknownKey node.nodeId key.nodeId rand.maskingIv nonce plaintext with
    -- The request is kept, for the WHOAREYOU that mirrors its nonce.
    | .ok bytes =>
      ({ state with
          requests := state.requests.insert key.endpoint { id := key.nodeId, nonce, plaintext } },
        [bytes])
    | .error _ => (state, [])

end EthLib.Networking.Discv5
