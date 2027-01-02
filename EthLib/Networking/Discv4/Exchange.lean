module

public import EthLib.Networking.Discv4.Packet
public import EthLib.Networking.Discv5.Distance

/-!
# `Networking.Discv4.Exchange`

When a node of discv4 answers a packet.

The sources are the section Endpoint Proof and the sections of the packets of [discv4].

A node answers a query only from a node that has proved its endpoint: its key and its IP address.

That guards against traffic amplification: a forged source address gets no large answer.

The source requires that endpoint proof, with must, before FindNode and ENRRequest get an answer.

It states the other rules with should or may, and this module makes them all rules.

The node's own Ping, after 12 hours without contact, is left to the caller.

[discv4]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv4/discv4.md#L48-L170
-/

@[expose] public section

namespace EthLib.Networking.Discv4

open EthLib.Cryptography.Secp256k1
open EthLib.Serialization.Rlp

/-- How long an endpoint proof lasts, in seconds: 12 hours.

A Pong within the last 12 hours verifies a sender, in [§Endpoint Proof][proof].

[proof]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv4/discv4.md#endpoint-proof -/
def ENDPOINT_PROOF_SECONDS : Nat := 12 * 3600

/-- Where a packet comes from: its IP address and UDP port. -/
structure Address where
  /-- The IP address: 4 bytes for IPv4, 16 for IPv6. -/
  ip : ByteArray
  /-- The UDP port. -/
  port : UInt16
  deriving DecidableEq

/-- What a node remembers of one node at one IP address. -/
structure Peer where
  /-- The hash of the most recent Ping that the node sent to it there, if any. -/
  lastPingHash : Option (Vector UInt8 32)
  /-- The time of the last Pong that it signed from there and that carried the hash of that Ping. -/
  lastPongTime : Option Nat
  deriving DecidableEq

/-- A node of the network: its public key, and the IP address that its packets come from. -/
abbrev Remote := Point × ByteArray

/-- What a node remembers of every node at every IP address; one it never met has nothing. -/
abbrev PeerState := Remote → Peer

/-- The state of a node that has met no other node. -/
def PeerState.empty : PeerState := fun _ => { lastPingHash := none, lastPongTime := none }

/-- The state with the peer of one node at one IP address replaced. -/
def PeerState.set (state : PeerState) (remote : Remote) (peer : Peer) : PeerState :=
  fun r => if r = remote then peer else state r

/-- What a node puts into the packets that it sends. -/
structure LocalNode where
  /-- The expiration of each packet that it sends, a UNIX time. -/
  expiration : Nat
  /-- Its record sequence number, which its Pong carries. -/
  enrSeq : Option UInt64
  /-- The nodes of its table that it gives for a target. -/
  neighbors : Vector UInt8 64 → List Node
  /-- Its node record, as an RLP item. -/
  record : Item

/-- Whether a node at an IP address has proved its endpoint at a time. -/
def proven (now : Nat) (state : PeerState) (remote : Remote) : Bool :=
  -- Endpoint Proof: the sender is verified if it sent a valid Pong with matching ping hash.
  --
  -- The source does not say what the proof is keyed by.
  --
  -- EthLib keys it by the node's key and its IP address, both.
  --
  -- A proof by the address alone would let any key that forges that address draw answers to it.
  --
  -- The UDP port is left out: a large answer floods the IP address, whatever its port.
  match (state remote).lastPongTime with
  -- That Pong came within the last 12 hours; 12 hours exactly still counts.
  | some time => time ≤ now && now ≤ time + ENDPOINT_PROOF_SECONDS
  -- No such Pong, so the sender is not verified.
  | none => false

/-- The Keccak-256 hash of a public key, taken on its 64 bytes `x || y`.

The key itself is the node ID, and [§Node Identities][ids] measures distance on its hash.

[ids]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv4/discv4.md#node-identities -/
def keyHash (key : Vector UInt8 64) : Vector UInt8 32 :=
  keccak key.toList

/-- The distance between two public keys: the XOR of their hashes, read as big-endian numbers.

[§Node Identities][ids] writes `distance(n₁, n₂) = keccak256(n₁) XOR keccak256(n₂)`.

[ids]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv4/discv4.md#node-identities -/
def keyDistance (a b : Vector UInt8 64) : Nat :=
  Discv5.distance (keyHash a) (keyHash b)

/-- How many nodes answer a FindNode: the closest 16 of [§FindNode Packet][findnode].

[findnode]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv4/discv4.md#findnode-packet-0x03 -/
def FIND_NODE_RESULTS : Nat := 16

/-- The nodes of a table closest to a target key: at most 16, nearest first.

It is the answer to a FindNode of [§FindNode Packet][findnode].

[findnode]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv4/discv4.md#findnode-packet-0x03 -/
def closestNodes (target : Vector UInt8 64) (table : List Node) : List Node :=
  -- FindNode: the recipient replies with the closest 16 nodes to `target` in its local table.
  --
  -- Not in the source: nodes at the same distance keep their order in the table, by a stable sort.
  (table.mergeSort fun a b => keyDistance a.id target ≤ keyDistance b.id target).take
    FIND_NODE_RESULTS

/-- The most nodes of one Neighbors packet.

It is EthLib's choice: [§Neighbors Packet][neighbors] gives no count of nodes per packet.

Twelve IPv6 nodes, with ports of two bytes and an expiration of four, make a packet of 1201 bytes.

Thirteen such nodes make 1292 bytes, more than the 1280 bytes of [§Wire Protocol][wire].

[neighbors]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv4/discv4.md#neighbors-packet-0x04
[wire]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv4/discv4.md#wire-protocol -/
def MAX_NEIGHBORS : Nat := 12

/-- The Neighbors packets that carry a list of nodes, at most twelve nodes each.

The source asks for the closest 16 nodes, so they take two packets. -/
def neighborsPackets (expiration : Nat) (nodes : List Node) : List Packet :=
  -- The source writes Neighbors packets, in the plural, and gives no count per packet.
  --
  -- EthLib puts at most twelve nodes in each, so each packet stays within 1280 bytes.
  if nodes.length ≤ MAX_NEIGHBORS then [.neighbors nodes expiration]
  else .neighbors (nodes.take MAX_NEIGHBORS) expiration ::
    neighborsPackets expiration (nodes.drop MAX_NEIGHBORS)
termination_by nodes.length
decreasing_by simp only [List.length_drop, MAX_NEIGHBORS] at *; omega

/-- The state after the node sends a Ping with a hash to a node at an IP address. -/
def sendPing (state : PeerState) (remote : Remote) (hash : Vector UInt8 32) : PeerState :=
  -- The node keeps the hash of its most recent Ping, which a Pong must carry.
  state.set remote { state remote with lastPingHash := some hash }

/-- The expiration of a packet; an ENRResponse has none. -/
def Packet.expiration? : Packet → Option Nat
  -- Each `packet-data` but that of ENRResponse holds `expiration`, an absolute UNIX time stamp.
  | .ping _ _ _ e _ | .pong _ _ e _ | .findNode _ e | .neighbors _ e | .enrRequest e => some e
  | .enrResponse .. => none

/-- Whether a packet has expired at a time: its expiration lies in the past. -/
def Packet.expired (now : Nat) (p : Packet) : Bool :=
  match p.expiration? with
  -- A time stamp that lies in the past is strictly before now, so `e = now` has not expired.
  | some e => e < now
  -- ENRResponse has no `expiration`, so it never expires.
  | none => false

/-- The state of a node after it receives a packet from an address, and the packets it sends back.

The packet's sender is the key that signed it, at the IP address that it came from. -/
def receive (node : LocalNode) (now : Nat) (state : PeerState) (address : Address)
    (received : Received) :
    PeerState × List Packet :=
  -- Packets containing a time stamp that lies in the past may not be processed.
  --
  -- EthLib does not process them: the state stays, and no answer is sent.
  if received.packet.expired now then (state, [])
  else
    match received.packet with
    -- Ping: the recipient should reply with a Pong, whose `ping-hash` is the hash of the Ping.
    --
    -- Not in the source: `to` is the IP address and UDP port that the Ping came from.
    --
    -- Its TCP port is the one that the Ping gives in `from`.
    | .ping _ sender _ _ _ =>
      (state, [.pong { ip := address.ip, udpPort := address.port, tcpPort := sender.tcpPort }
          received.hash node.expiration node.enrSeq])
    -- Pong: a Pong with the hash of the most recent Ping proves the endpoint from now.
    --
    -- That Ping went to the key that signed the Pong, at the IP address that the Pong came from.
    | .pong _ hash _ _ =>
      if (state (received.sender, address.ip)).lastPingHash = some hash then
        (state.set (received.sender, address.ip)
          { state (received.sender, address.ip) with lastPongTime := some now }, [])
      -- Implementations should ignore pongs without the hash of the most recent ping.
      else (state, [])
    -- FindNode: Neighbors with the closest nodes to `target`, only from a verified sender.
    | .findNode target _ =>
      (state, if proven now state (received.sender, address.ip) then
        neighborsPackets node.expiration (node.neighbors target) else [])
    -- ENRRequest: an ENRResponse with the node's record, only from a verified sender.
    --
    -- Its `request-hash` is the `hash` field of the header of the ENRRequest packet.
    --
    -- A Pong similarly echoes the header hash of its Ping.
    | .enrRequest _ =>
      (state, if proven now state (received.sender, address.ip) then
        [.enrResponse received.hash node.record] else [])
    -- Neighbors and ENRResponse are replies, which the node checks on their own.
    | .neighbors .. | .enrResponse .. => (state, [])

/-- Whether an ENRResponse answers an ENRRequest that the node sent to the node of a key. -/
def acceptEnrResponse (queried : Point) (request response : Received) : Bool :=
  match request.packet, response.packet with
  -- `request-hash` is the `hash` field of the header of the ENRRequest packet being replied to.
  --
  -- So EthLib compares it with the `hash` of the request header, as for `ping-hash`.
  --
  -- Not in the source: the response must be signed by the node that the request went to.
  --
  -- The address of the response is not checked: the key already names the node.
  --
  -- Two requests with the same expiration have the same hash, so the hash alone names no node.
  --
  -- The recipient should verify that the record is signed by the key that signed the response.
  | .enrRequest _, .enrResponse hash record =>
    response.sender == queried && hash == request.hash && recordSignedBy response.sender record
  -- Only an ENRResponse answers an ENRRequest.
  | _, _ => false

/-- An event of a node: a Ping that it sends, or a packet that it receives. -/
inductive Event where
  /-- The node sends a Ping with a hash to the node of a key at an IP address. -/
  | sent (remote : Remote) (hash : Vector UInt8 32)
  /-- The node receives a packet from an address at a time. -/
  | received (now : Nat) (address : Address) (packet : Received)

/-- The state of a node after an event, and the packets that it sends back. -/
def step (node : LocalNode) (state : PeerState) : Event → PeerState × List Packet
  | .sent remote hash => (sendPing state remote hash, [])
  | .received now address packet => receive node now state address packet

/-- The state of a node after a run of events, from a node that has met no other node. -/
def run (node : LocalNode) (events : List Event) : PeerState :=
  events.foldl (fun state event => (step node state event).1) PeerState.empty

end EthLib.Networking.Discv4
