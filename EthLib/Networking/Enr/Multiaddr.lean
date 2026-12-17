module

public import EthLib.Networking.Enr.Address
public import EthLib.Networking.Enr.V4
public import EthLib.Networking.Libp2p.Multiaddr

/-!
# `Networking.Enr.Multiaddr`

The multiaddrs of a node record, split into the addresses of libp2p and those of discovery.

The beacon API keeps the two apart in a node [identity]: `p2p_addresses` and `discovery_addresses`.

[identity]: https://github.com/ethereum/beacon-APIs/blob/64763d44e4ed09eef432c5b94d9688a444064b13/types/p2p.yaml#L9-L19
-/

@[expose] public section

namespace EthLib.Networking.Enr

open EthLib.Networking.Libp2p

/-- The address of each endpoint as a component, with one of its ports, when it has that port. -/
def endpointPorts (e4 : Option (Endpoint 4)) (e6 : Option (Endpoint 16))
    (port : ∀ {size : Nat}, Endpoint size → Option UInt16) : List (Multiaddr.Component × UInt16) :=
  -- The IPv4 endpoint first, then the IPv6 one.
  (e4.bind fun e => (port e).map (.ip4 e.ip, ·)).toList ++
    (e6.bind fun e => (port e).map (.ip6 e.ip, ·)).toList

/-- The multiaddrs of a node record: those that libp2p serves, and those where discv5 listens. -/
structure RecordMultiaddrs where
  /-- The libp2p addresses: each QUIC address, then each TCP address. -/
  libp2p : List Multiaddr
  /-- The discovery addresses: the UDP port of each address. -/
  discovery : List Multiaddr
  deriving DecidableEq, Repr

/-- The multiaddrs of a node record, each ended with the peer ID of its secp256k1 key. -/
def Enr.multiaddrs (r : Enr) : Except EnrError RecordMultiaddrs := do
  -- The p2p interface: multiaddrs can be derived securely from an authenticated record.
  --
  -- The signature is not checked here, so a caller verifies the record first.
  --
  -- The IPv6 endpoint takes the `tcp` and `udp` ports when `tcp6` and `udp6` are absent.
  --
  -- It does not take the `quic` port.
  let (e4, e6) ← r.endpoints
  -- Peer-ids: the peer ID of the secp256k1 key, the identity multihash of its protobuf.
  let id := peerId (← r.publicKeyV4)
  -- The ENR structure section of the p2p interface gives the ports.
  --
  -- The `quic` and `tcp` ports are libp2p ports, and the `udp` port is the one of discv5.
  --
  -- The Transport section: clients should prioritise a peer's QUIC addresses.
  --
  -- So every QUIC address comes before every TCP address.
  let quic := (endpointPorts e4 e6 Endpoint.quic).map fun p => [p.1, .udp p.2, .quicV1, .p2p id]
  let tcp := (endpointPorts e4 e6 Endpoint.tcp).map fun p => [p.1, .tcp p.2, .p2p id]
  -- The discovery addresses: the `udp` port of each endpoint.
  let udp := (endpointPorts e4 e6 Endpoint.udp).map fun p => [p.1, .udp p.2, .p2p id]
  return { libp2p := quic ++ tcp, discovery := udp }

end EthLib.Networking.Enr
