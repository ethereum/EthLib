module

public import EthLib.Networking.Enr.Multiaddr
public import EthLib.Networking.Proofs.Enr.V4
public import EthLib.Networking.Proofs.Libp2p.Multiaddr

/-!
# Proofs: the multiaddrs of a node record

The libp2p addresses of a record are its QUIC ports, then its TCP ports.

Its discovery addresses are its UDP ports.

Each of them is an address of the record, a port, and the peer ID of its key, and reads back.
-/

@[expose] public section

namespace EthLib.Networking.Enr

open EthLib.Networking.Libp2p
open EthLib.Networking.Proofs.Libp2p.Multiaddr
open EthLib.Networking.Proofs.Libp2p.PeerId

/-- An address and a port of the endpoints come from an endpoint that has that port. -/
theorem mem_endpointPorts {e4 : Option (Endpoint 4)} {e6 : Option (Endpoint 16)}
    {port : ∀ {size : Nat}, Endpoint size → Option UInt16} {ip : Multiaddr.Component}
    {number : UInt16} :
    (ip, number) ∈ endpointPorts e4 e6 port ↔
      (∃ e, e4 = some e ∧ port e = some number ∧ ip = .ip4 e.ip) ∨
        (∃ e, e6 = some e ∧ port e = some number ∧ ip = .ip6 e.ip) := by
  simp only [endpointPorts, List.mem_append, Option.mem_toList, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro (⟨e, he, n, hn, rfl, rfl⟩ | ⟨e, he, n, hn, rfl, rfl⟩)
    · exact .inl ⟨e, he, hn, rfl⟩
    · exact .inr ⟨e, he, hn, rfl⟩
  · rintro (⟨e, he, hn, rfl⟩ | ⟨e, he, hn, rfl⟩)
    · exact .inl ⟨e, he, number, hn, rfl, rfl⟩
    · exact .inr ⟨e, he, number, hn, rfl, rfl⟩

/-- The address of an endpoint is no peer ID. -/
theorem ne_p2p_of_mem_endpointPorts {e4 : Option (Endpoint 4)} {e6 : Option (Endpoint 16)}
    {port : ∀ {size : Nat}, Endpoint size → Option UInt16} {ip : Multiaddr.Component}
    {number : UInt16} (h : (ip, number) ∈ endpointPorts e4 e6 port) (id : ByteArray) :
    ip ≠ .p2p id := by
  rcases mem_endpointPorts.mp h with ⟨e, -, -, rfl⟩ | ⟨e, -, -, rfl⟩ <;> simp

/-- A record gives its multiaddrs exactly when it has endpoints and a key, and they are these. -/
theorem multiaddrs_eq_ok_iff {r : Enr} {multiaddrs : RecordMultiaddrs} :
    -- The record gives these multiaddrs exactly when the facts below hold.
    r.multiaddrs = .ok multiaddrs ↔
      ∃ e4 e6 key,
        -- The record has these endpoints.
        r.endpoints = .ok (e4, e6) ∧
        -- The record has this secp256k1 key, whose peer ID is `<id>`.
        r.publicKeyV4 = .ok key ∧
        -- The libp2p addresses: first each QUIC port as `<ip>/udp/<port>/quic-v1/p2p/<id>`.
        multiaddrs.libp2p =
          (endpointPorts e4 e6 Endpoint.quic).map
              (fun p => [p.1, .udp p.2, .quicV1, .p2p (peerId key)]) ++
            -- Then each TCP port as `<ip>/tcp/<port>/p2p/<id>`.
            (endpointPorts e4 e6 Endpoint.tcp).map (fun p => [p.1, .tcp p.2, .p2p (peerId key)]) ∧
        -- The discovery addresses: each UDP port as `<ip>/udp/<port>/p2p/<id>`.
        multiaddrs.discovery =
          (endpointPorts e4 e6 Endpoint.udp).map (fun p => [p.1, .udp p.2, .p2p (peerId key)]) := by
  unfold Enr.multiaddrs
  cases hend : r.endpoints with
  | error e => simp [bind, Except.bind]
  | ok endpoints =>
    obtain ⟨e4, e6⟩ := endpoints
    cases hkey : r.publicKeyV4 with
    | error e => simp [bind, Except.bind]
    | ok key =>
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
      constructor
      · rintro rfl
        exact ⟨e4, e6, key, rfl, rfl, rfl, rfl⟩
      · rintro ⟨e4', e6', key', he, hk, hl, hd⟩
        simp only [Prod.mk.injEq] at he hk
        obtain ⟨rfl, rfl⟩ := he
        subst hk
        cases multiaddrs
        simp_all

/-- Each multiaddr of a record is non-empty. -/
theorem ne_nil_of_mem_multiaddrs {r : Enr} {multiaddrs : RecordMultiaddrs}
    {multiaddr : Multiaddr} (h : r.multiaddrs = .ok multiaddrs)
    (hmem : multiaddr ∈ multiaddrs.libp2p ∨ multiaddr ∈ multiaddrs.discovery) :
    multiaddr ≠ [] := by
  obtain ⟨_, _, _, -, -, hl, hd⟩ := multiaddrs_eq_ok_iff.mp h
  rw [hl, hd] at hmem
  simp only [List.mem_append, List.mem_map] at hmem
  rcases hmem with (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩ <;> simp

/-- Each multiaddr of a record has valid peer IDs. -/
theorem peerIdsValid_of_mem_multiaddrs {r : Enr} {multiaddrs : RecordMultiaddrs}
    {multiaddr : Multiaddr} (h : r.multiaddrs = .ok multiaddrs)
    (hmem : multiaddr ∈ multiaddrs.libp2p ∨ multiaddr ∈ multiaddrs.discovery) :
    Multiaddr.PeerIdsValid multiaddr := by
  obtain ⟨e4, e6, key, -, hkey, hl, hd⟩ := multiaddrs_eq_ok_iff.mp h
  have hpeer := peerIdOfMultihash_peerId (publicKeyV4_ne_infinity hkey)
  -- The address is no peer ID, the port is no peer ID, and the last component is the key's.
  have hvalid : ∀ (ip : Multiaddr.Component) (middle : List Multiaddr.Component),
      (∀ id, ip ≠ .p2p id) → (∀ id, .p2p id ∉ middle) →
        Multiaddr.PeerIdsValid (ip :: middle ++ [.p2p (peerId key)]) := by
    intro ip middle hip hmiddle id hid
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
      Multiaddr.Component.p2p.injEq] at hid
    rcases hid with hid | hid | rfl
    · exact absurd hid.symm (hip id)
    · exact absurd hid (hmiddle id)
    · exact hpeer
  rw [hl, hd] at hmem
  simp only [List.mem_append, List.mem_map] at hmem
  rcases hmem with (⟨⟨ip, n⟩, hp, rfl⟩ | ⟨⟨ip, n⟩, hp, rfl⟩) | ⟨⟨ip, n⟩, hp, rfl⟩
  · exact hvalid ip [.udp n, .quicV1] (ne_p2p_of_mem_endpointPorts hp) (by simp)
  · exact hvalid ip [.tcp n] (ne_p2p_of_mem_endpointPorts hp) (by simp)
  · exact hvalid ip [.udp n] (ne_p2p_of_mem_endpointPorts hp) (by simp)

/-- Each multiaddr of a record reads back from its text. -/
theorem fromText_toText_of_mem_multiaddrs {r : Enr} {multiaddrs : RecordMultiaddrs}
    {multiaddr : Multiaddr} (h : r.multiaddrs = .ok multiaddrs)
    (hmem : multiaddr ∈ multiaddrs.libp2p ∨ multiaddr ∈ multiaddrs.discovery) :
    Multiaddr.fromText (Multiaddr.toText multiaddr) = .ok multiaddr :=
  Proofs.Libp2p.Multiaddr.fromText_toText (ne_nil_of_mem_multiaddrs h hmem)
    (peerIdsValid_of_mem_multiaddrs h hmem)

/-- Each multiaddr of a record reads back from its binary form. -/
theorem decode_encode_of_mem_multiaddrs {r : Enr} {multiaddrs : RecordMultiaddrs}
    {multiaddr : Multiaddr} (h : r.multiaddrs = .ok multiaddrs)
    (hmem : multiaddr ∈ multiaddrs.libp2p ∨ multiaddr ∈ multiaddrs.discovery) :
    Multiaddr.decode (Multiaddr.encode multiaddr) = .ok multiaddr :=
  Proofs.Libp2p.Multiaddr.decode_encode (ne_nil_of_mem_multiaddrs h hmem)
    (peerIdsValid_of_mem_multiaddrs h hmem)

end EthLib.Networking.Enr
