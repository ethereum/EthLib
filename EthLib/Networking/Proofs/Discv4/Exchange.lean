module

public import EthLib.Networking.Discv4.Exchange
public import Batteries.Data.List.Basic
public import Mathlib.Data.List.Induction
import EthLib.Networking.Proofs.Discv4.Packet

/-!
# `Networking.Proofs.Discv4.Exchange`

Properties of the exchange rules of discv4.

Along a run, a node answers with Neighbors or an ENRResponse only after a matching Pong.

That Pong came from the same key and the same IP address as the query.

A sender with no endpoint proof gets at most one Pong per packet.

That Pong is at most 44 bytes (IPv4) or 56 bytes (IPv6) larger than the packet.
-/

@[expose] public section

namespace EthLib.Networking.Discv4

open EthLib.Cryptography.Secp256k1

/-- A Neighbors packet carries one of the packets of a list of nodes. -/
theorem type_of_mem_neighborsPackets {expiration : Nat} :
    (nodes : List Node) → {p : Packet} → p ∈ neighborsPackets expiration nodes → p.type = 0x04
  | nodes, p, member => by
    unfold neighborsPackets at member
    split at member
    · simp only [List.mem_singleton] at member
      subst member
      rfl
    · rcases List.mem_cons.mp member with rfl | rest
      · rfl
      · exact type_of_mem_neighborsPackets (nodes.drop MAX_NEIGHBORS) rest
termination_by nodes => nodes.length
decreasing_by simp_all only [List.length_drop, MAX_NEIGHBORS]; omega

/-- The Neighbors packets carry the nodes in order, at most twelve to a packet, with the expiration.

Packet `i`, counting from 0, carries the nodes from position `12 * i`, at most twelve of them.

There are `(n + 11) / 12` packets for `n` nodes, and one packet with no nodes for none. -/
theorem neighborsPackets_eq (expiration : Nat) (nodes : List Node) :
    neighborsPackets expiration nodes =
      (List.range (max 1 ((nodes.length + 11) / 12))).map
        fun i => .neighbors ((nodes.drop (12 * i)).take 12) expiration := by
  unfold neighborsPackets
  split
  · rename_i short
    simp only [MAX_NEIGHBORS] at short
    rw [show max 1 ((nodes.length + 11) / 12) = 1 by omega]
    simp [List.take_of_length_le short]
  · rename_i long
    simp only [MAX_NEIGHBORS] at long ⊢
    rw [neighborsPackets_eq expiration (nodes.drop 12),
      show max 1 ((nodes.length + 11) / 12) = max 1 (((nodes.drop 12).length + 11) / 12) + 1 by
        simp only [List.length_drop]; omega,
      List.range_succ_eq_map]
    simp [List.drop_drop, Nat.mul_succ, Nat.add_comm]
termination_by nodes.length
decreasing_by simp_all only [List.length_drop, MAX_NEIGHBORS]; omega

/-- A node sends Neighbors or an ENRResponse only to a sender proven at that time.

The sender is the key that signed the query, at the IP address that it came from.

The state is any state, so this is one step of the bound along a run. -/
theorem proven_of_receive {node : LocalNode} {now : Nat} {state : PeerState} {address : Address}
    {received : Received} {reply : Packet}
    (member : reply ∈ (receive node now state address received).2)
    (answer : reply.type = 0x04 ∨ reply.type = 0x06) :
    proven now state (received.sender, address.ip) = true := by
  unfold receive at member
  split at member
  · cases member
  · split at member
    · simp only [List.mem_singleton] at member
      subst member
      simp [Packet.type] at answer
    · split at member <;> cases member
    · split at member
      · assumption
      · cases member
    · split at member
      · assumption
      · cases member
    · cases member
    · cases member

/-- An expired packet changes nothing and gets no answer. -/
theorem receive_expired {node : LocalNode} {now : Nat} {state : PeerState} {address : Address}
    {received : Received} (expired : received.packet.expired now = true) :
    receive node now state address received = (state, []) := by
  simp [receive, expired]

/-- A Pong without the hash of the most recent Ping changes nothing and gets no answer. -/
theorem receive_pong_unsolicited {node : LocalNode} {now : Nat} {state : PeerState}
    {address : Address} {received : Received} {recipient : Endpoint} {hash : Vector UInt8 32}
    {expiration : Nat} {enrSeq : Option UInt64}
    (pong : received.packet = .pong recipient hash expiration enrSeq)
    (other : (state (received.sender, address.ip)).lastPingHash ≠ some hash) :
    receive node now state address received = (state, []) := by
  unfold receive
  split
  · rfl
  · rw [pong]
    simp [other]

/-- The Pong for a Ping that has not expired carries the hash of the Ping. -/
theorem receive_ping {node : LocalNode} {now : Nat} {state : PeerState} {address : Address}
    -- The received packet, and the fields of its Ping.
    {received : Received} {version : Nat} {sender recipient : Endpoint} {expiration : Nat}
    {enrSeq : Option UInt64}
    -- The received packet is a Ping with these fields.
    (ping : received.packet = .ping version sender recipient expiration enrSeq)
    -- The Ping has not expired: its expiration is at least `now`.
    (fresh : now ≤ expiration) :
    -- The state stays, and the node sends back one Pong that carries the hash of the Ping.
    receive node now state address received = (state,
      -- The Pong names as `to` the source address of the Ping, with its TCP port, then its hash.
      [.pong { ip := address.ip, udpPort := address.port, tcpPort := sender.tcpPort } received.hash
        -- The Pong carries the node's expiration and its record sequence number.
        node.expiration node.enrSeq]) := by
  have : ¬ expiration < now := Nat.not_lt.mpr fresh
  simp [receive, ping, Packet.expired, Packet.expiration?, this]

/-- A Pong with the hash of the node's Ping, received in time, proves its sender for 12 hours. -/
theorem proven_receive_pong {node : LocalNode} {now later : Nat} {state : PeerState}
    -- The address of the packet, the packet, and the fields of its Pong.
    {address : Address} {received : Received} {recipient : Endpoint} {hash : Vector UInt8 32}
    {expiration : Nat} {enrSeq : Option UInt64}
    -- The received packet is a Pong that carries `hash`.
    (pong : received.packet = .pong recipient hash expiration enrSeq)
    -- The Pong has not expired: its expiration is at least `now`.
    (fresh : now ≤ expiration)
    -- The most recent Ping to the signer of the Pong, at the IP address of the Pong, has `hash`.
    (sent : (state (received.sender, address.ip)).lastPingHash = some hash)
    -- The time `later` is at least `now`.
    (from_ : now ≤ later)
    -- The time `later` is at most 12 hours after `now`.
    (within : later ≤ now + ENDPOINT_PROOF_SECONDS) :
    -- After the Pong, its signer at the IP address that it came from is proven at `later`.
    proven later (receive node now state address received).1 (received.sender, address.ip) =
      true := by
  have : ¬ expiration < now := Nat.not_lt.mpr fresh
  simp [receive, pong, Packet.expired, Packet.expiration?, this, sent, proven, PeerState.set,
    within, from_]

/-- A Ping, then the Pong that its receiver sends, prove the receiver to the sender. -/
theorem proven_ping_pong {node peer : LocalNode} {now : Nat} {state : PeerState}
    -- The receiver's key and address, the Ping and the Pong as received, and the answer.
    {key : Point} {address : Address} {ping pong : Received} {reply : Packet}
    -- The receiver's state, the address that the Ping came from, and the fields of the Ping.
    {senderState : PeerState} {from_ : Address} {version : Nat} {sender recipient : Endpoint}
    {expiration : Nat} {enrSeq : Option UInt64}
    -- The packet `ping` is a Ping with these fields.
    (isPing : ping.packet = .ping version sender recipient expiration enrSeq)
    -- The Ping has not expired: its expiration is at least `now`.
    (freshPing : now ≤ expiration)
    -- The receiver answers the Ping with the one packet `reply`.
    (answer : (receive peer now senderState from_ ping).2 = [reply])
    -- The packet of `pong` is that answer.
    (delivered : pong.packet = reply)
    -- The key that the Ping went to signs the Pong.
    (signer : pong.sender = key)
    -- The expiration that the receiver puts on its Pong is at least `now`.
    (freshPong : now ≤ peer.expiration) :
    -- With its Ping hash kept for `key` at the IP of `address`, the Pong proves `key` there now.
    proven now (receive node now (sendPing state (key, address.ip) ping.hash) address pong).1
      (key, address.ip) = true := by
  rw [receive_ping isPing freshPing] at answer
  simp only [List.cons.injEq, and_true] at answer
  subst answer signer
  exact proven_receive_pong delivered freshPong (by simp [sendPing, PeerState.set])
    (Nat.le_refl _) (Nat.le_add_right _ _)

/-- Receiving a packet changes only what the node remembers of its sender's key and IP address. -/
theorem receive_other {node : LocalNode} {now : Nat} {state : PeerState} {address : Address}
    {other : Remote} {received : Received} (differ : other ≠ (received.sender, address.ip)) :
    (receive node now state address received).1 other = state other := by
  unfold receive
  split
  · rfl
  · split
    · rfl
    · split
      · simp [PeerState.set, differ]
      · rfl
    all_goals rfl

/-- A proof comes from a Pong with the hash of the node's Ping to that key and IP address. -/
theorem lastPongTime_receive {node : LocalNode} {now time : Nat} {state : PeerState}
    -- The address of the packet, a node at an IP address, and the packet.
    {address : Address} {other : Remote} {received : Received}
    -- After the packet, the node keeps the Pong time `time` for `other`.
    (h : ((receive node now state address received).1 other).lastPongTime = some time) :
    -- Either the node kept that Pong time for `other` before.
    (state other).lastPongTime = some time ∨
      -- Or `other` is the key that signed the packet, at the IP address that it came from.
      (other = (received.sender, address.ip) ∧
        -- The time is `now`.
        time = now ∧
        -- The packet has not expired at `now`.
        received.packet.expired now = false ∧
        -- The packet is a Pong with the hash of the most recent Ping to `other`.
        match received.packet with
        | .pong _ hash _ _ => (state (received.sender, address.ip)).lastPingHash = some hash
        | _ => False) := by
  unfold receive at h
  by_cases expired : received.packet.expired now = true
  · simp only [expired, ↓reduceIte] at h
    exact Or.inl h
  simp only [expired, Bool.false_eq_true, ↓reduceIte] at h
  have fresh : received.packet.expired now = false := by simpa using expired
  cases packet : received.packet with
  | pong recipient hash expiration enrSeq =>
    simp only [packet] at h
    split at h
    · rename_i sent
      by_cases same : other = (received.sender, address.ip)
      · subst same
        simp only [PeerState.set, ↓reduceIte, Option.some.injEq] at h
        exact Or.inr ⟨rfl, h.symm, by rw [← packet]; exact fresh, sent⟩
      · simp only [PeerState.set, same, ↓reduceIte] at h
        exact Or.inl h
    · exact Or.inl h
  | _ => simp only [packet] at h; exact Or.inl h

/-- An ENRResponse answers an ENRRequest exactly when the queried key signed it, with the hash.

It must hold the request hash, and a record signed by the key that signed the response. -/
theorem acceptEnrResponse_eq_true_iff {queried : Point} {request response : Received}
    {expiration : Nat} {hash : Vector UInt8 32} {record : Serialization.Rlp.Item}
    (isRequest : request.packet = .enrRequest expiration)
    (isResponse : response.packet = .enrResponse hash record) :
    acceptEnrResponse queried request response = true ↔
      response.sender = queried ∧ hash = request.hash ∧
        recordSignedBy response.sender record = true := by
  simp [acceptEnrResponse, isRequest, isResponse, and_assoc]

/-! ## Along a run -/

/-- At an event of a run, the node received from a key at an IP address, at a time, a matching Pong.

The key signed the Pong, and the Pong came from an address with that IP address.

The Pong had not expired, and it carried the hash of the node's last Ping to that key there then.
-/
def PongAt (node : LocalNode) (events : List Event) (remote : Remote) (time : Nat) : Prop :=
  ∃ before after address packet, events = before ++ .received time address packet :: after ∧
    (packet.sender, address.ip) = remote ∧ packet.packet.expired time = false ∧
    match packet.packet with
    | .pong _ hash _ _ => (run node before remote).lastPingHash = some hash
    | _ => False

/-- The state after a run and one more event is the state after that event. -/
theorem run_append_event (node : LocalNode) (events : List Event) (event : Event) :
    run node (events ++ [event]) = (step node (run node events) event).1 := by
  simp [run, List.foldl_append]

/-- A Pong that the node records along a run is a matching Pong of that run. -/
theorem pongAt_of_run {node : LocalNode} {remote : Remote} {time : Nat} :
    (events : List Event) → (run node events remote).lastPongTime = some time →
      PongAt node events remote time := by
  intro events
  induction events using List.reverseRecOn with
  | nil => simp [run, PeerState.empty]
  | append_singleton events event ih =>
    intro h
    rw [run_append_event] at h
    -- A Pong found before the event is still in the run.
    have earlier (old : (run node events remote).lastPongTime = some time) :
        PongAt node (events ++ [event]) remote time := by
      obtain ⟨before, after, address, packet, split, signer, fresh, matching⟩ := ih old
      exact ⟨before, after ++ [event], address, packet, by simp [split], signer, fresh, matching⟩
    cases event with
    | sent other hash =>
      apply earlier
      by_cases same : remote = other
      · subst same
        simpa [step, sendPing, PeerState.set] using h
      · simpa [step, sendPing, PeerState.set, same] using h
    | received now other packet =>
      rcases lastPongTime_receive h with old | ⟨rfl, rfl, fresh, matching⟩
      · exact earlier old
      · exact ⟨events, [], other, packet, rfl, rfl, fresh, matching⟩

/-- Along a run, Neighbors or an ENRResponse goes only to a sender that sent a matching Pong.

The key that signed the query signed that Pong, and both came from the same IP address.

That Pong came at most 12 hours before, and carried the hash of the node's last Ping then.

This bounds the traffic that a forged source address can draw. -/
theorem pongAt_of_step {node : LocalNode} {events : List Event} {now : Nat} {address : Address}
    {received : Received} {reply : Packet}
    (member : reply ∈ (step node (run node events) (.received now address received)).2)
    (answer : reply.type = 0x04 ∨ reply.type = 0x06) :
    ∃ time, PongAt node events (received.sender, address.ip) time ∧ time ≤ now ∧
      now ≤ time + ENDPOINT_PROOF_SECONDS := by
  have proof := proven_of_receive member answer
  unfold proven at proof
  split at proof
  · rename_i time recorded
    simp only [Bool.and_eq_true, decide_eq_true_eq] at proof
    exact ⟨time, pongAt_of_run events recorded, proof.1, proof.2⟩
  · cases proof

/-! ## Amplification bound for unproven addresses -/

open EthLib.Serialization
open EthLib.Serialization.Rlp (Item joinEncodings encode_list_ok encode_list_size
  joinEncodings_cons_ok encode_scalar_size size_le_encode_bytes_size size_bigEndian
  encode_bytes_size)

/-- Joining a cons list adds the byte sizes of the head and tail encodings. -/
private theorem join_cons_size {x : Item} {xs : List Item} {p : ByteArray}
    (h : joinEncodings (x :: xs) = .ok p) :
    ∃ a b, Rlp.encode x = .ok a ∧ joinEncodings xs = .ok b ∧ p.size = a.size + b.size := by
  obtain ⟨a, b, ha, hb, rfl⟩ := joinEncodings_cons_ok x xs p h
  exact ⟨a, b, ha, hb, ByteArray.size_append⟩

/-- Joining the empty list produces zero bytes. -/
private theorem join_nil_size {p : ByteArray} (h : joinEncodings [] = .ok p) : p.size = 0 := by
  have empty : joinEncodings [] = .ok .empty := rfl
  rw [empty] at h
  cases h
  rfl

/-- Encoding a list adds its RLP length prefix to the joined element bytes. -/
private theorem list_encode_size {items : List Item} {e : ByteArray}
    (h : Rlp.encode (.list items) = .ok e) :
    ∃ p, joinEncodings items = .ok p ∧
      e.size = (if p.size < 56 then 1 else 1 + Base.ByteOrder.byteLength p.size) + p.size := by
  obtain ⟨p, _, hj, -, -⟩ := encode_list_ok items e h
  exact ⟨p, hj, encode_list_size items p e hj h⟩

/-- A 32-bit integer at least `2^24` takes four big-endian bytes. -/
private theorem byteLength_four {n : Nat} (lo : 2 ^ 24 ≤ n) (hi : n < 2 ^ 32) :
    Base.ByteOrder.byteLength n = 4 :=
  Base.ByteOrder.byteLength_eq_of_bounds (k := 3) (by simpa using lo) (by simpa using hi)

/-- An RLP scalar at least `2^24` takes at least five bytes. -/
private theorem scalar_size_ge_five {n : Nat} {e : ByteArray} (lo : 2 ^ 24 ≤ n)
    (h : Rlp.encode (Item.scalar n) = .ok e) : 5 ≤ e.size := by
  have hb : 4 ≤ Base.ByteOrder.byteLength n := by
    have n0 : n ≠ 0 := by
      rintro rfl
      simp at lo
    rw [Base.ByteOrder.byteLength_of_ne_zero n0]
    have := (Nat.le_log2 n0).mpr lo
    omega
  by_cases hs : Base.ByteOrder.byteLength n < 56
  · rw [encode_scalar_size n hs e h, ite_eq_right (by omega)]
    omega
  · have := size_le_encode_bytes_size _ e h
    rw [size_bigEndian] at this
    omega

/-- The RLP encoding of zero is one byte. -/
private theorem scalar_zero_size {e : ByteArray} (h : Rlp.encode (Item.scalar 0) = .ok e) :
    e.size = 1 := by
  rw [encode_scalar_size 0 (by decide) e h]
  rfl

/-- An RLP-encoded 16-bit port takes at most three bytes. -/
private theorem port_encode_size_le {n : UInt16} {e : ByteArray}
    (h : Rlp.encode (Item.scalar n.toNat) = .ok e) : e.size ≤ 3 :=
  Rlp.encode_scalar_size_le (k := 2) (by have := n.toNat_lt; omega) (by decide) h

/-- A Ping with expiration at least `2^24` is at least 112 bytes plus its encoded TCP port. -/
private theorem ping_decode_size {bytes : ByteArray} {r : Received} {v x : Nat}
    {fromEp toEp : Endpoint} {s : Option UInt64}
    (h : decode bytes = .ok r) (hp : r.packet = .ping v fromEp toEp x s) (hx : 2 ^ 24 ≤ x) :
    ∃ e, Rlp.encode (Item.scalar fromEp.tcpPort.toNat) = .ok e ∧ 112 + e.size ≤ bytes.size := by
  obtain ⟨items, e, type, he, ho, hle⟩ := decode_size h
  obtain ⟨-, extra, rfl, -, -⟩ := Packet.ofItems_eq_ok_iff.mp ho
  rw [hp] at he
  obtain ⟨p, hj, hs⟩ := list_encode_size he
  have hj : joinEncodings (Item.scalar v :: fromEp.toItem :: toEp.toItem :: Item.scalar x ::
      (Packet.enrSeqItems s ++ extra)) = .ok p := hj
  obtain ⟨a1, p1, h1, hj, e1⟩ := join_cons_size hj
  obtain ⟨a2, p2, h2, hj, e2⟩ := join_cons_size hj
  obtain ⟨a3, p3, h3, hj, e3⟩ := join_cons_size hj
  obtain ⟨a4, p4, h4, hj, e4⟩ := join_cons_size hj
  have l1 := Rlp.one_le_encode_size _ _ h1
  have l4 := scalar_size_ge_five hx h4
  obtain ⟨q, qj, qs⟩ := list_encode_size
    (items := [.bytes fromEp.ip, Item.scalar fromEp.udpPort.toNat,
      Item.scalar fromEp.tcpPort.toNat])
    h2
  obtain ⟨b1, q1, g1, qj, d1⟩ := join_cons_size qj
  obtain ⟨b2, q2, g2, qj, d2⟩ := join_cons_size qj
  obtain ⟨b3, q3, g3, qj, d3⟩ := join_cons_size qj
  have l3 := (Rlp.encode_list_size_gt
    [.bytes toEp.ip, Item.scalar toEp.udpPort.toNat, Item.scalar toEp.tcpPort.toNat] a3 h3).1
  simp only [List.length_cons, List.length_nil] at l3
  have m1 := Rlp.one_le_encode_size _ _ g1
  have m2 := Rlp.one_le_encode_size _ _ g2
  refine ⟨b3, g3, ?_⟩
  split at hs <;> split at qs <;> omega

/-- A Pong expiring before `2^32` is at most 156 (IPv4) or 168 (IPv6) bytes plus its TCP port. -/
private theorem pong_encode_size_le {key : Fn} {address : Address} {tcp : UInt16}
    {hash : Vector UInt8 32} {x : Nat} {s : Option UInt64} {answer e : ByteArray}
    (h : encode key (.pong { ip := address.ip, udpPort := address.port, tcpPort := tcp }
      hash x s) = .ok answer)
    (he : Rlp.encode (Item.scalar tcp.toNat) = .ok e) (hx : x < 2 ^ 32)
    (ip : address.ip.size = 4 ∨ address.ip.size = 16) :
    answer.size ≤ (if address.ip.size = 4 then 156 else 168) + e.size := by
  obtain ⟨d, hd, sz⟩ := encode_size h
  obtain ⟨p, hj, hs⟩ := list_encode_size hd
  have he3 := port_encode_size_le he
  have hj : joinEncodings
      (Endpoint.toItem { ip := address.ip, udpPort := address.port, tcpPort := tcp } ::
        .bytes ⟨hash.toArray⟩ :: Item.scalar x :: Packet.enrSeqItems s) = .ok p := hj
  obtain ⟨a1, p1, h1, hj, e1⟩ := join_cons_size hj
  obtain ⟨a2, p2, h2, hj, e2⟩ := join_cons_size hj
  obtain ⟨a3, p3, h3, hj, e3⟩ := join_cons_size hj
  obtain ⟨q, qj, qs⟩ := list_encode_size
    (items := [.bytes address.ip, Item.scalar address.port.toNat, Item.scalar tcp.toNat]) h1
  obtain ⟨b1, q1, g1, qj, d1⟩ := join_cons_size qj
  obtain ⟨b2, q2, g2, qj, d2⟩ := join_cons_size qj
  obtain ⟨b3, q3, g3, qj, d3⟩ := join_cons_size qj
  have d4 := join_nil_size qj
  rw [he] at g3
  cases g3
  have m1 := (Rlp.encode_bytes_size_le _ _ g1).2 (by omega)
  have m2 := port_encode_size_le g2
  have m3 : (ByteArray.mk hash.toArray).size = 32 := hash.size_toArray
  have m4 := (Rlp.encode_bytes_size_le _ _ h2).2 (by omega)
  have m5 := Rlp.encode_scalar_size_le (k := 4) (by simpa using hx) (by decide) h3
  have m6 : p3.size ≤ 9 := by
    cases s with
    | none =>
      rw [join_nil_size hj]
      omega
    | some n =>
      obtain ⟨c, c', k1, k2, k3⟩ := join_cons_size (x := Item.scalar n.toNat) (xs := []) hj
      have := join_nil_size k2
      have := Rlp.encode_scalar_size_le (k := 8) (by have := n.toNat_lt; simpa using this)
        (by decide) k1
      omega
  have m7 : p.size < 256 → Base.ByteOrder.byteLength p.size ≤ 1 := fun h =>
    Base.ByteOrder.byteLength_le_of_lt (k := 1) (by simpa using h)
  rcases ip with ip | ip
  · rw [ite_eq_left ip]
    rw [ip] at m1
    split at qs <;> split at hs <;> omega
  · rw [ite_eq_right (by omega)]
    rw [ip] at m1
    split at qs <;> split at hs <;> omega

/-- A packet from an unproven sender gets a reply only if it is a fresh Ping, and then one Pong. -/
theorem receive_unproven_eq_pong {node : LocalNode} {state : PeerState} {now : Nat}
    {address : Address} {r : Received} {reply : Packet}
    -- The sender has no endpoint proof at `address.ip`.
    (unproven : proven now state (r.sender, address.ip) = false)
    -- The node sends `reply` back.
    (sent : reply ∈ (receive node now state address r).2) :
    -- The packet is a fresh Ping, and `reply` is the sole matching Pong.
    ∃ v f t x s, r.packet = .ping v f t x s ∧ now ≤ x ∧
      (receive node now state address r).2 = [reply] ∧
      reply = .pong { ip := address.ip, udpPort := address.port, tcpPort := f.tcpPort }
        r.hash node.expiration node.enrSeq := by
  by_cases ex : r.packet.expired now = true
  · simp [receive_expired ex] at sent
  · cases hp : r.packet with
    | ping v f t x s =>
      have hx : now ≤ x := by simpa [hp, Packet.expired, Packet.expiration?] using ex
      rw [receive_ping hp hx] at sent ⊢
      have eq := List.mem_singleton.mp sent
      exact ⟨v, f, t, x, s, rfl, hx, by rw [eq], eq⟩
    | _ =>
      simp only [receive, hp] at sent
      split_ifs at sent <;> simp_all

/-- An empty endpoint encodes in RLP to four bytes. -/
private theorem empty_endpoint_encode_size {a : ByteArray}
    (h : Rlp.encode (Endpoint.toItem { ip := .empty, udpPort := 0, tcpPort := 0 }) = .ok a) :
    a.size = 4 := by
  obtain ⟨q, qj, qs⟩ := list_encode_size
    (items := [.bytes .empty, Item.scalar 0, Item.scalar 0]) h
  obtain ⟨b1, q1, g1, qj, d1⟩ := join_cons_size qj
  obtain ⟨b2, q2, g2, qj, d2⟩ := join_cons_size qj
  obtain ⟨b3, q3, g3, qj, d3⟩ := join_cons_size qj
  have d4 := join_nil_size qj
  have m1 : b1.size = 1 := by
    rw [encode_bytes_size .empty b1 g1]
    rfl
  have m2 := scalar_zero_size g2
  have m3 := scalar_zero_size g3
  rw [ite_eq_left (by omega)] at qs
  omega

/-- The Pong that a packet from an unproven sender draws is at most 44 or 56 bytes larger.

The 44 bytes are for IPv4, and the 56 bytes for IPv6.

The node's own Ping after 12 hours without contact, in [§Ping Packet (0x01)][ping], is not counted.

[ping]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv4/discv4.md#ping-packet-0x01 -/
theorem receive_unproven_reply_size {key : Fn} {node : LocalNode} {state : PeerState} {now : Nat}
    {address : Address} {datagram : ByteArray} {r : Received} {reply : Packet} {answer : ByteArray}
    -- `datagram` decodes to `r`.
    (decoded : decode datagram = .ok r)
    -- The sender has no endpoint proof at `address.ip`.
    (unproven : proven now state (r.sender, address.ip) = false)
    -- The address is IPv4 (4 bytes) or IPv6 (16 bytes).
    (ipSize : address.ip.size = 4 ∨ address.ip.size = 16)
    -- The clock is past July 1970 (`2^24` seconds), so a fresh expiration takes at least 4 bytes.
    (clockLarge : 2 ^ 24 ≤ now)
    -- The node's own expiration fits in 32 bits: a UNIX time before the year 2106.
    (expSmall : node.expiration < 2 ^ 32)
    -- The node sends `reply` back, and signs it into `answer`.
    (sent : reply ∈ (receive node now state address r).2) (signed : encode key reply = .ok answer) :
    -- `answer` exceeds `datagram` by at most 44 bytes (IPv4) or 56 bytes (IPv6).
    answer.size ≤ datagram.size + (if address.ip.size = 4 then 44 else 56) ∧
      -- The factor is at most 157/113 (IPv4) or 169/113 (IPv6), both under 1.5.
      113 * answer.size ≤ (if address.ip.size = 4 then 157 else 169) * datagram.size := by
  obtain ⟨v, f, t, x, s, hp, fresh, -, rfl⟩ := receive_unproven_eq_pong unproven sent
  obtain ⟨e, he, lo⟩ := ping_decode_size decoded hp (by omega)
  have hi := pong_encode_size_le signed he expSmall ipSize
  have := Rlp.one_le_encode_size _ _ he
  split at hi
  · rw [ite_eq_left ‹_›, ite_eq_left ‹_›]
    omega
  · rw [ite_eq_right ‹_›, ite_eq_right ‹_›]
    omega

/-- A 113-byte Ping with empty endpoints draws a 157-byte (IPv4) or 169-byte (IPv6) Pong. -/
theorem receive_unproven_ping_witness {sender key : Fn} {node : LocalNode} {state : PeerState}
    {now expiration : Nat} {address : Address} {seq : UInt64} {datagram answer : ByteArray}
    -- The address is IPv4 (4 bytes) or IPv6 (16 bytes) with a 2-byte port.
    (ipSize : address.ip.size = 4 ∨ address.ip.size = 16) (portLarge : 256 ≤ address.port.toNat)
    -- The Ping has not expired, and its timestamps take 4 bytes.
    (clockLarge : 2 ^ 24 ≤ now) (fresh : now ≤ expiration) (expSmall : expiration < 2 ^ 32)
    -- The node's expiration also takes 4 bytes.
    (nodeExpLarge : 2 ^ 24 ≤ node.expiration) (nodeExpSmall : node.expiration < 2 ^ 32)
    -- The node includes an 8-byte ENR sequence number in its Pong.
    (hasSeq : node.enrSeq = some seq) (seqLarge : 2 ^ 56 ≤ seq.toNat)
    -- `datagram` encodes the minimal Ping with empty endpoints and zero ports.
    (encoded : encode sender
      (.ping 4 { ip := .empty, udpPort := 0, tcpPort := 0 }
        { ip := .empty, udpPort := 0, tcpPort := 0 } expiration none) = .ok datagram)
    -- The node signs into `answer` its Pong to that Ping, which echoes the hash of `datagram`.
    (answered : encode key (.pong { ip := address.ip, udpPort := address.port, tcpPort := 0 }
      (keccak (datagram.data.toList.drop 32)) node.expiration node.enrSeq) = .ok answer) :
    -- The Ping is 113 bytes long, and the node reads it and sends back that Pong alone.
    datagram.size = 113 ∧ ∃ r, decode datagram = .ok r ∧
      (receive node now state address r).2 =
        [.pong { ip := address.ip, udpPort := address.port, tcpPort := 0 } r.hash node.expiration
          node.enrSeq] ∧
      -- That Pong encodes to 157 bytes for IPv4 and 169 bytes for IPv6.
      answer.size = if address.ip.size = 4 then 157 else 169 := by
  constructor
  · obtain ⟨d, hd, sz⟩ := encode_size encoded
    obtain ⟨p, hj, hs⟩ := list_encode_size hd
    have hj : joinEncodings (Item.scalar 4 ::
        Endpoint.toItem { ip := .empty, udpPort := 0, tcpPort := 0 } ::
        Endpoint.toItem { ip := .empty, udpPort := 0, tcpPort := 0 } ::
        [Item.scalar expiration]) = .ok p := hj
    obtain ⟨a1, p1, h1, hj, e1⟩ := join_cons_size hj
    obtain ⟨a2, p2, h2, hj, e2⟩ := join_cons_size hj
    obtain ⟨a3, p3, h3, hj, e3⟩ := join_cons_size hj
    obtain ⟨a4, p4, h4, hj, e4⟩ := join_cons_size hj
    have e5 := join_nil_size hj
    have l1 : a1.size = 1 := by
      rw [encode_scalar_size 4 (by decide) a1 h1]
      rfl
    have l4 : a4.size = 5 := by
      rw [encode_scalar_size expiration (by rw [byteLength_four (by omega) expSmall]; decide) a4 h4,
        byteLength_four (by omega) expSmall, ite_eq_right (by omega)]
    have l2 := empty_endpoint_encode_size h2
    have l3 := empty_endpoint_encode_size h3
    rw [ite_eq_left (by omega)] at hs
    omega
  · refine ⟨_, decode_encode encoded, congrArg Prod.snd (receive_ping (node := node)
      (state := state) (address := address) (sender := { ip := .empty, udpPort := 0, tcpPort := 0 })
      rfl fresh), ?_⟩
    generalize keccak (datagram.data.toList.drop 32) = hash at answered
    obtain ⟨d, hd, sz⟩ := encode_size answered
    obtain ⟨p, hj, hz⟩ := list_encode_size hd
    rw [hasSeq] at hj
    have hj : joinEncodings
        (Endpoint.toItem { ip := address.ip, udpPort := address.port, tcpPort := 0 } ::
          .bytes ⟨hash.toArray⟩ :: Item.scalar node.expiration :: [Item.scalar seq.toNat]) =
        .ok p := hj
    obtain ⟨a1, p1, h1, hj, e1⟩ := join_cons_size hj
    obtain ⟨a2, p2, h2, hj, e2⟩ := join_cons_size hj
    obtain ⟨a3, p3, h3, hj, e3⟩ := join_cons_size hj
    obtain ⟨a4, p4, h4, hj, e4⟩ := join_cons_size hj
    have e5 := join_nil_size hj
    obtain ⟨q, qj, qs⟩ := list_encode_size
      (items := [.bytes address.ip, Item.scalar address.port.toNat, Item.scalar 0]) h1
    obtain ⟨b1, q1, g1, qj, d1⟩ := join_cons_size qj
    obtain ⟨b2, q2, g2, qj, d2⟩ := join_cons_size qj
    obtain ⟨b3, q3, g3, qj, d3⟩ := join_cons_size qj
    have d4 := join_nil_size qj
    have single : ∀ b : ByteArray, b.size ≠ 1 → Rlp.isSingleLowByte b = false := by
      intro b hb
      unfold Rlp.isSingleLowByte
      exact dite_eq_right hb
    have m0 : (ByteArray.mk hash.toArray).size = 32 := Vector.size_toArray _
    have m2 : a2.size = 33 := by
      rw [encode_bytes_size _ a2 h2, single _ (by omega), m0]
      rfl
    have m1 : b1.size = address.ip.size + 1 := by
      rw [encode_bytes_size _ b1 g1, single _ (by omega), ite_eq_right (by decide),
        ite_eq_left (by omega)]
      omega
    have bp : Base.ByteOrder.byteLength address.port.toNat = 2 :=
      Base.ByteOrder.byteLength_eq_of_bounds (k := 1) (by simpa using portLarge)
        (by have := address.port.toNat_lt; simpa using this)
    have m3 : b2.size = 3 := by
      rw [encode_scalar_size _ (by rw [bp]; decide) b2 g2, bp, ite_eq_right (by omega)]
    have m4 := scalar_zero_size g3
    have m5 : a3.size = 5 := by
      rw [encode_scalar_size _ (by rw [byteLength_four nodeExpLarge nodeExpSmall]; decide) a3 h3,
        byteLength_four nodeExpLarge nodeExpSmall, ite_eq_right (by omega)]
    have bs : Base.ByteOrder.byteLength seq.toNat = 8 :=
      Base.ByteOrder.byteLength_eq_of_bounds (k := 7) (by simpa using seqLarge)
        (by have := seq.toNat_lt; simpa using this)
    have m6 : a4.size = 9 := by
      rw [encode_scalar_size _ (by rw [bs]; decide) a4 h4, bs, ite_eq_right (by omega)]
    rw [ite_eq_left (by omega)] at qs
    have bl : Base.ByteOrder.byteLength p.size = 1 :=
      Base.ByteOrder.byteLength_eq_of_bounds (k := 0) (by simp; omega) (by simp; omega)
    rw [ite_eq_right (by omega), bl] at hz
    rcases ipSize with ip | ip
    · rw [ite_eq_left ip]
      omega
    · rw [ite_eq_right (by omega)]
      omega

/-! ## The closest nodes of a FindNode answer -/

/-- The answer holds 16 nodes, or the whole table when it has fewer. -/
theorem length_closestNodes (target : Vector UInt8 64) (table : List Node) :
    (closestNodes target table).length = min FIND_NODE_RESULTS table.length := by
  simp [closestNodes]

/-- The answer is a sub-multiset of the table: it repeats no node more often than the table. -/
theorem subperm_closestNodes (target : Vector UInt8 64) (table : List Node) :
    (closestNodes target table).Subperm table :=
  (List.take_sublist _ _).subperm.trans (List.mergeSort_perm _ _).subperm

/-- The table sorted by distance to a target is in order of distance. -/
private theorem pairwise_mergeSort_keyDistance (target : Vector UInt8 64) (table : List Node) :
    (table.mergeSort fun a b => keyDistance a.id target ≤ keyDistance b.id target).Pairwise
      fun a b => keyDistance a.id target ≤ keyDistance b.id target := by
  have := List.pairwise_mergeSort
    (le := fun a b : Node => decide (keyDistance a.id target ≤ keyDistance b.id target))
    (fun _ _ _ hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) table
  simpa using this

/-- The answer is in order of distance to the target, nearest first. -/
theorem pairwise_closestNodes (target : Vector UInt8 64) (table : List Node) :
    (closestNodes target table).Pairwise
      fun a b => keyDistance a.id target ≤ keyDistance b.id target :=
  (pairwise_mergeSort_keyDistance target table).sublist (List.take_sublist _ _)

/-- A node of the answer is at most as far from the target as any node of the table left out. -/
theorem keyDistance_le_of_mem_closestNodes {target : Vector UInt8 64} {table : List Node}
    {near far : Node}
    -- The node `near` is in the answer.
    (chosen : near ∈ closestNodes target table)
    -- The node `far` is in the table.
    (inTable : far ∈ table)
    -- The node `far` is not in the answer.
    (leftOut : far ∉ closestNodes target table) :
    -- Then `near` is at most as far from the target as `far`.
    keyDistance near.id target ≤ keyDistance far.id target := by
  have sorted := pairwise_mergeSort_keyDistance target table
  rw [← List.take_append_drop FIND_NODE_RESULTS (List.mergeSort _ _)] at sorted
  -- The node left out comes after the first 16 of the sorted table.
  have later : far ∈ (table.mergeSort fun a b =>
      keyDistance a.id target ≤ keyDistance b.id target).drop FIND_NODE_RESULTS := by
    have whole := (List.mergeSort_perm table
      fun a b => keyDistance a.id target ≤ keyDistance b.id target).mem_iff.mpr inTable
    rw [← List.take_append_drop FIND_NODE_RESULTS (List.mergeSort _ _), List.mem_append] at whole
    exact whole.resolve_left leftOut
  exact List.pairwise_append.mp sorted |>.2.2 near chosen far later

end EthLib.Networking.Discv4
