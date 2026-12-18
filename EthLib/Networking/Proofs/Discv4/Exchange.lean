module

public import EthLib.Networking.Discv4.Exchange
public import Mathlib.Data.List.Induction

/-!
# `Networking.Proofs.Discv4.Exchange`

Properties of the exchange rules of discv4.

Along a run, a node answers with Neighbors or an ENRResponse only after a matching Pong.

That Pong came from the same key and the same IP address as the query.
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

end EthLib.Networking.Discv4
