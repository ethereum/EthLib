module

public import EthLib.Networking.Proofs.Gossip.Steps
public import EthLib.Networking.Proofs.Gossip.Rpc
import EthLib.Networking.Proofs.Encoding.Protobuf
import EthLib.Networking.Proofs.Encoding.Varint
import EthLib.Networking.Proofs.Encoding.ByteReader
import EthLib.Base.Proofs.List

/-!
# Proofs: per-peer gossipsub forwards fit the received RPC byte budget

Full-message forwards to any one peer from a decoded gossipsub RPC fit in the received wire size.

Each forwarded RPC also decodes back from its own bytes at the same payload cap.

The router starts with empty mesh, fanout, and peer topics, and no repeated explicit peers.

The seen cache must have positive lifetime, and the validator must reject empty-data publishes.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Gossip.ForwardBudget

open EthLib.Networking.Gossip
open EthLib.Networking.Proofs.Gossip.Steps
open EthLib.Networking.Encoding.Protobuf
open EthLib.Networking.Proofs.Encoding.Protobuf
open EthLib.Networking.Encoding.Varint
open EthLib.Networking.Proofs.Encoding.Varint
open EthLib.Networking.ReqResp (maxMessageSize)
open EthLib.Base

/-- The full-message forward RPCs emitted to peer `q` by a router output. -/
def forwardRpcs (o : RouterOutput) (q : PeerId) : List Rpc :=
  ((o.rpcs.take o.forward.length).filter (fun x => x.1 == q)).map Prod.snd

/-- Count one key byte, the varint for the length, and the payload itself. -/
private def framed (n : Nat) : Nat := 1 + (encodeAux n maxLength).length + n

/-- Only length-delimited values can contribute bytes to a forward. -/
private def charge : Value → Nat
  | .len b => framed b.size
  | _ => 0

/-- Varint encoding length is monotone in the encoded natural number. -/
private theorem aux_mono (fuel : Nat) {n m : Nat} (h : n ≤ m) :
    (encodeAux n fuel).length ≤ (encodeAux m fuel).length := by
  induction fuel generalizing n m with
  | zero => simp [encodeAux]
  | succ fuel ih =>
    have H := ih (Nat.div_le_div_right (c := radix) h)
    rw [encodeAux, encodeAux]
    split <;> split <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- Framed payload size is monotone in the payload byte length. -/
private theorem framed_mono {n m : Nat} (h : n ≤ m) : framed n ≤ framed m :=
  Nat.add_le_add (Nat.add_le_add_left (aux_mono _ h) 1) h

/-- Each varint byte contributes at most one base-128 digit. -/
private theorem groups_bound {fuel : Nat} {bs gs : List UInt8}
    (h : groups fuel bs = .ok gs) : 0 < bs.length ∧ valueOf gs < radix ^ bs.length := by
  induction fuel generalizing bs gs with
  | zero => cases bs <;> simp [groups] at h
  | succ fuel ih =>
    cases bs with
    | nil => simp [groups] at h
    | cons b bs =>
      refine ⟨Nat.succ_pos _, ?_⟩
      simp only [groups] at h
      split at h
      · cases bs with
        | nil =>
          cases h
          simp only [valueOf, List.length_cons, List.length_nil, Nat.mul_zero, Nat.add_zero]
          exact Nat.mod_lt _ (by simp [radix_eq])
        | cons => contradiction
      · obtain ⟨rs, hr, rfl⟩ := map_ok_iff.mp h
        have htail := (ih hr).2
        rw [valueOf, List.length_cons, Nat.pow_succ]
        rw [radix_eq] at htail ⊢
        omega

/-- Reading a varint consumes at least one byte and at least its canonical encoded length. -/
private theorem varint_bound {bs rest : List UInt8} {n : UInt64}
    (h : readVarint bs = .ok (n, rest)) :
    rest.length < bs.length ∧ (encodeAux n.toNat maxLength).length + rest.length ≤ bs.length := by
  have he := split_append bs
  unfold readVarint at h
  cases hh : EthLib.Networking.Encoding.Varint.split bs with
  | mk head tail =>
    rw [hh] at h he
    obtain ⟨gs, hg, hv⟩ := bind_ok_iff.mp h
    obtain ⟨hp, hb⟩ := groups_bound (mapError_ok_iff.mp hg)
    have hl := congrArg List.length he
    simp only [List.length_append] at hl
    split at hv
    · contradiction
    · have e : (UInt64.ofNat (valueOf gs), tail) = (n, rest) := Except.ok.inj hv
      cases e
      rw [UInt64.toNat_ofNat']
      have hlt := Nat.lt_of_le_of_lt (Nat.mod_le (valueOf gs) (2 ^ 64)) hb
      cases head with
      | nil => contradiction
      | cons b xs =>
        have ht := length_encodeAux_le_of_lt (fuel := maxLength) (k := xs.length) hlt
        simp only [List.length_cons] at hl hp
        omega

/-- Reading a protobuf key consumes at least one byte. -/
private theorem key_bound {bs rest : List UInt8} {f w : Nat}
    (h : readKey bs = .ok (f, w, rest)) : rest.length < bs.length :=
  (varint_bound (readKey_eq_ok_iff.mp h).2.2.2).1

/-- Reading a fixed-width field consumes exactly `n` bytes. -/
private theorem fixed_bound {n : Nat} {bs rest : List UInt8} {v : Vector UInt8 n}
    (h : readFixed n bs = .ok (v, rest)) : n + rest.length = bs.length := by
  rw [(EthLib.Networking.Encoding.ByteReader.vector_ok_iff _ bs rest v).mp h]
  simp

/-- Reading a length-delimited field pays for its framed size minus the key byte. -/
private theorem len_bound {bs rest : List UInt8} {x : ByteArray}
    (h : readLen bs = .ok (x, rest)) : framed x.size + rest.length ≤ bs.length + 1 := by
  unfold readLen at h
  obtain ⟨⟨n, r⟩, hn, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨v, t⟩, hv, h⟩ := bind_ok_iff.mp h
  have e : (ByteArray.mk v.toArray, t) = (x, rest) := Except.ok.inj h
  cases e
  have H := (varint_bound hn).2
  have K := fixed_bound hv
  simp only [ByteArray.size, v.size_toArray, framed]
  omega

/-- Reading a scalar value pays for its charge minus the preceding key byte. -/
private theorem scalar_bound {w : Nat} {bs rest : List UInt8} {v : Value}
    (h : readScalar w bs = .ok (v, rest)) : charge v + rest.length ≤ bs.length + 1 := by
  match w with
  | 0 =>
    obtain ⟨⟨n, r⟩, hv, e⟩ := map_ok_iff.mp h
    cases e
    have := (varint_bound hv).1
    simp only [charge]
    omega
  | 1 | 5 =>
    obtain ⟨⟨b, r⟩, hv, e⟩ := map_ok_iff.mp h
    cases e
    have := fixed_bound hv
    simp only [charge]
    omega
  | 2 =>
    obtain ⟨⟨b, r⟩, hv, e⟩ := map_ok_iff.mp h
    cases e
    exact len_bound hv
  | 3 | 4 | _ + 6 => contradiction

/-- Skipping a legacy protobuf group never increases the remaining byte count. -/
private theorem group_bound {fuel : Nat} {stack : List Nat} {bs rest : List UInt8}
    (h : skipGroup fuel stack bs = .ok rest) : rest.length ≤ bs.length := by
  induction fuel generalizing stack bs with
  | zero => cases stack <;> simp [skipGroup] at h; simp [h]
  | succ fuel ih =>
    cases stack with
    | nil =>
      simp [skipGroup] at h
      simp [h]
    | cons expected outer =>
      rw [skipGroup] at h
      split at h
      · contradiction
      obtain ⟨⟨f, w, r⟩, hk, h⟩ := bind_ok_iff.mp h
      have K := key_bound hk
      dsimp only at h
      match w with
      | 3 => exact Nat.le_trans (ih h) (Nat.le_of_lt K)
      | 4 =>
        change (if f = expected then skipGroup fuel outer r else .error (.groupEnd f)) =
          .ok rest at h
        split at h
        · exact Nat.le_trans (ih h) (Nat.le_of_lt K)
        · contradiction
      | 0 | 1 | 2 | _ + 5 =>
        obtain ⟨⟨v, t⟩, hv, h⟩ := bind_ok_iff.mp h
        have hscalar := scalar_bound hv
        have hrest := ih (bs := t) h
        omega

/-- Reading one protobuf record pays for its charge out of the consumed bytes. -/
private theorem record_bound {fuel : Nat} {bs rest : List UInt8} {x : Record}
    (h : readRecord fuel bs = .ok (x, rest)) : charge x.value + rest.length ≤ bs.length := by
  unfold readRecord at h
  obtain ⟨⟨f, w, r⟩, hk, h⟩ := bind_ok_iff.mp h
  have K := key_bound hk
  dsimp only at h
  split at h
  · obtain ⟨t, ht, e⟩ := bind_ok_iff.mp h
    have G := group_bound ht
    have E : ({ field := f, value := .group }, t) = (x, rest) := Except.ok.inj e
    cases E
    simp only [charge]
    omega
  · obtain ⟨⟨v, t⟩, ht, e⟩ := bind_ok_iff.mp h
    have G := scalar_bound ht
    have E : ({ field := f, value := v }, t) = (x, rest) := Except.ok.inj e
    cases E
    exact Nat.le_trans G K

/-- Reading records moves each record's charge from the remaining bytes to the accumulator. -/
private theorem go_bound {fuel : Nat} {bs : List UInt8} {acc rs : List Record}
    (h : records.go fuel bs acc = .ok rs) :
    (rs.map (charge ∘ Record.value)).sum ≤ (acc.map (charge ∘ Record.value)).sum + bs.length := by
  induction fuel generalizing bs acc with
  | zero => cases bs <;> simp [records.go] at h; simp [← h]
  | succ fuel ih =>
    cases bs with
    | nil =>
      simp [records.go] at h
      simp [← h]
    | cons b bs =>
      rw [records.go] at h
      obtain ⟨⟨x, r⟩, hx, h⟩ := bind_ok_iff.mp h
      have H := ih (bs := r) (acc := x :: acc) h
      have K := record_bound hx
      simp only [List.map_cons, List.sum_cons, Function.comp_apply] at H
      omega

/-- The total charge of all parsed protobuf records fits in the input byte array. -/
private theorem parsed_bound {b : ByteArray} {rs : List Record} (h : recordsOf b = .ok rs) :
    (rs.map (charge ∘ Record.value)).sum ≤ b.size := by
  unfold recordsOf records at h
  have H := go_bound (mapError_ok_iff.mp h)
  simp only [List.map_nil, List.sum_nil, Nat.zero_add, Array.length_toList] at H
  exact H

/-- Field 2 and field 4 records are disjoint, so their charges sum to at most the total. -/
private theorem fields_bound (rs : List Record) :
    ((valuesOf rs 2).map charge).sum + ((valuesOf rs 4).map charge).sum ≤
      (rs.map (charge ∘ Record.value)).sum := by
  induction rs with
  | nil => simp [valuesOf_nil]
  | cons r rs ih =>
    rw [valuesOf_cons, valuesOf_cons]
    split <;> split <;>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply] <;> omega

/-- Any element's weight is at most the sum of weights across its list. -/
private theorem member_bound {α : Type} (f : α → Nat) {l : List α} {x : α} (h : x ∈ l) :
    f x ≤ (l.map f).sum := by
  obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp h
  rw [List.map_append, List.sum_append_nat, List.map_cons, List.sum_cons]
  omega

/-- A bytes field's framed size is at most its record value charge. -/
private theorem bytes_bound (n : Nat) (v : Value) (b : ByteArray) (h : bytesOf n v = .ok b) :
    framed b.size ≤ charge v := by
  cases v <;> simp [bytesOf] at h
  subst b
  exact Nat.le_refl _

/-- A string field's framed UTF-8 size is at most its record value charge. -/
private theorem str_bound (n : Nat) (v : Value) (s : String) (h : stringOf n v = .ok s) :
    framed s.toUTF8.size ≤ charge v := by
  unfold stringOf at h
  obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
  cases he : String.fromUTF8? b with
  | none =>
    rw [he] at h
    contradiction
  | some t =>
    rw [he] at h
    cases h
    unfold String.fromUTF8? at he
    split at he
    · cases he
      exact bytes_bound n v b hb
    · contradiction

/-- Nonempty message data pays for its framed size out of the field-2 charge. -/
private theorem data_bound {rs : List Record} {b : ByteArray}
    (h : singular bytesOf .empty rs 2 = .ok b) (hpos : b ≠ .empty) :
    framed b.size ≤ ((valuesOf rs 2).map charge).sum := by
  unfold singular at h
  obtain ⟨xs, hx, h⟩ := bind_ok_iff.mp h
  have e : xs.getLastD ByteArray.empty = b := Except.ok.inj h
  have hb : b ∈ xs := by
    rw [← e]
    cases xs with
    | nil => exact False.elim (hpos e.symm)
    | cons a l => exact List.getLast_mem (by simp)
  exact Nat.le_trans (member_bound (fun x : ByteArray => framed x.size) hb)
    (sum_map_le_sum_map_of_mapM_ok (bytes_bound 2) hx)

/-- The message topic pays for its framed UTF-8 size out of the field-4 charge. -/
private theorem topic_bound {rs : List Record} {xs : List String} {s : String}
    (h : repeated stringOf rs 4 = .ok xs) (hs : xs.getLast? = some s) :
    framed s.toUTF8.size ≤ ((valuesOf rs 4).map charge).sum := by
  have hm : s ∈ xs := List.mem_of_getLast? hs
  exact Nat.le_trans (member_bound (fun x : String => framed x.toUTF8.size) hm)
    (sum_map_le_sum_map_of_mapM_ok (str_bound 4) h)

/-- Encoding a single-byte-key length-delimited record fits in its framed size. -/
private theorem len_record_bound {n : Nat} (hk : (encodeKey n 2).length = 1) (b : ByteArray) :
    (encodeRecord (lenRecord n b)).length ≤ framed b.size := by
  simp only [encodeRecord, lenRecord, Value.wireType, hk, encodeValue, List.length_append,
    Array.length_toList, encode, UInt64.toNat_ofNat', framed]
  have H := aux_mono maxLength (Nat.mod_le b.size (2 ^ 64))
  change 1 + (_ + b.size) ≤ _
  omega

/-- Re-encoding a message costs at most the framed sizes of its data and topic. -/
private theorem msg_cost (m : Message) :
    m.encode.size ≤ framed m.data.size + framed m.topic.toUTF8.size := by
  rw [Message.encode, size_serialize]
  simp only [encodeRecords, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, stringRecord]
  exact Nat.add_le_add (len_record_bound rfl _) (len_record_bound rfl _)

/-- A decoded message with nonempty data re-encodes within its wire byte length. -/
private theorem msg_bound {b : ByteArray} {m : Message}
    (h : decodeMessage b = .ok m) (hp : m.data ≠ .empty) : m.encode.size ≤ b.size := by
  unfold decodeMessage at h
  obtain ⟨rs, hr, h⟩ := bind_ok_iff.mp h
  cases hf : rs.find? (·.field ∈ signedFields) with
  | some r =>
    rw [hf] at h
    contradiction
  | none =>
    rw [hf] at h
    obtain ⟨d, hd, h⟩ := bind_ok_iff.mp h
    obtain ⟨ts, ht, h⟩ := bind_ok_iff.mp h
    cases he : ts.getLast? with
    | none =>
      rw [he] at h
      contradiction
    | some t =>
      rw [he] at h
      have e : { data := d, topic := t } = m := Except.ok.inj h
      subst m
      exact Nat.le_trans (msg_cost _) (Nat.le_trans (Nat.add_le_add (data_bound hd hp)
        (topic_bound ht he)) (Nat.le_trans (fields_bound rs) (parsed_bound hr)))

/-- The router sends each full message in an RPC of its own. -/
private def send (m : Message) : Rpc := { publish := [m] }

/-- Reserve no bytes for empty data since the validator must not accept it. -/
private def fee (m : Message) : Nat := if m.data = .empty then 0 else (send m).encode.size

/-- Each decoded publish message's forward fee fits in its framed wire length. -/
private theorem fee_bound (b : ByteArray) (m : Message) (h : decodeMessage b = .ok m) :
    fee m ≤ framed b.size := by
  unfold fee
  split
  · exact Nat.zero_le _
  · rename_i hpos
    refine Nat.le_trans ?_ (framed_mono (msg_bound h hpos))
    have e : (send m).encode = serialize [lenRecord 2 m.encode] := by
      simp [send, Rpc.encode]
    rw [e, size_serialize]
    simp only [encodeRecords, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact len_record_bound rfl _

/-- The sum of forward fees across all publishes of a decoded RPC fits in its wire size. -/
private theorem rpc_bound {cap : UInt64} {wire : ByteArray} {rpc : Rpc}
    (h : decodeRpc cap wire = .ok rpc) :
    (rpc.publish.map fee).sum ≤ wire.size ∧
      ∃ limit, maxMessageSize cap = .ok limit ∧ wire.size ≤ limit.toNat := by
  unfold decodeRpc at h
  obtain ⟨limit, hc, h⟩ := bind_ok_iff.mp h
  split at h
  · contradiction
  rename_i hle
  refine ⟨?_, limit, mapError_ok_iff.mp hc, Nat.not_lt.mp hle⟩
  obtain ⟨rs, hr, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨bs, hb, h⟩ := bind_ok_iff.mp h
  obtain ⟨ms, hm, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  have e : ms = rpc.publish := congrArg Rpc.publish (Except.ok.inj h)
  rw [← e]
  calc
    _ ≤ (bs.map (fun b => framed b.size)).sum := sum_map_le_sum_map_of_mapM_ok fee_bound hm
    _ ≤ ((valuesOf rs 2).map charge).sum := sum_map_le_sum_map_of_mapM_ok (bytes_bound 2) hb
    _ ≤ (rs.map (charge ∘ Record.value)).sum :=
      Nat.le_trans (Nat.le_add_right _ _) (fields_bound rs)
    _ ≤ wire.size := parsed_bound hr

/-- Projecting a duplicate-free peer-message list to one peer keeps messages duplicate-free. -/
private theorem project_nodup (q : PeerId) {xs : List (PeerId × Message)} (h : xs.Nodup) :
    ((xs.filter (fun x => x.1 == q)).map Prod.snd).Nodup := by
  unfold List.Nodup at h ⊢
  rw [List.pairwise_map, List.pairwise_filter]
  apply h.imp
  intro a b hab ha hb he
  exact hab (Prod.ext ((eq_of_beq ha).trans (eq_of_beq hb).symm) he)

/-- A duplicate-free subset has weighted sum at most that of the superset. -/
private theorem sum_subset {α : Type} {xs ys : List α} {f g : α → Nat}
    (hd : xs.Nodup) (h : ∀ x ∈ xs, x ∈ ys ∧ f x ≤ g x) :
    (xs.map f).sum ≤ (ys.map g).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hd
    obtain ⟨ha, hb⟩ := h a List.mem_cons_self
    obtain ⟨l, t, rfl⟩ := List.mem_iff_append.mp ha
    have H : (xs.map f).sum ≤ ((l ++ t).map g).sum := by
      refine ih hd ?_
      intro x hx
      obtain ⟨hy, hg⟩ := h x (List.mem_cons_of_mem _ hx)
      refine ⟨?_, hg⟩
      rcases List.mem_append.mp hy with hl | hr
      · exact List.mem_append_left _ hl
      rcases List.mem_cons.mp hr with e | ht
      · subst x
        exact False.elim (hn hx)
      · exact List.mem_append_right _ ht
    simp only [List.map_append, List.map_cons, List.sum_append_nat, List.sum_cons] at H ⊢
    omega

/-- The forward prefix of `RouterOutput.rpcs` for peer `q` maps each forwarded message to `send`. -/
private theorem relay_prefix (o : RouterOutput) (q : PeerId) :
    forwardRpcs o q = ((o.forward.filter (fun x => x.1 == q)).map Prod.snd).map send := by
  have take_map {α β : Type} (xs : List α) (f : α → β) (ys : List β) :
      ((xs.map f) ++ ys).take xs.length = xs.map f := by
    simp
  simp only [forwardRpcs, RouterOutput.rpcs, List.map_append, List.append_assoc, take_map,
    List.filter_map, List.map_map]
  rfl

/-- Encoded full-message forwards to peer `q` cost at most the sum of publish fees. -/
private theorem per_peer (o : RouterOutput) (q : PeerId) (rpc : Rpc)
    (hd : o.forward.Nodup)
    (hm : ∀ m, (q, m) ∈ o.forward → m ∈ rpc.publish ∧ m.data ≠ ByteArray.empty) :
    ((forwardRpcs o q).map (fun r : Rpc => r.encode.size)).sum ≤ (rpc.publish.map fee).sum := by
  rw [relay_prefix, List.map_map]
  refine sum_subset (project_nodup q hd) ?_
  intro m h
  obtain ⟨⟨p, n⟩, ht, e⟩ := List.mem_map.mp h
  obtain ⟨ht, he⟩ := List.mem_filter.mp ht
  have ep : p = q := eq_of_beq he
  change n = m at e
  subst p n
  obtain ⟨hp, hn⟩ := hm m ht
  exact ⟨hp, by simp only [Function.comp_apply, fee, hn, ↓reduceIte, Nat.le_refl]⟩

/-- The encoded full-message forwards to one peer fit in the received RPC wire size. -/
theorem forwardRpcs_size_sum_le
    -- The payload cap, the received bytes, and the decoded RPC.
    {cap : UInt64} {wire : ByteArray} {rpc : Rpc}
    -- The receiver decodes the incoming RPC at `cap`.
    (hd : decodeRpc cap wire = .ok rpc)
    -- The initial router state.
    {s0 : RouterState}
    -- The router starts without a mesh.
    (hm : s0.mesh = [])
    -- The router starts without a fanout.
    (hf : s0.fanout = [])
    -- The router starts with no recorded peer topics.
    (hk : s0.peerTopics = [])
    -- No explicit peer occurs twice in the initial state.
    (hx : s0.explicit.Nodup)
    -- The history of router steps before receipt.
    (steps : List (RouterState → RouterState))
    -- Each transition in the history is a router step.
    (hs : ∀ f ∈ steps, RouterStep f)
    -- The gossipsub parameters for this receipt.
    (p : GossipsubParameters)
    -- The seen cache has a positive lifetime.
    (hp : 0 < p.seen_ttl)
    -- Client choices, backoff times, peer standing, and message identifiers.
    (c : ClientChoices) (b pb : Nat) (st : PeerId → Standing) (mid : Message → MessageId)
    -- The validator, time, sender, and chosen recipient.
    (v : Message → ValidationResult) (now : Nat) (src q : PeerId)
    -- The validator accepts only publishes with nonempty data.
    (hn : ∀ m ∈ rpc.publish, v m = .accept → m.data ≠ ByteArray.empty) :
    -- The encoded forwards to `q` sum to at most `wire.size`.
    let s := steps.foldl (fun r f => f r) s0
    let o := (receiveRpc p c b pb st mid v now src rpc s).2
    ((forwardRpcs o q).map (fun r : Rpc => r.encode.size)).sum ≤ wire.size := by
  let s := steps.foldl (fun r f => f r) s0
  let o := (receiveRpc p c b pb st mid v now src rpc s).2
  have hnodup : o.forward.Nodup := steps_receiveRpc_forward_nodup steps hs hm hf hk hx
    (s := s) rfl p hp c b pb st mid v now src rpc
  have hpeer := per_peer o q rpc hnodup fun m hmem => by
    have acc := EthLib.Networking.Proofs.Gossip.Router.receiveRpc_forward_accept p c b pb st mid v
      now src rpc s (q := q) (m := m) (.inl hmem)
    exact ⟨acc.1, hn m acc.1 acc.2.2.2⟩
  exact Nat.le_trans hpeer (rpc_bound hd).1

/-- Each full-message forward RPC to one peer decodes back from its bytes at the same cap. -/
theorem decodeRpc_mem_forwardRpcs
    -- The payload cap, the received bytes, and the decoded RPC.
    {cap : UInt64} {wire : ByteArray} {rpc : Rpc}
    -- The receiver decodes the incoming RPC at `cap`.
    (hd : decodeRpc cap wire = .ok rpc)
    -- The initial router state.
    {s0 : RouterState}
    -- The router starts without a mesh.
    (hm : s0.mesh = [])
    -- The router starts without a fanout.
    (hf : s0.fanout = [])
    -- The router starts with no recorded peer topics.
    (hk : s0.peerTopics = [])
    -- No explicit peer occurs twice in the initial state.
    (hx : s0.explicit.Nodup)
    -- The history of router steps before receipt.
    (steps : List (RouterState → RouterState))
    -- Each transition in the history is a router step.
    (hs : ∀ f ∈ steps, RouterStep f)
    -- The gossipsub parameters for this receipt.
    (p : GossipsubParameters)
    -- The seen cache has a positive lifetime.
    (hp : 0 < p.seen_ttl)
    -- Client choices, backoff times, peer standing, and message identifiers.
    (c : ClientChoices) (b pb : Nat) (st : PeerId → Standing) (mid : Message → MessageId)
    -- The validator, time, sender, and chosen recipient.
    (v : Message → ValidationResult) (now : Nat) (src q : PeerId)
    -- The validator accepts only publishes with nonempty data.
    (hn : ∀ m ∈ rpc.publish, v m = .accept → m.data ≠ ByteArray.empty)
    -- Any full-message forward RPC emitted to peer `q`.
    {r : Rpc}
    -- The RPC appears among the full-message forwards emitted to peer `q`.
    (hr : r ∈ forwardRpcs (receiveRpc p c b pb st mid v now src rpc
      (steps.foldl (fun st' f => f st') s0)).2 q) :
    -- That forwarded RPC decodes back from its own encoding at `cap`.
    decodeRpc cap r.encode = .ok r := by
  obtain ⟨_, limit, hlimit, hwire⟩ := rpc_bound hd
  have hsum := forwardRpcs_size_sum_le hd hm hf hk hx steps hs p hp c b pb st mid v now src q hn
  exact EthLib.Networking.Proofs.Gossip.Rpc.decodeRpc_encode r hlimit
    (Nat.le_trans (member_bound (fun x : Rpc => x.encode.size) hr) (Nat.le_trans hsum hwire))

end EthLib.Networking.Proofs.Gossip.ForwardBudget
