module

public import EthLib.Networking.Proofs.Gossip.Router
public import EthLib.Networking.Proofs.Gossip.Rpc
import EthLib.Networking.Proofs.Encoding.Protobuf
import EthLib.Networking.Proofs.Encoding.Varint
import EthLib.Networking.Proofs.Encoding.ByteReader

/-!
# Proofs: per-peer gossipsub forwards fit the received RPC byte budget

The full-message forwards to any one peer from a decoded RPC fit in its wire size.

Each forwarded RPC also decodes back from its own bytes at the same payload cap.

The bound needs the validator never to accept a publish with empty data.

A message without a data field re-encodes with an empty one: a key byte and a zero length.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Gossip.ForwardBudget

open EthLib.Networking.Gossip
open EthLib.Networking.Proofs.Gossip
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
private def framedSize (n : Nat) : Nat := 1 + (encodeAux n maxLength).length + n

/-- The framed size of a length-delimited value, and zero for any other value. -/
private def chargedSize : Value → Nat
  | .len b => framedSize b.size
  | _ => 0

/-- Varint encoding length is monotone in the encoded natural number. -/
private theorem length_encodeAux_mono (fuel : Nat) {n m : Nat} (h : n ≤ m) :
    (encodeAux n fuel).length ≤ (encodeAux m fuel).length := by
  induction fuel generalizing n m with
  | zero => simp [encodeAux]
  | succ fuel ih =>
    have H := ih (Nat.div_le_div_right (c := radix) h)
    rw [encodeAux, encodeAux]
    split <;> split <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- Framed payload size is monotone in the payload byte length. -/
private theorem framed_mono {n m : Nat} (h : n ≤ m) : framedSize n ≤ framedSize m :=
  Nat.add_le_add (Nat.add_le_add_left (length_encodeAux_mono _ h) 1) h

/-- Each varint byte contributes at most one base-128 digit. -/
private theorem groups_bound {fuel : Nat} {bs gs : List UInt8}
    (h : groups fuel bs = .ok gs) : 0 < bs.length ∧ valueOf gs < radix ^ bs.length := by
  obtain ⟨rfl, a, x, rfl, -⟩ := groups_eq_ok_iff.mp h
  exact ⟨by simp, valueOf_lt _⟩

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
    (h : readLen bs = .ok (x, rest)) : framedSize x.size + rest.length ≤ bs.length + 1 := by
  unfold readLen at h
  obtain ⟨⟨n, r⟩, hn, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨v, t⟩, hv, h⟩ := bind_ok_iff.mp h
  have e : (ByteArray.mk v.toArray, t) = (x, rest) := Except.ok.inj h
  cases e
  have H := (varint_bound hn).2
  have K := fixed_bound hv
  simp only [ByteArray.size, v.size_toArray, framedSize]
  omega

/-- Reading a scalar value pays for its charge minus the preceding key byte. -/
private theorem scalar_bound {w : Nat} {bs rest : List UInt8} {v : Value}
    (h : readScalar w bs = .ok (v, rest)) : chargedSize v + rest.length ≤ bs.length + 1 := by
  match w with
  | 0 =>
    obtain ⟨⟨n, r⟩, hv, e⟩ := map_ok_iff.mp h
    cases e
    have := (varint_bound hv).1
    simp only [chargedSize]
    omega
  | 1 | 5 =>
    obtain ⟨⟨b, r⟩, hv, e⟩ := map_ok_iff.mp h
    cases e
    have := fixed_bound hv
    simp only [chargedSize]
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
    (h : readRecord fuel bs = .ok (x, rest)) : chargedSize x.value + rest.length ≤ bs.length := by
  unfold readRecord at h
  obtain ⟨⟨f, w, r⟩, hk, h⟩ := bind_ok_iff.mp h
  have K := key_bound hk
  dsimp only at h
  split at h
  · obtain ⟨t, ht, e⟩ := bind_ok_iff.mp h
    have G := group_bound ht
    have E : ({ field := f, value := .group }, t) = (x, rest) := Except.ok.inj e
    cases E
    simp only [chargedSize]
    omega
  · obtain ⟨⟨v, t⟩, ht, e⟩ := bind_ok_iff.mp h
    have G := scalar_bound ht
    have E : ({ field := f, value := v }, t) = (x, rest) := Except.ok.inj e
    cases E
    exact Nat.le_trans G K

/-- Reading records moves each record's charge from the remaining bytes to the accumulator. -/
private theorem go_bound {fuel : Nat} {bs : List UInt8} {acc rs : List Record}
    (h : records.go fuel bs acc = .ok rs) :
    (rs.map (chargedSize ∘ Record.value)).sum ≤
      (acc.map (chargedSize ∘ Record.value)).sum + bs.length := by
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
    (rs.map (chargedSize ∘ Record.value)).sum ≤ b.size := by
  unfold recordsOf records at h
  have H := go_bound (mapError_ok_iff.mp h)
  simp only [List.map_nil, List.sum_nil, Nat.zero_add, Array.length_toList] at H
  exact H

/-- Field 2 and field 4 records are disjoint, so their charges sum to at most the total. -/
private theorem fields_bound (rs : List Record) :
    ((valuesOf rs 2).map chargedSize).sum + ((valuesOf rs 4).map chargedSize).sum ≤
      (rs.map (chargedSize ∘ Record.value)).sum := by
  induction rs with
  | nil => simp [valuesOf_nil]
  | cons r rs ih =>
    rw [valuesOf_cons, valuesOf_cons]
    split <;> split <;>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply] <;> omega

/-- Any element's weight is at most the sum of weights across its list. -/
private theorem le_sum_map_of_mem {α : Type} (f : α → Nat) {l : List α} {x : α} (h : x ∈ l) :
    f x ≤ (l.map f).sum := by
  obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp h
  rw [List.map_append, List.sum_append_nat, List.map_cons, List.sum_cons]
  omega

/-- A bytes field's framed size is at most its record value charge. -/
private theorem bytes_bound (n : Nat) (v : Value) (b : ByteArray) (h : bytesOf n v = .ok b) :
    framedSize b.size ≤ chargedSize v := by
  cases v <;> simp [bytesOf] at h
  subst b
  exact Nat.le_refl _

/-- A string field's framed UTF-8 size is at most its record value charge. -/
private theorem str_bound (n : Nat) (v : Value) (s : String) (h : stringOf n v = .ok s) :
    framedSize s.toUTF8.size ≤ chargedSize v := by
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
    framedSize b.size ≤ ((valuesOf rs 2).map chargedSize).sum := by
  unfold singular at h
  obtain ⟨xs, hx, h⟩ := bind_ok_iff.mp h
  have e : xs.getLastD ByteArray.empty = b := Except.ok.inj h
  have hb : b ∈ xs := by
    rw [← e]
    cases xs with
    | nil => exact False.elim (hpos e.symm)
    | cons a l => exact List.getLast_mem (by simp)
  exact Nat.le_trans (le_sum_map_of_mem (fun x : ByteArray => framedSize x.size) hb)
    (sum_map_le_sum_map_of_mapM_ok (bytes_bound 2) hx)

/-- The message topic pays for its framed UTF-8 size out of the field-4 charge. -/
private theorem topic_bound {rs : List Record} {xs : List String} {s : String}
    (h : repeated stringOf rs 4 = .ok xs) (hs : xs.getLast? = some s) :
    framedSize s.toUTF8.size ≤ ((valuesOf rs 4).map chargedSize).sum := by
  have hm : s ∈ xs := List.mem_of_getLast? hs
  exact Nat.le_trans (le_sum_map_of_mem (fun x : String => framedSize x.toUTF8.size) hm)
    (sum_map_le_sum_map_of_mapM_ok (str_bound 4) h)

/-- Encoding a single-byte-key length-delimited record fits in its framed size. -/
private theorem len_record_bound {n : Nat} (hk : (encodeKey n 2).length = 1) (b : ByteArray) :
    (encodeRecord (lenRecord n b)).length ≤ framedSize b.size := by
  simp only [encodeRecord, lenRecord, Value.wireType, hk, encodeValue, List.length_append,
    Array.length_toList, encode, UInt64.toNat_ofNat', framedSize]
  have H := length_encodeAux_mono maxLength (Nat.mod_le b.size (2 ^ 64))
  change 1 + (_ + b.size) ≤ _
  omega

/-- Re-encoding a message costs at most the framed sizes of its data and topic. -/
private theorem msg_cost (m : Message) :
    m.encode.size ≤ framedSize m.data.size + framedSize m.topic.toUTF8.size := by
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

/-- The RPC that carries one message alone. -/
private def forwardRpc (m : Message) : Rpc := { publish := [m] }

/-- The size of the forward RPC of a message, and zero for a message with empty data. -/
private def forwardSize (m : Message) : Nat :=
  if m.data = .empty then 0 else (forwardRpc m).encode.size

/-- Each decoded publish message's forward size fits in its framed wire length. -/
private theorem forwardSize_le_framedSize (b : ByteArray) (m : Message)
    (h : decodeMessage b = .ok m) :
    forwardSize m ≤ framedSize b.size := by
  unfold forwardSize
  split
  · exact Nat.zero_le _
  · rename_i hpos
    refine Nat.le_trans ?_ (framed_mono (msg_bound h hpos))
    have e : (forwardRpc m).encode = serialize [lenRecord 2 m.encode] := by
      simp [forwardRpc, Rpc.encode]
    rw [e, size_serialize]
    simp only [encodeRecords, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact len_record_bound rfl _

/-- The forward sizes of all publishes of a decoded RPC sum to at most its wire size. -/
private theorem rpc_bound {cap : UInt64} {wire : ByteArray} {rpc : Rpc}
    (h : decodeRpc cap wire = .ok rpc) :
    (rpc.publish.map forwardSize).sum ≤ wire.size ∧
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
    _ ≤ (bs.map (fun b => framedSize b.size)).sum :=
      sum_map_le_sum_map_of_mapM_ok forwardSize_le_framedSize hm
    _ ≤ ((valuesOf rs 2).map chargedSize).sum := sum_map_le_sum_map_of_mapM_ok (bytes_bound 2) hb
    _ ≤ (rs.map (chargedSize ∘ Record.value)).sum :=
      Nat.le_trans (Nat.le_add_right _ _) (fields_bound rs)
    _ ≤ wire.size := parsed_bound hr

/-- Projecting a duplicate-free peer-message list to one peer keeps messages duplicate-free. -/
private theorem nodup_map_snd_filter (q : PeerId) {xs : List (PeerId × Message)} (h : xs.Nodup) :
    ((xs.filter (fun x => x.1 == q)).map Prod.snd).Nodup := by
  unfold List.Nodup at h ⊢
  rw [List.pairwise_map, List.pairwise_filter]
  apply h.imp
  intro a b hab ha hb he
  exact hab (Prod.ext ((eq_of_beq ha).trans (eq_of_beq hb).symm) he)

/-- A duplicate-free list within another weighs at most it, each weight at most the other. -/
private theorem sum_map_le_of_nodup_subset {α : Type} {xs ys : List α} {f g : α → Nat}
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

/-- The forward RPCs to a peer are its forwarded messages, each sent alone in an RPC. -/
theorem forwardRpcs_eq_map (o : RouterOutput) (q : PeerId) :
    forwardRpcs o q =
      ((o.forward.filter (fun x => x.1 == q)).map Prod.snd).map fun m => { publish := [m] } := by
  simp [forwardRpcs, RouterOutput.rpcs, List.filter_map]
  rfl

/-- Encoded full-message forwards to peer `q` cost at most the forward sizes of the publishes. -/
private theorem per_peer (o : RouterOutput) (q : PeerId) (rpc : Rpc)
    (hd : o.forward.Nodup)
    (hm : ∀ m, (q, m) ∈ o.forward → m ∈ rpc.publish ∧ m.data ≠ ByteArray.empty) :
    ((forwardRpcs o q).map (fun r : Rpc => r.encode.size)).sum ≤
      (rpc.publish.map forwardSize).sum := by
  rw [forwardRpcs_eq_map, List.map_map]
  refine sum_map_le_of_nodup_subset (nodup_map_snd_filter q hd) ?_
  intro m h
  obtain ⟨⟨p, n⟩, ht, e⟩ := List.mem_map.mp h
  obtain ⟨ht, he⟩ := List.mem_filter.mp ht
  have ep : p = q := eq_of_beq he
  change n = m at e
  subst p n
  obtain ⟨hp, hn⟩ := hm m ht
  exact ⟨hp, by simp only [Function.comp_apply, forwardSize, hn, ↓reduceIte]; exact Nat.le_refl _⟩

/-- The encoded full-message forwards to one peer fit in the received RPC wire size. -/
theorem forwardRpcs_size_sum_le
    -- The payload cap, the received bytes, and the decoded RPC.
    {cap : UInt64} {wire : ByteArray} {rpc : Rpc}
    -- The receiver decodes the incoming RPC at `cap`.
    (hd : decodeRpc cap wire = .ok rpc)
    -- The router state, the parameters, and a positive lifetime of the seen cache.
    (s : RouterState) (p : GossipsubParameters) (hp : 0 < p.seen_ttl)
    -- No mesh lists a peer twice.
    (hm : ∀ t, (peersOf s.mesh t).Nodup)
    -- No explicit peer is listed twice.
    (hx : s.explicit.Nodup)
    -- No explicit peer is in a mesh.
    (hdis : ∀ t, ∀ q ∈ peersOf s.mesh t, q ∉ s.explicit)
    -- Client choices, backoff times, peer standing, and message identifiers.
    (c : ClientChoices) (b pb : Nat) (st : PeerId → Standing) (mid : Message → MessageId)
    -- The validator, the time, the sender, and any peer `q`.
    (v : Message → ValidationResult) (now : Nat) (src q : PeerId)
    -- The validator never accepts a publish with empty data.
    (hn : ∀ m ∈ rpc.publish, v m = .accept → m.data ≠ ByteArray.empty) :
    -- The encoded forwards to `q` sum to at most `wire.size`.
    ((forwardRpcs (receiveRpc p c b pb st mid v now src rpc s).2 q).map
      (fun r : Rpc => r.encode.size)).sum ≤ wire.size := by
  have hnodup := Router.receiveRpc_forward_nodup p c b pb st mid v now src rpc s hp hm hx hdis
  refine Nat.le_trans (per_peer _ q rpc hnodup fun m hmem => ?_) (rpc_bound hd).1
  have acc := Router.receiveRpc_forward_accept p c b pb st mid v now src rpc s (q := q) (.inl hmem)
  exact ⟨acc.1, hn m acc.1 acc.2.2.2⟩

/-- Each full-message forward RPC to one peer decodes back from its bytes at the same cap. -/
theorem decodeRpc_encode_of_mem_forwardRpcs
    -- The payload cap, the received bytes, and the decoded RPC.
    {cap : UInt64} {wire : ByteArray} {rpc : Rpc}
    -- The receiver decodes the incoming RPC at `cap`.
    (hd : decodeRpc cap wire = .ok rpc)
    -- The router state and the parameters.
    (s : RouterState) (p : GossipsubParameters)
    -- Client choices, backoff times, peer standing, and message identifiers.
    (c : ClientChoices) (b pb : Nat) (st : PeerId → Standing) (mid : Message → MessageId)
    -- The validator, the time, the sender, and any peer `q`.
    (v : Message → ValidationResult) (now : Nat) (src q : PeerId)
    -- The validator never accepts a publish with empty data.
    (hn : ∀ m ∈ rpc.publish, v m = .accept → m.data ≠ ByteArray.empty)
    -- Any full-message forward RPC emitted to peer `q`.
    {r : Rpc} (hr : r ∈ forwardRpcs (receiveRpc p c b pb st mid v now src rpc s).2 q) :
    -- That forwarded RPC decodes back from its own encoding at `cap`.
    decodeRpc cap r.encode = .ok r := by
  obtain ⟨hsum, limit, hlimit, hwire⟩ := rpc_bound hd
  rw [forwardRpcs_eq_map] at hr
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
  obtain ⟨⟨q', m'⟩, ht, e⟩ := List.mem_map.mp hm
  change m' = m at e
  subst e
  have acc := Router.receiveRpc_forward_accept p c b pb st mid v now src rpc s (q := q')
    (.inl (List.mem_filter.mp ht).1)
  have hsize : forwardSize m' = (forwardRpc m').encode.size := by
    simp [forwardSize, hn m' acc.1 acc.2.2.2]
  refine Rpc.decodeRpc_encode _ hlimit ?_
  exact Nat.le_trans (hsize ▸ le_sum_map_of_mem forwardSize acc.1) (Nat.le_trans hsum hwire)

end EthLib.Networking.Proofs.Gossip.ForwardBudget
