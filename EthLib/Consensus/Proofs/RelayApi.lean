module

public import EthLib.Consensus.RelayApi
public import EthLib.Consensus.Proofs.BuilderApi
public import EthLib.Consensus.Proofs.BuilderApi.Bid
public import EthLib.Consensus.Proofs.BuilderApi.Registration
public import EthLib.Serialization.Proofs.Ssz.Codec.HexBytes
public import EthLib.Consensus.Proofs.BeaconApi.Encoding
public import EthLib.Consensus.Proofs.Proposers
public import EthLib.Consensus.Proofs.Transition.PayloadInputs
public import EthLib.Consensus.Proofs.Transition.ProposerLookahead
public import Std.Data.String.ToInt
import EthLib.Base.Proofs.Toolchain.JsonBasic

/-!
# Proofs: what a relay keeps from a submission, and the bid it serves

A signed submission for the slot of a store replaces the entry of its builder, whatever the values.

A submission whose signature does not verify changes nothing.

The served bid holds the header, the value, the key and, from Deneb, the commitments of the bundle.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz BuilderApi

variable {preset : Preset} {fork : Fork}

namespace RelayApi

/-- After a signed submission for the slot of the store, its builder's entry is that submission.

This holds whatever the value of the entry before, even when it was higher. -/
theorem SubmissionStore.submit_overwrites (store : SubmissionStore preset fork)
    {config : Config} {checks : SignatureChecks} {request : SubmitBlockRequest preset fork}
    (slot : request.message.slot = store.slot)
    (signed : verifyBuilderApiSignature config checks request.message request.message.builderPubkey
      request.signature = .ok true) :
    (store.submit config checks request).get request.message.builderPubkey = some request := by
  simp [SubmissionStore.submit, SubmissionStore.get, slot, signed]

/-- A submission whose signature does not verify leaves the store as it was. -/
theorem SubmissionStore.submit_of_not_signed (store : SubmissionStore preset fork)
    {config : Config} {checks : SignatureChecks} {request : SubmitBlockRequest preset fork}
    (unsigned : verifyBuilderApiSignature config checks request.message
      request.message.builderPubkey request.signature ≠ .ok true) :
    store.submit config checks request = store := by
  unfold SubmissionStore.submit
  split
  · split
    · contradiction
    · rfl
  · rfl

/-- A submission leaves the entries of other builders unchanged. -/
theorem SubmissionStore.submit_other (store : SubmissionStore preset fork) (config : Config)
    (checks : SignatureChecks) (request : SubmitBlockRequest preset fork) {pubkey : BLSPubkey}
    (other : pubkey ≠ request.message.builderPubkey) :
    (store.submit config checks request).get pubkey = store.get pubkey := by
  unfold SubmissionStore.submit
  split
  · split
    · unfold SubmissionStore.get
      dsimp only
      rw [List.find?_cons_of_neg (by simpa using fun h => other h.symm)]
      induction store.entries with
      | nil => rfl
      | cons head rest ih =>
        by_cases same : head.message.builderPubkey = request.message.builderPubkey
        · have mine : ¬head.message.builderPubkey = pubkey := fun h => other (h.symm.trans same)
          rw [List.filter_cons_of_neg (by simpa using same),
            List.find?_cons_of_neg (by simpa using mine), ih]
        · rw [List.filter_cons_of_pos (by simpa using same)]
          by_cases mine : head.message.builderPubkey = pubkey
          · rw [List.find?_cons_of_pos (by simpa using mine),
              List.find?_cons_of_pos (by simpa using mine)]
          · rw [List.find?_cons_of_neg (by simpa using mine),
              List.find?_cons_of_neg (by simpa using mine), ih]
    · rfl
  · rfl

/-- A submission for another slot leaves the store as it was. -/
theorem SubmissionStore.submit_other_slot (store : SubmissionStore preset fork)
    {config : Config} {checks : SignatureChecks} {request : SubmitBlockRequest preset fork}
    (slot : request.message.slot ≠ store.slot) :
    store.submit config checks request = store := by
  simp [SubmissionStore.submit, slot]

/-! ## The data API -/

instance : LawfulSszType BidTraceV2 :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

/-- The JSON reader gives back every delivered payload that the writer writes. -/
theorem BidTraceV2.ofApiJson_toApiJson {entry : BidTraceV2} {document : Lean.Json}
    (wrote : BeaconApi.toApiJson entry = .ok document) :
    BeaconApi.ofApiJson BidTraceV2 document = .ok entry :=
  BeaconApi.ofApiJson_toApiJson wrote

/-- The document of a bid is a well-formed object whose names are all among the declared ones. -/
private theorem toApiJson_bid_obj (x : BidTraceV2) {document : Lean.Json}
    (wrote : BeaconApi.toApiJson x = .ok document) :
    ∃ m, document = .obj m ∧ m.WF ∧ ∀ name ∈ objectNames document,
      name ∈ BidTrace.names ++ ["block_number", "num_tx"] := by
  unfold BeaconApi.toApiJson at wrote
  simp only [SszType.desc, SszType.toValue, jsonOf] at wrote
  generalize jsonOfFields _ _ 0 _ = written at wrote
  cases written with
  | error err => simp [Bind.bind, Except.bind] at wrote
  | ok parts =>
    simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at wrote
    subst wrote
    refine ⟨Std.TreeMap.Raw.ofList ((BidTrace.names ++ ["block_number", "num_tx"]).zip parts)
      (cmp := compare), by simp only [Base.Toolchain.Json.mkObj_eq], Std.TreeMap.Raw.WF.ofList,
      fun name member => ?_⟩
    obtain ⟨pair, mem, rfl⟩ := List.mem_map.mp (objectNames_mkObj member)
    exact (List.of_mem_zip mem).1

namespace BidTraceV2WithTimestamp

/-- The decimal text of an integer reads back as that integer. -/
theorem decimalInt_toString (i : Int) : decimalInt (toString i) = i := by
  have noMinus (n : Nat) (rest : List Char) : Nat.toDigits 10 n ≠ '-' :: rest := fun h => by
    have digit := Nat.isDigit_of_mem_toDigits (c := '-') (n := n) (by decide) (by decide)
      (h ▸ List.mem_cons_self)
    exact absurd digit (by decide)
  rw [Int.toString_eq_repr, Int.repr_eq_ite]
  split
  · unfold decimalInt
    rw [Nat.toList_repr]
    split
    · next rest h => exact absurd h (noMinus _ rest)
    · rw [Nat.ofDigitChars_ten_toDigits]
      omega
  · unfold decimalInt
    simp only [String.toList_append, Nat.toList_repr]
    simp [Nat.ofDigitChars_ten_toDigits]
    omega

/-- A signed integer of 64 bits reads back from its JSON. -/
theorem readInt64_int64Json (x : Int64) : readInt64 (int64Json x) = .ok x := by
  have low := Int64.le_toInt x
  have high := Int64.toInt_lt x
  simp only [readInt64, int64Json, decimalInt_toString]
  have inside : -2 ^ 63 ≤ x.toInt ∧ x.toInt < 2 ^ 63 := ⟨low, high⟩
  simp only [true_and, Int64.ofInt_toInt, inside, ite_true]

/-- A string that the reader accepts is the one that the writer gives for its value. -/
theorem int64Json_of_readInt64 {document : Lean.Json} {x : Int64}
    (read : readInt64 document = .ok x) : document = int64Json x := by
  unfold readInt64 at read
  split at read
  · simp only at read
    split at read
    · rename_i canonical
      obtain ⟨spelled, low, high⟩ := canonical
      cases read
      simp only [int64Json, Int64.toInt_ofInt_of_le low high, spelled]
    · cases read
  · cases read

/-- The writer never fails on a received bid. -/
theorem toJson_total (entry : BidTraceV2WithTimestamp) :
    ∃ document, entry.toJson = .ok document := by
  obtain ⟨document, wrote⟩ := BeaconApi.toApiJson_total entry.bid
  obtain ⟨m, rfl, -, -⟩ := toApiJson_bid_obj entry.bid wrote
  refine ⟨.obj ((m.insert "timestamp" (int64Json entry.timestamp)).insert "timestamp_ms"
    (int64Json entry.timestampMs)), ?_⟩
  simp only [toJson, wrote, Bind.bind, Except.bind]
  rfl

/-- The JSON reader gives back every received bid that the writer writes. -/
theorem ofJson_toJson {entry : BidTraceV2WithTimestamp} {document : Lean.Json}
    (wrote : entry.toJson = .ok document) : ofJson document = .ok entry := by
  have bid := BeaconApi.toApiJson_total entry.bid
  obtain ⟨written, hb⟩ := bid
  obtain ⟨m, rfl, wf, names⟩ := toApiJson_bid_obj entry.bid hb
  have absent : ∀ name, name ∉ BidTrace.names ++ ["block_number", "num_tx"] → name ∉ m :=
    fun name out member => out (names name (mem_objectNames wf member))
  have noTs : "timestamp" ∉ m := absent _ (by decide)
  have noMs : "timestamp_ms" ∉ m := absent _ (by decide)
  simp only [toJson, hb, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at wrote
  subst wrote
  have wf₁ : (m.insert "timestamp" (int64Json entry.timestamp)).WF := wf.insert
  have wf₂ : ((m.insert "timestamp" (int64Json entry.timestamp)).insert "timestamp_ms"
      (int64Json entry.timestampMs)).WF := wf₁.insert
  have noMs₁ : "timestamp_ms" ∉ m.insert "timestamp" (int64Json entry.timestamp) := by
    rw [Std.TreeMap.Raw.mem_insert wf]
    simpa using noMs
  -- The reader takes the two timestamps out first, which leaves the object of the bid.
  have first := erase_insert_equiv wf₁ noMs₁ (value := int64Json entry.timestampMs)
  have second :=
    Std.TreeMap.Raw.Equiv.erase (wf₂.erase (a := "timestamp_ms")) wf₁ first "timestamp"
  have third := erase_insert_equiv wf noTs (value := int64Json entry.timestamp)
  have same := second.trans third
  have gMs : (Lean.Json.obj ((m.insert "timestamp" (int64Json entry.timestamp)).insert
      "timestamp_ms" (int64Json entry.timestampMs))).getObjVal? "timestamp_ms"
        = .ok (int64Json entry.timestampMs) := by
    simp [Base.Toolchain.Json.getObjVal?_eq, Std.TreeMap.Raw.get?_eq_getElem?,
      Std.TreeMap.Raw.getElem?_insert_self wf₁]
  have gTs : (Lean.Json.obj ((m.insert "timestamp" (int64Json entry.timestamp)).insert
      "timestamp_ms" (int64Json entry.timestampMs))).getObjVal? "timestamp"
        = .ok (int64Json entry.timestamp) := by
    simp [Base.Toolchain.Json.getObjVal?_eq, Std.TreeMap.Raw.get?_eq_getElem?,
      Std.TreeMap.Raw.getElem?_insert wf₁, Std.TreeMap.Raw.getElem?_insert_self wf]
  have wfe := (wf₂.erase (a := "timestamp_ms")).erase (a := "timestamp")
  have back : BeaconApi.ofApiJson BidTraceV2 (.obj ((((m.insert "timestamp"
      (int64Json entry.timestamp)).insert "timestamp_ms" (int64Json entry.timestampMs)).erase
      "timestamp_ms").erase "timestamp")) = .ok entry.bid := by
    unfold BeaconApi.ofApiJson
    rw [valueOf_obj_of_equiv wfe wf same]
    exact BidTraceV2.ofApiJson_toApiJson hb
  unfold ofJson
  simp only [gTs, gMs, Except.toOption, back, readInt64_int64Json, Bind.bind, Except.bind,
    pure, Except.pure]

end BidTraceV2WithTimestamp

/-- The string of an order names that order. -/
theorem OrderBy.ofName?_name (order : OrderBy) : OrderBy.ofName? order.name = some order := by
  cases order <;> rfl

/-- A string names an order exactly when it is the string of that order, so others name none. -/
theorem OrderBy.ofName?_eq_some {text : String} {order : OrderBy} :
    OrderBy.ofName? text = some order ↔ order.name = text := by
  constructor
  · intro named
    unfold OrderBy.ofName? at named
    split at named <;> cases named <;> rfl
  · rintro rfl
    exact OrderBy.ofName?_name order

/-- The filter with no field keeps every delivered payload. -/
theorem DeliveredFilter.keeps_empty (entry : BidTraceV2) : ({} : DeliveredFilter).keeps entry := by
  rfl

/-- The filter with no field keeps every received bid. -/
theorem ReceivedFilter.keeps_empty (entry : BidTraceV2WithTimestamp) :
    ({} : ReceivedFilter).keeps entry := by
  rfl

/-- The filter with only a slot keeps exactly the delivered payloads of that slot. -/
theorem DeliveredFilter.keeps_slot (slot : Slot) (entry : BidTraceV2) :
    ({ slot := some slot } : DeliveredFilter).keeps entry ↔ entry.trace.slot = slot := by
  simp [DeliveredFilter.keeps, eq_comm]

/-- The filter with only a slot keeps exactly the received bids of that slot. -/
theorem ReceivedFilter.keeps_slot (slot : Slot) (entry : BidTraceV2WithTimestamp) :
    ({ slot := some slot } : ReceivedFilter).keeps entry ↔ entry.bid.trace.slot = slot := by
  simp [ReceivedFilter.keeps, eq_comm]

/-- Sorted lowest first, the values never decrease, and the payloads are those of the input. -/
theorem sortBy_ascending (entries : List BidTraceV2) :
    (sortBy .ascending entries).Pairwise (fun a b => a.trace.value ≤ b.trace.value) ∧
      (sortBy .ascending entries).Perm entries := by
  refine ⟨?_, List.mergeSort_perm _ _⟩
  have sorted := List.pairwise_mergeSort
    (le := fun a b : BidTraceV2 => decide (a.trace.value ≤ b.trace.value))
    (fun a b c first second => by
      simp only [decide_eq_true_eq] at first second ⊢
      bv_omega)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      bv_omega)
    entries
  simpa [sortBy] using sorted

/-- Sorted highest first, the values never increase, and the payloads are those of the input. -/
theorem sortBy_descending (entries : List BidTraceV2) :
    (sortBy .descending entries).Pairwise (fun a b => b.trace.value ≤ a.trace.value) ∧
      (sortBy .descending entries).Perm entries := by
  refine ⟨?_, List.mergeSort_perm _ _⟩
  have sorted := List.pairwise_mergeSort
    (le := fun a b : BidTraceV2 => decide (b.trace.value ≤ a.trace.value))
    (fun a b c first second => by
      simp only [decide_eq_true_eq] at first second ⊢
      bv_omega)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      bv_omega)
    entries
  simpa [sortBy] using sorted

/-- Payloads of equal value keep their input order, in either order of the sort. -/
theorem sortBy_stable (order : OrderBy) (entries : List BidTraceV2) (value : U256) :
    (sortBy order entries).filter (fun entry => entry.trace.value = value) =
      entries.filter (fun entry => entry.trace.value = value) := by
  -- The payloads of one value form a sublist of the input that the sort keeps in place.
  have stable (le : BidTraceV2 → BidTraceV2 → Bool)
      (trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
      (total : ∀ a b, (le a b || le b a) = true)
      (equal : ∀ a b, a.trace.value = b.trace.value → le a b = true) :
      (entries.mergeSort le).filter (fun entry => entry.trace.value = value) =
        entries.filter (fun entry => entry.trace.value = value) := by
    have ordered : (entries.filter fun entry => entry.trace.value = value).Pairwise
        (fun a b => le a b = true) := by
      rw [List.pairwise_filter]
      exact List.pairwise_of_forall fun a b first second => by
        simp only [decide_eq_true_eq] at first second
        exact equal a b (first.trans second.symm)
    have kept := (List.sublist_mergeSort trans total ordered List.filter_sublist).filter
      (fun entry : BidTraceV2 => decide (entry.trace.value = value))
    rw [List.filter_filter, show (fun entry : BidTraceV2 =>
        (decide (entry.trace.value = value) && decide (entry.trace.value = value)))
          = fun entry => decide (entry.trace.value = value) by simp] at kept
    exact (kept.eq_of_length ((List.mergeSort_perm _ _).filter _).length_eq.symm).symm
  cases order
  · exact stable _ (fun a b c first second => by
      simp only [decide_eq_true_eq] at first second ⊢
      bv_omega) (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      bv_omega) fun a b same => by simp [same]
  · exact stable _ (fun a b c first second => by
      simp only [decide_eq_true_eq] at first second ⊢
      bv_omega) (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      bv_omega) fun a b same => by simp [same]

private theorem lookup_split {α : Type} {xs : List α} {i : Nat} {x : α} :
    xs[i]? = some x ↔
      ∃ left right, xs = left ++ x :: right ∧ i = left.length := by
  constructor
  · intro found
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp found
    refine ⟨xs.take i, xs.drop (i + 1), ?_, (List.length_take_of_le (Nat.le_of_lt hi)).symm⟩
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  · rintro ⟨left, right, rfl, rfl⟩
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

private theorem lookup_filter {α : Type} {xs : List α} {p : α → Bool} {i : Nat} {x : α} :
    (xs.filter p)[i]? = some x ↔
      ∃ left right, xs = left ++ x :: right ∧ p x = true ∧ i = (left.filter p).length := by
  rw [lookup_split]
  constructor
  · rintro ⟨front, back, split, rfl⟩
    obtain ⟨a, b, rfl, rfl, rest⟩ := List.filter_eq_append_iff.mp split
    obtain ⟨skip, tail, rfl, rejects, keep, rfl⟩ := List.filter_eq_cons_iff.mp rest
    refine ⟨a ++ skip, tail, (List.append_assoc ..).symm, keep, ?_⟩
    rw [List.filter_append, List.filter_eq_nil_iff.mpr rejects, List.append_nil]
  · rintro ⟨left, right, rfl, keep, rfl⟩
    exact ⟨left.filter p, right.filter p, by
      rw [List.filter_append, List.filter_cons_of_pos keep], rfl⟩

private theorem ordered_lookup {α : Type} {xs : List α} {R : α → α → Prop}
    (ordered : xs.Pairwise R) (i : Nat) (x : α) (earlier tied : α → Bool)
    (self : tied x = true) (strict : earlier x = false)
    (before : ∀ y, R y x → earlier y = !tied y)
    (after : ∀ y, R x y → earlier y = false) :
    xs[i]? = some x ↔
      ∃ k, (xs.filter tied)[k]? = some x ∧ i = (xs.filter earlier).length + k := by
  have rank (left right : List α) (split : xs = left ++ x :: right) :
      (xs.filter earlier).length + (left.filter tied).length = left.length := by
    rw [split, List.pairwise_append] at ordered
    have front : left.filter earlier = left.filter (fun y => !tied y) :=
      List.filter_congr fun y hy => before y (ordered.2.2 y hy x List.mem_cons_self)
    have back : right.filter earlier = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro y hy
      exact Bool.eq_false_iff.mp (after y ((List.pairwise_cons.mp ordered.2.1).1 y hy))
    rw [split, List.filter_append, List.filter_cons_of_neg (Bool.eq_false_iff.mp strict),
      front, back, List.append_nil, Nat.add_comm, ← List.length_append]
    exact (List.filter_append_perm tied left).length_eq
  constructor
  · intro found
    obtain ⟨left, right, split, rfl⟩ := lookup_split.mp found
    exact ⟨_, lookup_filter.mpr ⟨left, right, split, self, rfl⟩, (rank left right split).symm⟩
  · rintro ⟨k, found, rfl⟩
    obtain ⟨left, right, split, _, rfl⟩ := lookup_filter.mp found
    exact lookup_split.mpr ⟨left, right, split, rank left right split⟩

private theorem stable_filter_rank {α : Type} (xs : List α) (keep : α → Bool)
    (sort : List α → List α) (R : α → α → Prop) (earlier tied : α → α → Bool)
    -- The sort orders its input and preserves its multiset.
    (orders : ∀ ys, (sort ys).Pairwise R ∧ (sort ys).Perm ys)
    -- Ties keep their input order.
    (stable : ∀ ys x, (sort ys).filter (tied x) = ys.filter (tied x))
    -- Every entry ties with itself and is not strictly earlier than itself.
    (self : ∀ x, tied x x = true ∧ earlier x x = false)
    -- Entries ordered before x are either strictly earlier or tied.
    (before : ∀ x y, R y x → earlier x y = !tied x y)
    -- Entries ordered after x are not strictly earlier.
    (after : ∀ x y, R x y → earlier x y = false) :
    -- Filtering commutes with sorting.
    sort (xs.filter keep) = (sort xs).filter keep ∧
    -- Each retained entry lands at the count of earlier entries plus ties to its left.
    ∀ (i : Nat) (x : α), (sort (xs.filter keep))[i]? = some x ↔
      ∃ left right, xs = left ++ x :: right ∧ keep x = true ∧
        i = (xs.filter fun y => earlier x y && keep y).length +
          (left.filter fun y => tied x y && keep y).length := by
  have lookup (ys : List α) (ordered : ys.Pairwise R) (perm : ys.Perm (xs.filter keep))
      (preserved : ∀ x, ys.filter (tied x) = (xs.filter keep).filter (tied x))
      (i : Nat) (x : α) :
      ys[i]? = some x ↔
        ∃ left right, xs = left ++ x :: right ∧ keep x = true ∧
          i = (xs.filter fun y => earlier x y && keep y).length +
            (left.filter fun y => tied x y && keep y).length := by
    rw [ordered_lookup ordered i x (earlier x) (tied x) (self x).1 (self x).2
      (before x) (after x), (perm.filter (earlier x)).length_eq, preserved,
      List.filter_filter, List.filter_filter]
    constructor
    · rintro ⟨k, hit, rfl⟩
      obtain ⟨left, right, split, pass, rfl⟩ := lookup_filter.mp hit
      exact ⟨left, right, split, (Bool.and_eq_true_iff.mp pass).2, rfl⟩
    · rintro ⟨left, right, split, pass, rfl⟩
      exact ⟨_, lookup_filter.mpr
        ⟨left, right, split, Bool.and_eq_true_iff.mpr ⟨(self x).1, pass⟩, rfl⟩, rfl⟩
  have first := lookup _ (orders (xs.filter keep)).1 (orders (xs.filter keep)).2
    (stable (xs.filter keep))
  refine ⟨?_, first⟩
  have commute (ys : List α) (p : α → Bool) :
      (ys.filter keep).filter p = (ys.filter p).filter keep := by
    rw [List.filter_filter, List.filter_filter]
    exact List.filter_congr fun _ _ => Bool.and_comm ..
  have last := lookup _ ((orders xs).1.filter keep) ((orders xs).2.filter keep)
    (fun x => by rw [commute, stable, commute xs])
  exact List.ext_getElem? fun i => Option.ext fun x => (first i x).trans (last i x).symm

private theorem strict_of_le_u256 {a b : U256} (h : a ≤ b) :
    decide (a < b) = !decide (a = b) := by
  by_cases eq : a = b
  · subst b
    simp [BitVec.lt_irrefl]
  · have lt := BitVec.not_le.mp fun rev => eq (BitVec.le_antisymm h rev)
    simp [lt, eq]

private theorem sortBy_filter_and_rank (order : OrderBy) (keep : BidTraceV2 → Bool)
    (entries : List BidTraceV2) :
    -- Filtering commutes with sorting.
    sortBy order (entries.filter keep) = (sortBy order entries).filter keep ∧
    -- Each retained payload lands at the count of earlier values plus ties to its left.
    ∀ (i : Nat) (bid : BidTraceV2),
      (sortBy order (entries.filter keep))[i]? = some bid ↔
        ∃ left right, entries = left ++ bid :: right ∧ keep bid = true ∧
          i = (entries.filter fun y =>
            (if order = .ascending then decide (y.trace.value < bid.trace.value)
             else decide (bid.trace.value < y.trace.value)) && keep y).length +
            (left.filter fun y => decide (y.trace.value = bid.trace.value) &&
              keep y).length := by
  refine stable_filter_rank entries keep (sortBy order)
    (fun a b => if order = .ascending then a.trace.value ≤ b.trace.value
      else b.trace.value ≤ a.trace.value)
    (fun x y => if order = .ascending then decide (y.trace.value < x.trace.value)
      else decide (x.trace.value < y.trace.value))
    (fun x y => decide (y.trace.value = x.trace.value))
    ?_ (fun ys x => sortBy_stable order ys x.trace.value) ?_ ?_ ?_
  · intro ys
    cases order
    · exact sortBy_ascending ys
    · exact sortBy_descending ys
  · intro x
    simp [BitVec.lt_irrefl]
  · intro x y h
    cases order
    · exact strict_of_le_u256 h
    · change decide (x.trace.value < y.trace.value) = !decide (y.trace.value = x.trace.value)
      have le : x.trace.value ≤ y.trace.value := h
      simpa only [eq_comm] using strict_of_le_u256 le
  · intro x y h
    cases order
    · exact decide_eq_false (BitVec.not_lt.mpr (show x.trace.value ≤ y.trace.value from h))
    · exact decide_eq_false (BitVec.not_lt.mpr (show y.trace.value ≤ x.trace.value from h))

/-- Filtering delivered payloads before or after sorting produces the same list. -/
theorem sortBy_filter (order : OrderBy) (keep : BidTraceV2 → Bool) (entries : List BidTraceV2) :
    sortBy order (entries.filter keep) = (sortBy order entries).filter keep :=
  (sortBy_filter_and_rank order keep entries).1

/-- A retained payload lands after all earlier values and all ties to its left. -/
theorem getElem?_sortBy_filter_iff (order : OrderBy) (keep : BidTraceV2 → Bool)
    (entries : List BidTraceV2) (i : Nat) (bid : BidTraceV2) :
    -- The position holds bid exactly when bid is a retained input entry at that rank.
    (sortBy order (entries.filter keep))[i]? = some bid ↔
      ∃ left right, entries = left ++ bid :: right ∧ keep bid = true ∧
        i = (entries.filter fun y =>
          (if order = .ascending then decide (y.trace.value < bid.trace.value)
           else decide (bid.trace.value < y.trace.value)) && keep y).length +
          (left.filter fun y => decide (y.trace.value = bid.trace.value) &&
            keep y).length :=
  (sortBy_filter_and_rank order keep entries).2 i bid

/-! ## The validators that a relay lists -/

instance : LawfulSszType ValidatorsResponseEntry :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

/-- The JSON reader gives back every entry that the writer writes. -/
theorem ValidatorsResponseEntry.ofApiJson_toApiJson {entry : ValidatorsResponseEntry}
    {document : Lean.Json} (wrote : BeaconApi.toApiJson entry = .ok document) :
    BeaconApi.ofApiJson ValidatorsResponseEntry document = .ok entry :=
  BeaconApi.ofApiJson_toApiJson wrote

/-- An entry is in the list of a proposer schedule exactly when it lies in its range of slots.

It must also name the proposer of its slot, with the registration kept for that proposer's key. -/
theorem mem_scheduledEntries {proposerSchedule : Slot → Option ValidatorIndex}
    {keyOf : ValidatorIndex → Option BLSPubkey} {registry : Registry} {first count : Nat}
    {entry : ValidatorsResponseEntry} :
    entry ∈ scheduledEntries proposerSchedule keyOf registry first count ↔
      first ≤ entry.slot.toNat ∧ entry.slot.toNat < first + count ∧
        proposerSchedule entry.slot = some entry.validatorIndex ∧
        ∃ key, keyOf entry.validatorIndex = some key ∧ registry.find? key = some entry.entry := by
  unfold scheduledEntries
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨offset, member, made⟩
    split at made
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at made
      obtain ⟨index, scheduled, key, keyed, signed, found, rfl⟩ := made
      have toNat : UInt64.toNat ⟨⟨first + offset, ‹_›⟩⟩ = first + offset := rfl
      simp only [toNat]
      exact ⟨by omega, by simp at member; omega, scheduled, key, keyed, found⟩
    · cases made
  · rintro ⟨low, high, scheduled, key, keyed, found⟩
    refine ⟨entry.slot.toNat - first, List.mem_range.mpr (by omega), ?_⟩
    have fits : first + (entry.slot.toNat - first) < 2 ^ 64 := by
      have := entry.slot.toNat_lt; omega
    have same : (⟨⟨first + (entry.slot.toNat - first), fits⟩⟩ : Slot) = entry.slot :=
      UInt64.toNat_inj.mp (by change first + (entry.slot.toNat - first) = _; omega)
    simp only [fits, ↓reduceDIte, same, scheduled, keyed, found, Option.bind_eq_bind,
      Option.bind_some]

/-- The slots of the entries of a proposer schedule are distinct. -/
theorem scheduledEntries_slots_nodup (proposerSchedule : Slot → Option ValidatorIndex)
    (keyOf : ValidatorIndex → Option BLSPubkey) (registry : Registry) (first count : Nat) :
    ((scheduledEntries proposerSchedule keyOf registry first count).map (·.slot)).Nodup := by
  unfold scheduledEntries
  rw [List.map_filterMap]
  refine List.Pairwise.filterMap _ ?_ List.nodup_range
  have slotOf : ∀ offset slot, (fun offset => Option.map (·.slot) (if fits :
      first + offset < 2 ^ 64 then do
        let slot : Slot := ⟨⟨first + offset, fits⟩⟩
        let index ← proposerSchedule slot
        let key ← keyOf index
        let entry ← registry.find? key
        some (⟨slot, index, entry⟩ : ValidatorsResponseEntry)
      else none)) offset = some slot → slot.toNat = first + offset := by
    intro offset slot member
    obtain ⟨entry, made, rfl⟩ := Option.map_eq_some_iff.mp member
    split at made
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at made
      obtain ⟨_, _, _, _, _, _, rfl⟩ := made
      rfl
    · cases made
  intro one two apart slot made slot' made' same
  have := slotOf one slot made
  have := slotOf two slot' made'
  subst same
  omega

/-- For any proposer schedule, its entries over an epoch and the next are what a relay serves. -/
theorem scheduledEntries_sound (proposerSchedule : Slot → Option ValidatorIndex)
    (keyOf : ValidatorIndex → Option BLSPubkey) (registry : Registry) (epoch : Epoch) :
    ValidatorsResponse.Sound preset proposerSchedule keyOf registry epoch
      (scheduledEntries proposerSchedule keyOf registry (epoch.toNat * preset.SLOTS_PER_EPOCH.toNat)
        (2 * preset.SLOTS_PER_EPOCH.toNat)) := by
  constructor
  · intro entry member
    obtain ⟨low, high, scheduled, registered⟩ := mem_scheduledEntries.mp member
    exact ⟨⟨low, by rw [Nat.add_mul]; omega⟩, scheduled, registered⟩
  · intro slot index key signed within scheduled keyed found
    have member : (⟨slot, index, signed⟩ : ValidatorsResponseEntry) ∈
        scheduledEntries proposerSchedule keyOf registry
          (epoch.toNat * preset.SLOTS_PER_EPOCH.toNat)
          (2 * preset.SLOTS_PER_EPOCH.toNat) :=
      mem_scheduledEntries.mpr ⟨within.1, by have := within.2; rw [Nat.add_mul] at this; omega,
        scheduled, key, keyed, found⟩
    have counted := (scheduledEntries_slots_nodup proposerSchedule keyOf registry _ _).count_of_mem
      (List.mem_map_of_mem (f := (·.slot)) member)
    rw [List.count, List.countP_map] at counted
    refine Eq.trans (List.countP_congr fun x _ => ?_) counted
    simp

/-- From Fulu, the list that a relay builds from its state is what it serves, by the lookahead. -/
theorem validatorsResponse_sound (state : BeaconState preset fork) (fulu : .fusaka ≤ fork)
    (registry : Registry) :
    ValidatorsResponse.Sound preset (lookaheadSchedule state fulu) (validatorPubkey? state)
      registry (getCurrentEpoch state) (validatorsResponse state fulu registry) :=
  scheduledEntries_sound _ _ _ _

/-! ## The lookahead of proposers through the slots -/

section Lookahead

variable {state : BeaconState preset fork}

/-- From Fulu, an entry of the list lies in the lookahead of the state, at its slot. -/
private theorem lookahead_of_mem {fulu : .fusaka ≤ fork} {registry : Registry}
    {entry : ValidatorsResponseEntry} (listed : entry ∈ validatorsResponse state fulu registry) :
    preset.SLOTS_PER_EPOCH ≠ 0 ∧ currentEpochStart state ≤ entry.slot.toNat ∧
      (state.proposerLookahead fulu)[entry.slot.toNat - currentEpochStart state]? =
        some entry.validatorIndex := by
  obtain ⟨low, high, scheduled, -⟩ := mem_scheduledEntries.mp listed
  refine ⟨fun zero => ?_, low, ?_⟩
  · simp only [zero, UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero] at high
    omega
  · unfold lookaheadSchedule at scheduled
    simp only [low, high, and_self, ↓reduceIte] at scheduled
    exact scheduled

end Lookahead

/-- From Fulu, each entry after the slot of the state names the proposer of its slot.

The proposer is that of the state that the slots of the transition reach, when they succeed. -/
theorem validatorsResponse_proposer {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {fulu : .fusaka ≤ fork} {registry : Registry}
    {entry : ValidatorsResponseEntry} (listed : entry ∈ validatorsResponse state fulu registry)
    (advanced : processSlots config checks state entry.slot = .ok after) :
    getBeaconProposerIndex after = .ok entry.validatorIndex := by
  obtain ⟨nonzero, low, found⟩ := lookahead_of_mem listed
  obtain ⟨-, reached⟩ := processSlots_slot advanced
  have shifted : ProposerLookaheadShifted ⟨fork, state⟩ ⟨fork, after⟩ := by
    obtain ⟨_, run⟩ := processSlots_ok_iff.mp advanced
    exact proposerLookaheadShifted_advanceSlots _ run
  have inside : entry.slot.toNat - currentEpochStart state <
      (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat := by
    obtain ⟨bound, -⟩ := Vector.getElem?_eq_some_iff.mp found
    exact bound
  have kept := shifted.2 fulu fulu entry.slot.toNat
    (by
      dsimp only
      rw [currentEpochStart, getCurrentEpoch_toNat, reached]
      exact Nat.div_mul_le_self _ _)
    (by dsimp only; omega)
  dsimp only at kept
  apply getBeaconProposerIndex_of_proposerLookahead fulu nonzero
  rw [reached, kept]
  exact found

/-- From Fulu, an entry for the slot of the state names the proposer of the state. -/
theorem validatorsResponse_proposer_self {state : BeaconState preset fork}
    {fulu : .fusaka ≤ fork} {registry : Registry} {entry : ValidatorsResponseEntry}
    (listed : entry ∈ validatorsResponse state fulu registry) (current : entry.slot = state.slot) :
    getBeaconProposerIndex state = .ok entry.validatorIndex := by
  obtain ⟨nonzero, -, found⟩ := lookahead_of_mem listed
  rw [current] at found
  exact getBeaconProposerIndex_of_proposerLookahead fulu nonzero found

/-! ## The registration of a key -/

/-- A request without a key gets 400. -/
theorem getValidatorRegistration_none (registry : Registry) :
    (getValidatorRegistration registry none).status = some 400 := rfl

/-- After the relay keeps a registration, a request for its key gets 200 with that registration.

This is how a validator checks that its own registration succeeded, as the source says. -/
theorem getValidatorRegistration_insert (registry : Registry)
    (signed : SignedValidatorRegistrationV1) {text : String}
    (spells : Serialization.Ssz.parseHexBytes 48 text = some signed.message.pubkey.bytes) :
    getValidatorRegistration (registry.insert signed) (some text) = .found signed := by
  -- The key that the text spells is the key of the registration.
  have kept : (registry.insert signed).find? ⟨signed.message.pubkey.bytes⟩ = some signed :=
    Registry.find?_insert_self registry signed
  simp [getValidatorRegistration, spells, kept]

/-- A request with the hex text of the key of a kept registration gets 200 with it. -/
theorem getValidatorRegistration_insert_toHex (registry : Registry)
    (signed : SignedValidatorRegistrationV1) :
    getValidatorRegistration (registry.insert signed)
        (some (Serialization.Ssz.toHex ⟨signed.message.pubkey.bytes.toArray⟩)) = .found signed :=
  getValidatorRegistration_insert registry signed (Serialization.Ssz.parseHexBytes_toHex _)

/-- After a registration passes and is kept, a request for its key gets 200 with it. -/
theorem getValidatorRegistration_insert_monotone {preset : Preset} {fork : Fork} {config : Config}
    -- Signature checks, a state, the relay registry, a new and a held registration, a time, a text.
    {checks : SignatureChecks} {state : BeaconState preset fork} {registry : Registry}
    {signed previous : SignedValidatorRegistrationV1} {now : UInt64} {text : String}
    -- The relay accepts the registration `signed` at time `now`.
    (kept : processRegistration config checks state registry signed now = .ok ())
    -- Before, the relay held the registration `previous` for the same key.
    (before : registry.find? signed.message.pubkey = some previous)
    -- The text reads as the 48 bytes of the key of `signed`.
    (spells : Serialization.Ssz.parseHexBytes 48 text = some signed.message.pubkey.bytes) :
    -- Once the relay keeps `signed`, a request with the text gets 200 with `signed`.
    getValidatorRegistration (registry.insert signed) (some text) = .found signed ∧
      -- The timestamp of `signed` is at least that of `previous`.
      previous.message.timestamp ≤ signed.message.timestamp :=
  ⟨getValidatorRegistration_insert registry signed spells,
    (processRegistration_monotone kept before).2⟩

/-- A key that does not read as 48 bytes of hex gets 400. -/
theorem getValidatorRegistration_malformed {registry : Registry} {text : String}
    (unread : Serialization.Ssz.parseHexBytes 48 text = none) :
    getValidatorRegistration registry (some text) =
      .badRequest { code := 400, message := "invalid pubkey argument", stacktraces := none } := by
  simp [getValidatorRegistration, unread]

/-- A key that the relay does not hold gets no status, since the source gives none. -/
theorem getValidatorRegistration_notHeld {registry : Registry} {text : String}
    {pubkey : BLSPubkey} (spells : Serialization.Ssz.parseHexBytes 48 text = some pubkey.bytes)
    (absent : registry.find? pubkey = none) :
    getValidatorRegistration registry (some text) = .notHeld ∧
      (getValidatorRegistration registry (some text)).status = none := by
  -- The key that the text spells is the key that the relay does not hold.
  have absent : registry.find? ⟨pubkey.bytes⟩ = none := absent
  simp [getValidatorRegistration, spells, absent, RegistrationAnswer.status]

/-! ## Block scoring -/

/-- A bid value passes exactly when the balance difference is it plus the excluded withdrawals.

All three are in Wei. -/
theorem verifyBidValue_iff {payload : ExecutionPayload preset fork} {deneb : .dencun ≤ fork}
    {feeRecipient : ExecutionAddress} {bidValue balanceDifference : U256} :
    verifyBidValue payload deneb feeRecipient bidValue balanceDifference = true ↔
      balanceDifference.toNat =
        bidValue.toNat + excludedWithdrawals payload deneb feeRecipient := by
  simp only [verifyBidValue, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

/-- With no Wei withdrawn to the fee recipient, a bid value passes exactly when it is the change. -/
theorem verifyBidValue_of_excluded_eq_zero {payload : ExecutionPayload preset fork}
    {deneb : .dencun ≤ fork} {feeRecipient : ExecutionAddress} {bidValue balanceDifference : U256}
    (zero : excludedWithdrawals payload deneb feeRecipient = 0) :
    verifyBidValue payload deneb feeRecipient bidValue balanceDifference = true ↔
      balanceDifference = bidValue := by
  rw [verifyBidValue_iff, zero, Nat.add_zero, BitVec.toNat_inj]

end RelayApi

/-- The served bid always computes, since before Gloas the preset bounds the counts. -/
theorem SubmitBlockRequest.bid_total (request : SubmitBlockRequest preset fork)
    (range : HasBuilderApi fork) (pubkey : BLSPubkey) :
    ∃ bid, request.bid range pubkey = .ok bid :=
  getBid_total _ (fun gloas => absurd gloas (not_switch_of_lt range.2))
    (fun gloas => absurd gloas (not_switch_of_lt range.2)) _ _ _ _

/-- The served bid holds the header of the payload of the submission. -/
theorem SubmitBlockRequest.bid_header (request : SubmitBlockRequest preset fork)
    (range : HasBuilderApi fork) (pubkey : BLSPubkey) :
    BuilderBid.header <$> request.bid range pubkey = request.executionPayload.header :=
  getBid_header _ _ _ _ _

/-- The served bid holds the value of the bid trace and the key it is served under. -/
theorem SubmitBlockRequest.bid_value_pubkey (request : SubmitBlockRequest preset fork)
    (range : HasBuilderApi fork) (pubkey : BLSPubkey) :
    (fun bid => (bid.value, bid.pubkey)) <$> request.bid range pubkey =
      .ok (request.message.value, pubkey) := by
  obtain ⟨header, made⟩ := ExecutionPayload.header_total request.executionPayload
    (fun gloas => absurd gloas (not_switch_of_lt range.2))
    (fun gloas => absurd gloas (not_switch_of_lt range.2))
  simp [SubmitBlockRequest.bid, getBid, made, bind, Except.bind, pure, Except.pure, Functor.map,
    Except.map]

/-- From Deneb, the served bid holds the commitments of the blobs bundle of the submission. -/
theorem SubmitBlockRequest.bid_commitments (request : SubmitBlockRequest preset fork)
    (range : HasBuilderApi fork) (pubkey : BLSPubkey) (deneb : .dencun ≤ fork) :
    (fun bid => bid.blobKzgCommitments deneb) <$> request.bid range pubkey =
      .ok (.ofSszList (request.blobsBundle ⟨deneb, range.2⟩).commitments) := by
  obtain ⟨header, made⟩ := ExecutionPayload.header_total request.executionPayload
    (fun gloas => absurd gloas (not_switch_of_lt range.2))
    (fun gloas => absurd gloas (not_switch_of_lt range.2))
  simp [SubmitBlockRequest.bid, getBid, made, bind, Except.bind, pure, Except.pure, Functor.map,
    Except.map]

/-- From Electra, the served bid holds the requests of the submission. -/
theorem SubmitBlockRequest.bid_requests (request : SubmitBlockRequest preset fork)
    (range : HasBuilderApi fork) (pubkey : BLSPubkey) (electra : .pectra ≤ fork) :
    (fun bid => bid.executionRequests electra) <$> request.bid range pubkey =
      .ok (request.executionRequests ⟨electra, range.2⟩) := by
  obtain ⟨header, made⟩ := ExecutionPayload.header_total request.executionPayload
    (fun gloas => absurd gloas (not_switch_of_lt range.2))
    (fun gloas => absurd gloas (not_switch_of_lt range.2))
  simp [SubmitBlockRequest.bid, getBid, made, bind, Except.bind, pure, Except.pure, Functor.map,
    Except.map]

/-- A blinded body that carries the header of the served bid unblinds with the payload.

The unblinded body holds the payload of the submission. -/
theorem SubmitBlockRequest.bid_unblind {request : SubmitBlockRequest preset fork}
    {range : HasBuilderApi fork} {pubkey : BLSPubkey} {bid : BuilderBid preset fork}
    (served : request.bid range pubkey = .ok bid) {body : BlindedBeaconBlockBody preset fork}
    (carries : body.executionPayloadHeader range = bid.header) :
    ∃ full, body.unblind range request.executionPayload = .ok full ∧
      full.executionPayload range = request.executionPayload := by
  have computed : request.executionPayload.header = .ok bid.header := by
    rw [← SubmitBlockRequest.bid_header request range pubkey, served]
    rfl
  simp only [BlindedBeaconBlockBody.unblind, computed, carries, ↓reduceIte]
  exact ⟨_, rfl, rfl⟩

/-- From Bellatrix to Capella, the block scoring rule sets no condition on a submission. -/
theorem SubmitBlockRequest.servable_of_lt_deneb (request : SubmitBlockRequest preset fork)
    (range : HasBuilderApi fork) (registration : ValidatorRegistrationV1)
    (balanceDifference : U256) (before : fork < .dencun) :
    request.servable range registration balanceDifference = true := by
  have notDeneb : ¬.dencun ≤ fork := Nat.not_le_of_lt before
  simp [SubmitBlockRequest.servable, notDeneb]

/-- From Deneb to Fulu, a submission is servable exactly when its bid value passes the check.

The change of the registered fee recipient is then the value plus the withdrawals to it, in Wei. -/
theorem SubmitBlockRequest.servable_iff {request : SubmitBlockRequest preset fork}
    {range : HasBuilderApi fork} {registration : ValidatorRegistrationV1}
    {balanceDifference : U256} (deneb : .dencun ≤ fork) :
    request.servable range registration balanceDifference = true ↔
      balanceDifference.toNat = request.message.value.toNat +
        RelayApi.excludedWithdrawals request.executionPayload deneb registration.feeRecipient := by
  simp only [SubmitBlockRequest.servable, deneb, ↓reduceDIte, RelayApi.verifyBidValue_iff]

/-- The block scoring rule does not read the fee recipient that the builder writes in its trace.

A submission whose trace names another address is servable exactly when the submission is. -/
theorem SubmitBlockRequest.servable_proposerFeeRecipient (request : SubmitBlockRequest preset fork)
    (range : HasBuilderApi fork) (registration : ValidatorRegistrationV1)
    (balanceDifference : U256) (address : ExecutionAddress) :
    { request with message.proposerFeeRecipient := address }.servable range
        registration balanceDifference =
      request.servable range registration balanceDifference := by
  rfl

/-- The block scoring rule does not read the fee recipient of the payload either.

That address may be the builder's own, when it pays the proposer with a transaction. -/
theorem SubmitBlockRequest.servable_payloadFeeRecipient (request : SubmitBlockRequest preset fork)
    (range : HasBuilderApi fork) (registration : ValidatorRegistrationV1)
    (balanceDifference : U256) (address : ExecutionAddress) :
    { request with executionPayload.feeRecipient := address }.servable range
        registration balanceDifference =
      request.servable range registration balanceDifference := by
  rfl

end EthLib.Consensus
