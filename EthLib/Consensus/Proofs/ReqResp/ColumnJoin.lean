module

public import EthLib.Consensus.Proofs.ReqResp.Validity
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Sort
import Mathlib.Data.List.SplitBy

/-!
# Proofs: joining by-range data column replies

Independently validated column replies covering a single range combine into at most one valid reply.

A combined reply exists exactly when the sub-replies agree on one chosen column and fit the limit.

The limit is the [EIP-7594] by-range response cap.

[EIP-7594]: https://eips.ethereum.org/EIPS/eip-7594
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.Validity

open EthLib.Consensus

private abbrev SlotRoot := Slot × Root

/-- The ordered slot and block-root pairs carried by one column of a reply. -/
private def columnKeys (index : UInt64) (sidecars : List ResponseSidecar) : List SlotRoot :=
  (sidecars.filter (fun s => s.index == index)).map (fun s => (s.slot, s.blockRoot))

/-- The deduplicated column indices of a request, sorted in ascending order. -/
private def sortedColumns {preset : Preset}
    (request : DataColumnSidecarsByRangeRequest preset) : List UInt64 :=
  request.columns.data.toList.dedup.mergeSort (fun i j => decide (i ≤ j))

/-- The row of sidecars for one slot and block root across all requested columns. -/
private def columnRow {preset : Preset}
    (request : DataColumnSidecarsByRangeRequest preset) (key : SlotRoot) : List ResponseSidecar :=
  (sortedColumns request).map (fun index => { slot := key.1, blockRoot := key.2, index })

/-- The canonical row-major response built from a request and a list of slot-root pairs. -/
def joinColumnSidecars {preset : Preset}
    (request : DataColumnSidecarsByRangeRequest preset) (keys : List (Slot × Root)) :
    List ResponseSidecar :=
  let cols := request.columns.data.toList.dedup.mergeSort (fun i j => decide (i ≤ j))
  (keys.map fun key =>
    cols.map fun index => { slot := key.1, blockRoot := key.2, index }).flatten

/-- A combined response is valid for the full request and restricts to each sub-reply. -/
def IsColumnJoinResponse (preset : Preset) (config : Config)
    (request : DataColumnSidecarsByRangeRequest preset)
    {J : Type} (sub : J → DataColumnSidecarsByRangeRequest preset)
    (data : J → List ResponseSidecar) (joined : List ResponseSidecar) : Prop :=
  isValidDataColumnSidecarsByRangeResponse preset config request joined = true ∧
    ∀ j, joined.filter (fun s => (sub j).columns.data.contains s.index) = data j

section Helpers

variable {preset : Preset} {config : Config}
  {request subReq : DataColumnSidecarsByRangeRequest preset}
  {xs ys : List ResponseSidecar}

private def stamp (s : ResponseSidecar) : SlotRoot := (s.slot, s.blockRoot)

private def restrictColumns (req : DataColumnSidecarsByRangeRequest preset)
    (sidecars : List ResponseSidecar) : List ResponseSidecar :=
  sidecars.filter (fun s => req.columns.data.contains s.index)

private def inReply (sidecars : List ResponseSidecar) (key : SlotRoot) : Prop :=
  ∃ s ∈ sidecars, stamp s = key

private def ValidReply (cfg : Config) (req : DataColumnSidecarsByRangeRequest preset)
    (sidecars : List ResponseSidecar) : Prop :=
  isValidDataColumnSidecarsByRangeResponse preset cfg req sidecars = true

/-- Two lists strictly ordered by an asymmetric relation with the same members are equal. -/
private theorem eq_of_pairwise_asymm {α : Type} {R : α → α → Prop} {l m : List α}
    (asymm : ∀ a b, R a b → ¬ R b a) (hl : l.Pairwise R) (hm : m.Pairwise R)
    (mem : ∀ a, a ∈ l ↔ a ∈ m) : l = m := by
  have nodup {zs : List α} (ord : zs.Pairwise R) : zs.Nodup := by
    refine ord.imp fun {a b} hab eq => ?_
    subst b
    exact asymm a a hab hab
  exact List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂ => (asymm a b h₁ h₂).elim)
    hl hm ((List.perm_ext_iff_of_nodup (nodup hl) (nodup hm)).mpr mem)

/-- The slot-root sequence of one column of a valid reply is strictly ordered by slot. -/
private theorem columnKeys_pairwise (valid : ValidReply config request xs) (index : UInt64) :
    (columnKeys index xs).Pairwise (fun u v => u.1 < v.1) := by
  apply List.pairwise_map.mpr
  refine (List.Pairwise.filter (fun s => s.index == index)
    (pairwise_of_isValidDataColumnSidecarsByRangeResponse valid)).imp_of_mem ?_
  intro a b ha hb before
  rcases before with lt | ⟨_, _, lt⟩
  · exact lt
  have ai := beq_iff_eq.mp (List.mem_filter.mp ha).2
  have bi := beq_iff_eq.mp (List.mem_filter.mp hb).2
  exact (UInt64.ne_of_lt lt (ai.trans bi.symm)).elim

/-- A key appears in a requested column of a valid reply iff it appears in the reply. -/
private theorem mem_columnKeys (valid : ValidReply config request xs) {index : UInt64}
    (requested : index ∈ request.columns.data) (key : SlotRoot) :
    key ∈ columnKeys index xs ↔ inReply xs key := by
  constructor
  · intro mem
    obtain ⟨s, hs, eq⟩ := List.mem_map.mp mem
    exact ⟨s, (List.mem_filter.mp hs).1, eq⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨t, ht, hsSlot, hsRoot, hsIdx⟩ :=
      exists_column_of_isValidDataColumnSidecarsByRangeResponse valid hs requested
    exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, beq_iff_eq.mpr hsIdx⟩,
      Prod.ext hsSlot hsRoot⟩

/-- Any two requested columns of a valid reply carry the same ordered slot-root list. -/
private theorem columnKeys_eq (valid : ValidReply config request xs) {i j : UInt64}
    (hi : i ∈ request.columns.data) (hj : j ∈ request.columns.data) :
    columnKeys i xs = columnKeys j xs := by
  apply eq_of_pairwise_asymm (fun _ _ h => UInt64.lt_asymm h)
    (columnKeys_pairwise valid i) (columnKeys_pairwise valid j)
  intro key
  rw [mem_columnKeys valid hi, mem_columnKeys valid hj]

/-- Membership in a valid reply is determined by its slot-root pair and column index. -/
private theorem mem_of_valid (valid : ValidReply config request xs) {index : UInt64}
    (requested : index ∈ request.columns.data) (s : ResponseSidecar) :
    s ∈ xs ↔ stamp s ∈ columnKeys index xs ∧ s.index ∈ request.columns.data := by
  rw [mem_columnKeys valid requested]
  constructor
  · intro hs
    exact ⟨⟨s, hs, rfl⟩,
      ((isValidDataColumnSidecarsByRangeResponse_iff _ _ _ _).mp valid).2.2.1 s hs |>.2.2⟩
  · rintro ⟨⟨a, ha, eq⟩, hc⟩
    obtain ⟨t, ht, ts, tr, ti⟩ :=
      exists_column_of_isValidDataColumnSidecarsByRangeResponse valid ha hc
    have same : t = s := by
      have ts' := ts.trans (congrArg Prod.fst eq)
      have tr' := tr.trans (congrArg Prod.snd eq)
      cases t; cases s
      rw [ResponseSidecar.mk.injEq]
      exact ⟨ts', tr', ti⟩
    exact same ▸ ht

/-- Sorted columns are a permutation of the deduplicated requested columns. -/
private theorem sortedColumns_perm (req : DataColumnSidecarsByRangeRequest preset) :
    (sortedColumns req).Perm req.columns.data.toList.dedup :=
  List.mergeSort_perm _ _

/-- Membership in the sorted column list matches membership in the request. -/
private theorem mem_sortedColumns {index : UInt64} :
    index ∈ sortedColumns request ↔ index ∈ request.columns.data := by
  rw [(sortedColumns_perm request).mem_iff, List.mem_dedup, Array.mem_toList_iff]

/-- The sorted column list is strictly ascending. -/
private theorem sortedColumns_pairwise (req : DataColumnSidecarsByRangeRequest preset) :
    (sortedColumns req).Pairwise (fun a b => a < b) := by
  have weak : (sortedColumns req).Pairwise (fun a b => a ≤ b) := by
    unfold sortedColumns
    exact (List.pairwise_mergeSort (le := fun i j : UInt64 => decide (i ≤ j))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => UInt64.le_trans)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact UInt64.le_total) _).imp
        (fun h => of_decide_eq_true h)
  have nd : (sortedColumns req).Nodup :=
    (sortedColumns_perm req).nodup_iff.mpr (List.nodup_dedup _)
  exact (weak.and nd).imp fun h => UInt64.lt_of_le_of_ne h.1 h.2

/-- Membership in one canonical row matches its slot-root key and column request. -/
private theorem mem_columnRow {s : ResponseSidecar} {key : SlotRoot} :
    s ∈ columnRow request key ↔ stamp s = key ∧ s.index ∈ request.columns.data := by
  constructor
  · intro mem
    obtain ⟨index, hi, rfl⟩ := List.mem_map.mp mem
    exact ⟨rfl, mem_sortedColumns.mp hi⟩
  · rintro ⟨rfl, hi⟩
    exact List.mem_map.mpr ⟨_, mem_sortedColumns.mpr hi, rfl⟩

/-- Membership in the canonical join matches the key list and requested columns. -/
private theorem mem_joinColumnSidecars {s : ResponseSidecar} {keys : List SlotRoot} :
    s ∈ joinColumnSidecars request keys ↔
      stamp s ∈ keys ∧ s.index ∈ request.columns.data := by
  simp only [joinColumnSidecars, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨key, hk, rfl⟩, hs⟩
    obtain ⟨rfl, hi⟩ := mem_columnRow.mp hs
    exact ⟨hk, hi⟩
  · rintro ⟨hk, hi⟩
    exact ⟨_, ⟨_, hk, rfl⟩, mem_columnRow.mpr ⟨rfl, hi⟩⟩

/-- The canonical join is strictly ordered by sidecar order whenever its keys are slot-ordered. -/
private theorem joinColumnSidecars_pairwise (req : DataColumnSidecarsByRangeRequest preset)
    {keys : List SlotRoot} (sorted : keys.Pairwise (fun u v => u.1 < v.1)) :
    (joinColumnSidecars req keys).Pairwise ResponseSidecar.Before := by
  apply List.pairwise_flatten.mpr
  constructor
  · intro row hrow
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp hrow
    apply List.pairwise_map.mpr
    exact (sortedColumns_pairwise req).imp fun h => Or.inr ⟨rfl, rfl, h⟩
  · apply List.pairwise_map.mpr
    apply sorted.imp
    intro k l kl x hx y hy
    have lt : (stamp x).1 < (stamp y).1 := by
      rw [(mem_columnRow.mp hx).1, (mem_columnRow.mp hy).1]
      exact kl
    exact Or.inl lt

/-- Two sidecar lists in strict sidecar order with the same members are equal. -/
private theorem eq_of_pairwise_before
    (hx : xs.Pairwise ResponseSidecar.Before) (hy : ys.Pairwise ResponseSidecar.Before)
    (mem : ∀ s, s ∈ xs ↔ s ∈ ys) : xs = ys := by
  refine eq_of_pairwise_asymm ?_ hx hy mem
  rintro a b (lt | ⟨eqSlot, _, lt⟩) (gt | ⟨eqSlot', _, gt⟩)
  · exact UInt64.lt_asymm lt gt
  · exact UInt64.ne_of_lt lt eqSlot'.symm
  · exact UInt64.ne_of_lt gt eqSlot.symm
  · exact UInt64.lt_asymm lt gt

/-- Any valid reply equals the canonical join of its own marker column. -/
private theorem joinColumnSidecars_eq_self (valid : ValidReply config request xs) {index : UInt64}
    (requested : index ∈ request.columns.data) :
    joinColumnSidecars request (columnKeys index xs) = xs := by
  refine eq_of_pairwise_before
    (joinColumnSidecars_pairwise request (columnKeys_pairwise valid index))
    (pairwise_of_isValidDataColumnSidecarsByRangeResponse valid) fun s => ?_
  rw [mem_joinColumnSidecars, mem_of_valid valid requested]

/-- Grouping the canonical join by slot recovers its exact row list. -/
private theorem groupBySlot_joinColumnSidecars {keys : List SlotRoot}
    (sorted : keys.Pairwise (fun u v => u.1 < v.1)) {index : UInt64}
    (requested : index ∈ request.columns.data) :
    ResponseSidecar.groupBySlot (joinColumnSidecars request keys) =
      keys.map (columnRow request) := by
  unfold ResponseSidecar.groupBySlot joinColumnSidecars
  rw [List.splitBy_eq_iff]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro emptyMem
    obtain ⟨key, _, empty⟩ := List.mem_map.mp emptyMem
    have mem : { slot := key.1, blockRoot := key.2, index } ∈ columnRow request key :=
      mem_columnRow.mpr ⟨rfl, requested⟩
    rw [empty] at mem
    exact List.not_mem_nil mem
  · intro row hrow
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp hrow
    have allSlot : ∀ s ∈ columnRow request key, s.slot = key.1 := fun s hs =>
      congrArg Prod.fst (mem_columnRow.mp hs).1
    exact List.isChain_iff_getElem.mpr fun i hi => by
      have h1 := allSlot (columnRow request key)[i] (List.getElem_mem (by omega))
      have h2 := allSlot (columnRow request key)[i + 1] (List.getElem_mem hi)
      exact beq_iff_eq.mpr (h1.trans h2.symm)
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    have neRow (key : SlotRoot) : columnRow request key ≠ [] := fun empty => by
      have mem : { slot := key.1, blockRoot := key.2, index } ∈ columnRow request key :=
        mem_columnRow.mpr ⟨rfl, requested⟩
      rw [empty] at mem
      exact List.not_mem_nil mem
    refine ⟨neRow keys[i], neRow keys[i + 1], ?_⟩
    have h1 : ((columnRow request keys[i]).getLast (neRow keys[i])).slot = keys[i].1 :=
      congrArg Prod.fst (mem_columnRow.mp (List.getLast_mem (neRow keys[i]))).1
    have h2 : ((columnRow request keys[i + 1]).head (neRow keys[i + 1])).slot = keys[i + 1].1 :=
      congrArg Prod.fst (mem_columnRow.mp (List.head_mem (neRow keys[i + 1]))).1
    have lt : keys[i].1 < keys[i + 1].1 :=
      List.pairwise_iff_getElem.mp sorted i (i + 1) (by omega) hi (by omega)
    rw [h1, h2]
    exact beq_false_of_ne (UInt64.ne_of_lt lt)

/-- The canonical join has length equal to keys times distinct requested columns. -/
private theorem length_joinColumnSidecars (req : DataColumnSidecarsByRangeRequest preset)
    (keys : List SlotRoot) :
    (joinColumnSidecars req keys).length = keys.length * req.columns.data.toList.dedup.length := by
  induction keys with
  | nil => simp [joinColumnSidecars]
  | cons key rest ih =>
    change (columnRow req key ++ joinColumnSidecars req rest).length = _
    rw [List.length_append, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
    simp only [columnRow, List.length_map, (sortedColumns_perm req).length_eq]

/-- A slot-root key lies inside the requested slot range. -/
private def InSlotRange (req : DataColumnSidecarsByRangeRequest preset) (key : SlotRoot) : Prop :=
  req.startSlot.toNat ≤ key.1.toNat ∧ key.1.toNat < req.startSlot.toNat + req.count.toNat

/-- Strictly increasing slot keys in an interval have length at most the interval width. -/
private theorem length_le_of_slot_bounds {keys : List SlotRoot}
    (sorted : keys.Pairwise (fun u v => u.1 < v.1))
    (loBound hiBound : Nat) (lo : ∀ k ∈ keys, loBound ≤ k.1.toNat)
    (hi : ∀ k ∈ keys, k.1.toNat < hiBound) :
    keys.length ≤ hiBound - loBound := by
  induction keys generalizing loBound with
  | nil => simp
  | cons key rest ih =>
    have hk := lo key List.mem_cons_self
    have hb := hi key List.mem_cons_self
    obtain ⟨lt, restSorted⟩ := List.pairwise_cons.mp sorted
    have nextLo : ∀ l ∈ rest, key.1.toNat + 1 ≤ l.1.toNat := fun l hl => lt l hl
    have later := ih restSorted (key.1.toNat + 1) nextLo
      (fun l hl => hi l (List.mem_cons_of_mem key hl))
    rw [List.length_cons]
    omega

/-- The product of row count and distinct requested columns fits the configured response cap. -/
private def FitsResponseCap (cfg : Config) (req : DataColumnSidecarsByRangeRequest preset)
    (keys : List SlotRoot) : Prop :=
  keys.length * req.columns.data.toList.dedup.length ≤
    cfg.MAX_REQUEST_BLOCKS_DENEB.toNat * preset.NUMBER_OF_COLUMNS.toNat

/-- The canonical join validates whenever its keys are ordered, in range, bounded, and fit. -/
private theorem valid_joinColumnSidecars {keys : List SlotRoot}
    (sorted : keys.Pairwise (fun u v => u.1 < v.1))
    {index : UInt64} (requested : index ∈ request.columns.data)
    (inRange : ∀ k ∈ keys, InSlotRange request k)
    (bounded : ∀ k ∈ keys, ∀ c ∈ request.columns.data, c < preset.NUMBER_OF_COLUMNS)
    (fits : FitsResponseCap config request keys) :
    ValidReply config request (joinColumnSidecars request keys) := by
  apply (isValidDataColumnSidecarsByRangeResponse_iff _ _ _ _).mpr
  refine ⟨?_, by rw [length_joinColumnSidecars]; exact fits, ?_, ?_, ?_⟩
  · rw [length_joinColumnSidecars]
    have le := length_le_of_slot_bounds sorted request.startSlot.toNat
      (request.startSlot.toNat + request.count.toNat)
      (fun k hk => (inRange k hk).1) (fun k hk => (inRange k hk).2)
    rw [Nat.add_sub_cancel_left] at le
    apply Nat.mul_le_mul le
    apply Nat.le_trans (List.dedup_sublist _).length_le
    simpa only [Array.length_toList] using request.columns.bound
  · intro s hs
    obtain ⟨hk, hc⟩ := mem_joinColumnSidecars.mp hs
    exact ⟨inRange _ hk, bounded _ hk s.index hc, hc⟩
  · intro j hj
    have ord := List.pairwise_iff_getElem.mp (joinColumnSidecars_pairwise request sorted) j (j + 1)
      (by omega) hj (by omega)
    rcases ord with lt | ⟨eqSlot, eqRoot, lt⟩
    · exact Or.inr lt
    · exact Or.inl ⟨eqSlot, eqRoot.symm, lt⟩
  · rw [groupBySlot_joinColumnSidecars sorted requested]
    intro row hrow c hc
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp hrow
    exact ⟨{ slot := key.1, blockRoot := key.2, index := c }, mem_columnRow.mpr ⟨rfl, hc⟩, rfl⟩

/-- A sub-request shares the slot range of the full request and requests a subset of its columns. -/
private def SubRequest (sub req : DataColumnSidecarsByRangeRequest preset) : Prop :=
  sub.startSlot = req.startSlot ∧ sub.count = req.count ∧
    ∀ c ∈ sub.columns.data, c ∈ req.columns.data

private theorem mem_restrictColumns {s : ResponseSidecar} :
    s ∈ restrictColumns subReq xs ↔ s ∈ xs ∧ s.index ∈ subReq.columns.data := by
  rw [restrictColumns, List.mem_filter, Array.contains_iff_mem]

private theorem columnKeys_restrictColumns {index : UInt64}
    (requested : index ∈ subReq.columns.data) :
    columnKeys index (restrictColumns subReq xs) = columnKeys index xs := by
  unfold columnKeys restrictColumns
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro s _
  by_cases eq : s.index = index
  · simp [eq, requested]
  · simp [eq]

private theorem inSlotRange_iff (sub : SubRequest subReq request) {key : SlotRoot} :
    InSlotRange subReq key ↔ InSlotRange request key := by
  simp only [InSlotRange, sub.1, sub.2.1]

private theorem key_supported (valid : ValidReply config request xs) {index : UInt64}
    (requested : index ∈ request.columns.data) {key : SlotRoot}
    (mem : key ∈ columnKeys index xs) :
    InSlotRange request key ∧ ∀ c ∈ request.columns.data, c < preset.NUMBER_OF_COLUMNS := by
  obtain ⟨s, hs, rfl⟩ := (mem_columnKeys valid requested key).mp mem
  have ok := ((isValidDataColumnSidecarsByRangeResponse_iff _ _ _ _).mp valid).2.2.1
  refine ⟨(ok s hs).1, ?_⟩
  intro c hc
  obtain ⟨t, ht, _, _, eq⟩ :=
    exists_column_of_isValidDataColumnSidecarsByRangeResponse valid hs hc
  rw [← eq]
  exact (ok t ht).2.1

private theorem restrictColumns_eq_join (valid : ValidReply config request xs) {index : UInt64}
    (requested : index ∈ request.columns.data) (sub : SubRequest subReq request) :
    restrictColumns subReq xs = joinColumnSidecars subReq (columnKeys index xs) := by
  refine eq_of_pairwise_before (List.Pairwise.filter _
    (pairwise_of_isValidDataColumnSidecarsByRangeResponse valid))
    (joinColumnSidecars_pairwise subReq (columnKeys_pairwise valid index)) ?_
  intro s
  rw [mem_restrictColumns, mem_joinColumnSidecars, mem_of_valid valid requested]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, sub.2.2 _ h.2⟩, h.2⟩⟩

private theorem valid_restrictColumns (valid : ValidReply config request xs) {index : UInt64}
    (requested : index ∈ subReq.columns.data) (sub : SubRequest subReq request) :
    ValidReply config subReq (restrictColumns subReq xs) := by
  have inFull := sub.2.2 index requested
  have eq := restrictColumns_eq_join valid inFull sub
  rw [eq]
  apply valid_joinColumnSidecars (columnKeys_pairwise valid index) requested
  · intro key hk
    exact (inSlotRange_iff sub).mpr (key_supported valid inFull hk).1
  · exact fun _ hk c hc => (key_supported valid inFull hk).2 c (sub.2.2 _ hc)
  · unfold FitsResponseCap
    rw [← length_joinColumnSidecars, ← eq]
    exact Nat.le_trans (List.length_filter_le _ _)
      ((isValidDataColumnSidecarsByRangeResponse_iff _ _ _ _).mp valid).2.1

end Helpers

/-- A valid combined column reply equals the canonical join built from any chosen marker column. -/
theorem eq_joinColumnSidecars_of_isColumnJoinResponse (preset : Preset) (config : Config)
    -- The full by-range request and the covering family of sub-requests.
    (request : DataColumnSidecarsByRangeRequest preset)
    {J : Type} (sub : J → DataColumnSidecarsByRangeRequest preset)
    -- The sub-replies, one chosen column per sub-reply, and a reference index.
    (data : J → List ResponseSidecar) (marker : J → UInt64) (base : J)
    -- The candidate joined response.
    {joined : List ResponseSidecar}
    -- Each sub-request shares the slot range and asks for a subset of the columns.
    (subreq : ∀ j, (sub j).startSlot = request.startSlot ∧ (sub j).count = request.count ∧
      ∀ c ∈ (sub j).columns.data, c ∈ request.columns.data)
    -- Each chosen marker is requested by its sub-request.
    (hit : ∀ j, marker j ∈ (sub j).columns.data)
    -- The joined response is valid and projects to every sub-reply.
    (isJoin : IsColumnJoinResponse preset config request sub data joined) :
    -- The joined response is uniquely the canonical row-major join of the base marker keys.
    joined = joinColumnSidecars request
      (((data base).filter (fun s => s.index == marker base)).map
        (fun s => (s.slot, s.blockRoot))) := by
  have sameMarker : columnKeys (marker base) (data base) = columnKeys (marker base) joined := by
    rw [← isJoin.2 base]
    exact columnKeys_restrictColumns (hit base)
  exact (joinColumnSidecars_eq_self isJoin.1 ((subreq base).2.2 _ (hit base))).symm.trans
    (congrArg (joinColumnSidecars request) sameMarker.symm)

/-- A combined reply exists exactly when each reply validates, markers agree, and the union fits. -/
theorem exists_isColumnJoinResponse_iff (preset : Preset) (config : Config)
    -- The full by-range request and the covering family of sub-requests.
    (request : DataColumnSidecarsByRangeRequest preset)
    {J : Type} (sub : J → DataColumnSidecarsByRangeRequest preset)
    -- The sub-replies, one chosen column per sub-reply, and a reference index.
    (data : J → List ResponseSidecar) (marker : J → UInt64) (base : J)
    -- Each sub-request shares the slot range and asks for a subset of the columns.
    (subreq : ∀ j, (sub j).startSlot = request.startSlot ∧ (sub j).count = request.count ∧
      ∀ c ∈ (sub j).columns.data, c ∈ request.columns.data)
    -- Each chosen marker is requested by its sub-request.
    (hit : ∀ j, marker j ∈ (sub j).columns.data)
    -- Together the sub-requests cover every column of the full request.
    (cover : ∀ c ∈ request.columns.data, ∃ j, c ∈ (sub j).columns.data) :
    -- A valid combined reply exists.
    (∃ joined, IsColumnJoinResponse preset config request sub data joined) ↔
      -- Every sub-reply validates for its own sub-request.
      (∀ j, isValidDataColumnSidecarsByRangeResponse preset config (sub j) (data j) = true) ∧
      -- Every chosen marker column gives the same ordered slot-root list as the base reply.
      (∀ j, ((data j).filter (fun s => s.index == marker j)).map (fun s => (s.slot, s.blockRoot)) =
        ((data base).filter (fun s => s.index == marker base)).map
          (fun s => (s.slot, s.blockRoot))) ∧
      -- The union of rows and distinct columns fits the configured response limit.
      (((data base).filter (fun s => s.index == marker base)).map
        (fun s => (s.slot, s.blockRoot))).length * request.columns.data.toList.dedup.length ≤
        config.MAX_REQUEST_BLOCKS_DENEB.toNat * preset.NUMBER_OF_COLUMNS.toNat := by
  constructor
  · rintro ⟨joined, isJoin⟩
    have sameMarker (j : J) : columnKeys (marker j) (data j) = columnKeys (marker j) joined := by
      rw [← isJoin.2 j]
      exact columnKeys_restrictColumns (hit j)
    have inFull (j : J) := (subreq j).2.2 _ (hit j)
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [← isJoin.2 j]
      exact valid_restrictColumns isJoin.1 (hit j) (subreq j)
    · intro j
      exact (sameMarker j).trans ((columnKeys_eq isJoin.1 (inFull j) (inFull base)).trans
        (sameMarker base).symm)
    · change FitsResponseCap config request (columnKeys (marker base) (data base))
      unfold FitsResponseCap
      rw [sameMarker base, ← length_joinColumnSidecars, joinColumnSidecars_eq_self isJoin.1
        (inFull base)]
      exact ((isValidDataColumnSidecarsByRangeResponse_iff _ _ _ _).mp isJoin.1).2.1
  · rintro ⟨allValid, allSame, fits⟩
    have allSame' (j : J) :
        columnKeys (marker j) (data j) = columnKeys (marker base) (data base) := allSame j
    refine ⟨joinColumnSidecars request (columnKeys (marker base) (data base)), ?_, ?_⟩
    · apply valid_joinColumnSidecars (columnKeys_pairwise (allValid base) (marker base))
        ((subreq base).2.2 _ (hit base))
      · intro key hk
        exact (inSlotRange_iff (subreq base)).mp (key_supported (allValid base) (hit base) hk).1
      · intro key hk c hc
        obtain ⟨j, hj⟩ := cover c hc
        have hk' : key ∈ columnKeys (marker j) (data j) := (allSame' j).symm ▸ hk
        exact (key_supported (allValid j) (hit j) hk').2 c hj
      · exact fits
    · intro j
      refine eq_of_pairwise_before
        (List.Pairwise.filter _
          (joinColumnSidecars_pairwise request
            (columnKeys_pairwise (allValid base) (marker base))))
        (pairwise_of_isValidDataColumnSidecarsByRangeResponse (allValid j)) ?_
      intro s
      change s ∈ restrictColumns (sub j) _ ↔ _
      rw [mem_restrictColumns, mem_joinColumnSidecars, mem_of_valid (allValid j) (hit j),
        allSame' j]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (subreq j).2.2 _ h.2⟩, h.2⟩⟩

end EthLib.Consensus.Proofs.ReqResp.Validity
