module

public import EthLib.Consensus.Proofs.ReqResp.Validity
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.SplitBy

/-!
# `Consensus.Proofs.ReqResp.ColumnJoin`

Replies to column sidecars by range, for parts of the columns of one request, as one reply.

A valid reply is fixed by the slots and block roots of any column that it holds.

When the parts cover the requested columns, the parts combine into a valid reply exactly when:

- each part is valid for its own sub-request;
- every column of every part gives one list of slots and block roots;
- that list times the requested columns stays within the request limit.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.ColumnJoin

universe u

open EthLib.Consensus EthLib.Consensus.Proofs.ReqResp.Validity

/-- The slots and block roots of the sidecars of one column, in the order of the reply. -/
def columnKeys (column : UInt64) (sidecars : List ResponseSidecar) : List (Slot × Root) :=
  (sidecars.filter (fun s => s.index == column)).map (fun s => (s.slot, s.blockRoot))

/-- One row per slot and block root, each with the requested columns in ascending order.

This is a construction for the proofs; the specification has no such function. -/
def joinColumnSidecars {preset : Preset}
    (request : DataColumnSidecarsByRangeRequest preset) (keys : List (Slot × Root)) :
    List ResponseSidecar :=
  -- The distinct requested columns, in ascending order.
  let columns := request.columns.data.toList.dedup.mergeSort (fun i j => decide (i ≤ j))
  (keys.map fun key =>
    columns.map fun index => { slot := key.1, blockRoot := key.2, index }).flatten

/-- A reply is valid for the full request, and its sidecars of each sub-request are that part.

This is a construction for the proofs; the specification has no such predicate. -/
def IsColumnJoinResponse (preset : Preset) (config : Config)
    (request : DataColumnSidecarsByRangeRequest preset)
    {J : Sort u} (sub : J → DataColumnSidecarsByRangeRequest preset)
    (data : J → List ResponseSidecar) (joined : List ResponseSidecar) : Prop :=
  isValidDataColumnSidecarsByRangeResponse preset config request joined = true ∧
    ∀ j, joined.filter (fun s => (sub j).columns.data.contains s.index) = data j

section Helpers

variable {preset : Preset} {config : Config}
  {request subReq : DataColumnSidecarsByRangeRequest preset}
  {xs ys : List ResponseSidecar}

private abbrev SlotRoot := Slot × Root

/-- The slot and block root of a sidecar. -/
private def stamp (s : ResponseSidecar) : SlotRoot := (s.slot, s.blockRoot)

/-- The distinct requested columns, in ascending order. -/
private def sortedColumns (request : DataColumnSidecarsByRangeRequest preset) : List UInt64 :=
  request.columns.data.toList.dedup.mergeSort (fun i j => decide (i ≤ j))

/-- The sidecars of one slot and block root, for every requested column. -/
private def columnRow (request : DataColumnSidecarsByRangeRequest preset) (key : SlotRoot) :
    List ResponseSidecar :=
  (sortedColumns request).map (fun index => { slot := key.1, blockRoot := key.2, index })

/-- The sidecars of a reply whose column the sub-request names. -/
private def restrictColumns (req : DataColumnSidecarsByRangeRequest preset)
    (sidecars : List ResponseSidecar) : List ResponseSidecar :=
  sidecars.filter (fun s => req.columns.data.contains s.index)

/-- Some sidecar of a reply has this slot and block root. -/
private def inReply (sidecars : List ResponseSidecar) (key : SlotRoot) : Prop :=
  ∃ s ∈ sidecars, stamp s = key

/-- The reply passes the by-range column check for the request. -/
private def ValidReply (cfg : Config) (req : DataColumnSidecarsByRangeRequest preset)
    (sidecars : List ResponseSidecar) : Prop :=
  isValidDataColumnSidecarsByRangeResponse preset cfg req sidecars = true

/-- Two lists strictly ordered by an asymmetric relation with the same members are equal.

Mathlib's version asks for instances, which a relation given as a function does not have. -/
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

/-- A valid reply to a request that names no column is empty. -/
private theorem eq_nil_of_valid (valid : ValidReply config request xs)
    (none : ∀ c, c ∉ request.columns.data) : xs = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun s hs =>
    none _ (((isValidDataColumnSidecarsByRangeResponse_iff _ _ _ _).mp valid).2.2.1 s hs).2.2

/-- The empty reply is valid for every request. -/
private theorem valid_nil : ValidReply config request [] := by
  simp [ValidReply, isValidDataColumnSidecarsByRangeResponse_iff, ResponseSidecar.groupBySlot]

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

/-- Membership in one row matches its slot-root key and the requested columns. -/
private theorem mem_columnRow {s : ResponseSidecar} {key : SlotRoot} :
    s ∈ columnRow request key ↔ stamp s = key ∧ s.index ∈ request.columns.data := by
  constructor
  · intro mem
    obtain ⟨index, hi, rfl⟩ := List.mem_map.mp mem
    exact ⟨rfl, mem_sortedColumns.mp hi⟩
  · rintro ⟨rfl, hi⟩
    exact List.mem_map.mpr ⟨_, mem_sortedColumns.mpr hi, rfl⟩

/-- A row is not empty when the request names a column. -/
private theorem columnRow_ne_nil {index : UInt64} (requested : index ∈ request.columns.data)
    (key : SlotRoot) : columnRow request key ≠ [] := fun empty => by
  have mem : { slot := key.1, blockRoot := key.2, index } ∈ columnRow request key :=
    mem_columnRow.mpr ⟨rfl, requested⟩
  rw [empty] at mem
  exact List.not_mem_nil mem

/-- Membership in the join matches the key list and the requested columns. -/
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

/-- The join is empty when the request names no column. -/
private theorem joinColumnSidecars_eq_nil (none : ∀ c, c ∉ request.columns.data)
    (keys : List SlotRoot) : joinColumnSidecars request keys = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ hs => none _ (mem_joinColumnSidecars.mp hs).2

/-- The join is strictly ordered by sidecar order whenever its keys are slot-ordered. -/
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

/-- Grouping the join by slot recovers its exact row list. -/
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
    exact columnRow_ne_nil requested key empty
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
    have neRow := columnRow_ne_nil requested (request := request)
    refine ⟨neRow keys[i], neRow keys[i + 1], ?_⟩
    have h1 : ((columnRow request keys[i]).getLast (neRow keys[i])).slot = keys[i].1 :=
      congrArg Prod.fst (mem_columnRow.mp (List.getLast_mem (neRow keys[i]))).1
    have h2 : ((columnRow request keys[i + 1]).head (neRow keys[i + 1])).slot = keys[i + 1].1 :=
      congrArg Prod.fst (mem_columnRow.mp (List.head_mem (neRow keys[i + 1]))).1
    have lt : keys[i].1 < keys[i + 1].1 :=
      List.pairwise_iff_getElem.mp sorted i (i + 1) (by omega) hi (by omega)
    rw [h1, h2]
    exact beq_false_of_ne (UInt64.ne_of_lt lt)

/-- The join has length equal to keys times distinct requested columns. -/
private theorem length_joinColumnSidecars (req : DataColumnSidecarsByRangeRequest preset)
    (keys : List SlotRoot) :
    (joinColumnSidecars req keys).length = keys.length * req.columns.data.toList.dedup.length := by
  induction keys with
  | nil => simp [joinColumnSidecars]
  | cons key rest ih =>
    change (columnRow req key ++ joinColumnSidecars req rest).length = _
    rw [List.length_append, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
    simp only [columnRow, List.length_map, (sortedColumns_perm req).length_eq]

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

/-- Rows times distinct requested columns fit the request limit for column sidecars. -/
private def FitsResponseCap (cfg : Config) (req : DataColumnSidecarsByRangeRequest preset)
    (keys : List SlotRoot) : Prop :=
  keys.length * req.columns.data.toList.dedup.length ≤
    computeMaxRequestDataColumnSidecars preset cfg

/-- The join of slot-ordered keys in range is valid when its columns are allowed and it fits. -/
private theorem valid_joinColumnSidecars {keys : List SlotRoot}
    (sorted : keys.Pairwise (fun u v => u.1 < v.1))
    {index : UInt64} (requested : index ∈ request.columns.data)
    (inRange : ∀ k ∈ keys, InCountRange request.startSlot request.count k.1)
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

/-- A sidecar stays in the restriction when the sub-request names its column. -/
private theorem mem_restrictColumns {s : ResponseSidecar} :
    s ∈ restrictColumns subReq xs ↔ s ∈ xs ∧ s.index ∈ subReq.columns.data := by
  rw [restrictColumns, List.mem_filter, Array.contains_iff_mem]

/-- Restricting to a sub-request keeps the slot-root list of any column it requests. -/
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

/-- Restricting to a sub-request that names no column leaves nothing. -/
private theorem restrictColumns_eq_nil (none : ∀ c, c ∉ subReq.columns.data) :
    restrictColumns subReq xs = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ hs => none _ (mem_restrictColumns.mp hs).2

/-- Each key of a requested column is in range, and every requested column is below the count. -/
private theorem key_supported (valid : ValidReply config request xs) {index : UInt64}
    (requested : index ∈ request.columns.data) {key : SlotRoot}
    (mem : key ∈ columnKeys index xs) :
    InCountRange request.startSlot request.count key.1 ∧
      ∀ c ∈ request.columns.data, c < preset.NUMBER_OF_COLUMNS := by
  obtain ⟨s, hs, rfl⟩ := (mem_columnKeys valid requested key).mp mem
  have ok := ((isValidDataColumnSidecarsByRangeResponse_iff _ _ _ _).mp valid).2.2.1
  refine ⟨(ok s hs).1, ?_⟩
  intro c hc
  obtain ⟨t, ht, _, _, eq⟩ :=
    exists_column_of_isValidDataColumnSidecarsByRangeResponse valid hs hc
  rw [← eq]
  exact (ok t ht).2.1

/-- Restricting a valid reply to a sub-request gives the join for that sub-request. -/
private theorem restrictColumns_eq_join (valid : ValidReply config request xs) {index : UInt64}
    (requested : index ∈ request.columns.data) (sub : SubRequest subReq request) :
    restrictColumns subReq xs = joinColumnSidecars subReq (columnKeys index xs) := by
  refine eq_of_pairwise_before (List.Pairwise.filter _
    (pairwise_of_isValidDataColumnSidecarsByRangeResponse valid))
    (joinColumnSidecars_pairwise subReq (columnKeys_pairwise valid index)) ?_
  intro s
  rw [mem_restrictColumns, mem_joinColumnSidecars, mem_of_valid valid requested]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, sub.2.2 _ h.2⟩, h.2⟩⟩

/-- Restricting a valid reply to a sub-request gives a valid reply to the sub-request. -/
private theorem valid_restrictColumns (valid : ValidReply config request xs)
    (sub : SubRequest subReq request) : ValidReply config subReq (restrictColumns subReq xs) := by
  by_cases some : ∃ index, index ∈ subReq.columns.data
  · obtain ⟨index, requested⟩ := some
    have inFull := sub.2.2 index requested
    have eq := restrictColumns_eq_join valid inFull sub
    rw [eq]
    apply valid_joinColumnSidecars (columnKeys_pairwise valid index) requested
    · intro key hk
      have range := (key_supported valid inFull hk).1
      rwa [InCountRange, ← sub.1, ← sub.2.1] at range
    · exact fun _ hk c hc => (key_supported valid inFull hk).2 c (sub.2.2 _ hc)
    · unfold FitsResponseCap
      rw [← length_joinColumnSidecars, ← eq]
      exact Nat.le_trans (List.length_filter_le _ _)
        ((isValidDataColumnSidecarsByRangeResponse_iff _ _ _ _).mp valid).2.1
  · rw [restrictColumns_eq_nil fun c hc => some ⟨c, hc⟩]
    exact valid_nil

/-- Each column of a part gives the slot-root list of that column in the combined reply. -/
private theorem columnKeys_of_isColumnJoinResponse {J : Sort u}
    {sub : J → DataColumnSidecarsByRangeRequest preset} {data : J → List ResponseSidecar}
    {joined : List ResponseSidecar}
    (isJoin : IsColumnJoinResponse preset config request sub data joined) (j : J) {index : UInt64}
    (requested : index ∈ (sub j).columns.data) :
    columnKeys index (data j) = columnKeys index joined := by
  rw [← isJoin.2 j]
  exact columnKeys_restrictColumns requested

end Helpers

/-- A valid reply is the join of the slot-root list of any column that it requests. -/
theorem joinColumnSidecars_columnKeys {preset : Preset} {config : Config}
    {request : DataColumnSidecarsByRangeRequest preset} {sidecars : List ResponseSidecar}
    -- The reply is valid for the request.
    (valid : isValidDataColumnSidecarsByRangeResponse preset config request sidecars = true)
    -- A requested column.
    {column : UInt64} (requested : column ∈ request.columns.data) :
    -- The join of the slot-root list of that column is the reply.
    joinColumnSidecars request (columnKeys column sidecars) = sidecars := by
  refine eq_of_pairwise_before
    (joinColumnSidecars_pairwise request (columnKeys_pairwise valid column))
    (pairwise_of_isValidDataColumnSidecarsByRangeResponse valid) fun s => ?_
  rw [mem_joinColumnSidecars, mem_of_valid valid requested]

/-- A combined reply is the join of any slot-root list that every column of every part gives. -/
theorem eq_joinColumnSidecars_of_isColumnJoinResponse (preset : Preset) (config : Config)
    -- The full by-range request, the sub-requests, and their parts of the reply.
    (request : DataColumnSidecarsByRangeRequest preset)
    {J : Sort u} (sub : J → DataColumnSidecarsByRangeRequest preset)
    (data : J → List ResponseSidecar)
    -- Together the sub-requests cover every column of the full request.
    (cover : ∀ c ∈ request.columns.data, ∃ j, c ∈ (sub j).columns.data)
    -- Every column of every part gives the slots and block roots `keys`.
    (keys : List (Slot × Root))
    (agree : ∀ j, ∀ c ∈ (sub j).columns.data, columnKeys c (data j) = keys)
    -- The combined reply is valid and its sidecars of each sub-request are that part.
    {joined : List ResponseSidecar}
    (isJoin : IsColumnJoinResponse preset config request sub data joined) :
    -- The combined reply is the join of `keys`.
    joined = joinColumnSidecars request keys := by
  by_cases some : ∃ c, c ∈ request.columns.data
  · obtain ⟨c, requested⟩ := some
    obtain ⟨j, inSub⟩ := cover c requested
    rw [← agree j c inSub, columnKeys_of_isColumnJoinResponse isJoin j inSub,
      joinColumnSidecars_columnKeys isJoin.1 requested]
  · have none : ∀ c, c ∉ request.columns.data := fun c hc => some ⟨c, hc⟩
    rw [eq_nil_of_valid isJoin.1 none, joinColumnSidecars_eq_nil none]

/-- A combined reply exists exactly when the parts are valid, agree, and fit the limit. -/
theorem exists_isColumnJoinResponse_iff (preset : Preset) (config : Config)
    -- The full by-range request, the sub-requests, and their parts of the reply.
    (request : DataColumnSidecarsByRangeRequest preset)
    {J : Sort u} (sub : J → DataColumnSidecarsByRangeRequest preset)
    (data : J → List ResponseSidecar)
    -- Each sub-request shares the slot range and asks for a subset of the columns.
    (subreq : ∀ j, (sub j).startSlot = request.startSlot ∧ (sub j).count = request.count ∧
      ∀ c ∈ (sub j).columns.data, c ∈ request.columns.data)
    -- Together the sub-requests cover every column of the full request.
    (cover : ∀ c ∈ request.columns.data, ∃ j, c ∈ (sub j).columns.data) :
    -- A valid combined reply exists.
    (∃ joined, IsColumnJoinResponse preset config request sub data joined) ↔
      -- Every part is valid for its own sub-request.
      (∀ j, isValidDataColumnSidecarsByRangeResponse preset config (sub j) (data j) = true) ∧
      -- Some list of slots and block roots `keys` is the one of every column of every part.
      ∃ keys : List (Slot × Root),
        (∀ j, ∀ c ∈ (sub j).columns.data, columnKeys c (data j) = keys) ∧
        -- The rows of `keys` times the distinct requested columns fit the request limit.
        keys.length * request.columns.data.toList.dedup.length ≤
          computeMaxRequestDataColumnSidecars preset config := by
  constructor
  · rintro ⟨joined, isJoin⟩
    refine ⟨fun j => ?_, ?_⟩
    · rw [← isJoin.2 j]
      exact valid_restrictColumns isJoin.1 (subreq j)
    by_cases some : ∃ c, c ∈ request.columns.data
    · obtain ⟨c, requested⟩ := some
      refine ⟨columnKeys c joined, fun j m hm => ?_, ?_⟩
      · rw [columnKeys_of_isColumnJoinResponse isJoin j hm]
        exact columnKeys_eq isJoin.1 ((subreq j).2.2 _ hm) requested
      · rw [← length_joinColumnSidecars, joinColumnSidecars_columnKeys isJoin.1 requested]
        exact ((isValidDataColumnSidecarsByRangeResponse_iff _ _ _ _).mp isJoin.1).2.1
    · refine ⟨[], fun j m hm => (some ⟨m, (subreq j).2.2 _ hm⟩).elim, ?_⟩
      simp
  · rintro ⟨allValid, keys, agree, fits⟩
    by_cases some : ∃ c, c ∈ request.columns.data
    · obtain ⟨c, requested⟩ := some
      obtain ⟨b, inSub⟩ := cover c requested
      have keysEq : columnKeys c (data b) = keys := agree b c inSub
      refine ⟨joinColumnSidecars request keys, ?_, fun j => ?_⟩
      · rw [← keysEq]
        apply valid_joinColumnSidecars (columnKeys_pairwise (allValid b) c) requested
        · intro key hk
          have range := (key_supported (allValid b) inSub hk).1
          rwa [InCountRange, (subreq b).1, (subreq b).2.1] at range
        · intro key hk c' hc'
          obtain ⟨j, hj⟩ := cover c' hc'
          have hk' : key ∈ columnKeys c' (data j) := by rw [agree j c' hj, ← keysEq]; exact hk
          exact (key_supported (allValid j) hj hk').2 c' hj
        · unfold FitsResponseCap
          rw [keysEq]
          exact fits
      · change restrictColumns (sub j) _ = _
        by_cases partSome : ∃ m, m ∈ (sub j).columns.data
        · obtain ⟨m, hm⟩ := partSome
          refine eq_of_pairwise_before
            (List.Pairwise.filter _ (joinColumnSidecars_pairwise request
              (keysEq ▸ columnKeys_pairwise (allValid b) c)))
            (pairwise_of_isValidDataColumnSidecarsByRangeResponse (allValid j)) fun s => ?_
          rw [mem_restrictColumns, mem_joinColumnSidecars, mem_of_valid (allValid j) hm,
            agree j m hm]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (subreq j).2.2 _ h.2⟩, h.2⟩⟩
        · have none : ∀ m, m ∉ (sub j).columns.data := fun m hm => partSome ⟨m, hm⟩
          rw [restrictColumns_eq_nil none, eq_nil_of_valid (allValid j) none]
    · have none : ∀ c, c ∉ request.columns.data := fun c hc => some ⟨c, hc⟩
      refine ⟨[], valid_nil, fun j => ?_⟩
      have partNone : ∀ m, m ∉ (sub j).columns.data := fun m hm => none m ((subreq j).2.2 _ hm)
      rw [eq_nil_of_valid (allValid j) partNone]
      exact List.filter_nil

end EthLib.Consensus.Proofs.ReqResp.ColumnJoin
