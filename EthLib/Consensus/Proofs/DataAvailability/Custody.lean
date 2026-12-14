module

public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.DataAvailability.CustodyColumns
import EthLib.Base.Proofs.CodeInjective
import EthLib.Base.Proofs.List

/-!
# Proofs: custody groups and their columns

A successful selection returns `count` distinct groups, sorted, each below the number of groups.

A request for every group returns all of them, and a request for more fails.

A node that asks for more groups keeps its groups and custody columns, whatever each search's fuel.

The groups split the columns: a column belongs to the group of its residue.

The custody columns of a node are those of its groups: `count` groups' worth, all distinct.

A custody column bit is set exactly when its column belongs to one of the groups of the node.
-/

@[expose] public section

namespace EthLib.Consensus.DataAvailability

variable {config : Config}

/-- The first eight of 32 bytes give the same integer as those of their byte array. -/
theorem firstUInt64_eq_byteRead (bytes : Base.Bytes32) :
    firstUInt64 bytes =
      (List.range 8).foldr
        (fun i (acc : UInt64) => acc <<< 8 ||| ((Base.bytesOfVector bytes).data.getD i 0).toUInt64)
        0 := by
  have hmap : (List.finRange 8).map Fin.val = List.range 8 := by
    apply List.ext_getElem <;> simp
  rw [firstUInt64, ← hmap, List.foldr_map]
  apply congrArg (fun step : Fin 8 → UInt64 → UInt64 => (List.finRange 8).foldr step 0)
  funext i acc
  have hi : i.val < bytes.toArray.size := by simp; omega
  simp only [Base.bytesOfVector, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
    Option.getD_some, Vector.getElem_toArray]

/-- The group of an ID: its first eight SHA-256 bytes, least significant first, modulo the count. -/
theorem groupOfId_eq_byteRead (config : Config) (id : NodeID) :
    groupOfId config id =
      (List.range 8).foldr (fun i (acc : UInt64) => acc <<< 8 |||
        ((Cryptography.Hash.Sha256.hash
          ⟨(Base.U256.toBeBytes id).toArray.reverse⟩).data.getD i 0).toUInt64) 0 %
        config.NUMBER_OF_CUSTODY_GROUPS := by
  rw [groupOfId, firstUInt64_eq_byteRead]
  rfl

/-- Two errors with one code come from one constructor. -/
theorem CustodyError.code_injective (e₁ e₂ : CustodyError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective CustodyError.code

/-! ## Selection of the groups -/

/-- Asking for more groups than exist fails. -/
theorem getCustodyGroups_tooManyGroups {id : NodeID} {count : UInt64} {fuel : Nat}
    (h : config.NUMBER_OF_CUSTODY_GROUPS < count) :
    getCustodyGroups config id count fuel = .error (.tooManyGroups count) := by
  rw [getCustodyGroups, ite_eq_left h]

/-- A request for every group returns all of them, in order. -/
theorem getCustodyGroups_all (id : NodeID) (fuel : Nat) :
    getCustodyGroups config id config.NUMBER_OF_CUSTODY_GROUPS fuel =
      .ok ((List.range config.NUMBER_OF_CUSTODY_GROUPS.toNat).map UInt64.ofNat) := by
  rw [getCustodyGroups, ite_eq_right (UInt64.lt_irrefl _), ite_eq_left rfl]

/-- The search keeps the groups it starts from, as a prefix. -/
theorem collectGroups_prefix {count fuel : Nat} {id : NodeID} {groups out : List CustodyIndex}
    (h : collectGroups config count fuel id groups = .ok out) : groups <+: out := by
  induction fuel generalizing id groups with
  | zero =>
    rw [collectGroups] at h
    split at h
    · cases h
      exact List.prefix_refl _
    · cases h
  | succ fuel ih =>
    rw [collectGroups] at h
    split at h
    · cases h
      exact List.prefix_refl _
    · dsimp only at h
      split at h
      · exact ih h
      · exact (List.prefix_append _ _).trans (ih h)

/-- From groups that are distinct and in range, the search finds exactly `count` such groups. -/
theorem collectGroups_ok {count fuel : Nat} {id : NodeID} {groups out : List CustodyIndex}
    (h : collectGroups config count fuel id groups = .ok out)
    (hpos : 0 < config.NUMBER_OF_CUSTODY_GROUPS) (hnd : groups.Nodup)
    (hlt : ∀ g ∈ groups, g < config.NUMBER_OF_CUSTODY_GROUPS) (hle : groups.length ≤ count) :
    out.Nodup ∧ (∀ g ∈ out, g < config.NUMBER_OF_CUSTODY_GROUPS) ∧ out.length = count := by
  induction fuel generalizing id groups with
  | zero =>
    rw [collectGroups] at h
    split at h
    · cases h
      exact ⟨hnd, hlt, by omega⟩
    · cases h
  | succ fuel ih =>
    rw [collectGroups] at h
    split at h
    · cases h
      exact ⟨hnd, hlt, by omega⟩
    · rename_i hlen
      dsimp only at h
      split at h
      · exact ih h hnd hlt hle
      · rename_i hnew
        refine ih h (List.nodup_append.mpr ⟨hnd, by simp, ?_⟩) ?_ ?_
        · intro a ha b hb
          rw [List.mem_singleton] at hb
          subst hb
          exact fun he => hnew (he ▸ ha)
        · intro g hg
          rcases List.mem_append.mp hg with hg | hg
          · exact hlt g hg
          · rw [List.mem_singleton.mp hg]
            exact UInt64.mod_lt _ hpos
        · rw [List.length_append, List.length_singleton]
          omega

/-- With the same fuel, a larger `count` finds every group that a smaller one finds. -/
theorem collectGroups_mono {count count' fuel : Nat} {id : NodeID}
    {groups out out' : List CustodyIndex} (hc : count ≤ count')
    (h : collectGroups config count fuel id groups = .ok out)
    (h' : collectGroups config count' fuel id groups = .ok out') : out <+: out' := by
  induction fuel generalizing id groups with
  | zero =>
    rw [collectGroups] at h h'
    split at h
    · cases h
      split at h'
      · cases h'
        exact List.prefix_refl _
      · cases h'
    · cases h
  | succ fuel ih =>
    rw [collectGroups] at h
    split at h
    · cases h
      exact collectGroups_prefix h'
    · rename_i hlen
      rw [collectGroups, ite_eq_right (by omega)] at h'
      exact ih h h'

/-- A search that already holds `count` groups returns them, whatever its fuel. -/
private theorem collectGroups_of_enough {count fuel : Nat} {id : NodeID}
    {groups : List CustodyIndex} (enough : count ≤ groups.length) :
    collectGroups config count fuel id groups = .ok groups := by
  cases fuel <;> rw [collectGroups, ite_eq_left enough]

/-- The search returns the same groups whatever fuel it has, as long as it succeeds. -/
theorem collectGroups_fuel {count fuel fuel' : Nat} {id : NodeID}
    {groups out out' : List CustodyIndex}
    (h : collectGroups config count fuel id groups = .ok out)
    (h' : collectGroups config count fuel' id groups = .ok out') : out = out' := by
  induction fuel generalizing fuel' id groups with
  | zero =>
    rw [collectGroups] at h
    split at h
    · rename_i enough
      rw [collectGroups_of_enough enough] at h'
      exact (Except.ok.inj h).symm.trans (Except.ok.inj h')
    · cases h
  | succ fuel ih =>
    rw [collectGroups] at h
    split at h
    · rename_i enough
      rw [collectGroups_of_enough enough] at h'
      exact (Except.ok.inj h).symm.trans (Except.ok.inj h')
    · rename_i short
      cases fuel' with
      | zero => rw [collectGroups, ite_eq_right short] at h'; cases h'
      | succ fuel' =>
        rw [collectGroups, ite_eq_right short] at h'
        exact ih h h'

/-- A search that finds `count'` groups also finds fewer, with the same fuel. -/
theorem collectGroups_ok_of_le {count count' fuel : Nat} {id : NodeID}
    {groups out' : List CustodyIndex} (hc : count ≤ count')
    (h' : collectGroups config count' fuel id groups = .ok out') :
    ∃ out, collectGroups config count fuel id groups = .ok out := by
  by_cases enough : count ≤ groups.length
  · exact ⟨groups, collectGroups_of_enough enough⟩
  induction fuel generalizing id groups with
  | zero =>
    rw [collectGroups, ite_eq_right (by omega)] at h'
    cases h'
  | succ fuel ih =>
    rw [collectGroups, ite_eq_right (by omega)] at h'
    rw [collectGroups, ite_eq_right enough]
    by_cases next : count ≤ (if groupOfId config id ∈ groups then groups
        else groups ++ [groupOfId config id]).length
    · exact ⟨_, collectGroups_of_enough next⟩
    · exact ih h' next

private theorem pairwise_lt_of_sort {l : List CustodyIndex} (hnd : l.Nodup) :
    (l.mergeSort).Pairwise (· < ·) := by
  have hs := List.pairwise_mergeSort (le := fun a b : UInt64 => decide (a ≤ b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact UInt64.le_trans hab hbc)
    (fun a b => by simp only [decide_eq_true_eq, Bool.or_eq_true]; exact UInt64.le_total a b) l
  have hnd' := (List.mergeSort_perm l (fun a b : UInt64 => decide (a ≤ b))).nodup_iff.mpr hnd
  exact (hs.and hnd').imp fun ⟨h1, h2⟩ =>
    UInt64.lt_of_le_of_ne (by simpa using h1) h2

/-- The groups that a selection returns: `count` of them, strictly increasing, all in range. -/
theorem getCustodyGroups_ok {id : NodeID} {count : UInt64} {fuel : Nat} {gs : List CustodyIndex}
    (h : getCustodyGroups config id count fuel = .ok gs) :
    gs.length = count.toNat ∧ gs.Pairwise (· < ·) ∧
      ∀ g ∈ gs, g < config.NUMBER_OF_CUSTODY_GROUPS := by
  rw [getCustodyGroups] at h
  split at h
  · cases h
  split at h
  · rename_i heq
    cases h
    subst heq
    have hN := UInt64.toNat_lt config.NUMBER_OF_CUSTODY_GROUPS
    refine ⟨by simp, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine List.pairwise_lt_range.imp_of_mem ?_
      intro a b ha hb hab
      rw [List.mem_range] at ha hb
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
      omega
    · intro g hg
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
      rw [List.mem_range] at ha
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']
      omega
  · rename_i hgt hne
    have hlt : count < config.NUMBER_OF_CUSTODY_GROUPS :=
      UInt64.lt_of_le_of_ne (UInt64.not_lt.mp hgt) hne
    have hpos : 0 < config.NUMBER_OF_CUSTODY_GROUPS := by
      rw [UInt64.lt_iff_toNat_lt] at hlt ⊢
      simp only [UInt64.toNat_zero]
      omega
    cases hc : collectGroups config count.toNat fuel id [] with
    | error e => rw [hc] at h; cases h
    | ok out =>
      rw [hc] at h
      cases h
      obtain ⟨hnd, hrange, hlen⟩ :=
        collectGroups_ok hc hpos List.nodup_nil (by simp) (by simp)
      have hp := List.mergeSort_perm out (fun a b : UInt64 => decide (a ≤ b))
      exact ⟨hp.length_eq.trans hlen, pairwise_lt_of_sort hnd,
        fun g hg => hrange g (hp.mem_iff.mp hg)⟩

/-- A node that asks for more groups keeps every group it had, whatever the fuel of each search. -/
theorem getCustodyGroups_mono {id : NodeID} {count count' : UInt64} {fuel fuel' : Nat}
    {gs gs' : List CustodyIndex} (hc : count ≤ count')
    (h : getCustodyGroups config id count fuel = .ok gs)
    (h' : getCustodyGroups config id count' fuel' = .ok gs') : ∀ g ∈ gs, g ∈ gs' := by
  intro g hg
  have hrange := (getCustodyGroups_ok h).2.2 g hg
  rw [getCustodyGroups] at h'
  split at h'
  · cases h'
  split at h'
  · rename_i heq
    cases h'
    rw [List.mem_map]
    refine ⟨g.toNat, List.mem_range.mpr ?_, UInt64.ofNat_toNat⟩
    exact UInt64.lt_iff_toNat_lt.mp hrange
  · rename_i hgt' hne'
    have hlt' : count' < config.NUMBER_OF_CUSTODY_GROUPS :=
      UInt64.lt_of_le_of_ne (UInt64.not_lt.mp hgt') hne'
    have hlt : count < config.NUMBER_OF_CUSTODY_GROUPS := UInt64.lt_of_le_of_lt hc hlt'
    rw [getCustodyGroups, ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt hlt)),
      ite_eq_right (UInt64.ne_of_lt hlt)] at h
    cases hc0 : collectGroups config count.toNat fuel id [] with
    | error e => rw [hc0] at h; cases h
    | ok out =>
      cases hc1 : collectGroups config count'.toNat fuel' id [] with
      | error e => rw [hc1] at h'; cases h'
      | ok out' =>
        rw [hc0] at h
        rw [hc1] at h'
        cases h
        cases h'
        -- With the fuel of the larger search, the smaller search finds the same groups.
        obtain ⟨other, hc2⟩ := collectGroups_ok_of_le (UInt64.le_iff_toNat_le.mp hc) hc1
        obtain rfl := collectGroups_fuel hc0 hc2
        have hpre := collectGroups_mono (UInt64.le_iff_toNat_le.mp hc) hc2 hc1
        exact (List.mergeSort_perm _ _).mem_iff.mpr
          (hpre.subset ((List.mergeSort_perm _ _).mem_iff.mp hg))

/-! ## The search as a scan of the IDs -/

/-- The groups `groups`, then each new group of the `fuel` IDs `id + i`, for `i < fuel`.

The IDs wrap around at `2^256`.

Each group joins the list at its end, unless it is there already.

Unlike the search, the scan does not stop once it has enough groups. -/
def custodyScan (config : Config) (fuel : Nat) (id : NodeID) (groups : List CustodyIndex) :
    List CustodyIndex :=
  ((List.range fuel).map fun i => groupOfId config (id + BitVec.ofNat 256 i)).foldl
    (fun acc group => if group ∈ acc then acc else acc ++ [group]) groups

/-- A scan of one more ID first adds the group of `id`, unless it is there already.

It then scans from `id + 1`. -/
theorem custodyScan_succ (fuel : Nat) (id : NodeID) (groups : List CustodyIndex) :
    custodyScan config (fuel + 1) id groups =
      custodyScan config fuel (id + 1)
        (if groupOfId config id ∈ groups then groups else groups ++ [groupOfId config id]) := by
  -- The ID `id + (i + 1)` is the ID `(id + 1) + i`, modulo `2^256`.
  have shift (i : Nat) : id + BitVec.ofNat 256 (i + 1) = (id + 1) + BitVec.ofNat 256 i := by
    rw [BitVec.add_assoc, Nat.add_comm, BitVec.ofNat_add]
    rfl
  unfold custodyScan
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.foldl_cons]
  congr 1
  · simp
  · exact List.map_congr_left fun i _ => congrArg (groupOfId config) (shift i)

/-- The scan keeps the groups it starts from, as a prefix. -/
theorem prefix_custodyScan (fuel : Nat) (id : NodeID) (groups : List CustodyIndex) :
    groups <+: custodyScan config fuel id groups := by
  induction fuel generalizing id groups with
  | zero => exact List.prefix_refl _
  | succ fuel ih =>
    rw [custodyScan_succ]
    split
    · exact ih (id + 1) groups
    · exact (List.prefix_append groups [groupOfId config id]).trans (ih (id + 1) _)

/-- A scan of `fuel + extra` IDs is the scan of the first `fuel`, resumed for `extra` more. -/
theorem custodyScan_add (fuel extra : Nat) (id : NodeID) (groups : List CustodyIndex) :
    custodyScan config (fuel + extra) id groups =
      custodyScan config extra (id + BitVec.ofNat 256 fuel)
        (custodyScan config fuel id groups) := by
  unfold custodyScan
  rw [List.range_add, List.map_append, List.foldl_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.ofNat_add, BitVec.add_assoc]

private theorem mem_foldl_appendNew (group : CustodyIndex)
    (hits groups : List CustodyIndex) :
    group ∈ hits.foldl (fun acc hit => if hit ∈ acc then acc else acc ++ [hit]) groups ↔
      group ∈ groups ∨ group ∈ hits := by
  induction hits generalizing groups with
  | nil => simp
  | cons hit hits ih =>
    rw [List.foldl_cons, ih]
    split <;> by_cases same : group = hit <;> simp_all

private theorem foldl_appendNew_eq_self (hits groups : List CustodyIndex)
    (seen : ∀ group ∈ hits, group ∈ groups) :
    hits.foldl (fun acc hit => if hit ∈ acc then acc else acc ++ [hit]) groups = groups := by
  induction hits with
  | nil => rfl
  | cons hit hits ih =>
    simp only [List.foldl_cons, seen hit List.mem_cons_self, ↓reduceIte]
    exact ih fun group member => seen group (List.mem_cons_of_mem _ member)

/-- A scan of more than `2^256` IDs is the scan of the first `2^256`, since the IDs repeat. -/
theorem custodyScan_eq_min_two_pow (fuel : Nat) (id : NodeID) (groups : List CustodyIndex) :
    custodyScan config fuel id groups =
      custodyScan config (min fuel (2 ^ 256)) id groups := by
  rcases Nat.le_total fuel (2 ^ 256) with within | past
  · rw [Nat.min_eq_left within]
  · obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le past
    rw [Nat.min_eq_right past, custodyScan_add]
    -- The ID `id + 2^256` is `id` again, modulo `2^256`.
    rw [show BitVec.ofNat 256 (2 ^ 256) = 0#256 by decide, BitVec.add_zero]
    generalize seen : custodyScan config (2 ^ 256) id groups = found
    unfold custodyScan
    apply foldl_appendNew_eq_self
    intro group member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    -- The ID `id + i` is the ID `id + i % 2^256` of the full cycle.
    rw [← seen, custodyScan, mem_foldl_appendNew, List.mem_map]
    refine Or.inr ⟨i % 2 ^ 256, List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)), ?_⟩
    exact congrArg (fun i => groupOfId config (id + i))
      (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, Nat.mod_mod]))

/-- The search succeeds exactly when the scan of all its fuel finds at least `count` groups.

It then returns the starting groups if they suffice, and else the first `count` of the scan.

If it fails, the error gives the number of groups that the scan finds. -/
theorem collectGroups_eq_custodyScan {count fuel : Nat} {id : NodeID}
    {groups : List CustodyIndex} :
    collectGroups config count fuel id groups =
      if count ≤ (custodyScan config fuel id groups).length then
        .ok (if count ≤ groups.length then groups
          else (custodyScan config fuel id groups).take count)
      else .error (.outOfFuel (custodyScan config fuel id groups).length count) := by
  by_cases enough : count ≤ groups.length
  · -- The search stops at once, and the scan only adds to the groups.
    obtain ⟨tail, appended⟩ := prefix_custodyScan (config := config) fuel id groups
    have found : count ≤ (custodyScan config fuel id groups).length := by
      rw [← appended, List.length_append]
      omega
    rw [collectGroups_of_enough enough]
    simp only [enough, found, ↓reduceIte]
  induction fuel generalizing id groups with
  | zero => simp [collectGroups, custodyScan, enough]
  | succ fuel ih =>
    rw [collectGroups, ite_eq_right enough, custodyScan_succ]
    simp only [enough, ↓reduceIte]
    generalize nextDef :
      (if groupOfId config id ∈ groups then groups else groups ++ [groupOfId config id]) = next
    by_cases reached : count ≤ next.length
    · -- The new group is the last one asked for, so the result is the first `count` of the scan.
      have step : next.length ≤ groups.length + 1 := by
        subst nextDef
        split <;> simp
      have exactLength : count = next.length := by omega
      obtain ⟨tail, appended⟩ := prefix_custodyScan (config := config) fuel (id + 1) next
      rw [collectGroups_of_enough reached]
      simp only [← appended, List.length_append, exactLength, Nat.le_add_right, ↓reduceIte,
        List.take_left' rfl]
    · rw [ih reached]
      simp only [reached, ↓reduceIte]

/-- Below the number of groups, the search for `count` groups is the scan of all its fuel.

It succeeds exactly when the scan finds at least `count` groups.

It then returns the first `count` of them, sorted.

Else the error gives the number of groups that the scan finds. -/
theorem getCustodyGroups_eq_custodyScan {id : NodeID} {count : UInt64} {fuel : Nat}
    (search : count < config.NUMBER_OF_CUSTODY_GROUPS) :
    getCustodyGroups config id count fuel =
      if count.toNat ≤ (custodyScan config fuel id []).length then
        .ok (((custodyScan config fuel id []).take count.toNat).mergeSort)
      else .error (.outOfFuel (custodyScan config fuel id []).length count.toNat) := by
  rw [getCustodyGroups, ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt search)),
    ite_eq_right (UInt64.ne_of_lt search), collectGroups_eq_custodyScan]
  by_cases enough : count.toNat ≤ (custodyScan config fuel id []).length
  · by_cases zero : count.toNat = 0 <;> simp [enough, zero, Except.map]
  · simp [enough, Except.map]

/-- The search for groups gives the same result with any fuel past `2^256`. -/
theorem getCustodyGroups_eq_min_two_pow (id : NodeID) (count : UInt64) (fuel : Nat) :
    getCustodyGroups config id count fuel =
      getCustodyGroups config id count (min fuel (2 ^ 256)) := by
  unfold getCustodyGroups
  rw [collectGroups_eq_custodyScan, collectGroups_eq_custodyScan, ← custodyScan_eq_min_two_pow]

/-- The search for `count` groups succeeds exactly in two cases.

The count is the number of groups.

Or it is below, and the scan of all the fuel finds at least `count` groups. -/
theorem exists_getCustodyGroups_eq_ok_iff {id : NodeID} {count : UInt64} {fuel : Nat} :
    (∃ groups, getCustodyGroups config id count fuel = .ok groups) ↔
      count = config.NUMBER_OF_CUSTODY_GROUPS ∨
        count < config.NUMBER_OF_CUSTODY_GROUPS ∧
          count.toNat ≤ (custodyScan config fuel id []).length := by
  by_cases above : config.NUMBER_OF_CUSTODY_GROUPS < count
  · -- Above the number of groups, the search fails at once.
    rw [getCustodyGroups_tooManyGroups above]
    simp only [reduceCtorEq, exists_false, false_iff, not_or, not_and]
    exact ⟨(UInt64.ne_of_lt above).symm,
      fun below => absurd above (UInt64.not_lt.mpr (UInt64.le_of_lt below))⟩
  by_cases every : count = config.NUMBER_OF_CUSTODY_GROUPS
  · -- At the number of groups, the search returns every group, whatever its fuel.
    subst every
    exact iff_of_true ⟨_, getCustodyGroups_all id fuel⟩ (Or.inl rfl)
  have search : count < config.NUMBER_OF_CUSTODY_GROUPS :=
    UInt64.lt_of_le_of_ne (UInt64.not_lt.mp above) every
  rw [getCustodyGroups_eq_custodyScan search]
  split <;> simp_all

/-- A search that finds `count'` groups also finds any smaller count with the same fuel.

A search for every group needs no scan, so the smaller count must then be the same. -/
theorem exists_getCustodyGroups_eq_ok_of_le {id : NodeID} {count count' : UInt64} {fuel : Nat}
    {groups' : List CustodyIndex} (le : count ≤ count')
    (every : count' = config.NUMBER_OF_CUSTODY_GROUPS → count = count')
    (found : getCustodyGroups config id count' fuel = .ok groups') :
    ∃ groups, getCustodyGroups config id count fuel = .ok groups := by
  rw [exists_getCustodyGroups_eq_ok_iff]
  rcases exists_getCustodyGroups_eq_ok_iff.mp ⟨groups', found⟩ with all | ⟨below, enough⟩
  · exact .inl ((every all).trans all)
  · -- The scan that finds `count'` groups finds the first `count` of them.
    exact .inr ⟨UInt64.lt_of_le_of_lt le below,
      Nat.le_trans (UInt64.le_iff_toNat_le.mp le) enough⟩

/-! ## The number of groups held by at least a threshold of nodes -/

/-- The number of groups below `G` that node `i` holds in the assignment `assigned`. -/
def custodyGroupCount (G : Nat) (assigned : Nat → Nat → Bool) (i : Nat) : Nat :=
  (List.range G).countP (assigned i)

/-- The number of groups below `G` held by at least `t` of the first `k` nodes. -/
def custodyGroupThresholdCount (G k t : Nat) (assigned : Nat → Nat → Bool) : Nat :=
  (List.range G).countP fun g => decide (t ≤ (List.range k).countP (fun i => assigned i g))

private theorem sum_indicator {α : Type} (p : α → Bool) (xs : List α) :
    (xs.map fun x => if p x then 1 else 0).sum = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h, ih, Nat.add_comm]

private theorem sum_const {α : Type} (c : Nat) (xs : List α) :
    (xs.map fun _ => c).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem sum_transpose (f : Nat → Nat → Nat) (xs ys : List Nat) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp [sum_const]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [Base.sum_map_add]

private abbrev custodyDegree (k : Nat) (assigned : Nat → Nat → Bool) (g : Nat) : Nat :=
  (List.range k).countP (fun i => assigned i g)

private theorem sum_custodyDegree {G k c : Nat} {assigned : Nat → Nat → Bool}
    (rows : ∀ i < k, custodyGroupCount G assigned i = c) :
    ((List.range G).map (custodyDegree k assigned)).sum = k * c := by
  calc
    _ = ((List.range G).map fun g =>
        ((List.range k).map fun i => if assigned i g then 1 else 0).sum).sum := by
      simp only [sum_indicator]
    _ = ((List.range k).map (custodyGroupCount G assigned)).sum := by
      rw [sum_transpose]
      simp only [sum_indicator]
      rfl
    _ = _ := by
      rw [List.map_congr_left (g := fun _ => c)
        (fun i hi => rows i (List.mem_range.mp hi)), sum_const, List.length_range]

private theorem threshold_sum_bounds (k t : Nat) (degree : Nat → Nat) (groups : List Nat)
    (_ht : t ≤ k) (bounded : ∀ g ∈ groups, degree g ≤ k) :
    let m := groups.countP (fun g => decide (t ≤ degree g))
    m * t ≤ (groups.map degree).sum ∧
      (groups.map degree).sum ≤ groups.length * (t - 1) + m * (k - (t - 1)) := by
  induction groups with
  | nil => simp
  | cons g groups ih =>
    obtain ⟨lo, hi⟩ := ih (fun x hx => bounded x (List.mem_cons_of_mem _ hx))
    have head := bounded g List.mem_cons_self
    by_cases hit : t ≤ degree g
    · simp [hit, Nat.succ_mul]
      exact ⟨(by omega), (by omega)⟩
    · simp [hit, Nat.succ_mul]
      exact ⟨(by omega), (by omega)⟩

private theorem custodyThreshold_mass_bounds {G k t c : Nat} {assigned : Nat → Nat → Bool}
    (rows : ∀ i < k, custodyGroupCount G assigned i = c) (ht : t ≤ k) :
    let m := custodyGroupThresholdCount G k t assigned
    m * t ≤ k * c ∧ k * c ≤ G * (t - 1) + m * (k - (t - 1)) := by
  have bounds := threshold_sum_bounds k t (custodyDegree k assigned) (List.range G) ht
    (fun g _ => Nat.le_trans List.countP_le_length (Nat.le_of_eq List.length_range))
  simpa only [sum_custodyDegree rows, List.length_range, custodyGroupThresholdCount]
    using bounds

private theorem ceil_le_iff {x d m : Nat} (hd : 0 < d) :
    (x + d - 1) / d ≤ m ↔ x ≤ m * d := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
  omega

/-- Let `x = k * c - G * (t - 1)` and `d = k - t + 1`.

At least `ceil(x / d)` groups are held by at least `t` nodes. -/
theorem le_custodyGroupThresholdCount {G k t c : Nat} {assigned : Nat → Nat → Bool}
    (ht : 1 ≤ t) (htk : t ≤ k) (rows : ∀ i < k, custodyGroupCount G assigned i = c) :
    let d := k - t + 1
    (k * c - G * (t - 1) + d - 1) / d ≤ custodyGroupThresholdCount G k t assigned := by
  have upper := (custodyThreshold_mass_bounds rows htk).2
  rw [show k - (t - 1) = k - t + 1 by omega] at upper
  exact (ceil_le_iff (by omega)).mpr (by omega)

/-- At most `min G (k * c / t)` groups are held by at least `t` nodes. -/
theorem custodyGroupThresholdCount_le {G k t c : Nat} {assigned : Nat → Nat → Bool}
    (ht : 1 ≤ t) (htk : t ≤ k) (rows : ∀ i < k, custodyGroupCount G assigned i = c) :
    custodyGroupThresholdCount G k t assigned ≤ min G (k * c / t) := by
  apply Nat.le_min.mpr
  refine ⟨?_, (Nat.le_div_iff_mul_le (by omega)).mpr (custodyThreshold_mass_bounds rows htk).1⟩
  exact Nat.le_trans List.countP_le_length (Nat.le_of_eq List.length_range)

private theorem sum_consecutive_div {k : Nat} (hk : 0 < k) (n : Nat) :
    ((List.range k).map fun i => (n + i) / k).sum = n := by
  induction n with
  | zero =>
    simp only [Nat.zero_add]
    have same := List.map_congr_left (l := List.range k) (g := fun _ => 0)
      (fun i hi => Nat.div_eq_of_lt (List.mem_range.mp hi))
    rw [same, sum_const, Nat.mul_zero]
  | succ n ih =>
    -- Shifting the interval by one adds the quotient at its end and removes its first.
    have shifted : ((List.range (k + 1)).map fun i => (n + i) / k).sum = n + 1 +
        n / k := by
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      have last : (n + k) / k = n / k + 1 := by
        simpa using Nat.add_mul_div_left n 1 hk
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, last]
      omega
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map] at shifted
    simp only [Nat.add_zero] at shifted
    have same := List.map_congr_left (l := List.range k)
      (f := (fun i => (n + i) / k) ∘ Nat.succ) (g := fun i => (n + 1 + i) / k)
      (fun i _ => by simp only [Function.comp_apply]; congr 1; omega)
    rw [same] at shifted
    omega

private theorem sum_adjacent_sub (f : Nat → Nat) (n : Nat)
    (step : ∀ j < n, f j ≤ f (j + 1)) :
    ((List.range n).map fun j => f (j + 1) - f j).sum + f 0 = f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun j hj => step j (by omega))
    have last := step n (by omega)
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

private theorem quotient_step {a b k i : Nat} (hk : 0 < k)
    (hle : a ≤ b) (hstep : b ≤ a + k) :
    (if (a + i) / k < (b + i) / k then 1 else 0) = (b + i) / k - (a + i) / k := by
  have low : (a + i) / k ≤ (b + i) / k := Nat.div_le_div_right (by omega)
  have high : (b + i) / k ≤ (a + i + k) / k := Nat.div_le_div_right (by omega)
  have add : (a + i + k) / k = (a + i) / k + 1 := by
    simpa using Nat.add_mul_div_left (a + i) 1 hk
  by_cases hit : (a + i) / k < (b + i) / k <;> simp [hit] <;> omega

-- Node `i` holds a group when its interval crosses a multiple of `k` after shifting by `i`.
private def cyclicCustody (k : Nat) (offset : Nat → Nat) (i g : Nat) : Bool :=
  decide ((offset g + i) / k < (offset (g + 1) + i) / k)

private theorem cyclicCustody_row {G k c : Nat} (offset : Nat → Nat)
    (hk : 0 < k) (start : offset 0 = 0) (finish : offset G = k * c)
    (low : ∀ g < G, offset g ≤ offset (g + 1))
    (high : ∀ g < G, offset (g + 1) ≤ offset g + k) {i : Nat} (hi : i < k) :
    custodyGroupCount G (cyclicCustody k offset) i = c := by
  rw [custodyGroupCount, ← sum_indicator]
  have same := List.map_congr_left (l := List.range G)
    (f := fun g => if cyclicCustody k offset i g then 1 else 0)
    (g := fun g => (offset (g + 1) + i) / k - (offset g + i) / k)
    (fun g hg => by
      change (if cyclicCustody k offset i g then 1 else 0) = _
      simpa only [cyclicCustody, decide_eq_true_eq] using
        quotient_step (i := i) hk (low g (List.mem_range.mp hg)) (high g (List.mem_range.mp hg)))
  rw [same]
  have total := sum_adjacent_sub (fun g => (offset g + i) / k) G
    (fun g hg => Nat.div_le_div_right (Nat.add_le_add_right (low g hg) i))
  have last : (k * c + i) / k = c := by
    rw [Nat.add_comm (k * c) i, Nat.add_mul_div_left i c hk, Nat.div_eq_of_lt hi, Nat.zero_add]
  rw [start, finish, Nat.zero_add, Nat.div_eq_of_lt hi, Nat.add_zero, last] at total
  exact total

private theorem cyclicCustody_degree {k a b : Nat} (hk : 0 < k)
    (low : a ≤ b) (high : b ≤ a + k) :
    (List.range k).countP (fun i => decide ((a + i) / k < (b + i) / k)) = b - a := by
  rw [← sum_indicator]
  have pointwise (i : Nat) :
      (if decide ((a + i) / k < (b + i) / k) then 1 else 0) + (a + i) / k =
        (b + i) / k := by
    have mono : (a + i) / k ≤ (b + i) / k :=
      Nat.div_le_div_right (Nat.add_le_add_right low i)
    simp only [decide_eq_true_eq, quotient_step hk low high]
    omega
  have total := congrArg List.sum
    (List.map_congr_left (l := List.range k) (fun i _ => pointwise i))
  rw [Base.sum_map_add, sum_consecutive_div hk, sum_consecutive_div hk] at total
  omega

private theorem clipped_step (cap x step : Nat) :
    min cap x ≤ min cap (x + step) ∧ min cap (x + step) ≤ min cap x + step := by
  constructor
  · exact Nat.le_min.mpr ⟨Nat.min_le_left _ _,
      Nat.le_trans (Nat.min_le_right _ _) (by omega)⟩
  · rcases Nat.le_total cap x with h | h
    · rw [Nat.min_eq_left h]
      exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    · rw [Nat.min_eq_right h]
      exact Nat.min_le_right _ _

-- Reserve `t` slots for each of the first `m` groups and give each at most `k`.

-- Give each remaining group at most `t - 1` slots.
private def custodyOffset (k t c m g : Nat) : Nat :=
  let b := min (m * k) (k * c)
  min g m * t + min (b - m * t) (min g m * (k - t)) +
    min (k * c - b) ((g - m) * (t - 1))

private theorem custodyOffset_step {k t c m g : Nat} (ht : 1 ≤ t) (htk : t ≤ k) :
    let offset := custodyOffset k t c m
    offset g ≤ offset (g + 1) ∧ offset (g + 1) ≤ offset g + k ∧
      (t ≤ offset (g + 1) - offset g ↔ g < m) := by
  let b := min (m * k) (k * c)
  change
    custodyOffset k t c m g ≤ custodyOffset k t c m (g + 1) ∧
    custodyOffset k t c m (g + 1) ≤ custodyOffset k t c m g + k ∧
    (t ≤ custodyOffset k t c m (g + 1) - custodyOffset k t c m g ↔ g < m)
  by_cases first : g < m
  · have step := clipped_step (b - m * t) (g * (k - t)) (k - t)
    simp only [custodyOffset, ← show b = min (m * k) (k * c) from rfl,
      Nat.min_eq_left (show g ≤ m by omega), Nat.min_eq_left (show g + 1 ≤ m by omega),
      show g - m = 0 by omega, show g + 1 - m = 0 by omega,
      Nat.zero_mul, Nat.min_zero, Nat.add_zero, Nat.succ_mul, first, iff_true]
    exact ⟨(by omega), (by omega), (by omega)⟩
  · have step := clipped_step (k * c - b) ((g - m) * (t - 1)) (t - 1)
    simp only [custodyOffset, ← show b = min (m * k) (k * c) from rfl,
      Nat.min_eq_right (show m ≤ g by omega), Nat.min_eq_right (show m ≤ g + 1 by omega),
      show g + 1 - m = (g - m) + 1 by omega, Nat.succ_mul, first, iff_false]
    exact ⟨(by omega), (by omega), (by omega)⟩

private theorem custodyOffset_finish {G k t c m : Nat} (ht : 1 ≤ t) (htk : t ≤ k)
    (hmG : m ≤ G) (massLo : m * t ≤ k * c)
    (massHi : k * c ≤ G * (t - 1) + m * (k - t + 1)) :
    custodyOffset k t c m G = k * c := by
  let b := min (m * k) (k * c)
  have bLo : m * t ≤ b := Nat.le_min.mpr ⟨Nat.mul_le_mul_left m htk, massLo⟩
  have bHi : b ≤ m * k := Nat.min_le_left _ _
  have bTotal : b ≤ k * c := Nat.min_le_right _ _
  have first : b - m * t ≤ m * (k - t) := by
    rw [Nat.mul_sub]
    omega
  have capacity : G * (t - 1) + m * (k - t + 1) = m * k + (G - m) * (t - 1) := by
    have hm := Nat.mul_le_mul_right (t - 1) hmG
    have hk := Nat.mul_le_mul_left m (show t - 1 ≤ k by omega)
    rw [show k - t + 1 = k - (t - 1) by omega, Nat.mul_sub m k (t - 1), Nat.sub_mul G m (t - 1)]
    omega
  have second : k * c - b ≤ (G - m) * (t - 1) := by
    rw [capacity] at massHi
    rcases Nat.le_total (m * k) (k * c) with h | h
    · rw [show b = m * k from Nat.min_eq_left h]
      omega
    · rw [show b = k * c from Nat.min_eq_right h]
      simp
  change min G m * t + min (b - m * t) (min G m * (k - t)) +
    min (k * c - b) ((G - m) * (t - 1)) = k * c
  rw [Nat.min_eq_right hmG, Nat.min_eq_left first, Nat.min_eq_left second]
  omega

/-- Every count in the interval occurs with `c` groups per node. -/
theorem exists_custodyGroupThresholdCount_eq {G k t c m : Nat} (ht : 1 ≤ t) (htk : t ≤ k)
    (lower : (k * c - G * (t - 1) + (k - t + 1) - 1) / (k - t + 1) ≤ m)
    (upper : m ≤ min G (k * c / t)) :
    ∃ assigned : Nat → Nat → Bool, (∀ i < k, custodyGroupCount G assigned i = c) ∧
      custodyGroupThresholdCount G k t assigned = m := by
  have hk : 0 < k := by omega
  have hmG := (Nat.le_min.mp upper).1
  have massLo := (Nat.le_div_iff_mul_le (show 0 < t by omega)).mp (Nat.le_min.mp upper).2
  have massHi : k * c ≤ G * (t - 1) + m * (k - t + 1) := by
    have excess := (ceil_le_iff (show 0 < k - t + 1 by omega)).mp lower
    omega
  let offset := custodyOffset k t c m
  have start : offset 0 = 0 := by simp [offset, custodyOffset]
  have finish := custodyOffset_finish ht htk hmG massLo massHi
  have step (g : Nat) := custodyOffset_step (c := c) (m := m) (g := g) ht htk
  refine ⟨cyclicCustody k offset, fun i hi => cyclicCustody_row offset hk start finish
    (fun g _ => (step g).1) (fun g _ => (step g).2.1) hi, ?_⟩
  rw [custodyGroupThresholdCount, List.countP_eq_length_filter]
  have filters : (List.range G).filter
      (fun g => decide (t ≤ custodyDegree k (cyclicCustody k offset) g)) = List.range m := by
    rw [← Nat.add_sub_of_le hmG, List.range_add, List.filter_append]
    have pass (g : Nat) : t ≤ custodyDegree k (cyclicCustody k offset) g ↔ g < m := by
      rw [show custodyDegree k (cyclicCustody k offset) g = offset (g + 1) - offset g from
        cyclicCustody_degree hk (step g).1 (step g).2.1]
      exact (step g).2.2
    rw [List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
    · intro g hg
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
      simp [pass]
    · intro g hg
      exact decide_eq_true ((pass g).mpr (List.mem_range.mp hg))
  rw [filters, List.length_range]
/-- The membership row of a successful search holds exactly the requested number of groups. -/
theorem custodyGroupCount_getCustodyGroups {id : NodeID} {count : UInt64} {fuel : Nat}
    {groups : List CustodyIndex} {assigned : Nat → Nat → Bool} {i : Nat}
    (chosen : getCustodyGroups config id count fuel = .ok groups)
    (row : assigned i = fun g => (groups.map UInt64.toNat).contains g) :
    custodyGroupCount config.NUMBER_OF_CUSTODY_GROUPS.toNat assigned i = count.toNat := by
  obtain ⟨len, sorted, inRange⟩ := getCustodyGroups_ok chosen
  have distinct : (groups.map UInt64.toNat).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact sorted.imp fun h same => UInt64.ne_of_lt h (UInt64.toNat_inj.mp same)
  have filtered : ((List.range config.NUMBER_OF_CUSTODY_GROUPS.toNat).filter
      (fun g => (groups.map UInt64.toNat).contains g)).Perm (groups.map UInt64.toNat) := by
    apply (List.perm_ext_iff_of_nodup
      (List.Nodup.sublist List.filter_sublist List.nodup_range) distinct).mpr
    intro g
    simp only [List.mem_filter, List.mem_range, List.contains_iff_mem]
    refine ⟨And.right, fun member => ⟨?_, member⟩⟩
    obtain ⟨group, hg, rfl⟩ := List.mem_map.mp member
    exact UInt64.lt_iff_toNat_lt.mp (inRange group hg)
  rw [custodyGroupCount, row, List.countP_eq_length_filter, filtered.length_eq,
    List.length_map, len]

/-! ## Columns of a group -/

/-- A group out of range has no columns. -/
theorem computeColumnsForCustodyGroup_outOfRange {preset : Preset} {group : CustodyIndex}
    (h : ¬group < config.NUMBER_OF_CUSTODY_GROUPS) :
    computeColumnsForCustodyGroup config preset group = .error (.groupOutOfRange group) := by
  rw [computeColumnsForCustodyGroup, ite_eq_right h]

/-- Let `N` be the number of groups, and `k = floor(NUMBER_OF_COLUMNS / N)`.

A group `g` below `N` has the columns `N * i + g` for `i < k`, in increasing order. -/
theorem computeColumnsForCustodyGroup_eq_ok {preset : Preset} {group : CustodyIndex}
    (h : group < config.NUMBER_OF_CUSTODY_GROUPS) :
    computeColumnsForCustodyGroup config preset group =
      .ok ((List.range (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat).map
        fun i => config.NUMBER_OF_CUSTODY_GROUPS * UInt64.ofNat i + group) := by
  simp only [computeColumnsForCustodyGroup, h, ↓reduceIte]

/-- Let `N` be the number of groups.

The columns of a group are those below `N * (NUMBER_OF_COLUMNS / N)` with its residue modulo `N`. -/
theorem mem_computeColumnsForCustodyGroup {preset : Preset} {group : CustodyIndex}
    {cols : List ColumnIndex} (h : computeColumnsForCustodyGroup config preset group = .ok cols)
    (c : ColumnIndex) :
    c ∈ cols ↔ c.toNat < config.NUMBER_OF_CUSTODY_GROUPS.toNat *
        (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat ∧
      c.toNat % config.NUMBER_OF_CUSTODY_GROUPS.toNat = group.toNat := by
  rw [computeColumnsForCustodyGroup] at h
  split at h
  · rename_i hg
    cases h
    have hg' := UInt64.lt_iff_toNat_lt.mp hg
    have hC := UInt64.toNat_lt preset.NUMBER_OF_COLUMNS
    have hM : config.NUMBER_OF_CUSTODY_GROUPS.toNat *
        (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat ≤
        preset.NUMBER_OF_COLUMNS.toNat := by
      rw [UInt64.toNat_div]
      exact Nat.mul_div_le _ _
    -- Below the bound, the column `N * i + group` does not wrap around `2^64`.
    have hval : ∀ i < (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat,
        (config.NUMBER_OF_CUSTODY_GROUPS * UInt64.ofNat i + group).toNat =
          config.NUMBER_OF_CUSTODY_GROUPS.toNat * i + group.toNat ∧
        config.NUMBER_OF_CUSTODY_GROUPS.toNat * i + group.toNat <
          config.NUMBER_OF_CUSTODY_GROUPS.toNat *
            (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat := by
      intro i hi
      have hlt : config.NUMBER_OF_CUSTODY_GROUPS.toNat * i + group.toNat <
          config.NUMBER_OF_CUSTODY_GROUPS.toNat *
            (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat :=
        calc _ < config.NUMBER_OF_CUSTODY_GROUPS.toNat * (i + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
              omega
          _ ≤ _ := Nat.mul_le_mul_left _ hi
      refine ⟨?_, hlt⟩
      have hi' : config.NUMBER_OF_CUSTODY_GROUPS.toNat * i < 2 ^ 64 := by omega
      have hi'' : i < 2 ^ 64 := by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · omega
        · exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left i (by omega)) hi'
      rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hi'',
        Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt (by omega)]
    constructor
    · intro hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      rw [List.mem_range] at hi
      obtain ⟨he, hlt⟩ := hval i hi
      rw [he]
      refine ⟨hlt, ?_⟩
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg']
    · rintro ⟨hlt, hmod⟩
      have hpos : 0 < config.NUMBER_OF_CUSTODY_GROUPS.toNat := by omega
      have hi : c.toNat / config.NUMBER_OF_CUSTODY_GROUPS.toNat <
          (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat :=
        (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.mul_comm]; exact hlt)
      refine List.mem_map.mpr ⟨_, List.mem_range.mpr hi, ?_⟩
      apply UInt64.toNat_inj.mp
      rw [(hval _ hi).1, ← hmod, Nat.div_add_mod]
  · cases h

/-! ## The custody columns -/

/-- Custody columns come from a choice of groups that succeeds. -/
theorem getCustodyColumns_groups {preset : Preset} {nodeId : NodeID} {count : UInt64}
    {fuel : Nat} {columns : List ColumnIndex}
    (computed : getCustodyColumns config preset nodeId count fuel = .ok columns) :
    ∃ groups, getCustodyGroups config nodeId count fuel = .ok groups := by
  simp only [getCustodyColumns, bind, Except.bind] at computed
  split at computed
  · cases computed
  · exact ⟨_, by assumption⟩

/-- The custody columns, written out: the columns of each group of the node, group after group.

Let `N` be the number of groups, and `k = floor(NUMBER_OF_COLUMNS / N)`.

The columns of group `g` are `N * i + g` for `i < k`, in increasing order. -/
theorem getCustodyColumns_eq {preset : Preset} {nodeId : NodeID} {count : UInt64}
    {fuel : Nat} {columns : List ColumnIndex} {groups : List CustodyIndex}
    (computed : getCustodyColumns config preset nodeId count fuel = .ok columns)
    (chosen : getCustodyGroups config nodeId count fuel = .ok groups) :
    columns = (groups.map fun group =>
      (List.range (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat).map
        fun i => config.NUMBER_OF_CUSTODY_GROUPS * UInt64.ofNat i + group).flatten := by
  have inRange := (getCustodyGroups_ok chosen).2.2
  have made := Base.mapM_eq_ok_map (f := computeColumnsForCustodyGroup config preset)
    (g := fun group =>
      (List.range (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat).map
        fun i => config.NUMBER_OF_CUSTODY_GROUPS * UInt64.ofNat i + group) (xs := groups)
    fun group mem => by
      simp only [computeColumnsForCustodyGroup, inRange group mem, ↓reduceIte]
  simp only [getCustodyColumns, chosen, made, bind, Except.bind, pure, Except.pure] at computed
  exact (Except.ok.inj computed).symm

/-- Custody columns exist whenever the choice of the groups succeeds. -/
theorem getCustodyColumns_exists_ok {preset : Preset} {nodeId : NodeID} {count : UInt64}
    {fuel : Nat} {groups : List CustodyIndex}
    (chosen : getCustodyGroups config nodeId count fuel = .ok groups) :
    ∃ columns, getCustodyColumns config preset nodeId count fuel = .ok columns := by
  have inRange := (getCustodyGroups_ok chosen).2.2
  obtain ⟨all, made⟩ := Base.mapM_exists_ok (f := computeColumnsForCustodyGroup config preset)
    (xs := groups) fun group mem => ⟨_, by
      simp only [computeColumnsForCustodyGroup, inRange group mem, ↓reduceIte]
      rfl⟩
  exact ⟨all.flatten, by simp only [getCustodyColumns, chosen, made, bind, Except.bind, pure,
    Except.pure]⟩

/-- Custody columns exist exactly when the choice of the groups succeeds. -/
theorem exists_getCustodyColumns_eq_ok_iff {preset : Preset} {nodeId : NodeID}
    {count : UInt64} {fuel : Nat} :
    (∃ columns, getCustodyColumns config preset nodeId count fuel = .ok columns) ↔
      ∃ groups, getCustodyGroups config nodeId count fuel = .ok groups :=
  ⟨fun ⟨_, computed⟩ => getCustodyColumns_groups computed,
    fun ⟨_, chosen⟩ => getCustodyColumns_exists_ok chosen⟩

/-- The custody columns fail with exactly the error of the choice of the groups. -/
theorem getCustodyColumns_eq_error_iff {preset : Preset} {nodeId : NodeID}
    {count : UInt64} {fuel : Nat} {e : CustodyError} :
    getCustodyColumns config preset nodeId count fuel = .error e ↔
      getCustodyGroups config nodeId count fuel = .error e := by
  cases chosen : getCustodyGroups config nodeId count fuel with
  | error found => simp [getCustodyColumns, chosen, bind, Except.bind, eq_comm]
  | ok groups =>
    -- Once the groups are chosen, the columns of each group exist.
    obtain ⟨columns, computed⟩ := getCustodyColumns_exists_ok (preset := preset) chosen
    simp [computed]

/-- A column is a custody column exactly when a group of the node has that column. -/
theorem mem_getCustodyColumns {preset : Preset} {nodeId : NodeID} {count : UInt64}
    {fuel : Nat} {columns : List ColumnIndex} {groups : List CustodyIndex}
    (computed : getCustodyColumns config preset nodeId count fuel = .ok columns)
    (chosen : getCustodyGroups config nodeId count fuel = .ok groups) (column : ColumnIndex) :
    column ∈ columns ↔ ∃ group ∈ groups, ∃ groupColumns,
      computeColumnsForCustodyGroup config preset group = .ok groupColumns ∧
        column ∈ groupColumns := by
  have inRange := (getCustodyGroups_ok chosen).2.2
  rw [getCustodyColumns_eq computed chosen, List.mem_flatten]
  constructor
  · rintro ⟨groupColumns, held, member⟩
    obtain ⟨group, mem, rfl⟩ := List.mem_map.mp held
    exact ⟨group, mem, _, by simp only [computeColumnsForCustodyGroup, inRange group mem,
      ↓reduceIte], member⟩
  · rintro ⟨group, mem, groupColumns, found, member⟩
    simp only [computeColumnsForCustodyGroup, inRange group mem, ↓reduceIte,
      Except.ok.injEq] at found
    exact ⟨_, List.mem_map.mpr ⟨group, mem, found⟩, member⟩

/-- A node that asks for more groups keeps every custody column it had.

The two searches for groups may run with different fuel. -/
theorem getCustodyColumns_mono {preset : Preset} {nodeId : NodeID} {count count' : UInt64}
    {fuel fuel' : Nat} {columns columns' : List ColumnIndex} (leCount : count ≤ count')
    (computed : getCustodyColumns config preset nodeId count fuel = .ok columns)
    (computed' : getCustodyColumns config preset nodeId count' fuel' = .ok columns') :
    ∀ column ∈ columns, column ∈ columns' := by
  intro column member
  obtain ⟨groups, chosen⟩ := getCustodyColumns_groups computed
  obtain ⟨groups', chosen'⟩ := getCustodyColumns_groups computed'
  obtain ⟨group, mem, groupColumns, found, inGroup⟩ :=
    (mem_getCustodyColumns computed chosen column).mp member
  -- The search for more groups keeps every group that the search for fewer found.
  exact (mem_getCustodyColumns computed' chosen' column).mpr
    ⟨group, getCustodyGroups_mono leCount chosen chosen' group mem, groupColumns, found, inGroup⟩

/-- A node has `count` groups' worth of custody columns, `floor(NUMBER_OF_COLUMNS / N)` each.

Here `N` is the number of custody groups of the configuration. -/
theorem getCustodyColumns_length {preset : Preset} {nodeId : NodeID} {count : UInt64}
    {fuel : Nat} {columns : List ColumnIndex}
    (computed : getCustodyColumns config preset nodeId count fuel = .ok columns) :
    columns.length =
      count.toNat * (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat := by
  obtain ⟨groups, chosen⟩ := getCustodyColumns_groups computed
  rw [getCustodyColumns_eq computed chosen, ← (getCustodyGroups_ok chosen).1, ← List.flatMap_def,
    Base.length_flatMap_eq_mul (k := (preset.NUMBER_OF_COLUMNS /
      config.NUMBER_OF_CUSTODY_GROUPS).toNat) fun _ _ => by simp, Nat.mul_comm]

/-! ## Shared custody columns -/

private abbrev groupColumns (config : Config) (preset : Preset) (group : CustodyIndex) :
    List ColumnIndex :=
  (List.range (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat).map
    fun i => config.NUMBER_OF_CUSTODY_GROUPS * UInt64.ofNat i + group

private theorem filter_flatMap_groupColumns {preset : Preset} (groups other : List CustodyIndex)
    (columns : List ColumnIndex)
    (included : ∀ g ∈ groups, ∀ c ∈ groupColumns config preset g,
      c ∈ columns ↔ g ∈ other) :
    ((groups.flatMap (groupColumns config preset)).filter (fun c => columns.contains c)) =
      (groups.filter (fun g => other.contains g)).flatMap (groupColumns config preset) := by
  induction groups with
  | nil => rfl
  | cons g rest ih =>
    have restIncluded : ∀ x ∈ rest, ∀ c ∈ groupColumns config preset x,
        c ∈ columns ↔ x ∈ other :=
      fun x hx => included x (List.mem_cons_of_mem g hx)
    have tail := ih restIncluded
    have head := included g List.mem_cons_self
    rw [List.flatMap_cons, List.filter_append, tail]
    by_cases belongs : g ∈ other
    · have all : ((groupColumns config preset g).filter (fun c => columns.contains c)) =
          groupColumns config preset g :=
        List.filter_eq_self.mpr fun c hc => List.contains_iff_mem.mpr ((head c hc).mpr belongs)
      rw [all, List.filter_cons_of_pos (List.contains_iff_mem.mpr belongs), List.flatMap_cons]
    · have noneHeld : ((groupColumns config preset g).filter (fun c => columns.contains c)) =
          [] :=
        List.filter_eq_nil_iff.mpr fun c hc held =>
          belongs ((head c hc).mp (List.contains_iff_mem.mp held))
      have excluded : ¬other.contains g := fun held => belongs (List.contains_iff_mem.mp held)
      rw [noneHeld, List.filter_cons_of_neg excluded, List.nil_append]

/-- Let `N` be the number of groups, and `k = floor(NUMBER_OF_COLUMNS / N)`.

The columns of one node that another node also custodies are those of their shared groups.

Each shared group `g` gives `N * i + g` for `i < k`, in the order of the first node's groups. -/
theorem getCustodyColumns_filter_shared {preset : Preset} {node1 node2 : NodeID}
    {count1 count2 : UInt64} {fuel1 fuel2 : Nat}
    {groups1 groups2 : List CustodyIndex} {columns1 columns2 : List ColumnIndex}
    (computed1 : getCustodyColumns config preset node1 count1 fuel1 = .ok columns1)
    (chosen1 : getCustodyGroups config node1 count1 fuel1 = .ok groups1)
    (computed2 : getCustodyColumns config preset node2 count2 fuel2 = .ok columns2)
    (chosen2 : getCustodyGroups config node2 count2 fuel2 = .ok groups2) :
    columns1.filter (fun c => columns2.contains c) =
      ((groups1.filter (fun group => groups2.contains group)).map fun group =>
        (List.range (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat).map
          fun i => config.NUMBER_OF_CUSTODY_GROUPS * UInt64.ofNat i + group).flatten := by
  have select : ∀ g ∈ groups1, ∀ c ∈ groupColumns config preset g, c ∈ columns2 ↔ g ∈ groups2 := by
    intro g hg c hc
    have calculated : computeColumnsForCustodyGroup config preset g =
        .ok (groupColumns config preset g) :=
      computeColumnsForCustodyGroup_eq_ok ((getCustodyGroups_ok chosen1).2.2 g hg)
    have residue := ((mem_computeColumnsForCustodyGroup calculated c).mp hc).2
    constructor
    · intro held
      obtain ⟨other, member, _, otherOk, inOther⟩ :=
        (mem_getCustodyColumns computed2 chosen2 c).mp held
      have otherResidue := ((mem_computeColumnsForCustodyGroup otherOk c).mp inOther).2
      have same : other = g := UInt64.toNat_inj.mp (otherResidue.symm.trans residue)
      exact same ▸ member
    · intro held
      exact (mem_getCustodyColumns computed2 chosen2 c).mpr ⟨g, held, _, calculated, hc⟩
  have expanded : columns1 = groups1.flatMap (groupColumns config preset) := by
    rw [List.flatMap_def]
    exact getCustodyColumns_eq computed1 chosen1
  rw [expanded, ← List.flatMap_def]
  exact filter_flatMap_groupColumns groups1 groups2 columns2 select

/-- Two nodes share `floor(NUMBER_OF_COLUMNS / N)` custody columns for each shared group.

Here `N` is the number of custody groups of the configuration. -/
theorem getCustodyColumns_filter_shared_length {preset : Preset} {node1 node2 : NodeID}
    {count1 count2 : UInt64} {fuel1 fuel2 : Nat}
    {groups1 groups2 : List CustodyIndex} {columns1 columns2 : List ColumnIndex}
    (computed1 : getCustodyColumns config preset node1 count1 fuel1 = .ok columns1)
    (chosen1 : getCustodyGroups config node1 count1 fuel1 = .ok groups1)
    (computed2 : getCustodyColumns config preset node2 count2 fuel2 = .ok columns2)
    (chosen2 : getCustodyGroups config node2 count2 fuel2 = .ok groups2) :
    (columns1.filter (fun c => columns2.contains c)).length =
      (groups1.filter (fun group => groups2.contains group)).length *
        (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat := by
  rw [getCustodyColumns_filter_shared computed1 chosen1 computed2 chosen2, ← List.flatMap_def,
    Base.length_flatMap_eq_mul (k := (preset.NUMBER_OF_COLUMNS /
      config.NUMBER_OF_CUSTODY_GROUPS).toNat) fun _ _ => by simp, Nat.mul_comm]

/-! ## Distinct custody columns -/

/-- Let `N` be the number of groups, and `k = floor(NUMBER_OF_COLUMNS / N)`.

For `i < k`, the column `N * i + g` of a group `g` below `N` does not wrap around `2^64`. -/
private theorem toNat_groupColumn {preset : Preset} {group : CustodyIndex}
    (inRange : group < config.NUMBER_OF_CUSTODY_GROUPS) {i : Nat}
    (below : i < (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat) :
    (config.NUMBER_OF_CUSTODY_GROUPS * UInt64.ofNat i + group).toNat =
      config.NUMBER_OF_CUSTODY_GROUPS.toNat * i + group.toNat := by
  have hg' := UInt64.lt_iff_toNat_lt.mp inRange
  have hC := UInt64.toNat_lt preset.NUMBER_OF_COLUMNS
  have hM : config.NUMBER_OF_CUSTODY_GROUPS.toNat *
      (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat ≤
      preset.NUMBER_OF_COLUMNS.toNat := by
    rw [UInt64.toNat_div]
    exact Nat.mul_div_le _ _
  have hlt : config.NUMBER_OF_CUSTODY_GROUPS.toNat * i + group.toNat <
      config.NUMBER_OF_CUSTODY_GROUPS.toNat *
        (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat :=
    calc _ < config.NUMBER_OF_CUSTODY_GROUPS.toNat * (i + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          omega
      _ ≤ _ := Nat.mul_le_mul_left _ below
  have hi' : config.NUMBER_OF_CUSTODY_GROUPS.toNat * i < 2 ^ 64 := by omega
  have hi'' : i < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · omega
    · exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left i (by omega)) hi'
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hi'',
    Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt (by omega)]

/-- The custody columns of a node are distinct. -/
theorem getCustodyColumns_nodup {preset : Preset} {nodeId : NodeID} {count : UInt64}
    {fuel : Nat} {columns : List ColumnIndex}
    (computed : getCustodyColumns config preset nodeId count fuel = .ok columns) :
    columns.Nodup := by
  obtain ⟨groups, chosen⟩ := getCustodyColumns_groups computed
  obtain ⟨_, sorted, inRange⟩ := getCustodyGroups_ok chosen
  have found : ∀ group ∈ groups, computeColumnsForCustodyGroup config preset group =
      .ok ((List.range (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat).map
        fun i => config.NUMBER_OF_CUSTODY_GROUPS * UInt64.ofNat i + group) := fun group mem => by
    simp only [computeColumnsForCustodyGroup, inRange group mem, ↓reduceIte]
  rw [getCustodyColumns_eq computed chosen, List.Nodup, List.pairwise_flatten]
  refine ⟨?_, ?_⟩
  · -- The columns of one group are distinct: column `N * i + g` gives back `i`.
    intro groupColumns held
    obtain ⟨group, mem, rfl⟩ := List.mem_map.mp held
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun {i j} memI memJ lt same => ?_
    have valI := toNat_groupColumn (inRange group mem) (List.mem_range.mp memI)
    have valJ := toNat_groupColumn (inRange group mem) (List.mem_range.mp memJ)
    rw [same, valJ] at valI
    have pos : 0 < config.NUMBER_OF_CUSTODY_GROUPS.toNat := by
      have := UInt64.lt_iff_toNat_lt.mp (inRange group mem)
      omega
    have := Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel valI)
    omega
  · -- Columns of distinct groups differ: each column gives back its group, as its residue.
    rw [List.pairwise_map]
    refine sorted.imp_of_mem fun {a b} memA memB lt => ?_
    intro column inA other inB same
    subst same
    have resA := ((mem_computeColumnsForCustodyGroup (found a memA) column).mp inA).2
    have resB := ((mem_computeColumnsForCustodyGroup (found b memB) column).mp inB).2
    exact UInt64.ne_of_lt lt (UInt64.toNat_inj.mp (resA.symm.trans resB))

/-! ## The custody column bits -/

/-- Custody column bits come from a choice of groups that succeeds. -/
theorem getCustodyColumnBits_groups {preset : Preset} {nodeId : NodeID} {count : UInt64}
    {fuel : Nat} {bits : Serialization.Ssz.Bitvector preset.NUMBER_OF_COLUMNS.toNat}
    (computed : getCustodyColumnBits config preset nodeId count fuel = .ok bits) :
    ∃ groups, getCustodyGroups config nodeId count fuel = .ok groups := by
  simp only [getCustodyColumnBits, bind, Except.bind] at computed
  split at computed
  · cases computed
  · exact getCustodyColumns_groups (by assumption)

/-- A custody column bit is set exactly when a group of the node has that column. -/
theorem getCustodyColumnBits_getElem_iff {preset : Preset} {nodeId : NodeID} {count : UInt64}
    {fuel : Nat} {bits : Serialization.Ssz.Bitvector preset.NUMBER_OF_COLUMNS.toNat}
    {groups : List CustodyIndex}
    (computed : getCustodyColumnBits config preset nodeId count fuel = .ok bits)
    (chosen : getCustodyGroups config nodeId count fuel = .ok groups)
    (column : Fin preset.NUMBER_OF_COLUMNS.toNat) :
    bits.bits[column] = true ↔ ∃ group ∈ groups, ∃ columns,
      computeColumnsForCustodyGroup config preset group = .ok columns ∧
        UInt64.ofNat column ∈ columns := by
  simp only [getCustodyColumnBits, bind, Except.bind] at computed
  split at computed
  · cases computed
  · rename_i columns made
    obtain rfl := (Except.ok.inj computed).symm
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, List.contains_iff_mem]
    exact mem_getCustodyColumns made chosen _

/-- Let `N` be the number of custody groups of the configuration.

Let `C` be the number of columns.

A custody column bit is set exactly when the column is below `N * (C / N)`.

It also needs a residue modulo `N` among the groups of the node. -/
theorem getCustodyColumnBits_getElem_iff_mod {preset : Preset} {nodeId : NodeID} {count : UInt64}
    {fuel : Nat} {bits : Serialization.Ssz.Bitvector preset.NUMBER_OF_COLUMNS.toNat}
    {groups : List CustodyIndex}
    (computed : getCustodyColumnBits config preset nodeId count fuel = .ok bits)
    (chosen : getCustodyGroups config nodeId count fuel = .ok groups)
    (column : Fin preset.NUMBER_OF_COLUMNS.toNat) :
    bits.bits[column] = true ↔ column.val < config.NUMBER_OF_CUSTODY_GROUPS.toNat *
        (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat ∧
      ∃ group ∈ groups, column.val % config.NUMBER_OF_CUSTODY_GROUPS.toNat = group.toNat := by
  have noWrap : (UInt64.ofNat column.val).toNat = column.val :=
    Nat.mod_eq_of_lt (Nat.lt_trans column.isLt (UInt64.toNat_lt _))
  rw [getCustodyColumnBits_getElem_iff computed chosen column]
  have inRange := (getCustodyGroups_ok chosen).2.2
  constructor
  · rintro ⟨group, mem, columns, found, member⟩
    have := (mem_computeColumnsForCustodyGroup found _).mp member
    rw [noWrap] at this
    exact ⟨this.1, group, mem, this.2⟩
  · rintro ⟨below, group, mem, residue⟩
    have found : computeColumnsForCustodyGroup config preset group =
        .ok (((List.range (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat).map
          fun i => config.NUMBER_OF_CUSTODY_GROUPS * UInt64.ofNat i + group)) := by
      simp only [computeColumnsForCustodyGroup, inRange group mem, ↓reduceIte]
    refine ⟨group, mem, _, found, ?_⟩
    rw [mem_computeColumnsForCustodyGroup found, noWrap]
    exact ⟨below, residue⟩

end EthLib.Consensus.DataAvailability
