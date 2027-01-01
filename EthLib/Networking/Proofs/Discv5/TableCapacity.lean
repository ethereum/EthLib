module

public import EthLib.Networking.Discv5.Table
public import Mathlib.Logic.Relation
import EthLib.Base.Proofs.ByteOrder
import EthLib.Networking.Proofs.Discv5.Distance
import EthLib.Networking.Proofs.Discv5.Table
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Proofs: discv5 routing table bucket capacity

In a discv5 routing table, bucket `i` holds node IDs at logarithmic distance `i + 1`.

Only `2^i` distinct node IDs fall in bucket `i`, so occupancy is at most `min 16 (2^i)`.

Every occupancy profile between the current sizes and that bound is reachable.

In particular, buckets 0 through 4 hold at most 16 distinct node IDs and never ask to revalidate.
-/

@[expose] public section

namespace EthLib.Networking.Discv5

open EthLib.Base
open EthLib.Networking.Proofs.Discv5.Distance

private abbrev BucketIdx : Type := Fin BUCKET_COUNT

/-- A node ID falls in bucket `i` exactly when its XOR distance lies in `[2^i, 2^(i + 1))`. -/
private theorem bucketIndex_iff_distance_range {x y : NodeId} {i : BucketIdx} :
    bucketIndex x y = some i ↔ 2 ^ i.val ≤ distance x y ∧ distance x y < 2 ^ i.val * 2 := by
  rw [bucketIndex_eq_some_iff, ← Nat.pow_succ, distance_lt_two_pow_iff,
    ← Nat.not_lt, distance_lt_two_pow_iff]
  omega

/-- XOR distance from a fixed node ID is injective. -/
private theorem distance_injective (x : NodeId) : Function.Injective (distance x) := by
  intro a b h
  unfold distance at h
  have z := congrArg (fun n => ByteOrder.ofBE x.toList ^^^ n) h
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at z
  exact ByteOrder.ofBE_toList_injective z

private def bucketOffset (x : NodeId) (i : BucketIdx) (a : NodeId) : Nat :=
  distance x a - 2 ^ i.val

/-- At most `2^i` distinct node IDs map to bucket `i`. -/
private theorem nodup_length_le_two_pow {ids : List NodeId} {x : NodeId} {i : BucketIdx}
    (nd : ids.Nodup) (atI : ∀ a ∈ ids, bucketIndex x a = some i) :
    ids.length ≤ 2 ^ i.val := by
  have hn : (ids.map (bucketOffset x i)).Nodup := by
    apply nd.map_on
    intro a ha b hb e
    have := (bucketIndex_iff_distance_range.mp (atI a ha)).1
    have := (bucketIndex_iff_distance_range.mp (atI b hb)).1
    apply distance_injective x
    unfold bucketOffset at e
    omega
  have sub : ids.map (bucketOffset x i) ⊆ List.range (2 ^ i.val) := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
    have := bucketIndex_iff_distance_range.mp (atI a ha)
    rw [List.mem_range]
    unfold bucketOffset
    omega
  simpa using hn.length_le_of_subset sub

private def nodeIdAt (x : NodeId) (i : BucketIdx) (k : Nat) : NodeId :=
  ByteOrder.toBE 32 (ByteOrder.ofBE x.toList ^^^ (2 ^ i.val + k))

/-- The constructed node ID has the exact requested XOR distance. -/
private theorem distance_nodeIdAt (x : NodeId) (i : BucketIdx) {k : Nat} (h : k < 2 ^ i.val) :
    distance x (nodeIdAt x i k) = 2 ^ i.val + k := by
  have hi : i.val + 1 ≤ 256 := i.isLt
  have lim := Nat.pow_le_pow_right (n := 2) (by decide) hi
  rw [Nat.pow_succ] at lim
  have small : ByteOrder.ofBE x.toList < 2 ^ 256 := ByteOrder.ofBE_toList_lt x
  have hm : ByteOrder.ofBE x.toList ^^^ (2 ^ i.val + k) < 256 ^ 32 :=
    Nat.xor_lt_two_pow small (by omega)
  unfold distance nodeIdAt
  rw [ByteOrder.ofBE_toBE_of_lt hm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- When fewer than `2^i` IDs are taken, there is a fresh node ID for bucket `i`. -/
private theorem exists_fresh_nodeId (ids : List NodeId) (x : NodeId) (i : BucketIdx)
    (h : ids.length < 2 ^ i.val) : ∃ y, bucketIndex x y = some i ∧ y ∉ ids := by
  by_contra no
  have sub : List.range (2 ^ i.val) ⊆ ids.map (bucketOffset x i) := by
    intro k hk
    have p := List.mem_range.mp hk
    have e := distance_nodeIdAt x i p
    have hi : bucketIndex x (nodeIdAt x i k) = some i :=
      bucketIndex_iff_distance_range.mpr (by omega)
    have mem : nodeIdAt x i k ∈ ids := Classical.byContradiction fun u => no ⟨_, hi, u⟩
    exact List.mem_map.mpr ⟨_, mem, by simp [bucketOffset, e]⟩
  have a := List.nodup_range.length_le_of_subset sub
  simp only [List.length_range, List.length_map] at a
  omega

private def bucketSize (t : Table) (i : BucketIdx) : Nat :=
  t.buckets[i].entries.length

private def TableWellFormed (t : Table) : Prop :=
  (∀ i : BucketIdx, (t.buckets[i].entries.map Entry.id).Nodup) ∧
    ∀ i : BucketIdx, ∀ e ∈ t.buckets[i].entries, bucketIndex t.self e.id = some i

private def InsertStep (t u : Table) : Prop :=
  ∃ e, t.insert e = .updated u

private abbrev InsertRun : Table → Table → Prop :=
  Relation.ReflTransGen InsertStep

/-- One updated insertion preserves well-formedness and never shrinks any bucket. -/
private theorem insertStep_preserves {t u : Table} (ok : TableWellFormed t) (h : InsertStep t u) :
    TableWellFormed u ∧ ∀ i, bucketSize t i ≤ bucketSize u i := by
  obtain ⟨e, ins⟩ := h
  have pos := Table.bucketIndex_of_mem_insert ok.2 ins
  suffices ∀ i : BucketIdx, (u.buckets[i].entries.map Entry.id).Nodup ∧
      bucketSize t i ≤ bucketSize u i from
    ⟨⟨fun i => (this i).1, pos⟩, fun i => (this i).2⟩
  intro j
  unfold Table.insert at ins
  cases atI : bucketIndex t.self e.id with
  | none =>
    rw [atI] at ins
    cases ins
    exact ⟨ok.1 j, le_rfl⟩
  | some i =>
    simp only [atI] at ins
    cases m : t.buckets[i].insert e with
    | full o => rw [m] at ins; cases ins
    | updated b =>
      rw [m] at ins
      cases ins
      change (((t.buckets.set i b)[j.val]).entries.map Entry.id).Nodup ∧
        t.buckets[j.val].entries.length ≤ (t.buckets.set i b)[j.val].entries.length
      by_cases eq : i = j
      · subst j
        simp only [Vector.getElem_set_self]
        refine ⟨Bucket.nodup_of_insert_eq_updated (ok.1 i) m, ?_⟩
        by_cases old : ∃ a ∈ t.buckets[i].entries, a.id = e.id
        · obtain ⟨a, ha, ea⟩ := old
          obtain ⟨b', h', ent⟩ := Bucket.entries_insert_of_mem (ok.1 i) ha ea
          rw [m] at h'; cases h'
          rw [ent, List.length_append, List.length_erase_of_mem ha]
          simp; omega
        · have absent : ∀ a ∈ t.buckets[i].entries, a.id ≠ e.id :=
            fun a ha ea => old ⟨a, ha, ea⟩
          have room : t.buckets[i].entries.length < K_BUCKET_SIZE := by
            by_contra nr
            have he := le_antisymm t.buckets[i].length_le (Nat.le_of_not_lt nr)
            obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
              (show t.buckets[i].entries.head?.isSome from by
                simp
                intro hnil
                rw [show t.buckets[i].entries = [] from hnil] at he
                cases he)
            have q := Bucket.insert_eq_full_iff.mpr ⟨absent, he, ha⟩
            rw [m] at q; cases q
          obtain ⟨b', h', ent⟩ := Bucket.entries_insert_of_forall_ne absent room
          rw [m] at h'; cases h'
          simp [ent]
      · have ne : i.val ≠ j.val := fun h => eq (Fin.ext h)
        simp only [Vector.getElem_set_ne _ _ ne]
        exact ⟨ok.1 j, le_rfl⟩

/-- Every bucket of a well-formed table holds at most `min K_BUCKET_SIZE (2^i)` entries. -/
private theorem bucketSize_le_cap {t : Table} (h : TableWellFormed t) (i : BucketIdx) :
    bucketSize t i ≤ min K_BUCKET_SIZE (2 ^ i.val) := by
  refine le_min t.buckets[i].length_le ?_
  have g : ∀ a ∈ t.buckets[i].entries.map Entry.id, bucketIndex t.self a = some i := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact h.2 i e he
  simpa [bucketSize] using nodup_length_le_two_pow (h.1 i) g

/-- A well-formed table asks to revalidate in bucket `i` iff it is full and `5 ≤ i`. -/
private theorem exists_insert_eq_full_iff_wellFormed {t : Table} (h : TableWellFormed t)
    (i : BucketIdx) :
    (∃ e o : Entry, bucketIndex t.self e.id = some i ∧ t.insert e = .full o) ↔
      bucketSize t i = K_BUCKET_SIZE ∧ 5 ≤ i.val := by
  constructor
  · rintro ⟨e, o, p, m⟩
    unfold Table.insert at m; simp only [p] at m
    cases b : t.buckets[i].insert e with
    | updated r => rw [b] at m; cases m
    | full v =>
      obtain ⟨absent, sz, _⟩ := Bucket.insert_eq_full_iff.mp b
      have hn : (e.id :: t.buckets[i].entries.map Entry.id).Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, h.1 i⟩
        intro he
        obtain ⟨z, hz, eq⟩ := List.mem_map.mp he
        exact absent z hz eq
      have g : ∀ a ∈ e.id :: t.buckets[i].entries.map Entry.id,
          bucketIndex t.self a = some i := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | hh
        · exact p
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hh
        exact h.2 i z hz
      have le := nodup_length_le_two_pow hn g
      rw [List.length_cons, List.length_map, sz] at le
      refine ⟨sz, ?_⟩
      by_contra small
      have r := Nat.pow_le_pow_right (n := 2) (i := i.val) (j := 4) (by decide) (by omega)
      exact absurd (le.trans r) (by decide)
  · rintro ⟨sz, big⟩
    unfold bucketSize at sz
    have lim := Nat.pow_le_pow_right (n := 2) (by decide) big
    obtain ⟨a, pa, abs⟩ := exists_fresh_nodeId (t.buckets[i].entries.map Entry.id) t.self i
      (by rw [List.length_map, sz]; exact lt_of_lt_of_le (by decide) lim)
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp
      (show t.buckets[i].entries.head?.isSome from by
        simp
        intro hnil
        rw [show t.buckets[i].entries = [] from hnil] at sz
        cases sz)
    let e : Entry := { id := a, record := .list [], verified := false }
    have hb : t.buckets[i].insert e = .full o := Bucket.insert_eq_full_iff.mpr
      ⟨fun x hx e => abs (List.mem_map.mpr ⟨x, hx, e⟩), sz, ho⟩
    refine ⟨e, o, pa, ?_⟩
    have atI : bucketIndex t.self e.id = some i := pa
    unfold Table.insert; simp only [atI, hb]; rfl

/-- Any bucket below its capacity can grow by one in a single insertion step. -/
private theorem exists_insertStep_grow (t : Table) (i : BucketIdx)
    (h : bucketSize t i < min K_BUCKET_SIZE (2 ^ i.val)) :
    ∃ u, InsertStep t u ∧ ∀ j, bucketSize u j = bucketSize t j + if i = j then 1 else 0 := by
  obtain ⟨room, sm⟩ := lt_min_iff.mp h
  obtain ⟨a, pa, abs⟩ := exists_fresh_nodeId (t.buckets[i].entries.map Entry.id) t.self i
    (by rw [List.length_map]; exact sm)
  let e : Entry := { id := a, record := .list [], verified := false }
  have atI : bucketIndex t.self e.id = some i := pa
  have free : ∀ x ∈ t.buckets[i].entries, x.id ≠ e.id :=
    fun x hx eq => abs (List.mem_map.mpr ⟨x, hx, eq⟩)
  obtain ⟨b, hb, ent⟩ := Bucket.entries_insert_of_forall_ne free room
  refine ⟨{ t with buckets := t.buckets.set i b }, ⟨e, ?_⟩, ?_⟩
  · unfold Table.insert; simp only [atI, hb]; rfl
  intro j
  change (t.buckets.set i b)[j.val].entries.length = _
  by_cases eq : i = j
  · subst j
    rw [Vector.getElem_set_self, ent, List.length_append, ite_eq_left rfl]
    rfl
  · have ne : i.val ≠ j.val := fun h => eq (Fin.ext h)
    rw [Vector.getElem_set_ne _ _ ne, ite_eq_right eq,
      Nat.add_zero]
    rfl

/-- Any sequence of updated insertions preserves well-formedness and bucket size monotonicity. -/
private theorem insertRun_preserves {t u : Table} (v : TableWellFormed t) (r : InsertRun t u) :
    TableWellFormed u ∧ ∀ i, bucketSize t i ≤ bucketSize u i := by
  induction r with
  | refl => exact ⟨v, fun _ => le_rfl⟩
  | tail _ e ih =>
    have h := insertStep_preserves ih.1 e
    exact ⟨h.1, fun i => (ih.2 i).trans (h.2 i)⟩

/-- Every occupancy profile between current sizes and bucket capacities is reachable. -/
private theorem exists_insertRun_of_profile (n : BucketIdx → Nat)
    (capN : ∀ i, n i ≤ min K_BUCKET_SIZE (2 ^ i.val))
    (t : Table) (lo : ∀ i, bucketSize t i ≤ n i) :
    ∃ u, InsertRun t u ∧ ∀ i, bucketSize u i = n i := by
  suffices ∀ m : Nat, ∀ v : Table, (∀ i, bucketSize v i ≤ n i) →
      (∑ i, n i) ≤ (∑ i, bucketSize v i) + m → ∃ u, InsertRun v u ∧ ∀ i, bucketSize u i = n i from
    this (∑ i, n i) t lo (by omega)
  intro m
  induction m with
  | zero =>
    intro v low lim
    rw [Nat.add_zero] at lim
    refine ⟨v, .refl, ?_⟩
    intro i
    by_contra ne
    exact absurd (Finset.sum_lt_sum (s := Finset.univ) (f := bucketSize v) (g := n)
      (fun j _ => low j) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (low i) ne⟩) (not_lt_of_ge lim)
  | succ m ih =>
    intro v low lim
    by_cases eq : ∀ i, bucketSize v i = n i
    · exact ⟨v, .refl, eq⟩
    obtain ⟨i, ne⟩ := not_forall.mp eq
    have lt := lt_of_le_of_ne (low i) ne
    obtain ⟨w, st, up⟩ := exists_insertStep_grow v i (lt_of_lt_of_le lt (capN i))
    have lw : ∀ j, bucketSize w j ≤ n j := by
      intro j
      rw [up]
      by_cases e : i = j
      · subst j; rw [ite_eq_left rfl]; exact lt
      · rw [ite_eq_right e, Nat.add_zero]; exact low j
    have tot : (∑ j, bucketSize w j) = (∑ j, bucketSize v j) + 1 := by
      simp only [up, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq]; simp
    obtain ⟨u, r, o⟩ := ih w lw (by rw [tot]; omega)
    exact ⟨u, .head st r, o⟩

/-- The empty table is well-formed. -/
private theorem tableWellFormed_empty (self : NodeId) : TableWellFormed (Table.empty self) := by
  change (∀ i : BucketIdx, (((Vector.replicate BUCKET_COUNT Bucket.empty)[i.val]).entries.map
    Entry.id).Nodup) ∧ _
  constructor
  · intro i
    rw [Vector.getElem_replicate]
    exact List.nodup_nil
  · intro i x h
    change x ∈ (Vector.replicate BUCKET_COUNT Bucket.empty)[i.val].entries at h
    rw [Vector.getElem_replicate] at h
    cases h

/-- Reachable bucket occupancies are exactly those between current sizes and `min 16 (2^i)`. -/
theorem Table.reachable_bucket_lengths_iff (self : NodeId) (t : Table)
    -- The table was reached from the empty table by updated insertions.
    (reachable : Relation.ReflTransGen
      (fun a b : Table => ∃ e, a.insert e = .updated b) (Table.empty self) t)
    -- Take any target occupancy profile across all buckets.
    (n : Fin BUCKET_COUNT → Nat) :
    -- Some sequence of updated insertions reaches that profile.
    (∃ u, Relation.ReflTransGen (fun a b : Table => ∃ e, a.insert e = .updated b) t u ∧
      ∀ i : Fin BUCKET_COUNT, (u.buckets.get i).entries.length = n i) ↔
    -- Exactly when every bucket target lies between its current size and `min K_BUCKET_SIZE (2^i)`.
    ∀ i : Fin BUCKET_COUNT, (t.buckets.get i).entries.length ≤ n i ∧
      n i ≤ min K_BUCKET_SIZE (2 ^ i.val) := by
  have v := (insertRun_preserves (tableWellFormed_empty self) reachable).1
  constructor
  · rintro ⟨u, r, p⟩ i
    rw [← p i]
    have uok := insertRun_preserves v r
    exact ⟨uok.2 i, bucketSize_le_cap uok.1 i⟩
  · intro h
    exact exists_insertRun_of_profile n (fun i => (h i).2) t (fun i => (h i).1)

/-- A reachable table asks to revalidate in bucket `i` iff the bucket is full and `5 ≤ i`. -/
theorem Table.exists_insert_eq_full_iff (self : NodeId) (t : Table)
    -- The table was reached from the empty table by updated insertions.
    (reachable : Relation.ReflTransGen
      (fun a b : Table => ∃ e, a.insert e = .updated b) (Table.empty self) t)
    -- Take any bucket index.
    (i : Fin BUCKET_COUNT) :
    -- Some insertion targeting bucket `i` asks to revalidate an entry.
    (∃ e o : Entry, bucketIndex t.self e.id = some i ∧ t.insert e = .full o) ↔
    -- Exactly when the bucket holds `K_BUCKET_SIZE` entries and its index is at least 5.
    (t.buckets.get i).entries.length = K_BUCKET_SIZE ∧ 5 ≤ i.val := by
  have v := (insertRun_preserves (tableWellFormed_empty self) reachable).1
  exact exists_insert_eq_full_iff_wellFormed v i

end EthLib.Networking.Discv5
