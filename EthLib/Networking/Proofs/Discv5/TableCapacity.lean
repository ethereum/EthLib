module

public import EthLib.Networking.Discv5.Table
import EthLib.Networking.Proofs.Discv5.Distance
import EthLib.Networking.Proofs.Discv5.Table

/-!
# `Networking.Proofs.Discv5.TableCapacity`

Bucket `i` of a discv5 node table holds the IDs at logarithmic distance `i + 1`, `2^i` of them.

With distinct IDs, all at its distance, it holds at most `2^i` entries.

Then buckets 0 to 4 never ask to revalidate, and bucket `i ≥ 5` asks exactly when it is full.

The table is that of section [Node Table][node-table] of `discv5-theory.md`.

[node-table]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/discovery/discv5/discv5-theory.md#node-table
-/

@[expose] public section

namespace EthLib.Networking.Discv5

open EthLib.Base
open EthLib.Networking.Proofs.Discv5.Distance
open EthLib.Networking.Proofs.Discv5.Identity

/-- A node ID falls in bucket `i` exactly when its XOR distance lies in `[2^i, 2^(i + 1))`. -/
private theorem bucketIndex_iff_distance_range {x y : NodeId} {i : Fin BUCKET_COUNT} :
    bucketIndex x y = some i ↔ 2 ^ i.val ≤ distance x y ∧ distance x y < 2 ^ i.val * 2 := by
  rw [bucketIndex_eq_some_iff, ← Nat.pow_succ, distance_lt_two_pow_iff,
    ← Nat.not_lt, distance_lt_two_pow_iff]
  omega

/-- The distance from a fixed node ID is injective. -/
private theorem distance_injective (x : NodeId) : Function.Injective (distance x) := fun a b h => by
  rw [← distance_eq_zero_iff, ← distance_xor_distance a x b, distance_comm a x, h,
    Nat.xor_self]

private def bucketOffset (x : NodeId) (i : Fin BUCKET_COUNT) (a : NodeId) : Nat :=
  distance x a - 2 ^ i.val

/-- At most `2^i` distinct node IDs map to bucket `i`. -/
private theorem nodup_length_le_two_pow {ids : List NodeId} {x : NodeId} {i : Fin BUCKET_COUNT}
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

private def nodeIdAt (x : NodeId) (i : Fin BUCKET_COUNT) (k : Nat) : NodeId :=
  ByteOrder.toBE 32 (ByteOrder.ofBE x.toList ^^^ (2 ^ i.val + k))

/-- The constructed node ID has the exact requested XOR distance. -/
private theorem distance_nodeIdAt (x : NodeId) (i : Fin BUCKET_COUNT) {k : Nat}
    (h : k < 2 ^ i.val) :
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
private theorem exists_fresh_nodeId (ids : List NodeId) (x : NodeId) (i : Fin BUCKET_COUNT)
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

/-- A bucket with distinct IDs, all at bucket index `i`, holds at most `2^i` entries. -/
theorem Bucket.length_le_two_pow {b : Bucket} {self : NodeId} {i : Fin BUCKET_COUNT}
    -- No two entries of the bucket have the same ID.
    (nodup : (b.entries.map (·.id)).Nodup)
    -- Every entry of the bucket has bucket index `i`.
    (placed : ∀ x ∈ b.entries, bucketIndex self x.id = some i) :
    b.entries.length ≤ 2 ^ i.val := by
  simpa using nodup_length_le_two_pow nodup (by simpa using placed)

/-- A bucket asks to revalidate on some insertion exactly when it is full and `5 ≤ i`.

Buckets 0 to 4 hold at most `2^4 = 16` node IDs, so a full one has no room for a new ID. -/
theorem Table.exists_insert_eq_full_iff {t : Table} {i : Fin BUCKET_COUNT}
    -- No two entries of bucket `i` have the same ID.
    (nodup : (t.buckets[i].entries.map (·.id)).Nodup)
    -- Every entry of bucket `i` has bucket index `i`.
    (placed : ∀ x ∈ t.buckets[i].entries, bucketIndex t.self x.id = some i) :
    -- Some node of bucket `i`, once seen, makes the table ask to revalidate an entry.
    (∃ e oldest : Entry, bucketIndex t.self e.id = some i ∧ t.insert e = .full oldest) ↔
    -- Exactly when bucket `i` holds `K_BUCKET_SIZE` entries and its index is at least 5.
    t.buckets[i].entries.length = K_BUCKET_SIZE ∧ 5 ≤ i.val := by
  constructor
  · rintro ⟨e, o, p, m⟩
    unfold Table.insert at m
    simp only [p] at m
    cases b : t.buckets[i].insert e with
    | updated r => rw [b] at m; cases m
    | full v =>
      obtain ⟨absent, sz, _⟩ := Bucket.insert_eq_full_iff.mp b
      -- The new ID and the 16 entries are 17 distinct IDs of bucket `i`.
      have hn : (e.id :: t.buckets[i].entries.map (·.id)).Nodup :=
        List.nodup_cons.mpr ⟨fun he => by
          obtain ⟨z, hz, eq⟩ := List.mem_map.mp he
          exact absent z hz eq, nodup⟩
      have g : ∀ a ∈ e.id :: t.buckets[i].entries.map (·.id), bucketIndex t.self a = some i := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | hh
        · exact p
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hh
        exact placed z hz
      have le := nodup_length_le_two_pow hn g
      rw [List.length_cons, List.length_map, sz] at le
      refine ⟨sz, ?_⟩
      by_contra small
      have r := Nat.pow_le_pow_right (n := 2) (i := i.val) (j := 4) (by decide) (by omega)
      exact absurd (le.trans r) (by decide)
  · rintro ⟨sz, big⟩
    have lim := Nat.pow_le_pow_right (n := 2) (by decide) big
    -- Bucket `i` has `2^i ≥ 32` IDs, so one is not in the 16 entries.
    obtain ⟨a, pa, abs⟩ := exists_fresh_nodeId (t.buckets[i].entries.map (·.id)) t.self i
      (by rw [List.length_map, sz]; exact lt_of_lt_of_le (by decide) lim)
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp
      ((List.isSome_head? (l := t.buckets[i].entries)).mpr fun hnil => by rw [hnil] at sz; cases sz)
    let e : Entry := { id := a, record := .list [], verified := false }
    have hb : t.buckets[i].insert e = .full o := Bucket.insert_eq_full_iff.mpr
      ⟨fun x hx e => abs (List.mem_map.mpr ⟨x, hx, e⟩), sz, ho⟩
    refine ⟨e, o, pa, ?_⟩
    have atI : bucketIndex t.self e.id = some i := pa
    unfold Table.insert
    simp only [atI, hb]
    rfl

end EthLib.Networking.Discv5
