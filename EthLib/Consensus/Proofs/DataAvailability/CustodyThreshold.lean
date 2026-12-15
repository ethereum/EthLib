module

public import EthLib.Consensus.Proofs.DataAvailability.Custody
import EthLib.Base.Proofs.List

/-!
# Proofs: custody groups that at least `t` of `k` nodes hold

Two bounds limit how many of `G` custody groups at least `t` of `k` nodes hold.

They see the assignment only through the sum of the nodes' group counts.

The upper bound needs `0 < t`.

When `0 < t ≤ k` and each node holds `c` groups, some assignment reaches each count between them.

A node whose groups come from a successful selection holds the number of groups it asked for.
-/

@[expose] public section

namespace EthLib.Consensus.DataAvailability

open Base

variable {config : Config}

/-- The number of groups below `G` that a node holds, given the test of whether it holds one. -/
def heldGroupCount (G : Nat) (holds : Nat → Bool) : Nat :=
  (List.range G).countP holds

/-- The number of the first `k` nodes that hold group `g`. -/
def custodyDegree (k : Nat) (assigned : Nat → Nat → Bool) (g : Nat) : Nat :=
  (List.range k).countP fun i => assigned i g

/-- The number of pairs of one of the first `k` nodes and a group below `G` that it holds. -/
def custodySlotCount (G k : Nat) (assigned : Nat → Nat → Bool) : Nat :=
  ((List.range k).map fun i => heldGroupCount G (assigned i)).sum

/-- The number of groups below `G` that at least `t` of the first `k` nodes hold. -/
def custodyGroupThresholdCount (G k t : Nat) (assigned : Nat → Nat → Bool) : Nat :=
  (List.range G).countP fun g => decide (t ≤ custodyDegree k assigned g)

/-! ## The two bounds -/

-- The degrees of the groups and the group counts of the nodes both count the slots.
private theorem sum_custodyDegree (G k : Nat) (assigned : Nat → Nat → Bool) :
    ((List.range G).map (custodyDegree k assigned)).sum = custodySlotCount G k assigned := by
  calc
    _ = ((List.range G).map fun g =>
        ((List.range k).map fun i => if assigned i g then 1 else 0).sum).sum := by
      simp only [sum_map_ite_one_zero_eq_countP]
      rfl
    _ = _ := by
      rw [sum_map_sum_comm]
      simp only [sum_map_ite_one_zero_eq_countP]
      rfl

/-- If each of the first `k` nodes holds `c` groups, they hold `k * c` slots. -/
theorem custodySlotCount_eq_mul {G k c : Nat} {assigned : Nat → Nat → Bool}
    (rows : ∀ i < k, heldGroupCount G (assigned i) = c) :
    custodySlotCount G k assigned = k * c := by
  rw [custodySlotCount,
    List.map_congr_left (g := fun _ => c) (fun i hi => rows i (List.mem_range.mp hi))]
  simp [List.map_const', List.sum_replicate_nat]

-- A group that passes the threshold has between `t` and `k` holders, any other at most `t - 1`.
private theorem threshold_sum_bounds (k t : Nat) (degree : Nat → Nat) (groups : List Nat)
    (bounded : ∀ g ∈ groups, degree g ≤ k) :
    groups.countP (fun g => decide (t ≤ degree g)) * t ≤ (groups.map degree).sum ∧
      (groups.map degree).sum ≤ groups.length * (t - 1) +
        groups.countP (fun g => decide (t ≤ degree g)) * (k - (t - 1)) := by
  induction groups with
  | nil => simp
  | cons g groups ih =>
    obtain ⟨lo, hi⟩ := ih fun x hx => bounded x (List.mem_cons_of_mem _ hx)
    have head := bounded g List.mem_cons_self
    by_cases hit : t ≤ degree g <;> simp [hit, Nat.succ_mul] <;> omega

private theorem custodyThreshold_mass_bounds (G k t : Nat) (assigned : Nat → Nat → Bool) :
    custodyGroupThresholdCount G k t assigned * t ≤ custodySlotCount G k assigned ∧
      custodySlotCount G k assigned ≤
        G * (t - 1) + custodyGroupThresholdCount G k t assigned * (k - (t - 1)) := by
  have bounds := threshold_sum_bounds k t (custodyDegree k assigned) (List.range G)
    fun g _ => Nat.le_trans List.countP_le_length (Nat.le_of_eq List.length_range)
  simpa only [sum_custodyDegree, List.length_range, custodyGroupThresholdCount] using bounds

/-- Let the first `k` nodes hold `S` slots, a slot being a node and a group below `G` it holds.

Then at least `ceil((S - G * (t - 1)) / (k - t + 1))` groups below `G` have `t` or more holders.

Each subtraction stops at 0. -/
theorem le_custodyGroupThresholdCount {G k t : Nat} (assigned : Nat → Nat → Bool) :
    (custodySlotCount G k assigned - G * (t - 1) + (k - t + 1) - 1) / (k - t + 1) ≤
      custodyGroupThresholdCount G k t assigned := by
  have upper := (custodyThreshold_mass_bounds G k t assigned).2
  have wider := Nat.mul_le_mul_left (custodyGroupThresholdCount G k t assigned)
    (show k - (t - 1) ≤ k - t + 1 by omega)
  rw [Nat.div_le_iff_le_mul_add_pred (by omega), Nat.mul_comm (k - t + 1)]
  omega

/-- Let the first `k` nodes hold `S` slots in all, and let `0 < t`.

Then at most `min(G, floor(S / t))` groups below `G` have `t` or more holders. -/
theorem custodyGroupThresholdCount_le {G k t : Nat} (assigned : Nat → Nat → Bool)
    (positive : 0 < t) :
    custodyGroupThresholdCount G k t assigned ≤ min G (custodySlotCount G k assigned / t) :=
  Nat.le_min.mpr ⟨Nat.le_trans List.countP_le_length (Nat.le_of_eq List.length_range),
    (Nat.le_div_iff_mul_le positive).mpr (custodyThreshold_mass_bounds G k t assigned).1⟩

/-! ## Every count between the bounds -/

private theorem quotient_step {a b k i : Nat} (hk : 0 < k) (hle : a ≤ b) (hstep : b ≤ a + k) :
    (if (a + i) / k < (b + i) / k then 1 else 0) = (b + i) / k - (a + i) / k := by
  have low : (a + i) / k ≤ (b + i) / k := Nat.div_le_div_right (by omega)
  have high : (b + i) / k ≤ (a + i + k) / k := Nat.div_le_div_right (by omega)
  have add : (a + i + k) / k = (a + i) / k + 1 := by
    simpa using Nat.add_mul_div_left (a + i) 1 hk
  split <;> omega

-- Number the slots in a row, and give slot `s` to the node `i` for which `k` divides `s + i`.

-- Group `g` takes the slots after `offset g` up to `offset (g + 1)`, at most `k` of them.

-- So node `i` holds group `g` when that range, shifted by `i`, crosses a multiple of `k`.
private def cyclicCustody (k : Nat) (offset : Nat → Nat) (i g : Nat) : Bool :=
  decide ((offset g + i) / k < (offset (g + 1) + i) / k)

private theorem cyclicCustody_row {G k c : Nat} (offset : Nat → Nat)
    (hk : 0 < k) (start : offset 0 = 0) (finish : offset G = k * c)
    (low : ∀ g < G, offset g ≤ offset (g + 1))
    (high : ∀ g < G, offset (g + 1) ≤ offset g + k) {i : Nat} (hi : i < k) :
    heldGroupCount G (cyclicCustody k offset i) = c := by
  rw [heldGroupCount, ← sum_map_ite_one_zero_eq_countP]
  rw [List.map_congr_left (l := List.range G)
    (g := fun g => (offset (g + 1) + i) / k - (offset g + i) / k)
    (fun g hg => by
      simpa only [cyclicCustody, decide_eq_true_eq] using
        quotient_step (i := i) hk (low g (List.mem_range.mp hg)) (high g (List.mem_range.mp hg)))]
  have total := sum_map_range_sub_add (f := fun g => (offset g + i) / k) (n := G)
    fun g hg => Nat.div_le_div_right (Nat.add_le_add_right (low g hg) i)
  have last : (k * c + i) / k = c := by
    rw [Nat.add_comm (k * c) i, Nat.add_mul_div_left i c hk, Nat.div_eq_of_lt hi, Nat.zero_add]
  rw [start, finish, Nat.zero_add, Nat.div_eq_of_lt hi, Nat.add_zero, last] at total
  exact total

private theorem cyclicCustody_degree {k a b : Nat} (hk : 0 < k) (low : a ≤ b)
    (high : b ≤ a + k) :
    (List.range k).countP (fun i => decide ((a + i) / k < (b + i) / k)) = b - a := by
  rw [← sum_map_ite_one_zero_eq_countP]
  have pointwise (i : Nat) :
      (if decide ((a + i) / k < (b + i) / k) then 1 else 0) + (a + i) / k = (b + i) / k := by
    have mono : (a + i) / k ≤ (b + i) / k := Nat.div_le_div_right (Nat.add_le_add_right low i)
    simp only [decide_eq_true_eq, quotient_step hk low high]
    omega
  have total := congrArg List.sum
    (List.map_congr_left (l := List.range k) (fun i _ => pointwise i))
  rw [sum_map_add, sum_map_range_add_div hk, sum_map_range_add_div hk] at total
  omega

-- A slot is one group held by one node, so `k` nodes with `c` groups each fill `k * c` slots.

-- The offset of a group counts the slots of the groups before it.

-- Each of the first `m` groups gets at least `t` and at most `k` slots.

-- Each other group gets at most `t - 1` slots.
private def custodyOffset (k t c m g : Nat) : Nat :=
  let b := min (m * k) (k * c)
  min g m * t + min (b - m * t) (min g m * (k - t)) + min (k * c - b) ((g - m) * (t - 1))

private theorem custodyOffset_step {k t c m g : Nat} (ht : 0 < t) (htk : t ≤ k) :
    custodyOffset k t c m g ≤ custodyOffset k t c m (g + 1) ∧
      custodyOffset k t c m (g + 1) ≤ custodyOffset k t c m g + k ∧
      (t ≤ custodyOffset k t c m (g + 1) - custodyOffset k t c m g ↔ g < m) := by
  by_cases first : g < m
  · simp only [custodyOffset, Nat.min_eq_left (show g ≤ m by omega),
      Nat.min_eq_left (show g + 1 ≤ m by omega), show g - m = 0 by omega,
      show g + 1 - m = 0 by omega, Nat.zero_mul, Nat.min_zero, Nat.add_zero, Nat.succ_mul, first,
      iff_true]
    omega
  · simp only [custodyOffset, Nat.min_eq_right (show m ≤ g by omega),
      Nat.min_eq_right (show m ≤ g + 1 by omega), show g + 1 - m = (g - m) + 1 by omega,
      Nat.succ_mul, first, iff_false]
    omega

private theorem custodyOffset_finish {G k t c m : Nat} (ht : 0 < t) (htk : t ≤ k)
    (hmG : m ≤ G) (massLo : m * t ≤ k * c)
    (massHi : k * c ≤ G * (t - 1) + m * (k - t + 1)) :
    custodyOffset k t c m G = k * c := by
  have hm := Nat.mul_le_mul_right (t - 1) hmG
  have hk := Nat.mul_le_mul_left m (show t - 1 ≤ k by omega)
  have hkt := Nat.mul_le_mul_left m htk
  have capacity : G * (t - 1) + m * (k - t + 1) = m * k + (G - m) * (t - 1) := by
    rw [show k - t + 1 = k - (t - 1) by omega, Nat.mul_sub m k (t - 1), Nat.sub_mul G m (t - 1)]
    omega
  have split : m * (k - t) = m * k - m * t := Nat.mul_sub m k t
  simp only [custodyOffset, Nat.min_eq_right hmG]
  omega

/-- Let `0 < t ≤ k`, and let `m` lie between the two bounds above, with `S = k * c`.

Then some assignment gives each of the first `k` nodes `c` groups below `G`.

In it, exactly `m` groups have `t` or more holders.

The assignment need not be one the custody selection makes. -/
theorem exists_custodyGroupThresholdCount_eq {G k t c m : Nat} (ht : 0 < t) (htk : t ≤ k)
    (lower : (k * c - G * (t - 1) + (k - t + 1) - 1) / (k - t + 1) ≤ m)
    (upper : m ≤ min G (k * c / t)) :
    ∃ assigned : Nat → Nat → Bool, (∀ i < k, heldGroupCount G (assigned i) = c) ∧
      custodyGroupThresholdCount G k t assigned = m := by
  have hk : 0 < k := by omega
  have hmG := (Nat.le_min.mp upper).1
  have massLo := (Nat.le_div_iff_mul_le ht).mp (Nat.le_min.mp upper).2
  have massHi : k * c ≤ G * (t - 1) + m * (k - t + 1) := by
    have excess := (Nat.div_le_iff_le_mul_add_pred (show 0 < k - t + 1 by omega)).mp lower
    rw [Nat.mul_comm m]
    omega
  let offset := custodyOffset k t c m
  have start : offset 0 = 0 := by simp [offset, custodyOffset]
  have finish := custodyOffset_finish ht htk hmG massLo massHi
  have step (g : Nat) := custodyOffset_step (c := c) (m := m) (g := g) ht htk
  refine ⟨cyclicCustody k offset, fun i hi => cyclicCustody_row offset hk start finish
    (fun g _ => (step g).1) (fun g _ => (step g).2.1) hi, ?_⟩
  have pass (g : Nat) : t ≤ custodyDegree k (cyclicCustody k offset) g ↔ g < m := by
    rw [custodyDegree, show (List.range k).countP (fun i => cyclicCustody k offset i g) =
      offset (g + 1) - offset g from cyclicCustody_degree hk (step g).1 (step g).2.1]
    exact (step g).2.2
  rw [custodyGroupThresholdCount, List.countP_eq_length_filter, ← Nat.add_sub_of_le hmG,
    List.range_add, List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr,
    List.append_nil, List.length_range]
  · intro g hg
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
    simp [pass]
  · intro g hg
    exact decide_eq_true ((pass g).mpr (List.mem_range.mp hg))

/-! ## Nodes that use the custody selection -/

/-- A node whose groups come from a successful selection holds the number of groups it asked for. -/
theorem heldGroupCount_of_getCustodyGroups_eq_ok {id : NodeID} {count : UInt64} {fuel : Nat}
    {groups : List CustodyIndex} (chosen : getCustodyGroups config id count fuel = .ok groups) :
    heldGroupCount config.NUMBER_OF_CUSTODY_GROUPS.toNat
      (fun g => (groups.map UInt64.toNat).contains g) = count.toNat := by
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
  rw [heldGroupCount, List.countP_eq_length_filter, filtered.length_eq, List.length_map, len]

end EthLib.Consensus.DataAvailability
