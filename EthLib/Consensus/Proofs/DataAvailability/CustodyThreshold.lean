module

public import EthLib.Consensus.Proofs.DataAvailability.Custody
import EthLib.Base.Proofs.List

/-!
# Proofs: custody groups that several of `k` nodes hold or share

Two bounds limit how many of `G` custody groups at least `t` of `k` nodes hold.

They see the assignment only through the sum of the nodes' group counts.

When `0 < t ≤ k` and each node holds `c` groups, some assignment reaches each count between them.

Summed over all pairs of nodes, the shared groups number at least those of an even spread.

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

/-! ## Pairs of nodes that share a group -/

-- The number `n * (n - 1)` is even, so halving it loses nothing.
private theorem two_mul_pairCount (n : Nat) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩ <;> grind

-- One more item adds `n` pairs to the `n * (n - 1) / 2` pairs of `n` items.
private theorem pairCount_succ (n : Nat) : (n + 1) * n / 2 = n + n * (n - 1) / 2 := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
  · rcases m with _ | m <;> grind
  · grind

-- No integer lies strictly between `q` and `q + 1`, so `(d - q) * (d - q - 1)` is never negative.
private theorem two_mul_le_pairCount_add (d q : Nat) :
    2 * q * d ≤ d * (d - 1) + q * (q + 1) := by
  rcases Nat.lt_or_ge d (q + 1) with below | above
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ below)
    rcases d with _ | d <;> grind
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le above
    grind

-- The pairs of indices below `k` that both pass a test, counted pair by pair.
private theorem pairCount_countP (k : Nat) (test : Nat → Bool) :
    (List.range k).countP test * ((List.range k).countP test - 1) / 2 =
      ((List.range k).map fun i =>
        ((List.range i).map fun j => if test i && test j then 1 else 0).sum).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton, ← ih]
    cases test k with
    | false => simp [List.map_const']
    | true =>
      simp only [Bool.true_and, sum_map_ite_one_zero_eq_countP, ite_true, Nat.add_sub_cancel,
        pairCount_succ]
      omega

/-- The groups that each pair of nodes shares add up to the pairs of holders of each group. -/
theorem sum_pairwise_shared_custodyGroups_eq (G k : Nat) (assigned : Nat → Nat → Bool) :
    -- For each node `i < k` and each node `j < i`, the groups below `G` that both hold.
    ((List.range k).map fun i =>
        ((List.range i).map fun j =>
          (List.range G).countP fun g => assigned i g && assigned j g).sum).sum =
      -- For each group below `G`, held by `d` of the first `k` nodes, the `d * (d - 1) / 2` pairs.
      ((List.range G).map fun g =>
        custodyDegree k assigned g * (custodyDegree k assigned g - 1) / 2).sum := by
  simp only [← sum_map_ite_one_zero_eq_countP]
  rw [List.map_congr_left fun i _ => sum_map_sum_comm _ _ _, sum_map_sum_comm]
  exact congrArg List.sum (List.map_congr_left fun g _ =>
    (by simpa only [custodyDegree, ← sum_map_ite_one_zero_eq_countP] using
      (pairCount_countP k fun i => assigned i g).symm))

/-- Let the first `k` nodes hold `S` slots, a slot being a node and a group below `G` it holds.

Let `q = S / G` and `r = S % G`.

Over all pairs of nodes, the shared groups number at least `G * (q * (q - 1) / 2) + r * q`.

This is the count when `r` groups have `q + 1` holders and the others `q`. -/
theorem balanced_residue_le_sum_pairwise_shared_custodyGroups (G k : Nat)
    (assigned : Nat → Nat → Bool) :
    -- The pairs that an even spread of the `S` slots over the `G` groups gives.
    G * (custodySlotCount G k assigned / G * (custodySlotCount G k assigned / G - 1) / 2) +
        custodySlotCount G k assigned % G * (custodySlotCount G k assigned / G) ≤
      -- For each node `i < k` and each node `j < i`, the groups below `G` that both hold.
      ((List.range k).map fun i =>
        ((List.range i).map fun j =>
          (List.range G).countP fun g => assigned i g && assigned j g).sum).sum := by
  rw [sum_pairwise_shared_custodyGroups_eq, ← sum_custodyDegree]
  generalize custodyDegree k assigned = degree
  generalize total : ((List.range G).map degree).sum = S
  have tangent := sum_map_le_sum_map (xs := List.range G)
    fun g _ => two_mul_le_pairCount_add (degree g) (S / G)
  rw [sum_map_mul_left, sum_map_add, total, List.map_const', List.sum_replicate_nat,
    List.length_range, List.map_congr_left fun g _ => (two_mul_pairCount (degree g)).symm,
    sum_map_mul_left] at tangent
  have balanced : G * (S / G * (S / G - 1)) + G * (S / G * (S / G + 1)) + 2 * (S % G * (S / G)) =
      2 * (S / G) * S := by
    have split := Nat.div_add_mod S G
    generalize S / G = q at split ⊢
    generalize S % G = r at split ⊢
    subst split
    rcases q with _ | q <;> grind
  have halved : 2 * (G * (S / G * (S / G - 1) / 2)) = G * (S / G * (S / G - 1)) := by
    rw [Nat.mul_left_comm, two_mul_pairCount]
  omega

/-! ## Nodes that use the custody selection -/

-- The groups of a successful selection, as numbers, are distinct and below the group count.
private theorem getCustodyGroups_toNat {id : NodeID} {count : UInt64} {fuel : Nat}
    {groups : List CustodyIndex} (chosen : getCustodyGroups config id count fuel = .ok groups) :
    (groups.map UInt64.toNat).Nodup ∧
      ∀ g ∈ groups.map UInt64.toNat, g < config.NUMBER_OF_CUSTODY_GROUPS.toNat := by
  obtain ⟨_, sorted, inRange⟩ := getCustodyGroups_ok chosen
  refine ⟨?_, fun g member => ?_⟩
  · rw [List.Nodup, List.pairwise_map]
    exact sorted.imp fun h same => UInt64.ne_of_lt h (UInt64.toNat_inj.mp same)
  · obtain ⟨group, hg, rfl⟩ := List.mem_map.mp member
    exact UInt64.lt_iff_toNat_lt.mp (inRange group hg)

-- Held numbers, distinct and below `G`, that pass a test count alike over all numbers below `G`.
private theorem countP_range_contains_and {G : Nat} {held : List Nat} (distinct : held.Nodup)
    (inRange : ∀ g ∈ held, g < G) (test : Nat → Bool) :
    (List.range G).countP (fun g => held.contains g && test g) = held.countP test := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.nodup_range.sublist List.filter_sublist)
    (distinct.sublist List.filter_sublist)).mpr
  intro g
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, List.contains_iff_mem]
  exact ⟨fun ⟨_, member, passes⟩ => ⟨member, passes⟩,
    fun ⟨member, passes⟩ => ⟨inRange g member, member, passes⟩⟩

/-- A node whose groups come from a successful selection holds the number of groups it asked for. -/
theorem heldGroupCount_of_getCustodyGroups_eq_ok {id : NodeID} {count : UInt64} {fuel : Nat}
    {groups : List CustodyIndex} (chosen : getCustodyGroups config id count fuel = .ok groups) :
    heldGroupCount config.NUMBER_OF_CUSTODY_GROUPS.toNat
      (fun g => (groups.map UInt64.toNat).contains g) = count.toNat := by
  obtain ⟨distinct, inRange⟩ := getCustodyGroups_toNat chosen
  have counted := countP_range_contains_and distinct inRange fun _ => true
  simp only [Bool.and_true, List.countP_true, List.length_map] at counted
  rw [heldGroupCount, counted, (getCustodyGroups_ok chosen).1]

/-- Let the first `k` nodes select their custody groups, asking for `S` groups in all.

Let `q = S / G` and `r = S % G`, for `G` custody groups.

Over all pairs of nodes, the shared groups number at least `G * (q * (q - 1) / 2) + r * q`. -/
theorem balanced_residue_le_sum_pairwise_shared_getCustodyGroups {k : Nat}
    -- The node ID, the custody group count and the bound on the steps of each node.
    {nodeIds : Nat → NodeID} {counts : Nat → UInt64} {fuels : Nat → Nat}
    -- The custody groups of each node.
    {groups : Nat → List CustodyIndex}
    -- Each node `i < k` selects the groups `groups i`.
    (chosen : ∀ i < k,
      getCustodyGroups config (nodeIds i) (counts i) (fuels i) = .ok (groups i)) :
    -- The number of custody groups and the number of groups that the nodes ask for.
    let G := config.NUMBER_OF_CUSTODY_GROUPS.toNat
    let S := ((List.range k).map fun i => (counts i).toNat).sum
    -- The pairs that an even spread of the `S` slots over the `G` groups gives.
    G * (S / G * (S / G - 1) / 2) + S % G * (S / G) ≤
      -- For each node `i < k` and each node `j < i`, the groups of `i` that `j` also selects.
      ((List.range k).map fun i =>
        ((List.range i).map fun j =>
          ((groups i).filter fun g => (groups j).contains g).length).sum).sum := by
  intro G S
  let assigned : Nat → Nat → Bool := fun i g => ((groups i).map UInt64.toNat).contains g
  have slots : custodySlotCount G k assigned = S :=
    congrArg List.sum (List.map_congr_left fun i hi =>
      heldGroupCount_of_getCustodyGroups_eq_ok (chosen i (List.mem_range.mp hi)))
  have shared {i j : Nat} (hi : i < k) :
      ((List.range G).countP fun g => assigned i g && assigned j g) =
        ((groups i).filter fun g => (groups j).contains g).length := by
    obtain ⟨distinct, inRange⟩ := getCustodyGroups_toNat (chosen i hi)
    rw [countP_range_contains_and distinct inRange, List.countP_map,
      List.countP_eq_length_filter]
    congr 2
    funext g
    rw [Function.comp_apply, Bool.eq_iff_iff]
    simp only [assigned, List.contains_iff_mem, List.mem_map, UInt64.toNat_inj, exists_eq_right]
  have bound := balanced_residue_le_sum_pairwise_shared_custodyGroups G k assigned
  rw [slots] at bound
  exact Nat.le_trans bound (Nat.le_of_eq (congrArg List.sum (List.map_congr_left fun i hi =>
    congrArg List.sum (List.map_congr_left fun _ _ => shared (List.mem_range.mp hi)))))

/-- Let the first `k` nodes compute their custody columns, asking for more groups in all than exist.

Then two of them share at least the columns of one group.

A group has `floor(C / N)` columns, for `C` columns and `N` groups, which is 0 when `C < N`. -/
theorem exists_shared_getCustodyColumns_ge {preset : Preset} {k : Nat}
    -- The node ID, the custody group count and the bound on the steps of each node.
    {nodeIds : Nat → NodeID} {counts : Nat → UInt64} {fuels : Nat → Nat}
    -- The custody columns of each node.
    {columns : Nat → List ColumnIndex}
    -- Each node `i < k` computes the columns `columns i`.
    (computed : ∀ i < k,
      getCustodyColumns config preset (nodeIds i) (counts i) (fuels i) = .ok (columns i))
    -- The nodes ask for more groups in all than there are custody groups.
    (excess : config.NUMBER_OF_CUSTODY_GROUPS.toNat <
      ((List.range k).map fun i => (counts i).toNat).sum) :
    -- Two distinct nodes `j < i < k`.
    ∃ i j, j < i ∧ i < k ∧
      -- The columns of `i` that `j` also custodies number at least those of one group.
      (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat ≤
        ((columns i).filter fun c => (columns j).contains c).length := by
  let groups (i : Nat) : List CustodyIndex :=
    match getCustodyGroups config (nodeIds i) (counts i) (fuels i) with
    | .ok selected => selected
    | .error _ => []
  have chosen (i : Nat) (hi : i < k) :
      getCustodyGroups config (nodeIds i) (counts i) (fuels i) = .ok (groups i) := by
    obtain ⟨selected, hs⟩ := getCustodyColumns_groups (computed i hi)
    simp only [groups, hs]
  generalize hS : ((List.range k).map fun i => (counts i).toNat).sum = S at excess
  generalize hG : config.NUMBER_OF_CUSTODY_GROUPS.toNat = G at excess
  -- With no custody group, every node asks for none.
  have positive : 0 < G := by
    refine Nat.pos_of_ne_zero fun noGroup => ?_
    have askedNone := Base.sum_map_le (high := 0) (xs := List.range k)
      (f := fun i => (counts i).toNat) fun i hi => by
        rw [← heldGroupCount_of_getCustodyGroups_eq_ok (chosen i (List.mem_range.mp hi)), hG,
          noGroup, heldGroupCount, List.range_zero, List.countP_nil]
        exact Nat.le_refl 0
    omega
  have bound := balanced_residue_le_sum_pairwise_shared_getCustodyGroups chosen
  simp only [hS, hG] at bound
  have filled := Nat.div_add_mod S G
  have under := Nat.mod_lt S positive
  -- More slots than groups leave at least one pair of holders of one group.
  have some_pair : 0 < G * (S / G * (S / G - 1) / 2) + S % G * (S / G) := by
    rcases h : S / G with _ | _ | q
    · grind
    · grind
    · have pair : 1 ≤ (q + 2) * (q + 2 - 1) / 2 := by grind
      have := Nat.mul_le_mul_left G pair
      grind
  -- A positive sum has a positive term, first over `i`, then over `j < i`.
  obtain ⟨i, hi, inner⟩ : ∃ i ∈ List.range k, 0 < ((List.range i).map fun j =>
      ((groups i).filter fun g => (groups j).contains g).length).sum := by
    refine Classical.byContradiction fun noPair => ?_
    have := Base.sum_map_le (high := 0) fun i hi => Nat.le_of_not_lt fun pos => noPair ⟨i, hi, pos⟩
    omega
  obtain ⟨j, hj, sharing⟩ : ∃ j ∈ List.range i,
      0 < ((groups i).filter fun g => (groups j).contains g).length := by
    refine Classical.byContradiction fun noPair => ?_
    have := Base.sum_map_le (high := 0) fun j hj => Nat.le_of_not_lt fun pos => noPair ⟨j, hj, pos⟩
    omega
  have hik := List.mem_range.mp hi
  have hji := List.mem_range.mp hj
  refine ⟨i, j, hji, hik, ?_⟩
  rw [getCustodyColumns_filter_shared_length (computed i hik) (chosen i hik)
    (computed j (Nat.lt_trans hji hik)) (chosen j (Nat.lt_trans hji hik))]
  exact Nat.le_mul_of_pos_left _ sharing

end EthLib.Consensus.DataAvailability
