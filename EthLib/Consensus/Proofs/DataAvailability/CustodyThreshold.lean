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

/-! ## Pairwise custody overlap and balanced-residue bounds -/

/-- Twice `n * (n - 1) / 2` equals `n * (n - 1)`. -/
private theorem two_mul_half_mul_pred (n : Nat) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have heq : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        omega
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [heq, Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.mul_add, ih]

/-- Adding one to `n` adds `n` to the triangular number `n * (n - 1) / 2`. -/
private theorem half_succ_mul_eq (n : Nat) : (n + 1) * n / 2 = n + n * (n - 1) / 2 := by
  have h1 := two_mul_half_mul_pred (n + 1)
  have h2 := two_mul_half_mul_pred n
  simp only [Nat.add_sub_cancel] at h1
  cases n with
  | zero => simp
  | succ m =>
    have heq : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
    simp only [Nat.add_sub_cancel] at h2 ⊢
    omega

/-- Step identity for `n * (n - 1)`. -/
private theorem mul_succ_pred_step (n : Nat) :
    (n + 1) * n = n * (n - 1) + 2 * n := by
  cases n with
  | zero => simp
  | succ m =>
    have h1 : m + 1 - 1 = m := by omega
    rw [h1, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega

/-- Discrete tangent inequality for `d ↦ d * (d - 1)` at integer point `q`. -/
private theorem choose_two_balance_le (d q : Nat) :
    2 * q * d ≤ d * (d - 1) + q * (q + 1) := by
  by_cases h : q ≤ d
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    induction t with
    | zero =>
      simp only [Nat.add_zero]
      cases q with
      | zero => simp
      | succ s =>
        have hsum : (s + 1 - 1) + (s + 1 + 1) = 2 * (s + 1) := by omega
        rw [Nat.mul_assoc, ← Nat.mul_add, hsum, Nat.mul_left_comm]
        exact Nat.le_refl _
    | succ t ih =>
      have hstepR := mul_succ_pred_step (q + t)
      have hsub : q + (t + 1) - 1 = q + t := by omega
      have hbase := ih (by omega)
      rw [hsub, show q + (t + 1) = (q + t) + 1 by omega, hstepR, Nat.mul_add, Nat.mul_one]
      omega
  · have hlt : d < q := Nat.lt_of_not_le h
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    induction t with
    | zero =>
      have hstepD := mul_succ_pred_step d
      have hl : 2 * (d + 1) * d = 2 * ((d + 1) * d) := Nat.mul_assoc 2 (d + 1) d
      have hr : (d + 1) * (d + 1 + 1) = (d + 1) * d + 2 * (d + 1) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        omega
      simp only [Nat.add_zero]
      rw [hl, hr, hstepD]
      omega
    | succ t ih =>
      have hq : d + (t + 1) + 1 = (d + t + 1) + 1 := by omega
      have hstepL : 2 * ((d + t + 1) + 1) * d = 2 * (d + t + 1) * d + 2 * d := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      have hstepR : ((d + t + 1) + 1) * (((d + t + 1) + 1) + 1) =
          (d + t + 1) * ((d + t + 1) + 1) + 2 * ((d + t + 1) + 1) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
        omega
      have hbase := ih (by omega) (by omega)
      rw [hq, hstepL, hstepR]
      omega

/-- Pointwise addition distributes across mapping and summing natural numbers. -/
private theorem sum_map_add_nat {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- Constant multiplication factors out of a mapped natural-number sum. -/
private theorem sum_map_mul_left_nat {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

/-- Pointwise inequalities lift to mapped natural-number sums. -/
private theorem sum_map_le_sum_map_nat {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- Summing a constant over a list multiplies the constant by the list length. -/
private theorem sum_map_const_nat {α : Type} (l : List α) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
    omega

/-- Balanced-residue discrete convexity lower bound on `sum_{g < G} d(g) * (d(g) - 1) / 2`. -/
private theorem pairs_sum_ge_balanced {G : Nat} (hG : 0 < G) (d : Nat → Nat) :
    let S := ((List.range G).map d).sum
    let q := S / G
    let r := S % G
    r * ((q + 1) * q / 2) + (G - r) * (q * (q - 1) / 2) ≤
      ((List.range G).map fun g => d g * (d g - 1) / 2).sum := by
  intro S q r
  have hdiv : G * q + r = S := Nat.div_add_mod S G
  have hrlt : r < G := Nat.mod_lt S hG
  have hsumLe : ((List.range G).map fun g => 2 * q * d g).sum ≤
      ((List.range G).map fun g => d g * (d g - 1) + q * (q + 1)).sum :=
    sum_map_le_sum_map_nat _ _ _ fun g _ => choose_two_balance_le (d g) q
  rw [sum_map_mul_left_nat, sum_map_add_nat, sum_map_const_nat, List.length_range] at hsumLe
  have hrhsEq : ((List.range G).map fun g => d g * (d g - 1)).sum =
      2 * ((List.range G).map fun g => d g * (d g - 1) / 2).sum := by
    rw [← sum_map_mul_left_nat]
    congr 1
    exact List.map_congr_left fun g _ => (two_mul_half_mul_pred (d g)).symm
  rw [hrhsEq] at hsumLe
  have hbalEq : 2 * (r * ((q + 1) * q / 2) + (G - r) * (q * (q - 1) / 2)) + G * (q * (q + 1)) =
      2 * q * S := by
    have h1 : 2 * ((q + 1) * q / 2) = (q + 1) * q := by
      simpa only [Nat.add_sub_cancel] using two_mul_half_mul_pred (q + 1)
    have h2 : 2 * (q * (q - 1) / 2) = q * (q - 1) := two_mul_half_mul_pred q
    have hlhs : 2 * (r * ((q + 1) * q / 2) + (G - r) * (q * (q - 1) / 2)) =
        r * ((q + 1) * q) + (G - r) * (q * (q - 1)) := by
      calc 2 * (r * ((q + 1) * q / 2) + (G - r) * (q * (q - 1) / 2))
          = r * (2 * ((q + 1) * q / 2)) + (G - r) * (2 * (q * (q - 1) / 2)) := by
            simp only [Nat.mul_add, Nat.mul_left_comm]
        _ = r * ((q + 1) * q) + (G - r) * (q * (q - 1)) := by rw [h1, h2]
    rw [hlhs, ← hdiv]
    cases q with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hGr : (G - r) + r = G := Nat.sub_add_cancel (Nat.le_of_lt hrlt)
      have hmul : (G - r) * ((m + 1) * m) + r * ((m + 1) * m) = G * ((m + 1) * m) := by
        rw [← Nat.add_mul, hGr]
      have hrterm : r * ((m + 1 + 1) * (m + 1)) =
          r * ((m + 1) * m) + 2 * (m + 1) * r := by
        rw [mul_succ_pred_step (m + 1), Nat.add_sub_cancel, Nat.mul_add,
          Nat.mul_comm r (2 * (m + 1))]
      have hdist : 2 * (m + 1) * (G * (m + 1) + r) =
          G * ((m + 1) * m) + G * ((m + 1) * (m + 1 + 1)) + 2 * (m + 1) * r := by
        have hsum : (m + 1) * m + (m + 1) * (m + 1 + 1) = 2 * (m + 1) * (m + 1) := by
          rw [← Nat.mul_add, show m + (m + 1 + 1) = 2 * (m + 1) by omega,
            Nat.mul_comm (m + 1) (2 * (m + 1))]
        rw [Nat.mul_add, ← Nat.mul_add G, hsum,
          ← Nat.mul_assoc (2 * (m + 1)) G (m + 1), Nat.mul_comm (2 * (m + 1)) G, Nat.mul_assoc]
      omega
  change 2 * q * S ≤
    2 * ((List.range G).map fun g => d g * (d g - 1) / 2).sum + G * (q * (q + 1)) at hsumLe
  omega

/-- Summing custody degrees over all groups equals the total number of custody slots. -/
private theorem sum_custodyDegree_eq_slotCount (G k : Nat) (assigned : Nat → Nat → Bool) :
    ((List.range G).map (custodyDegree k assigned)).sum = custodySlotCount G k assigned := by
  calc ((List.range G).map (custodyDegree k assigned)).sum
      = ((List.range G).map fun g =>
          ((List.range k).map fun i => if assigned i g then 1 else 0).sum).sum := by
        simp only [sum_map_ite_one_zero_eq_countP]
        rfl
    _ = ((List.range k).map fun i =>
          ((List.range G).map fun g => if assigned i g then 1 else 0).sum).sum :=
        sum_map_sum_comm _ _ _
    _ = custodySlotCount G k assigned := by
        simp only [sum_map_ite_one_zero_eq_countP]
        rfl

/-- Number of unordered pairs of matching indices below `k` equals `c * (c - 1) / 2`. -/
private theorem pairs_countP_eq_pair_sum (k : Nat) (p : Nat → Bool) :
    (List.range k).countP p * ((List.range k).countP p - 1) / 2 =
      ((List.range k).map fun i =>
        ((List.range i).map fun j => if p i && p j then 1 else 0).sum).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← ih]
    cases hpk : p k with
    | false => simp [sum_map_const_nat]
    | true =>
      rw [show (if true = true then 1 else 0) = 1 from rfl, Nat.add_sub_cancel, half_succ_mul_eq]
      simp only [Bool.true_and, sum_map_ite_one_zero_eq_countP]
      omega

/-- Whenever total slots exceed the group count, the balanced-residue lower bound is positive. -/
private theorem balanced_lb_pos {G S : Nat} (hG : 0 < G) (hgt : G < S) :
    0 < (S % G) * ((S / G + 1) * (S / G) / 2) + (G - S % G) * ((S / G) * (S / G - 1) / 2) := by
  have hqpos : 1 ≤ S / G := (Nat.le_div_iff_mul_le hG).mpr (by omega)
  have hdiv : G * (S / G) + S % G = S := Nat.div_add_mod S G
  by_cases hq2 : 2 ≤ S / G
  · have hrlt : S % G < G := Nat.mod_lt S hG
    have hmul := two_mul_half_mul_pred (S / G)
    have hposPair : 0 < (S / G) * (S / G - 1) / 2 := by
      have hp : 0 < (S / G) * (S / G - 1) := Nat.mul_pos (by omega) (by omega)
      omega
    exact Nat.add_pos_right _ (Nat.mul_pos (by omega) hposPair)
  · have hq1 : S / G = 1 := by omega
    have hmod : 0 < S % G := by
      rw [hq1, Nat.mul_one] at hdiv
      omega
    rw [hq1]
    simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_div, Nat.add_zero]
    omega

/-- A positive mapped sum over a list witnesses an element with value at least one. -/
private theorem exists_pos_in_list_sum {α : Type} {l : List α} {f : α → Nat}
    (hpos : 0 < (l.map f).sum) : ∃ x ∈ l, 1 ≤ f x := by
  induction l with
  | nil => simp at hpos
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons] at hpos
    by_cases ha : 1 ≤ f a
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨x, hx, hfx⟩ := ih (by omega)
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

/-- Total pairwise shared custody groups across `k` nodes equals the sum of degree pairs. -/
theorem sum_pairwise_shared_custodyGroups_eq (G k : Nat) (assigned : Nat → Nat → Bool) :
    -- Pairwise shared custody groups summed over all unordered node pairs `j < i < k`.
    ((List.range k).map fun i =>
        ((List.range i).map fun j =>
          (List.range G).countP fun g => assigned i g && assigned j g).sum).sum =
      -- Equals the sum of `d * (d - 1) / 2` over all custody groups `g < G`.
      ((List.range G).map fun g =>
        custodyDegree k assigned g * (custodyDegree k assigned g - 1) / 2).sum := by
  calc ((List.range k).map fun i =>
          ((List.range i).map fun j =>
            (List.range G).countP fun g => assigned i g && assigned j g).sum).sum
      = ((List.range k).map fun i =>
          ((List.range i).map fun j =>
            ((List.range G).map fun g =>
              if assigned i g && assigned j g then 1 else 0).sum).sum).sum := by
        simp only [sum_map_ite_one_zero_eq_countP]
    _ = ((List.range k).map fun i =>
          ((List.range G).map fun g =>
            ((List.range i).map fun j =>
              if assigned i g && assigned j g then 1 else 0).sum).sum).sum := by
        congr 1
        exact List.map_congr_left fun i _ => sum_map_sum_comm _ _ _
    _ = ((List.range G).map fun g =>
          ((List.range k).map fun i =>
            ((List.range i).map fun j =>
              if assigned i g && assigned j g then 1 else 0).sum).sum).sum :=
        sum_map_sum_comm _ _ _
    _ = ((List.range G).map fun g =>
          custodyDegree k assigned g * (custodyDegree k assigned g - 1) / 2).sum := by
        congr 1
        exact List.map_congr_left fun g _ =>
          (pairs_countP_eq_pair_sum k fun i => assigned i g).symm

/-- Pairwise shared custody groups satisfy the sharp balanced-residue convexity lower bound. -/
theorem balanced_residue_le_sum_pairwise_shared_custodyGroups {G : Nat} (k : Nat)
    (assigned : Nat → Nat → Bool)
    -- There is at least one custody group.
    (hG : 0 < G) :
    -- Total pairwise shared groups is at least the balanced-residue lower bound.
    (custodySlotCount G k assigned % G) *
        ((custodySlotCount G k assigned / G + 1) * (custodySlotCount G k assigned / G) / 2) +
      (G - custodySlotCount G k assigned % G) *
        ((custodySlotCount G k assigned / G) * (custodySlotCount G k assigned / G - 1) / 2) ≤
      ((List.range k).map fun i =>
        ((List.range i).map fun j =>
          (List.range G).countP fun g => assigned i g && assigned j g).sum).sum := by
  rw [sum_pairwise_shared_custodyGroups_eq]
  have hbal := pairs_sum_ge_balanced hG (custodyDegree k assigned)
  dsimp only at hbal
  rwa [sum_custodyDegree_eq_slotCount] at hbal

/-- Pairwise shared custody groups from `getCustodyGroups` satisfy the balanced-residue bound. -/
theorem balanced_residue_le_sum_pairwise_shared_getCustodyGroups {k : Nat}
    {nodeIds : Nat → NodeID} {counts : Nat → UInt64} {fuels : Nat → Nat}
    {groups : Nat → List CustodyIndex}
    -- The configuration has at least one custody group.
    (hG : 0 < config.NUMBER_OF_CUSTODY_GROUPS.toNat)
    -- Every node below `k` succeeds in selecting its custody groups.
    (hgroups : ∀ i < k, getCustodyGroups config (nodeIds i) (counts i) (fuels i) = .ok (groups i)) :
    -- Total requested groups across all `k` nodes.
    let G := config.NUMBER_OF_CUSTODY_GROUPS.toNat
    let S := ((List.range k).map fun i => (counts i).toNat).sum
    -- The sharp balanced-residue lower bound holds on total pairwise shared groups.
    (S % G) * ((S / G + 1) * (S / G) / 2) + (G - S % G) * ((S / G) * (S / G - 1) / 2) ≤
      ((List.range k).map fun i =>
        ((List.range i).map fun j =>
          ((groups i).filter fun g => (groups j).contains g).length).sum).sum := by
  let G := config.NUMBER_OF_CUSTODY_GROUPS.toNat
  let assigned : Nat → Nat → Bool := fun i g => ((groups i).map UInt64.toNat).contains g
  have hS : custodySlotCount G k assigned =
      ((List.range k).map fun i => (counts i).toNat).sum := by
    unfold custodySlotCount
    congr 1
    exact List.map_congr_left fun i hi =>
      heldGroupCount_of_getCustodyGroups_eq_ok (hgroups i (List.mem_range.mp hi))
  have hsharedEq : ∀ i j, i < k → j < k →
      ((List.range G).countP fun g => assigned i g && assigned j g) =
        ((groups i).filter fun g => (groups j).contains g).length := by
    intro i j hi hj
    obtain ⟨_, sortedI, inRangeI⟩ := getCustodyGroups_ok (hgroups i hi)
    have ndI : ((groups i).map UInt64.toNat).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      exact sortedI.imp fun h same => UInt64.ne_of_lt h (UInt64.toNat_inj.mp same)
    have hperm :
        ((List.range G).filter fun g => assigned i g && assigned j g).Perm
          (((groups i).filter fun g => (groups j).contains g).map UInt64.toNat) := by
      apply (List.perm_ext_iff_of_nodup
        (List.Nodup.sublist List.filter_sublist List.nodup_range)
        (List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ndI)).mpr
      intro g
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, List.contains_iff_mem,
        List.mem_map, assigned]
      constructor
      · rintro ⟨_, ⟨gi, hgi, rfl⟩, ⟨gj, hgj, hjeq⟩⟩
        exact ⟨gi, ⟨hgi, by rwa [UInt64.toNat_inj.mp hjeq] at hgj⟩, rfl⟩
      · rintro ⟨gi, ⟨hgi, hgj⟩, rfl⟩
        exact ⟨UInt64.lt_iff_toNat_lt.mp (inRangeI gi hgi), ⟨gi, hgi, rfl⟩, ⟨gi, hgj, rfl⟩⟩
    rw [List.countP_eq_length_filter, hperm.length_eq, List.length_map]
  have hbal := balanced_residue_le_sum_pairwise_shared_custodyGroups k assigned hG
  rw [hS] at hbal
  have hsumEq :
      ((List.range k).map fun i =>
          ((List.range i).map fun j =>
            (List.range G).countP fun g => assigned i g && assigned j g).sum).sum =
        ((List.range k).map fun i =>
          ((List.range i).map fun j =>
            ((groups i).filter fun g => (groups j).contains g).length).sum).sum := by
    congr 1
    refine List.map_congr_left fun i hi => ?_
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have hik : i < k := List.mem_range.mp hi
    exact hsharedEq i j hik (Nat.lt_trans (List.mem_range.mp hj) hik)
  rwa [hsumEq] at hbal

/-- When total requested custody groups exceed the group count, two nodes share columns. -/
theorem exists_shared_getCustodyColumns_ge {preset : Preset} {k : Nat}
    {nodeIds : Nat → NodeID} {counts : Nat → UInt64} {fuels : Nat → Nat}
    {groups : Nat → List CustodyIndex} {cols : Nat → List ColumnIndex}
    -- The configuration has at least one custody group.
    (hG : 0 < config.NUMBER_OF_CUSTODY_GROUPS.toNat)
    -- Every node below `k` succeeds in selecting its custody groups.
    (hgroups : ∀ i < k, getCustodyGroups config (nodeIds i) (counts i) (fuels i) = .ok (groups i))
    -- Every node below `k` succeeds in computing its custody columns.
    (hcols : ∀ i < k,
      getCustodyColumns config preset (nodeIds i) (counts i) (fuels i) = .ok (cols i))
    -- The total requested custody groups strictly exceeds the number of custody groups.
    (hgt : config.NUMBER_OF_CUSTODY_GROUPS.toNat <
      ((List.range k).map fun i => (counts i).toNat).sum) :
    -- Some pair of distinct nodes shares at least one group's worth of columns.
    ∃ i j, j < i ∧ i < k ∧
      (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat ≤
        ((cols i).filter fun c => (cols j).contains c).length := by
  have hbal := balanced_residue_le_sum_pairwise_shared_getCustodyGroups hG hgroups
  dsimp only at hbal
  have hlb := balanced_lb_pos hG hgt
  have hpos : 0 < ((List.range k).map fun i =>
      ((List.range i).map fun j =>
        ((groups i).filter fun g => (groups j).contains g).length).sum).sum :=
    Nat.lt_of_lt_of_le hlb hbal
  obtain ⟨i, hi, hinner⟩ := exists_pos_in_list_sum hpos
  obtain ⟨j, hj, hshare1⟩ := exists_pos_in_list_sum hinner
  have hik : i < k := List.mem_range.mp hi
  have hji : j < i := List.mem_range.mp hj
  have hjk : j < k := Nat.lt_trans hji hik
  refine ⟨i, j, hji, hik, ?_⟩
  have hlen := getCustodyColumns_filter_shared_length
    (hcols i hik) (hgroups i hik) (hcols j hjk) (hgroups j hjk)
  rw [hlen]
  simpa only [Nat.one_mul] using
    Nat.mul_le_mul_right (preset.NUMBER_OF_COLUMNS / config.NUMBER_OF_CUSTODY_GROUPS).toNat hshare1

end EthLib.Consensus.DataAvailability
