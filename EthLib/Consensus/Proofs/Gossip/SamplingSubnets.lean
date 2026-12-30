-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Consensus.Gossip.Topics
public import EthLib.Consensus.Proofs.DataAvailability.Sampling
import EthLib.Base.Proofs.List

/-!
# Proofs: data column subnets for sampled columns

A node computes a shortest list of data column subnets directly from its sampled custody groups.

Every cover of the sampled columns contains the plan, and shortest covers are its permutations.
-/

@[expose] public section

namespace EthLib.Consensus.DataAvailability

open EthLib.Base
open EthLib.Consensus
open EthLib.Consensus.DataAvailability
open EthLib.Networking.Gossip (SubnetID)

variable {config : Config} {preset : Preset} {nodeId : NodeID} {count : UInt64} {fuel : Nat}
variable {sampled : List ColumnIndex} {groups : List CustodyIndex}

/-! ## The subnets of the columns of one group -/

/-- Whether a subnet list carries every sampled data column under the gossip subnet map. -/
def CoversSampledColumns (config : Config) (sampled : List ColumnIndex)
    (subnets : List SubnetID) : Prop :=
  ∀ c ∈ sampled, ∃ subnet ∈ subnets, computeSubnetForDataColumnSidecar config c = .ok subnet

private theorem subnet_mem (positive : 0 < config.DATA_COLUMN_SIDECAR_SUBNET_COUNT)
    (column : ColumnIndex) (subnets : List SubnetID) :
    (∃ subnet ∈ subnets, computeSubnetForDataColumnSidecar config column = .ok subnet) ↔
      column.toNat % config.DATA_COLUMN_SIDECAR_SUBNET_COUNT.toNat ∈ subnets.map UInt64.toNat := by
  have nonzero := (UInt64.ne_of_lt positive).symm
  rw [← UInt64.toNat_mod, List.mem_map]
  simp only [computeSubnetForDataColumnSidecar, nonzero, ↓reduceIte, pure, Except.pure,
    Except.ok.injEq, UInt64.toNat_inj, eq_comm]

private theorem sampled_positions
    -- Successful column sampling.
    (sampling : getSamplingColumns config preset nodeId count fuel = .ok sampled)
    -- The custody groups selected for that sampling call.
    (chosen : getCustodyGroups config nodeId (samplingSize config count) fuel = .ok groups)
    (column : ColumnIndex) :
    -- A column is sampled iff it sits at some offset of a selected custody group.
    column ∈ sampled ↔
      ∃ group ∈ groups,
      ∃ i < preset.NUMBER_OF_COLUMNS.toNat / config.NUMBER_OF_CUSTODY_GROUPS.toNat,
        config.NUMBER_OF_CUSTODY_GROUPS.toNat * i + group.toNat = column.toNat := by
  rw [mem_getSamplingColumns sampling chosen]
  constructor
  · rintro ⟨g, member, _, computed, held⟩
    obtain ⟨bound, residue⟩ := (mem_computeColumnsForCustodyGroup computed column).mp held
    rw [UInt64.toNat_div, Nat.mul_comm] at bound
    have below := UInt64.lt_iff_toNat_lt.mp ((getCustodyGroups_ok chosen).2.2 g member)
    refine ⟨g, member, column.toNat / config.NUMBER_OF_CUSTODY_GROUPS.toNat,
      (Nat.div_lt_iff_lt_mul (by omega)).mpr bound, ?_⟩
    rw [← residue, Nat.div_add_mod]
  · rintro ⟨g, member, i, index, value⟩
    have inRange := (getCustodyGroups_ok chosen).2.2 g member
    have computed := computeColumnsForCustodyGroup_eq_ok (preset := preset) inRange
    refine ⟨g, member, _, computed, (mem_computeColumnsForCustodyGroup computed column).mpr ?_⟩
    rw [← value, UInt64.toNat_div]
    have below := UInt64.lt_iff_toNat_lt.mp inRange
    constructor
    · have h := Nat.mul_le_mul_left config.NUMBER_OF_CUSTODY_GROUPS.toNat index
      rw [Nat.mul_succ] at h
      omega
    · rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt below]

private theorem subscriptions_iff
    -- Positive subnet count.
    (positive : 0 < config.DATA_COLUMN_SIDECAR_SUBNET_COUNT)
    -- Successful column sampling.
    (sampling : getSamplingColumns config preset nodeId count fuel = .ok sampled)
    -- The custody groups selected for that sampling call.
    (chosen : getCustodyGroups config nodeId (samplingSize config count) fuel = .ok groups)
    (subnets : List SubnetID) :
    -- Covering sampled columns matches covering every group-offset subnet residue.
    CoversSampledColumns config sampled subnets ↔
      ∀ g ∈ groups, ∀ i < preset.NUMBER_OF_COLUMNS.toNat / config.NUMBER_OF_CUSTODY_GROUPS.toNat,
        (config.NUMBER_OF_CUSTODY_GROUPS.toNat * i + g.toNat) %
          config.DATA_COLUMN_SIDECAR_SUBNET_COUNT.toNat ∈ subnets.map UInt64.toNat := by
  constructor
  · intro covers g member i index
    have below := UInt64.lt_iff_toNat_lt.mp ((getCustodyGroups_ok chosen).2.2 g member)
    have h := Nat.mul_le_mul_left config.NUMBER_OF_CUSTODY_GROUPS.toNat index
    rw [Nat.mul_succ] at h
    have := Nat.mul_div_le preset.NUMBER_OF_COLUMNS.toNat config.NUMBER_OF_CUSTODY_GROUPS.toNat
    have := UInt64.toNat_lt preset.NUMBER_OF_COLUMNS
    let c := UInt64.ofNat (config.NUMBER_OF_CUSTODY_GROUPS.toNat * i + g.toNat)
    have value : c.toNat = config.NUMBER_OF_CUSTODY_GROUPS.toNat * i + g.toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have sampledAt := (sampled_positions sampling chosen c).mpr ⟨g, member, i, index, value.symm⟩
    rw [← value]
    exact (subnet_mem positive c subnets).mp (covers c sampledAt)
  · intro all c member
    obtain ⟨g, held, i, index, value⟩ := (sampled_positions sampling chosen c).mp member
    apply (subnet_mem positive c subnets).mpr
    rw [← value]
    exact all g held i index

/-! ## A complete period of the subnet sequence -/

private theorem neq_row {n s g i j : Nat} (hn : 0 < n) (earlier : i < j)
    (inside : j < s / n.gcd s) :
    (n * i + g) % s ≠ (n * j + g) % s := by
  intro same
  have divides := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq same.symm)
  rw [Nat.add_sub_add_right, ← Nat.mul_sub] at divides
  have multiple := Nat.lcm_dvd (Nat.dvd_mul_right n (j - i)) divides
  rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc n (Nat.gcd_dvd_right n s)] at multiple
  have bound := Nat.le_of_dvd (show 0 < j - i by omega)
    (Nat.dvd_of_mul_dvd_mul_left hn multiple)
  omega

private theorem row_residue (n s g i : Nat) :
    (n * i + g) % s % n.gcd s = g % n.gcd s := by
  rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right n s)]
  have mult := Nat.dvd_trans (Nat.gcd_dvd_left n s) (Nat.dvd_mul_right n i)
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd mult, Nat.zero_add, Nat.mod_mod]

private theorem row_complete {n s g x : Nat} (hn : 0 < n) (hs : 0 < s)
    (below : x < s) (residue : x % n.gcd s = g % n.gcd s) :
    ∃ i < s / n.gcd s, (n * i + g) % s = x := by
  -- The first period has as many distinct subnets as the residue class has places.
  let d := n.gcd s
  let row := (List.range (s / d)).map fun i => (n * i + g) % s
  have distinct : row.Nodup := by
    apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp_of_mem fun _ h lt =>
      neq_row hn lt (List.mem_range.mp h)
  have slots : ∀ y, y < s → y % d = g % d →
      y ∈ (List.range (s / d)).map (fun k => d * k + g % d) := by
    intro y bounded congruent
    have hd := Nat.gcd_pos_of_pos_right n hs
    refine List.mem_map.mpr ⟨y / d, List.mem_range.mpr ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right n s)]
      exact bounded
    · rw [← congruent, Nat.div_add_mod]
  have member : x ∈ row := by
    apply Classical.byContradiction
    intro missing
    have extra := List.nodup_cons.mpr ⟨missing, distinct⟩
    have fits : x :: row ⊆ (List.range (s / d)).map (fun k => d * k + g % d) := by
      intro y present
      rcases List.mem_cons.mp present with rfl | later
      · exact slots _ below residue
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp later
        exact slots _ (Nat.mod_lt _ hs) (row_residue n s g i)
    have tooMany := extra.length_le_of_subset fits
    simp only [List.length_cons, row, List.length_map, List.length_range] at tooMany
    omega
  obtain ⟨i, hi, same⟩ := List.mem_map.mp member
  exact ⟨i, List.mem_range.mp hi, same⟩

/-! ## Split at the next starting subnet -/

private def span (n s k : Nat) (starts : List Nat) (x : Nat) : Nat :=
  (List.range k).findIdx fun i => i != 0 && starts.contains ((n * i + x) % s)

private def pieces (n s k : Nat) (starts : List Nat) : List Nat :=
  starts.flatMap fun x => (List.range (span n s k starts x)).map fun i => (n * i + x) % s

/-- Shortest list of data column subnets covering the columns of the given custody groups. -/
def samplingSubnetPlan (config : Config) (preset : Preset)
    (groups : List CustodyIndex) : List SubnetID :=
  let n := config.NUMBER_OF_CUSTODY_GROUPS.toNat
  let s := config.DATA_COLUMN_SIDECAR_SUBNET_COUNT.toNat
  let limit := min (preset.NUMBER_OF_COLUMNS.toNat / n) (s / n.gcd s)
  let starts := (groups.map (fun g => g.toNat % s)).eraseDups
  let keep := fun x => (List.range limit).findIdx fun i =>
    i != 0 && starts.contains ((n * i + x) % s)
  starts.flatMap fun x => (List.range (keep x)).map fun i => UInt64.ofNat ((n * i + x) % s)

private theorem samplingSubnetPlan_eq_pieces :
    -- The public plan matches mapping `UInt64.ofNat` over the internal pieces list.
    samplingSubnetPlan config preset groups =
      (pieces config.NUMBER_OF_CUSTODY_GROUPS.toNat
        config.DATA_COLUMN_SIDECAR_SUBNET_COUNT.toNat
        (min (preset.NUMBER_OF_COLUMNS.toNat / config.NUMBER_OF_CUSTODY_GROUPS.toNat)
          (config.DATA_COLUMN_SIDECAR_SUBNET_COUNT.toNat /
            config.NUMBER_OF_CUSTODY_GROUPS.toNat.gcd
              config.DATA_COLUMN_SIDECAR_SUBNET_COUNT.toNat))
        (groups.map fun g =>
          g.toNat % config.DATA_COLUMN_SIDECAR_SUBNET_COUNT.toNat).eraseDups).map
        UInt64.ofNat := by
  unfold samplingSubnetPlan pieces span
  rw [List.map_flatMap]
  simp only [List.map_map]
  rfl

private theorem span_le {n s k x : Nat} {starts : List Nat} :
    span n s k starts x ≤ k := by
  unfold span
  exact Nat.le_trans List.findIdx_le_length (Nat.le_of_eq List.length_range)

private theorem span_end {n s k x : Nat} {starts : List Nat}
    (short : span n s k starts x < k) :
    0 < span n s k starts x ∧ (n * span n s k starts x + x) % s ∈ starts := by
  have test := List.findIdx_getElem (xs := List.range k)
    (p := fun i => i != 0 && starts.contains ((n * i + x) % s))
    (w := by rw [List.length_range]; exact short)
  rw [List.getElem_range, Bool.and_eq_true, List.contains_iff_mem] at test
  exact ⟨Nat.pos_of_ne_zero (bne_iff_ne.mp test.1), test.2⟩

private theorem inside_span {n s k x i : Nat} {starts : List Nat}
    (pos : 0 < i) (inside : i < span n s k starts x) : (n * i + x) % s ∉ starts := by
  unfold span at inside
  have test := List.not_of_lt_findIdx inside
  rw [List.getElem_range] at test
  intro mem
  exact (Bool.eq_false_iff.mp test)
    ((Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr (Nat.ne_of_gt pos), List.contains_iff_mem.mpr mem⟩)

private theorem mem_pieces {n s k : Nat} {starts : List Nat} {a : Nat} :
    a ∈ pieces n s k starts ↔ ∃ x ∈ starts, ∃ i < k, (n * i + x) % s = a := by
  constructor
  · intro mem
    obtain ⟨x, hx, hit⟩ := List.mem_flatMap.mp mem
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hit
    exact ⟨x, hx, i, Nat.lt_of_lt_of_le (List.mem_range.mp hi) span_le, rfl⟩
  · rintro ⟨x, hx, i, hi, rfl⟩
    induction i using Nat.strongRecOn generalizing x with
    | ind i ih =>
      by_cases here : i < span n s k starts x
      · exact List.mem_flatMap.mpr
          ⟨x, hx, List.mem_map.mpr ⟨i, List.mem_range.mpr here, rfl⟩⟩
      -- Continue from the next start, which takes fewer steps to the same subnet.
      let j := span n s k starts x
      have past : j ≤ i := Nat.le_of_not_lt here
      obtain ⟨pos, next⟩ := span_end (Nat.lt_of_le_of_lt past hi)
      have arrived := ih (i - j) (Nat.sub_lt_self pos past) _ next (by omega)
      rw [Nat.add_mod_mod, ← Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel past] at arrived
      exact arrived

private theorem shorter_span {n s k x y i j : Nat} {starts : List Nat} (hy : y ∈ starts)
    (below : y < s) (hi : i < span n s k starts x)
    (same : (n * i + x) % s = (n * j + y) % s) : i ≤ j := by
  apply Nat.le_of_not_gt
  intro earlier
  have shifted : (n * (i - j) + x) % s = y := by
    rw [← Nat.mod_eq_of_lt below]
    apply Nat.mod_eq_mod_iff.mpr
    obtain ⟨a, b, equal⟩ := Nat.mod_eq_mod_iff.mp same
    refine ⟨a, b, Nat.add_left_cancel (n := n * j) ?_⟩
    rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt earlier),
      ← Nat.add_assoc, equal]
  exact inside_span (by omega : 0 < i - j) (by omega : i - j < span n s k starts x)
    (shifted.symm ▸ hy)

private theorem pieces_nodup {n s k : Nat} {starts : List Nat}
    (period : k ≤ s / n.gcd s) (hn : 0 < n) (unique : starts.Nodup)
    (small : ∀ x ∈ starts, x < s) : (pieces n s k starts).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp_of_mem fun _ hj lt =>
      neq_row hn lt (Nat.lt_of_lt_of_le (List.mem_range.mp hj) (Nat.le_trans span_le period))
  · apply unique.imp_of_mem
    intro x y hx hy different a ha b hb same
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    have first := shorter_span hy (small y hy) (List.mem_range.mp hi) same
    have second := shorter_span hx (small x hx) (List.mem_range.mp hj) same.symm
    have eq : i = j := Nat.le_antisymm first second
    subst j
    apply different
    rw [← Nat.mod_eq_of_lt (small x hx), ← Nat.mod_eq_of_lt (small y hy)]
    obtain ⟨c, d, value⟩ := Nat.mod_eq_mod_iff.mp same
    rw [Nat.add_assoc, Nat.add_assoc] at value
    exact Nat.mod_eq_mod_iff.mpr ⟨c, d, Nat.add_left_cancel value⟩

/-! ## The full subscription set -/

private theorem complete_iff {n s width : Nat} {gs : List CustodyIndex} {x : Nat}
    (hn : 0 < n) (hs : 0 < s) :
    x ∈ pieces n s (min width (s / n.gcd s)) (gs.map (fun g => g.toNat % s)).eraseDups ↔
      ∃ g ∈ gs, ∃ i < width, (n * i + g.toNat) % s = x := by
  rw [mem_pieces]
  constructor
  · rintro ⟨r, present, i, index, same⟩
    obtain ⟨g, member, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp present)
    rw [Nat.add_mod_mod] at same
    exact ⟨g, member, i, (Nat.lt_min.mp index).1, same⟩
  · rintro ⟨g, member, i, index, rfl⟩
    refine ⟨g.toNat % s, List.mem_eraseDups.mpr (List.mem_map_of_mem member), ?_⟩
    by_cases first : i < s / n.gcd s
    · exact ⟨i, Nat.lt_min.mpr ⟨index, first⟩, Nat.add_mod_mod _ _ _⟩
    obtain ⟨j, earlier, same⟩ := row_complete hn hs (Nat.mod_lt _ hs) (row_residue n s g.toNat i)
    exact ⟨j, Nat.lt_min.mpr ⟨by omega, earlier⟩, (Nat.add_mod_mod _ _ _).trans same⟩

private theorem unique_sublist {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup ∧ xs.eraseDups.Sublist xs := by
  -- Induct on the length since the recursive step also removes later copies of the head.
  generalize bound : xs.length = m
  induction m using Nat.strongRecOn generalizing xs with
  | ind m ih =>
    cases xs with
    | nil => exact ⟨List.nodup_nil, List.Sublist.slnil⟩
    | cons x tail =>
      let rest := tail.filter (fun y => !(y == x))
      have shorter : rest.length < m := by
        rw [← bound, List.length_cons]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      obtain ⟨unique, sub⟩ := ih _ shorter rest rfl
      rw [List.eraseDups_cons]
      refine ⟨List.nodup_cons.mpr ⟨?_, unique⟩, (sub.trans List.filter_sublist).cons_cons _⟩
      intro again
      have absent := (List.mem_filter.mp (sub.subset again)).2
      simp at absent

private theorem saturated_length {n s width : Nat} {gs : List CustodyIndex}
    (hn : 0 < n) (hs : 0 < s) (enough : s / n.gcd s ≤ width) :
    (pieces n s (min width (s / n.gcd s)) (gs.map (fun g => g.toNat % s)).eraseDups).length =
      (gs.map (fun g => g.toNat % n.gcd s)).eraseDups.length * (s / n.gcd s) := by
  let d := n.gcd s
  let residues := (gs.map (fun g => g.toNat % d)).eraseDups
  let all := residues.flatMap fun r => (List.range (s / d)).map (fun i => d * i + r)
  have hd := Nat.gcd_pos_of_pos_right n hs
  have below : ∀ r ∈ residues, r < d := by
    intro r inSet
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp inSet)
    exact Nat.mod_lt _ hd
  have nodup : all.Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro r _
      apply List.pairwise_map.mpr
      exact List.nodup_range.imp fun ne same =>
        ne (Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel same))
    · have distinct : residues.Nodup := (unique_sublist _).1
      apply distinct.imp_of_mem
      intro a b ha hb ne _ left _ right same
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp left
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp right
      have h := congrArg (· % d) same
      rw [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (below a ha),
        Nat.mod_eq_of_lt (below b hb)] at h
      exact ne h
  have distinct : (pieces n s (min width (s / d))
      (gs.map (fun g => g.toNat % s)).eraseDups).Nodup := by
    apply pieces_nodup (Nat.min_le_right _ _) hn (unique_sublist _).1
    intro x present
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp present)
    exact Nat.mod_lt _ hs
  have same : (pieces n s (min width (s / d))
      (gs.map (fun g => g.toNat % s)).eraseDups).Perm all := by
    apply (List.perm_ext_iff_of_nodup distinct nodup).mpr
    intro x
    rw [complete_iff hn hs]
    constructor
    · rintro ⟨g, member, i, _, rfl⟩
      have residue := row_residue n s g.toNat i
      have size := Nat.mod_lt (n * i + g.toNat) hs
      refine List.mem_flatMap.mpr ⟨g.toNat % d,
        List.mem_eraseDups.mpr (List.mem_map_of_mem member), List.mem_map.mpr
          ⟨(n * i + g.toNat) % s / d, List.mem_range.mpr ?_, ?_⟩⟩
      · rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm (s / d) d,
          Nat.mul_div_cancel' (Nat.gcd_dvd_right n s)]
        exact size
      · rw [← residue, Nat.div_add_mod]
    · intro present
      obtain ⟨r, hr, elem⟩ := List.mem_flatMap.mp present
      obtain ⟨g, member, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hr)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp elem
      have small := below _ hr
      have size : d * j + g.toNat % d < s := by
        have edge := Nat.mul_le_mul_left d (List.mem_range.mp hj)
        rw [Nat.mul_succ, Nat.mul_div_cancel' (Nat.gcd_dvd_right n s)] at edge
        omega
      have residue : (d * j + g.toNat % d) % d = g.toNat % d := by
        rw [Nat.mul_add_mod_self_left, Nat.mod_mod]
      obtain ⟨i, hi, same⟩ := row_complete hn hs size residue
      exact ⟨g, member, i, Nat.lt_of_lt_of_le hi enough, same⟩
  rw [same.length_eq, Nat.mul_comm]
  exact EthLib.Base.length_flatMap_eq_mul fun _ _ => by rw [List.length_map, List.length_range]

/-! ## Shortest subnet lists -/

private theorem cover_unique {xs ys : List SubnetID}
    (distinct : xs.Nodup) (part : xs ⊆ ys) (tight : ys.length ≤ xs.length) :
    xs.Perm ys := by
  have same : ∀ x, x ∈ xs ↔ x ∈ ys := by
    intro x
    refine ⟨fun h => part h, fun h => ?_⟩
    apply Classical.byContradiction
    intro new
    have sub : x :: xs ⊆ ys := by
      intro y mem
      rcases List.mem_cons.mp mem with rfl | fromOld
      · exact h
      · exact part fromOld
    have extra := (List.nodup_cons.mpr ⟨new, distinct⟩).length_le_of_subset sub
    rw [List.length_cons] at extra
    omega
  have minimal : xs ⊆ ys.eraseDups := fun {_} h => List.mem_eraseDups.mpr (part h)
  have sub : ys.eraseDups.Sublist ys := (unique_sublist ys).2
  have unique := sub.eq_of_length_le (Nat.le_trans tight (distinct.length_le_of_subset minimal))
  have dy : ys.Nodup := unique ▸ (unique_sublist ys).1
  exact (List.perm_ext_iff_of_nodup distinct dy).mpr same

private theorem aligned_subnets {s width : Nat}
    (hs : 0 < s) (wide : 1 ≤ width)
    (sorted : groups.Pairwise (· < ·)) (below : ∀ g ∈ groups, g.toNat < s) :
    (pieces s s (min width (s / s.gcd s))
      (groups.map (fun g => g.toNat % s)).eraseDups).map UInt64.ofNat = groups := by
  have starts : groups.map (fun g => g.toNat % s) = groups.map UInt64.toNat :=
    List.map_congr_left fun g member => Nat.mod_eq_of_lt (below g member)
  have distinct : (groups.map UInt64.toNat).Nodup := by
    apply List.pairwise_map.mpr
    exact sorted.imp fun lt => Nat.ne_of_lt (UInt64.lt_iff_toNat_lt.mp lt)
  have sub : (groups.map UInt64.toNat).eraseDups.Sublist (groups.map UInt64.toNat) :=
    (unique_sublist _).2
  have unchanged := sub.eq_of_length_le
    (distinct.length_le_of_subset fun {_} mem => List.mem_eraseDups.mpr mem)
  rw [starts, unchanged, Nat.gcd_self, Nat.div_self hs, Nat.min_eq_right wide]
  clear sorted starts sub distinct unchanged
  induction groups with
  | nil => rfl
  | cons g rest ih =>
    have hg := below g List.mem_cons_self
    have tail : ∀ x ∈ rest, x.toNat < s := fun x here =>
      below x (List.mem_cons_of_mem g here)
    have aux : (pieces s s 1 (rest.map UInt64.toNat)).map UInt64.ofNat = rest := by
      exact ih tail
    simp only [pieces, List.map_cons, List.flatMap_cons, span, List.range_one,
      List.findIdx_singleton, bne_self_eq_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, Nat.mul_zero, Nat.zero_add, List.map_nil, List.cons_append, List.nil_append,
      Nat.mod_eq_of_lt hg, UInt64.ofNat_toNat] at aux ⊢
    rw [aux]

/-- The computed data column subnet plan lists each subnet at most once. -/
theorem samplingSubnetPlan_nodup
    -- Positive subnet count.
    (positive : 0 < config.DATA_COLUMN_SIDECAR_SUBNET_COUNT)
    -- Positive custody group count.
    (nonempty : 0 < config.NUMBER_OF_CUSTODY_GROUPS) :
    -- The planned subnets contain no duplicates.
    (samplingSubnetPlan config preset groups).Nodup := by
  have hn : 0 < config.NUMBER_OF_CUSTODY_GROUPS.toNat := UInt64.lt_iff_toNat_lt.mp nonempty
  have hs : 0 < config.DATA_COLUMN_SIDECAR_SUBNET_COUNT.toNat := UInt64.lt_iff_toNat_lt.mp positive
  let n := config.NUMBER_OF_CUSTODY_GROUPS.toNat
  let s := config.DATA_COLUMN_SIDECAR_SUBNET_COUNT.toNat
  let rows := pieces n s (min (preset.NUMBER_OF_COLUMNS.toNat / n) (s / n.gcd s))
    (groups.map (fun g => g.toNat % s)).eraseDups
  have fits : ∀ x ∈ rows, x < 2 ^ 64 := by
    intro x hit
    obtain ⟨_, _, _, _, rfl⟩ := mem_pieces.mp hit
    exact Nat.lt_trans (Nat.mod_lt _ hs) (UInt64.toNat_lt _)
  have distinct : rows.Nodup := by
    apply pieces_nodup (Nat.min_le_right _ _) hn (unique_sublist _).1
    intro x present
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp present)
    exact Nat.mod_lt _ hs
  rw [samplingSubnetPlan_eq_pieces]
  show (rows.map UInt64.ofNat).Nodup
  apply List.pairwise_map.mpr
  apply distinct.imp_of_mem
  intro x y left right ne same
  have eq := congrArg UInt64.toNat same
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (fits _ left),
    Nat.mod_eq_of_lt (fits _ right)] at eq
  exact ne eq

/-- A subnet list covers all sampled columns exactly when it contains every planned subnet. -/
theorem coversSampledColumns_iff_subset_plan
    -- Positive subnet count.
    (positive : 0 < config.DATA_COLUMN_SIDECAR_SUBNET_COUNT)
    -- Positive custody group count.
    (nonempty : 0 < config.NUMBER_OF_CUSTODY_GROUPS)
    -- Successful column sampling.
    (sampling : getSamplingColumns config preset nodeId count fuel = .ok sampled)
    -- The custody groups selected for that sampling call.
    (chosen : getCustodyGroups config nodeId (samplingSize config count) fuel = .ok groups)
    (subnets : List SubnetID) :
    -- Covering every sampled column is equivalent to containing the planned subnets.
    CoversSampledColumns config sampled subnets ↔
      samplingSubnetPlan config preset groups ⊆ subnets := by
  have hn : 0 < config.NUMBER_OF_CUSTODY_GROUPS.toNat := UInt64.lt_iff_toNat_lt.mp nonempty
  have hs : 0 < config.DATA_COLUMN_SIDECAR_SUBNET_COUNT.toNat := UInt64.lt_iff_toNat_lt.mp positive
  let n := config.NUMBER_OF_CUSTODY_GROUPS.toNat
  let s := config.DATA_COLUMN_SIDECAR_SUBNET_COUNT.toNat
  let rows := pieces n s (min (preset.NUMBER_OF_COLUMNS.toNat / n) (s / n.gcd s))
    (groups.map (fun g => g.toNat % s)).eraseDups
  have fits : ∀ x ∈ rows, x < 2 ^ 64 := by
    intro x hit
    obtain ⟨_, _, _, _, rfl⟩ := mem_pieces.mp hit
    exact Nat.lt_trans (Nat.mod_lt _ hs) (UInt64.toNat_lt _)
  rw [subscriptions_iff positive sampling chosen, samplingSubnetPlan_eq_pieces]
  show (∀ g ∈ groups, ∀ i < preset.NUMBER_OF_COLUMNS.toNat / n,
      (n * i + g.toNat) % s ∈ subnets.map UInt64.toNat) ↔ rows.map UInt64.ofNat ⊆ subnets
  constructor
  · intro ok subnet member
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨g, selected, i, index, rfl⟩ := (complete_iff hn hs).mp inside
    obtain ⟨y, mem, hy⟩ := List.mem_map.mp (ok g selected i index)
    rw [← hy, UInt64.ofNat_toNat]
    exact mem
  · intro subset g selected i index
    have hit : (n * i + g.toNat) % s ∈ rows :=
      (complete_iff hn hs).mpr ⟨g, selected, i, index, rfl⟩
    refine List.mem_map.mpr ⟨_, subset (List.mem_map_of_mem hit), ?_⟩
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (fits _ hit)]

/-- The computed subnet plan covers every column that the node samples. -/
theorem samplingSubnetPlan_covers
    -- Positive subnet count.
    (positive : 0 < config.DATA_COLUMN_SIDECAR_SUBNET_COUNT)
    -- Positive custody group count.
    (nonempty : 0 < config.NUMBER_OF_CUSTODY_GROUPS)
    -- Successful column sampling.
    (sampling : getSamplingColumns config preset nodeId count fuel = .ok sampled)
    -- The custody groups selected for that sampling call.
    (chosen : getCustodyGroups config nodeId (samplingSize config count) fuel = .ok groups) :
    -- The planned subnets cover every sampled column.
    CoversSampledColumns config sampled (samplingSubnetPlan config preset groups) :=
  (coversSampledColumns_iff_subset_plan positive nonempty sampling chosen _).mpr
    (List.Subset.refl _)

/-- Every subnet list that covers all sampled columns is at least as long as the plan. -/
theorem samplingSubnetPlan_length_le_of_covers
    -- Positive subnet count.
    (positive : 0 < config.DATA_COLUMN_SIDECAR_SUBNET_COUNT)
    -- Positive custody group count.
    (nonempty : 0 < config.NUMBER_OF_CUSTODY_GROUPS)
    -- Successful column sampling.
    (sampling : getSamplingColumns config preset nodeId count fuel = .ok sampled)
    -- The custody groups selected for that sampling call.
    (chosen : getCustodyGroups config nodeId (samplingSize config count) fuel = .ok groups)
    {subnets : List SubnetID}
    -- The candidate list covers every sampled column.
    (covers : CoversSampledColumns config sampled subnets) :
    -- No cover has fewer subnets than the plan.
    (samplingSubnetPlan config preset groups).length ≤ subnets.length :=
  (samplingSubnetPlan_nodup positive nonempty).length_le_of_subset
    ((coversSampledColumns_iff_subset_plan positive nonempty sampling chosen subnets).mp covers)

/-- A subnet list is a shortest cover of the sampled columns exactly when it permutes the plan. -/
theorem samplingSubnetPlan_perm_iff
    -- Positive subnet count.
    (positive : 0 < config.DATA_COLUMN_SIDECAR_SUBNET_COUNT)
    -- Positive custody group count.
    (nonempty : 0 < config.NUMBER_OF_CUSTODY_GROUPS)
    -- Successful column sampling.
    (sampling : getSamplingColumns config preset nodeId count fuel = .ok sampled)
    -- The custody groups selected for that sampling call.
    (chosen : getCustodyGroups config nodeId (samplingSize config count) fuel = .ok groups)
    (subnets : List SubnetID) :
    -- Covering all sampled columns with at most the plan length is equivalent to permuting it.
    (CoversSampledColumns config sampled subnets ∧
        subnets.length ≤ (samplingSubnetPlan config preset groups).length) ↔
      (samplingSubnetPlan config preset groups).Perm subnets := by
  have unique := samplingSubnetPlan_nodup (preset := preset) (groups := groups) positive nonempty
  rw [coversSampledColumns_iff_subset_plan positive nonempty sampling chosen]
  exact ⟨fun ⟨sub, le⟩ => cover_unique unique sub le,
    fun perm => ⟨fun {_} mem => perm.mem_iff.mp mem, Nat.le_of_eq perm.length_eq.symm⟩⟩

/-- When each custody group spans a full period, the plan size counts distinct group residues. -/
theorem samplingSubnetPlan_length_of_period_le
    -- Positive subnet count.
    (positive : 0 < config.DATA_COLUMN_SIDECAR_SUBNET_COUNT)
    -- Positive custody group count.
    (nonempty : 0 < config.NUMBER_OF_CUSTODY_GROUPS)
    -- Each custody group holds at least one full period of columns.
    (enough :
      config.DATA_COLUMN_SIDECAR_SUBNET_COUNT.toNat /
          config.NUMBER_OF_CUSTODY_GROUPS.toNat.gcd
            config.DATA_COLUMN_SIDECAR_SUBNET_COUNT.toNat ≤
        preset.NUMBER_OF_COLUMNS.toNat / config.NUMBER_OF_CUSTODY_GROUPS.toNat) :
    -- The plan length is the distinct group residues times the period length.
    (samplingSubnetPlan config preset groups).length =
      (groups.map fun g =>
          g.toNat % config.NUMBER_OF_CUSTODY_GROUPS.toNat.gcd
            config.DATA_COLUMN_SIDECAR_SUBNET_COUNT.toNat).eraseDups.length *
        (config.DATA_COLUMN_SIDECAR_SUBNET_COUNT.toNat /
          config.NUMBER_OF_CUSTODY_GROUPS.toNat.gcd
            config.DATA_COLUMN_SIDECAR_SUBNET_COUNT.toNat) := by
  rw [samplingSubnetPlan_eq_pieces, List.length_map]
  exact saturated_length (UInt64.lt_iff_toNat_lt.mp nonempty)
    (UInt64.lt_iff_toNat_lt.mp positive) enough

/-- When custody groups and column subnets have equal counts, the plan is the group list. -/
theorem samplingSubnetPlan_eq_groups_of_aligned
    -- Positive custody group count.
    (nonempty : 0 < config.NUMBER_OF_CUSTODY_GROUPS)
    -- Equal numbers of custody groups and data column subnets.
    (aligned : config.NUMBER_OF_CUSTODY_GROUPS = config.DATA_COLUMN_SIDECAR_SUBNET_COUNT)
    -- At least one column per custody group.
    (wide : config.NUMBER_OF_CUSTODY_GROUPS.toNat ≤ preset.NUMBER_OF_COLUMNS.toNat)
    -- The custody groups selected for sampling.
    (chosen : getCustodyGroups config nodeId (samplingSize config count) fuel = .ok groups) :
    -- The planned subnets coincide with the selected custody groups.
    samplingSubnetPlan config preset groups = groups := by
  obtain ⟨_, sorted, below⟩ := getCustodyGroups_ok chosen
  have hn : 0 < config.NUMBER_OF_CUSTODY_GROUPS.toNat := UInt64.lt_iff_toNat_lt.mp nonempty
  rw [samplingSubnetPlan_eq_pieces, ← aligned]
  exact aligned_subnets hn (Nat.div_pos wide hn) sorted
    fun g member => UInt64.lt_iff_toNat_lt.mp (below g member)

end EthLib.Consensus.DataAvailability
