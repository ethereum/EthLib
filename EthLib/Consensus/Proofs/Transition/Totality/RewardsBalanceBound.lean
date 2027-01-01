module

public import EthLib.Consensus.Proofs.Transition.Totality.Rewards
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.Transition.RewardDeltas

/-!
# Exact starting balance ceilings for epoch rewards

From Altair onward, one backward scan of the deltas gives exact starting balance ceilings.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base

/-- Strict upper bound on a validator's starting balance so delta passes do not overflow. -/
def rewardsBalanceCeiling (index : Nat) (deltas : List RewardsAndPenalties) : Nat :=
  deltas.foldr (fun d lim =>
      if lim = 0 then 0 else
      min (2 ^ 64) (lim + (d.penalties.getD index 0).toNat) - (d.rewards.getD index 0).toNat)
    (2 ^ 64)

private def balancesBelowCeiling {preset : Preset} {fork : Fork}
    (state : BeaconState preset fork) (deltas : List RewardsAndPenalties) : Prop :=
  ∀ i, i < state.validators.data.size →
    (state.balances.data.getD i 0).toNat < rewardsBalanceCeiling i deltas

private def fullDelta (n : Nat) (d : RewardsAndPenalties) : Prop :=
  d.rewards.size = n ∧ d.penalties.size = n

private theorem lt_rewardsBalanceCeiling_cons (index : Nat)
    (deltas : List RewardsAndPenalties) (d : RewardsAndPenalties) (b : Gwei) :
    b.toNat < rewardsBalanceCeiling index (d :: deltas) ↔
      b.toNat + (d.rewards.getD index 0).toNat < 2 ^ 64 ∧
      b.toNat + (d.rewards.getD index 0).toNat - (d.penalties.getD index 0).toNat <
        rewardsBalanceCeiling index deltas := by
  change b.toNat < (if rewardsBalanceCeiling index deltas = 0 then 0 else
    min (2 ^ 64) (rewardsBalanceCeiling index deltas + (d.penalties.getD index 0).toNat) -
      (d.rewards.getD index 0).toNat) ↔ _
  split <;> omega

private theorem balancesBelowCeiling_shift {preset : Preset} {fork : Fork}
    {state after : BeaconState preset fork} {d : RewardsAndPenalties}
    (deltas : List RewardsAndPenalties) (h : applyAllDeltas state d = .ok after) :
    balancesBelowCeiling state (d :: deltas) ↔ balancesBelowCeiling after deltas := by
  have moved (i : Nat) (hi : i < state.validators.data.size) :
      (state.balances.data.getD i 0).toNat < rewardsBalanceCeiling i (d :: deltas) ↔
      (after.balances.data.getD i 0).toNat < rewardsBalanceCeiling i deltas := by
    obtain ⟨b, bs, fit, ba⟩ := (applyAllDeltas_balances h i).1 hi
    rw [lt_rewardsBalanceCeiling_cons]
    have bs' : state.balances.data.getD i 0 = b := by
      rw [Array.getD_eq_getD_getElem?, bs]
      rfl
    have ba' : after.balances.data.getD i 0 =
        Uint64.saturatingSub (b + d.rewards.getD i 0) (d.penalties.getD i 0) := by
      rw [Array.getD_eq_getD_getElem?, ba]
      rfl
    rw [bs', ba', Uint64.toNat_saturatingSub, UInt64.toNat_add, Nat.mod_eq_of_lt fit]
    exact and_iff_right fit
  unfold balancesBelowCeiling
  rw [(sameSizes_applyAllDeltas h).1]
  exact forall_congr' fun i => forall_congr' (moved i)

private theorem applyAllDeltas_exists_ok_of_ceiling {preset : Preset} {fork : Fork}
    {state : BeaconState preset fork} (d : RewardsAndPenalties)
    (deltas : List RewardsAndPenalties) (h : BalancesMatch state)
    (small : state.validators.data.size < 2 ^ 64)
    (cover : fullDelta state.validators.data.size d)
    (ha : balancesBelowCeiling state (d :: deltas)) :
    ∃ after, applyAllDeltas state d = .ok after := by
  obtain ⟨rs, ps⟩ := cover
  have fit : ∀ i (hi : i < state.balances.data.size),
      state.balances.data[i].toNat + (d.rewards.getD i 0).toNat < 2 ^ 64 := by
    intro i hi
    have q := ((lt_rewardsBalanceCeiling_cons i deltas d _).mp (ha i (by rw [← h]; exact hi))).1
    simpa [Array.getD, hi] using q
  exact applyAllDeltas_exists_ok h small (Nat.le_of_eq rs.symm) (Nat.le_of_eq ps.symm) fit

private theorem foldlM_cons_exists_ok {α β ε : Type} (f : α → β → Except ε α) (s : α) (d : β)
    (ds : List β) :
    (∃ z, (d :: ds).foldlM f s = .ok z) ↔
      ∃ a, f s d = .ok a ∧ ∃ z, ds.foldlM f a = .ok z := by
  rw [List.foldlM_cons]
  constructor
  · rintro ⟨z, h⟩
    obtain ⟨a, ha, hz⟩ := bind_ok_iff.mp h
    exact ⟨a, ha, z, hz⟩
  · rintro ⟨a, ha, z, hz⟩
    exact ⟨z, bind_ok_iff.mpr ⟨a, ha, hz⟩⟩

/-- Delta passes succeed exactly when every starting balance lies below its ceiling. -/
theorem foldlM_applyAllDeltas_exists_ok_iff {preset : Preset} {fork : Fork}
    {state : BeaconState preset fork} (deltas : List RewardsAndPenalties)
    -- The state has one balance per validator.
    (matched : BalancesMatch state)
    -- The registry size fits in 64 bits.
    (small : state.validators.data.size < 2 ^ 64)
    -- Every delta pass matches the validator registry size.
    (cover : ∀ d ∈ deltas, d.rewards.size = state.validators.data.size ∧
      d.penalties.size = state.validators.data.size) :
    -- Applying all passes succeeds iff every starting balance is strictly below its ceiling.
    (∃ after, deltas.foldlM applyAllDeltas state = .ok after) ↔
      ∀ i, i < state.validators.data.size →
        (state.balances.data.getD i 0).toNat < rewardsBalanceCeiling i deltas := by
  induction deltas generalizing state with
  | nil =>
    constructor
    · intro _ i _
      rw [rewardsBalanceCeiling, List.foldr_nil]
      exact UInt64.toNat_lt _
    · intro _
      exact ⟨state, rfl⟩
  | cons d ds ih =>
    have recur (a : BeaconState preset fork) (step : applyAllDeltas state d = .ok a) :
        (∃ z, ds.foldlM applyAllDeltas a = .ok z) ↔ balancesBelowCeiling state (d :: ds) := by
      have r := sameSizes_applyAllDeltas step
      have m : BalancesMatch a := Eq.trans r.2 (Eq.trans matched r.1.symm)
      have n : a.validators.data.size < 2 ^ 64 := by rw [r.1]; exact small
      have c : ∀ z ∈ ds, z.rewards.size = a.validators.data.size ∧
          z.penalties.size = a.validators.data.size := by
        rw [r.1]
        exact fun e he => cover e (List.mem_cons_of_mem _ he)
      exact (ih m n c).trans (balancesBelowCeiling_shift ds step).symm
    refine (foldlM_cons_exists_ok applyAllDeltas state d ds).trans ⟨?_, ?_⟩
    · rintro ⟨a, ha, hr⟩
      exact (recur a ha).mp hr
    · intro ha
      obtain ⟨a, step⟩ := applyAllDeltas_exists_ok_of_ceiling d ds matched small
        (cover d List.mem_cons_self) ha
      exact ⟨a, step, (recur a step).mpr ha⟩

private theorem mapM_getFlagIndexDeltas_size {preset : Preset} {fork : Fork}
    {state : BeaconState preset fork} (h : .altair ≤ fork)
    {inds : List (Fin PARTICIPATION_FLAG_WEIGHTS.length)} {ds : List RewardsAndPenalties}
    (ok : inds.mapM (getFlagIndexDeltas state h) = .ok ds) :
    ∀ d ∈ ds, fullDelta state.validators.data.size d := by
  induction inds generalizing ds with
  | nil =>
    rw [List.mapM_nil] at ok
    cases ok
    simp
  | cons i l ih =>
    obtain ⟨x, xs, hx, hxs, rfl⟩ := mapM_cons_ok.mp ok
    intro d hd
    rcases List.mem_cons.mp hd with rfl | tail
    · exact getFlagIndexDeltas_size hx
    · exact ih hxs d tail

/-- From Altair onward, reward processing succeeds exactly when deltas compute and balances fit. -/
theorem processRewardsAndPenalties_exists_ok_iff {preset : Preset} {fork : Fork}
    (config : Config) (state : BeaconState preset fork)
    -- The fork is at least Altair.
    (altair : .altair ≤ fork)
    -- The current epoch is past genesis.
    (later : getCurrentEpoch state ≠ GENESIS_EPOCH)
    -- The registry size fits in 64 bits.
    (small : state.validators.data.size < 2 ^ 64)
    -- Replacement balances matching the validator registry size.
    (balances : Balances preset fork) (length : balances.data.size = state.validators.data.size) :
    -- Reward processing succeeds iff both delta computations succeed and every balance fits.
    (∃ after, processRewardsAndPenalties config { state with balances := balances } = .ok after) ↔
      ∃ flags inactivity,
        (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).mapM
          (getFlagIndexDeltas state altair) = .ok flags ∧
        getInactivityPenaltyDeltas config state = .ok inactivity ∧
        ∀ i, i < state.validators.data.size →
          (balances.data.getD i 0).toNat < rewardsBalanceCeiling i (flags ++ [inactivity]) := by
  let t : BeaconState preset fork := { state with balances := balances }
  have law {ds : List RewardsAndPenalties} {q : RewardsAndPenalties}
      (a : (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).mapM
        (getFlagIndexDeltas state altair) = .ok ds)
      (x : getInactivityPenaltyDeltas config state = .ok q) :
      (∃ z, (ds ++ [q]).foldlM applyAllDeltas t = .ok z) ↔
        ∀ i, i < t.validators.data.size →
          (t.balances.data.getD i 0).toNat < rewardsBalanceCeiling i (ds ++ [q]) := by
    apply foldlM_applyAllDeltas_exists_ok_iff (state := t) (ds ++ [q]) length small
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact mapM_getFlagIndexDeltas_size altair a d hd
    · obtain rfl := List.mem_singleton.mp hd
      exact getInactivityPenaltyDeltas_size x
  have same : getFlagIndexDeltas t altair = getFlagIndexDeltas state altair :=
    funext fun _ => rfl
  have sameInact : getInactivityPenaltyDeltas config t = getInactivityPenaltyDeltas config state :=
    rfl
  change (∃ after, processRewardsAndPenalties config t = .ok after) ↔ _
  unfold processRewardsAndPenalties
  have ng : getCurrentEpoch t ≠ GENESIS_EPOCH := later
  simp only [ng, altair, ↓reduceIte, ↓reduceDIte, same, sameInact]
  constructor
  · rintro ⟨a, run⟩
    obtain ⟨ds, dx, run⟩ := bind_ok_iff.mp run
    obtain ⟨q, qx, done⟩ := bind_ok_iff.mp run
    exact ⟨ds, q, dx, qx, (law dx qx).mp ⟨a, done⟩⟩
  · rintro ⟨ds, q, dx, qx, accept⟩
    obtain ⟨a, done⟩ := (law dx qx).mpr accept
    exact ⟨a, bind_ok_iff.mpr ⟨ds, dx, bind_ok_iff.mpr ⟨q, qx, done⟩⟩⟩

end EthLib.Consensus
