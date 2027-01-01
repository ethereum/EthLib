module

public import EthLib.Consensus.Proofs.Transition.Totality.Rewards

/-!
# Proofs: exact starting balance ceilings of epoch rewards

One backward scan of the reward and penalty passes gives each validator a bound.

Every pass adds its reward without a 64-bit overflow exactly when the starting balance is below it.

From Altair and past genesis, rewards succeed exactly when deltas compute and balances fit.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- The strict bound on a starting balance under which each pass adds its reward in 64 bits.

A missing reward or penalty counts as zero. -/
def startingBalanceCeiling (index : Nat) (deltas : List RewardsAndPenalties) : Nat :=
  deltas.foldr (fun delta laterCeiling =>
      -- No balance passes the later passes, so none passes this one.
      if laterCeiling = 0 then 0
      -- The balance plus the reward fits, and after the penalty lies below the later bound.
      else min (2 ^ 64) (laterCeiling + (delta.penalties.getD index 0).toNat) -
        (delta.rewards.getD index 0).toNat)
    -- With no pass left, every 64-bit balance passes.
    (2 ^ 64)

/-- One step of the backward scan: the first pass must fit, and its result lie below the rest. -/
theorem lt_startingBalanceCeiling_cons (index : Nat) (delta : RewardsAndPenalties)
    (rest : List RewardsAndPenalties) (balance : Gwei) :
    -- The balance lies below the bound of all passes,
    balance.toNat < startingBalanceCeiling index (delta :: rest) ↔
      -- exactly when the balance plus the reward of the first pass fits in 64 bits,
      balance.toNat + (delta.rewards.getD index 0).toNat < 2 ^ 64 ∧
      -- and after the reward and the penalty, stopping at zero, lies below the bound of the rest.
      balance.toNat + (delta.rewards.getD index 0).toNat - (delta.penalties.getD index 0).toNat <
        startingBalanceCeiling index rest := by
  -- Unfold one step of the backward scan.
  change balance.toNat < (if startingBalanceCeiling index rest = 0 then 0 else
    min (2 ^ 64) (startingBalanceCeiling index rest + (delta.penalties.getD index 0).toNat) -
      (delta.rewards.getD index 0).toNat) ↔ _
  split <;> omega

/-- Each balance of the registry lies below its bound for some passes. -/
private def BalancesBelowCeiling (state : BeaconState preset fork)
    (deltas : List RewardsAndPenalties) : Prop :=
  ∀ i, i < state.validators.data.size →
    (state.balances.data.getD i 0).toNat < startingBalanceCeiling i deltas

/-- After a first pass, balances lie below the bounds of the rest exactly when they began below. -/
private theorem balancesBelowCeiling_cons {state after : BeaconState preset fork}
    {delta : RewardsAndPenalties} (rest : List RewardsAndPenalties)
    (applied : applyAllDeltas state delta = .ok after) :
    BalancesBelowCeiling state (delta :: rest) ↔ BalancesBelowCeiling after rest := by
  have moved (i : Nat) (inRegistry : i < state.validators.data.size) :
      (state.balances.data.getD i 0).toNat < startingBalanceCeiling i (delta :: rest) ↔
      (after.balances.data.getD i 0).toNat < startingBalanceCeiling i rest := by
    obtain ⟨balance, found, fit, raised⟩ := (applyAllDeltas_balances applied i).1 inRegistry
    have before : state.balances.data.getD i 0 = balance := by
      rw [Array.getD_eq_getD_getElem?, found]
      rfl
    have later : after.balances.data.getD i 0 =
        saturatingSub (balance + delta.rewards.getD i 0) (delta.penalties.getD i 0) := by
      rw [Array.getD_eq_getD_getElem?, raised]
      rfl
    rw [lt_startingBalanceCeiling_cons, before, later, toNat_saturatingSub, toNat_add_of_lt fit]
    exact and_iff_right fit
  unfold BalancesBelowCeiling
  rw [(sameSizes_applyAllDeltas applied).1]
  exact forall_congr' fun i => forall_congr' (moved i)

/-- Passes with an entry per validator apply in turn exactly when starting balances lie below. -/
theorem foldlM_applyAllDeltas_exists_ok_iff {state : BeaconState preset fork}
    (deltas : List RewardsAndPenalties)
    -- The state has one balance per validator.
    (matched : BalancesMatch state)
    -- The registry holds fewer than `2^64` validators.
    (small : state.validators.data.size < 2 ^ 64)
    -- Each pass has a reward and a penalty for each validator.
    (sized : ∀ delta ∈ deltas, state.validators.data.size ≤ delta.rewards.size ∧
      state.validators.data.size ≤ delta.penalties.size) :
    -- The passes apply in turn,
    (∃ after, deltas.foldlM applyAllDeltas state = .ok after) ↔
      -- exactly when each starting balance lies below its bound.
      ∀ i, i < state.validators.data.size →
        (state.balances.data.getD i 0).toNat < startingBalanceCeiling i deltas := by
  induction deltas generalizing state with
  | nil =>
    refine ⟨fun _ i _ => ?_, fun _ => ⟨state, rfl⟩⟩
    rw [startingBalanceCeiling, List.foldr_nil]
    exact UInt64.toNat_lt _
  | cons delta rest ih =>
    -- After a first pass, the rest applies exactly when the starting balances lie below.
    have restOk (middle : BeaconState preset fork)
        (applied : applyAllDeltas state delta = .ok middle) :
        (∃ after, rest.foldlM applyAllDeltas middle = .ok after) ↔
          BalancesBelowCeiling state (delta :: rest) := by
      have sizes := sameSizes_applyAllDeltas applied
      refine (ih (balancesMatch_of_sameSizes sizes matched) (by rw [sizes.1]; exact small)
        (fun other member => by
          rw [sizes.1]
          exact sized other (List.mem_cons_of_mem _ member))).trans ?_
      exact (balancesBelowCeiling_cons rest applied).symm
    simp only [List.foldlM_cons, bind_ok_iff]
    constructor
    · rintro ⟨after, middle, applied, folded⟩
      exact (restOk middle applied).mp ⟨after, folded⟩
    · intro below
      obtain ⟨rewardsSize, penaltiesSize⟩ := sized delta List.mem_cons_self
      -- Each balance plus the reward of the first pass fits, so the first pass applies.
      obtain ⟨middle, applied⟩ := applyAllDeltas_exists_ok (rewards := delta.rewards)
        (penalties := delta.penalties) matched small rewardsSize penaltiesSize
        fun i inside => by
          have first := ((lt_startingBalanceCeiling_cons i delta rest _).mp
            (below i (by rw [← matched]; exact inside))).1
          simpa [Array.getD, inside] using first
      obtain ⟨after, folded⟩ := (restOk middle applied).mpr below
      exact ⟨after, middle, applied, folded⟩

/-- From Altair and past genesis, rewards succeed exactly when the deltas compute and balances fit.

The balances are any of registry size, since the deltas never read them. -/
theorem processRewardsAndPenalties_exists_ok_iff {config : Config}
    {state : BeaconState preset fork}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The current epoch is not the genesis epoch.
    (later : getCurrentEpoch state ≠ GENESIS_EPOCH)
    -- The registry holds fewer than `2^64` validators.
    (small : state.validators.data.size < 2 ^ 64)
    -- The balances to check, which the deltas never read.
    (balances : Balances preset fork)
    -- There is one balance per validator.
    (matched : balances.data.size = state.validators.data.size) :
    -- The rewards and penalties on these balances succeed,
    (∃ after,
        processRewardsAndPenalties config { state with balances := balances } = .ok after) ↔
      -- exactly when the deltas of the flags, in the order of the flags, are some `flagDeltas`.
      ∃ flagDeltas inactivityDeltas,
        (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).mapM
          (getFlagIndexDeltas state altair) = .ok flagDeltas ∧
        -- The inactivity deltas are some `inactivityDeltas`.
        getInactivityPenaltyDeltas config state = .ok inactivityDeltas ∧
        -- Each balance lies below its bound for the flag passes, then the inactivity pass.
        ∀ i, i < state.validators.data.size →
          (balances.data.getD i 0).toNat <
            startingBalanceCeiling i (flagDeltas ++ [inactivityDeltas]) := by
  let replaced : BeaconState preset fork := { state with balances := balances }
  -- Given the deltas, the passes apply exactly when each balance lies below its bound.
  have passesOk {flagDeltas : List RewardsAndPenalties} {inactivityDeltas : RewardsAndPenalties}
      (flagOk : (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).mapM
        (getFlagIndexDeltas state altair) = .ok flagDeltas)
      (inactivityOk : getInactivityPenaltyDeltas config state = .ok inactivityDeltas) :
      (∃ after, (flagDeltas ++ [inactivityDeltas]).foldlM applyAllDeltas replaced = .ok after) ↔
        ∀ i, i < state.validators.data.size → (balances.data.getD i 0).toNat <
          startingBalanceCeiling i (flagDeltas ++ [inactivityDeltas]) := by
    refine foldlM_applyAllDeltas_exists_ok_iff (state := replaced) _ matched small
      fun delta member => ?_
    -- Each pass has exactly one reward and one penalty per validator.
    suffices exact : delta.rewards.size = replaced.validators.data.size ∧
        delta.penalties.size = replaced.validators.data.size from ⟨exact.1.ge, exact.2.ge⟩
    rcases List.mem_append.mp member with flag | inactive
    · obtain ⟨_, _, computed⟩ := mapM_ok_mem flagOk delta flag
      exact getFlagIndexDeltas_size computed
    · obtain rfl := List.mem_singleton.mp inactive
      exact getInactivityPenaltyDeltas_size inactivityOk
  -- The deltas read no balance, so they are those of the original state.
  have sameFlags : getFlagIndexDeltas replaced altair = getFlagIndexDeltas state altair :=
    funext fun _ => rfl
  have sameInactivity :
      getInactivityPenaltyDeltas config replaced = getInactivityPenaltyDeltas config state := rfl
  have notGenesis : getCurrentEpoch replaced ≠ GENESIS_EPOCH := later
  change (∃ after, processRewardsAndPenalties config replaced = .ok after) ↔ _
  simp only [processRewardsAndPenalties, notGenesis, altair, ↓reduceIte, ↓reduceDIte,
    sameFlags, sameInactivity, bind_ok_iff]
  constructor
  · rintro ⟨after, flagDeltas, flagOk, inactivityDeltas, inactivityOk, folded⟩
    exact ⟨flagDeltas, inactivityDeltas, flagOk, inactivityOk,
      (passesOk flagOk inactivityOk).mp ⟨after, folded⟩⟩
  · rintro ⟨flagDeltas, inactivityDeltas, flagOk, inactivityOk, below⟩
    obtain ⟨after, folded⟩ := (passesOk flagOk inactivityOk).mpr below
    exact ⟨after, flagDeltas, flagOk, inactivityDeltas, inactivityOk, folded⟩

end EthLib.Consensus
