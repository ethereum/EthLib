module

import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDriftBound
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.LookaheadActive
import EthLib.Consensus.Proofs.DirectSafety.Apriori.BlockFold
import EthLib.Consensus.Proofs.Preset
import Mathlib.Algebra.Order.Floor.Div
import EthLib.Consensus.Proofs.DirectSafety.GloasChurn
import Batteries.Data.UInt
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDriftBound.Setting

/-! The pin reserve: exit charges, balance bounds and credit budgets. -/

@[expose] public section

namespace EthLib.Consensus.Models.Network
namespace PinDrift

open Base Uint64 Models DirectSafety
open DirectSafety.Apriori.Internal (recordBalance_single)
open BlockLedger (CompoundingKept CompoundingKept.of_ledger CompoundingKept.of_validators)

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## The bounds of the terms -/

section Terms
variable {g : ForkedBeaconState preset} {split fin pulled anc counted : BeaconState preset fork}
  {V : Finset ValidatorIndex}

namespace Internal

/-- Activity up to the seed lookahead after the split is the same at R and C. -/
theorem activity_shared {g : ForkedBeaconState preset}
    {split fin pulled anc counted : BeaconState preset fork} {V : Finset ValidatorIndex}
    (h : Setting config checks g split fin pulled anc counted V) {e : Epoch}
    (fixed : e.toNat ≤ (getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
    (i : ℕ) : isActiveAt pulled e i = isActiveAt counted e i := by
  obtain ⟨rp⟩ := h.toPulled
  obtain ⟨rc⟩ := h.toCounted
  have inside : e ≤ activityFixedEpoch split := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
    have := e.toNat_lt
    omega
  exact (activeKept_of_chainSteps rp.chainSteps (.inl (h.beforePq)) e inside
    i).trans
    (activeKept_of_chainSteps rc.chainSteps (.inl (h.beforePq)) e inside i).symm

/-- A key active at C's epoch is activated by then at R, when that epoch is within the lookahead. -/
theorem activation_le_of_active {g : ForkedBeaconState preset}
    -- The states of the two branches and the voter set.
    {split fin pulled anc counted : BeaconState preset fork} {V : Finset ValidatorIndex}
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's epoch is at most the seed lookahead past the finalized epoch of the ancestor.
    (bound : (getCurrentEpoch counted).toNat ≤
      anc.finalizedCheckpoint.epoch.toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The key `v` is active at C's current epoch.
    {v : ValidatorIndex} (member : v ∈ countedActiveVoters counted)
    -- A validator record `w`.
    {w : Validator}
    -- The record of `v` at R is `w`.
    (found : pulled.validators.data[v.toNat]? = some w) :
    -- The activation epoch of `w` is at most C's current epoch.
    w.activationEpoch.toNat ≤ (getCurrentEpoch counted).toNat := by
  -- Activity up to the seed lookahead after the split is the same on both branches.
  have finalized := UInt64.le_iff_toNat_le.mp h.finalized
  obtain ⟨u, foundU, activeU⟩ := Internal.active_of_activeVoters h.countedIndexable member
  have activeAtC : isActiveAt counted (getCurrentEpoch counted) v.toNat = true :=
    isActiveAt_eq_true_iff.mpr ⟨u, foundU, activeU⟩
  have activeAtR : isActiveAt pulled (getCurrentEpoch counted) v.toNat = true := by
    rw [Internal.activity_shared h (e := getCurrentEpoch counted) (by omega) v.toNat]
    exact activeAtC
  obtain ⟨w', found', active⟩ := isActiveAt_eq_true_iff.mp activeAtR
  rw [found] at found'
  cases found'
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
  exact UInt64.le_iff_toNat_le.mp active.1

/-- Glue: an unslashed V key active in C counts in C's quorum. -/
theorem glue_quorum (h : Setting config checks g split fin pulled anc counted V) :
    ∀ v ∈ V, v ∈ countedActiveVoters counted → v ∈ countedQuorum counted := by
  intro v member active
  have unslashed := (h.voting v member).2
  have listed : v ∈ getActiveValidatorIndices counted (getCurrentEpoch counted) := by
    simpa [countedActiveVoters, activeVoters] using active
  have inside := lt_size_of_mem_getActiveValidatorIndices listed
  have found : counted.validators.data[v.toNat]? = some counted.validators.data[v.toNat] :=
    Array.getElem?_eq_getElem inside
  have flag : ((counted.validators.data[v.toNat]?).map (·.slashed)).getD true = false := by
    simpa [slashedFlagAt, found] using unslashed
  simp only [countedQuorum, quorumVoters, Finset.mem_filter, List.mem_toFinset, List.mem_append]
  exact ⟨.inl listed, flag⟩

/-- The two costs of V keys are the fall of those active in C and the stake of the others. -/
private theorem cV_split (h : Setting config checks g split fin pulled anc counted V) :
    voterFallCost pulled counted V + inactiveVoterCost pulled counted V =
      ∑ v ∈ V.filter (· ∈ countedActiveVoters counted), ((pulledBalance pulled v : ℤ) -
          countedBalance counted v)
        +
        ∑ v ∈ countedInactiveVoters counted V, (pulledBalance pulled v : ℤ) := by
  classical
  have sub : V ⊆ costKeys pulled counted := fun v hv =>
    Finset.mem_union_right _ (h.voting v hv).1
  unfold voterFallCost inactiveVoterCost countedInactiveVoters
  congr 1 <;>
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨_, a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨sub a, a, b⟩⟩

/-- The fall of the V keys, from their per-key facts. -/
theorem cV_le_of
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's tail is a run from the split to C.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    {eventsF eventsC : List (BalanceEvent preset)}
    -- A V key that is active in C falls from R to C by at most the terms below.
    (active : ∀ v ∈ V, v ∈ countedActiveVoters counted → (pulledBalance pulled v : ℤ) -
        countedBalance counted v
      ≤
      -- The first term is the key's fall in the pin terms.
      ((pinTerms config pulled anc fin).fall v.toNat : ℤ) +
        -- It adds C's sync movement and the sync debits since finalization, which C's floor omits.
        ((eventsF.map (Internal.syncDebit v.toNat)).sum + Internal.syncF eventsC v.toNat) +
          -- C's floor also leaves out the rounding band of those sync debits.
          Internal.bandR (eventsF ++ eventsC) v.toNat)
    -- A V key that is not active in C has an R balance of at most the same terms and its charges.
    (left : ∀ v ∈ countedInactiveVoters counted V, (pulledBalance pulled v : ℤ) ≤
      ((pinTerms config pulled anc fin).fall v.toNat +
        ((eventsF.map (Internal.syncDebit v.toNat)).sum + Internal.syncF eventsC v.toNat) +
        -- The charges are the band, the exit charge on C's tail, and the exiting and late terms.
        Internal.bandR (eventsF ++ eventsC) v.toNat + Internal.exitQ tailC v.toNat +
        (if (pinTerms config pulled anc fin).exitingB v.toNat = true then pulledBalance pulled v
          else 0) +
        (if (pinTerms config pulled anc fin).lateB v.toNat = true then pulledBalance pulled v
          else 0) : ℕ)) :
    -- The fall cost and the inactive cost of V are at most the sum of the terms below.
    voterFallCost pulled counted V + inactiveVoterCost pulled counted V ≤
      -- The first term is the falls of the V keys in the pin terms.
      ((∑ v ∈ V, (pinTerms config pulled anc fin).fall v.toNat) +
        -- The run from the finalized block adds the sync debits, and C's tail the sync movement.
        (∑ v ∈ V,
          ((eventsF.map (Internal.syncDebit v.toNat)).sum + Internal.syncF eventsC v.toNat)) +
        -- Each V key adds the rounding band of its sync debits.
        (∑ v ∈ V, Internal.bandR (eventsF ++ eventsC) v.toNat) +
        -- Each V key not active in C adds its exit charge on C's tail.
        (∑ v ∈ (countedInactiveVoters counted V), Internal.exitQ tailC v.toNat) +
        -- Each V key not active in C whose exit R reads adds its R balance.
        (∑ v ∈ (countedInactiveVoters counted V) with
            (pinTerms config pulled anc fin).exitingB v.toNat = true,
          pulledBalance pulled v) +
        -- Each V key not active in C that is late at R adds its R balance.
        (∑ v ∈ (countedInactiveVoters counted V) with
            (pinTerms config pulled anc fin).lateB v.toNat = true,
          pulledBalance pulled v) : ℕ) := by
  classical
  rw [cV_split h]
  -- the bound of each key that does not depend on how it left
  let P : ValidatorIndex → ℕ := fun v =>
    (pinTerms config pulled anc fin).fall v.toNat +
      ((eventsF.map (Internal.syncDebit v.toNat)).sum + Internal.syncF eventsC v.toNat) +
        Internal.bandR (eventsF ++ eventsC) v.toNat
  let X : ValidatorIndex → ℕ := fun v =>
    Internal.exitQ tailC v.toNat +
      (if (pinTerms config pulled anc fin).exitingB v.toNat = true then pulledBalance pulled v
        else 0) +
      (if (pinTerms config pulled anc fin).lateB v.toNat = true then pulledBalance pulled v else 0)
  have first : ∑ v ∈ V.filter (· ∈ countedActiveVoters counted),
      ((pulledBalance pulled v : ℤ) - countedBalance counted v) ≤
      ∑ v ∈ V.filter (· ∈ countedActiveVoters counted), (P v : ℤ) := by
    refine Finset.sum_le_sum fun v hv => ?_
    obtain ⟨member, act⟩ := Finset.mem_filter.mp hv
    have := active v member act
    simp only [P]
    push_cast at this ⊢
    omega
  have second : ∑ v ∈ countedInactiveVoters counted V, (pulledBalance pulled v : ℤ) ≤
      ∑ v ∈ countedInactiveVoters counted V, ((P v : ℤ) + X v) := by
    refine Finset.sum_le_sum fun v hv => ?_
    have := left v hv
    simp only [P, X]
    push_cast at this ⊢
    omega
  have partition : ∑ v ∈ V, (P v : ℤ) =
      ∑ v ∈ V.filter (· ∈ countedActiveVoters counted), (P v : ℤ) +
        ∑ v ∈ countedInactiveVoters counted V, (P v : ℤ) := by
    unfold countedInactiveVoters
    exact (Finset.sum_filter_add_sum_filter_not V (· ∈ countedActiveVoters counted) _).symm
  have total : ∑ v ∈ V, (P v : ℤ) =
      ((∑ v ∈ V, (pinTerms config pulled anc fin).fall v.toNat) +
        (∑ v ∈ V,
          ((eventsF.map (Internal.syncDebit v.toNat)).sum + Internal.syncF eventsC v.toNat)) +
        (∑ v ∈ V, Internal.bandR (eventsF ++ eventsC) v.toNat) : ℕ) := by
    simp only [P]
    push_cast
    simp only [Finset.sum_add_distrib]
  have exits : ∑ v ∈ countedInactiveVoters counted V, (X v : ℤ) =
      ((∑ v ∈ (countedInactiveVoters counted V), Internal.exitQ tailC v.toNat) +
        (∑ v ∈ (countedInactiveVoters counted V) with
            (pinTerms config pulled anc fin).exitingB v.toNat = true,
          pulledBalance pulled v) +
        (∑ v ∈ (countedInactiveVoters counted V) with
            (pinTerms config pulled anc fin).lateB v.toNat = true,
          pulledBalance pulled v) : ℕ) := by
    simp only [X, Finset.sum_filter]
    push_cast
    simp only [Finset.sum_add_distrib]
  have split : ∑ v ∈ countedInactiveVoters counted V, ((P v : ℤ) + X v) =
      ∑ v ∈ countedInactiveVoters counted V, (P v : ℤ) +
        ∑ v ∈ countedInactiveVoters counted V, (X v : ℤ) :=
    Finset.sum_add_distrib
  push_cast at total exits ⊢
  omega

/-- A key that is unslashed at the end of a run is unslashed at its start.

A slashed validator stays slashed at its index along a run. -/
theorem unslashed_of_run {x y : ForkedBeaconState preset} (run : Run config checks x y)
    {i : ℕ} {a : Validator} (found : x.state.validators.data[i]? = some a)
    (clean : ∀ w, y.state.validators.data[i]? = some w → w.slashed = false) :
    a.slashed = false := by
  cases flag : a.slashed
  · rfl
  · obtain ⟨u, read, marked⟩ := run.slashedPersistence i a found flag
    simp [clean u read] at marked

open DirectSafety.Apriori in
/-- The guard's slashing quotient is at most the fork's.

From Electra they are equal.

Before it the guard reads the least quotient of the forks before Electra. -/
theorem quotient_le_fork (x : BeaconState preset fork) (high : ℕ) :
    minSlashingPenaltyQuotient preset (preElectraEpochs config ⟨fork, x⟩ high) ≤
      (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat := by
  by_cases electra : .pectra ≤ fork
  · have zero : preElectraEpochs config (⟨fork, x⟩ : ForkedBeaconState preset) high = 0 := by
      have notBefore : ¬ fork < .pectra := Nat.not_lt_of_ge electra
      simp [preElectraEpochs, notBefore]
    simp [minSlashingPenaltyQuotient, zero, minSlashingPenaltyQuotient_of_electra electra]
  have before : fork < .pectra := Nat.lt_of_not_le electra
  have positive : 0 < preElectraEpochs config (⟨fork, x⟩ : ForkedBeaconState preset) high := by
    unfold preElectraEpochs
    simp only [before, ↓reduceIte]
    split_ifs <;> omega
  simp only [minSlashingPenaltyQuotient, positive, ↓reduceIte, EthLib.Consensus.parameters,
    ge_iff_le, electra]
  split_ifs <;> omega

/-- The guards of the floor trace that do not read the key, on a run from a state `zs`. -/
private theorem floor_guards
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- A run goes from the finalized block to `zs`, on R's branch or on C's.
    {zs y : BeaconState preset fork} (pre : Run config checks ⟨fork, fin⟩ ⟨fork, zs⟩)
    -- The run ends at any state `y` that is at most one epoch after `pulled`.
    (endpoint : (getCurrentEpoch y).toNat ≤ (getCurrentEpoch pulled).toNat + 1) :
    -- The slashing quotient of the fork is at least the guard's, which is positive.
    0 < (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
    -- Take each step of a run from `zs` to `y`.
    ∀ {m n : ForkedBeaconState preset}, Run config checks ⟨fork, zs⟩ m →
      ∀ step : Step config checks m n, Run config checks n ⟨fork, y⟩ →
      -- The step starts before the epoch of `zs` plus the slashings vector less its half.
      (getCurrentEpoch m.state).toNat < (getCurrentEpoch zs).toNat +
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
          (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat ∧
      -- The fork's slashing quotient is at most that of the fork where the step starts.
      (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ≤
        (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
      -- No step records a crossing event, since the run stays at one fork.
      ∀ events, step.balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .crossing := by
  obtain ⟨toFin⟩ := h.toFin
  have finZ : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch zs).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  refine ⟨?_, fun {m n} before step after => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨_, _, _, _, _, _, _, quotient, _⟩ := h.guard.1
    exact Nat.lt_of_lt_of_le quotient (Internal.quotient_le_fork fin _)
  · have window := DirectSafety.Apriori.Internal.short_window_of_guardWith h.guard.1 endpoint
      ((Run.nil.snoc step).append after)
    simp only at window ⊢
    omega
  · have same : m.fork = fork := Fork.ctorIdx_injective (Nat.le_antisymm
      (fork_le_of_chainSteps ((Run.nil.snoc step).append after).chainSteps)
      (fork_le_of_chainSteps before.chainSteps))
    rw [same]
  · intro added addedOk
    -- The step starts from Electra, or it ends before Electra.
    have regime : .pectra ≤ m.fork ∨ n.fork < .pectra := by
      by_cases electra : .pectra ≤ fork
      · exact .inl (Nat.le_trans electra (fork_le_of_chainSteps before.chainSteps))
      · exact .inr (Nat.lt_of_le_of_lt (fork_le_of_chainSteps after.chainSteps)
          (Nat.lt_of_not_le electra))
    exact DirectSafety.Apriori.Internal.no_crossing_of_regime_any_fork (toFin.append pre) before
      h.genesis h.caps step regime
      (.of_lt_pq (Nat.lt_of_le_of_lt (fork_le_of_chainSteps after.chainSteps)
        (h.beforePq))) addedOk

/-- R's balance of a key that is not withdrawable in the window falls only by its debit events. -/
theorem key_floorR_from
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The state `zs` lies on R's run from the finalized block.
    -- The rest of the run leads to `pulled`.
    {zs : BeaconState preset fork} (pre : Run config checks ⟨fork, fin⟩ ⟨fork, zs⟩)
    (rest : Run config checks ⟨fork, zs⟩ ⟨fork, pulled⟩) (high : ℕ)
    -- The epoch of `pulled` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch pulled).toNat ≤ high + 1)
    -- The replay of the rest, for steps starting by epoch `high + 1`, records `events`.
    {events : List (BalanceEvent preset)} (replayed : rest.balanceEvents high = .ok events)
    (i : ValidatorIndex) (val : Validator)
    -- The key `i` has the record `val` at `zs`.
    (initial : zs.validators.data[i.toNat]? = some val)
    -- The key is not slashed at `pulled`.
    (stays : ∀ w, pulled.validators.data[i.toNat]? = some w → w.slashed = false)
    -- After each step of the rest, the key's exit epoch is after epoch `high + 1`.
    (retained : ∀ {m n : ForkedBeaconState preset} (before : Run config checks ⟨fork, zs⟩ m)
      (step : Step config checks m n) (after : Run config checks n ⟨fork, pulled⟩),
      (before.snoc step).append after = rest → ∀ w,
      n.state.validators.data[i.toNat]? = some w → high + 1 < w.exitEpoch.toNat ∨
        -- Or the key may exit, with its withdrawable epoch at the step's start after `high + 1`.
        ∀ u, m.state.validators.data[i.toNat]? = some u → high + 1 < u.withdrawableEpoch.toNat) :
    -- The floor starts from the smaller of the key's balance at `zs` and its cap.
    min (actualBalanceAt ⟨fork, zs⟩ i.toNat)
        (maxEffectiveBalanceAtFork preset fork val).toNat ≤
      -- It is at most the key's balance at `pulled` plus its debits below.
      actualBalanceAt ⟨fork, pulled⟩ i.toNat +
        -- It adds the key's penalty and inactivity penalty debits in the events.
        (events.map (DirectSafety.Apriori.Internal.penaltyDebit i.toNat)).sum +
        -- It adds the key's sync debits in the events.
        (events.map (Internal.syncDebit i.toNat)).sum +
        -- It adds the key's payments of the pending-partial pass in the events.
        (events.map (DirectSafety.Apriori.Internal.floorPartialDebit i)).sum := by
  obtain ⟨toFin⟩ := h.toFin
  -- The guards of the floor trace come from the setting's guard at the finalized block.
  -- The window of the slashing vector is the guard's.
  -- The slashing quotient is the fork's, which is at least the guard's.
  -- No step records a crossing event, since the run stays at one fork.
  obtain ⟨positive, guards⟩ := floor_guards h pre (y := pulled) (Nat.le_succ _)
  refine Internal.Run.balanceFloor_events_of_route (toFin.append pre) rest h.genesis h.caps
    (Internal.Setting.delay h)
    (Setting.small h (pre.append rest) (fun _ => Nat.le_refl _) (Nat.le_succ _))
    (.of_lt_pq (h.beforePq)) high endEpoch i
    val initial (.inr (Nat.le_refl _)) _ positive ?_ stays replayed
  intro m n before step after cut w found
  exact ⟨retained before step after cut w found, guards before step after⟩

/-- From Fusaka until PQ, the parameters are those of Fusaka.

PQ changes the limit of attestations of a block. -/
theorem parameters_of_fusaka {fork : Fork} (fusaka : .fusaka ≤ fork) (before : fork < .pq) :
    EthLib.Consensus.parameters preset fork = EthLib.Consensus.parameters preset .fusaka := by
  cases fork <;> first
    | rfl
    | exact absurd fusaka (by decide)
    | exact absurd before (by decide)

/-- The floor debit of a replay is its penalties plus its sync debits. -/
theorem floorPenaltyDebit_sum (i : ℕ) (events : List (BalanceEvent preset)) :
    (events.map (DirectSafety.Apriori.Internal.floorPenaltyDebit i)).sum =
      (events.map (DirectSafety.Apriori.Internal.penaltyDebit i)).sum +
        (events.map (Internal.syncDebit i)).sum := by
  rw [← List.sum_map_add]
  rfl

/-- The debit that a segment's potential floor leaves is at most the debits of the whole run.

The run's events are the segment's, then the rest.

The debits are the sync debits and the partial withdrawals. -/
private theorem prefix_debit_le (i : ValidatorIndex) (before rest : List (BalanceEvent preset))
    (D : ℕ) (split : D + (before.map (DirectSafety.Apriori.Internal.penaltyDebit i.toNat)).sum =
      (before.map (DirectSafety.Apriori.Internal.floorPenaltyDebit i.toNat)).sum +
        (before.map (DirectSafety.Apriori.Internal.floorPartialDebit i)).sum) :
    D ≤ ((before ++ rest).map (Internal.syncDebit i.toNat)).sum +
      ((before ++ rest).map (DirectSafety.Apriori.Internal.floorPartialDebit i)).sum := by
  have splitDebit := Internal.floorPenaltyDebit_sum i.toNat before
  simp only [List.map_append, List.sum_append]
  omega

/-- A run's debit events and one slashing penalty bound the fall of a key's balance. -/
theorem slashed_floor
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    {zs e : BeaconState preset fork}
    -- The run starts at a state `zs` of R's run from the finalized block.
    (toZ : Run config checks ⟨fork, fin⟩ ⟨fork, zs⟩)
    -- It ends within one epoch after the call.
    (near : (getCurrentEpoch e).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    -- The run goes from `zs` to `e`.
    (tail : Run config checks ⟨fork, zs⟩ ⟨fork, e⟩) (high : ℕ)
    -- The epoch of `e` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch e).toNat ≤ high + 1)
    -- The replay of the run, for steps starting by epoch `high + 1`, records `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (i : ValidatorIndex) (val : Validator)
    -- The key `i` has the record `val` at `zs`.
    (initial : zs.validators.data[i.toNat]? = some val)
    -- The key need not be slashed, and a key slashed at `zs` has a late withdrawal.
    (slashedLate : val.slashed = true → (getCurrentEpoch fin).toNat +
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤ val.withdrawableEpoch.toNat)
    (top : ℕ)
    -- Its effective balance stays at most `top` along the run.
    (envelope : ∀ z ∈ tail.balancePath, effectiveAt z i.toNat ≤ top)
    -- After each step of the run, the key's exit epoch is after epoch `high + 1`.
    (retained : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks ⟨fork, zs⟩ m)
      (step : Step config checks m n) (post : Run config checks n ⟨fork, e⟩),
      (pre.snoc step).append post = tail → ∀ w, n.state.validators.data[i.toNat]? = some w →
      high + 1 < w.exitEpoch.toNat ∨
        -- Or the key's withdrawable epoch at the step's start is after epoch `high + 1`.
        ∀ u, m.state.validators.data[i.toNat]? = some u → high + 1 < u.withdrawableEpoch.toNat) :
    -- The floor starts from the smaller of the key's balance at `zs` and its largest balance.
    min (actualBalanceAt ⟨fork, zs⟩ i.toNat)
        (maxEffectiveBalanceAtFork preset fork val).toNat ≤
      -- It is at most the key's balance at `e` plus its debits below.
      actualBalanceAt ⟨fork, e⟩ i.toNat +
        -- It adds the key's penalty and inactivity penalty debits in the events.
        (events.map (DirectSafety.Apriori.Internal.penaltyDebit i.toNat)).sum +
        -- It adds the key's sync debits in the events.
        (events.map (Internal.syncDebit i.toNat)).sum +
        -- It adds the key's payments of the pending-partial pass in the events.
        (events.map (DirectSafety.Apriori.Internal.floorPartialDebit i)).sum +
        -- A key slashed at `zs` adds nothing; any other key adds `top` over the slashing quotient.
        (if val.slashed = true then 0 else
          top / (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat) := by
  obtain ⟨toFin⟩ := h.toFin
  -- The guard at the finalized block supplies the conditions for the floor along the branch.
  -- No step records a crossing event, since the run stays at one fork.
  obtain ⟨positive, guards⟩ := floor_guards h toZ (y := e) near
  have member : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks ⟨fork, zs⟩ m)
      (step : Step config checks m n) (post : Run config checks n ⟨fork, e⟩),
      (pre.snoc step).append post = tail → m ∈ tail.balancePath := by
    intro m n pre step post cut
    obtain ⟨front, atEnd⟩ := Run.balancePath_last pre
    have path := Run.balancePath_append (pre.snoc step) post
    rw [cut] at path
    rw [path]
    simp [Run.balancePath, atEnd]
  have start : effectiveAt ⟨fork, zs⟩ i.toNat ≤ top := by
    obtain ⟨rest, atHead⟩ := Run.balancePath_head tail
    exact envelope _ (by rw [atHead]; exact List.mem_cons_self)
  obtain ⟨last, trace, balance, debt, -, w, -, -, -, -, ceiling, startNone⟩ :=
    DirectSafety.Apriori.Internal.FloorTrace.run_of_le_cap_general_any_fork (toFin.append toZ) tail
      h.genesis h.caps (Internal.Setting.delay h)
      (Setting.small h (toZ.append tail) (fun _ => Nat.le_refl _) near) (.refl fork) high endEpoch i
      val initial
      (.inr (Nat.le_refl _))
      (min (actualBalanceAt ⟨fork, zs⟩ i.toNat)
        (maxEffectiveBalanceAtFork preset fork val).toNat) top _
      (Nat.min_le_right _ _) positive
      (fun pre step post cut w found =>
        ⟨retained pre step post cut w found,
          ⟨fun _ => (guards pre step post).1, fun s => by
            have window := DirectSafety.Apriori.Internal.short_window_of_guardWith h.guard.1 near
              ((Run.nil.snoc step).append post)
            -- The window is under half the vector, so a delayed penalty is not due on the run.
            have late := slashedLate s
            simp only [UInt64.toNat_div, UInt64.reduceToNat] at window ⊢
            omega⟩,
          (guards pre step post).2⟩)
      replayed
  obtain ⟨-, below⟩ := ceiling top start fun pre step post cut =>
    envelope _ (member pre step post cut)
  have floor := DirectSafety.Apriori.Internal.FloorTrace.balance_floor_general trace
    (by simp)
  have penalty : last.slashedHigh.elim 0 (fun s =>
      top / (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat + (s - top)) ≤
      (if val.slashed = true then 0 else
        top / (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat) := by
    by_cases startSlashed : val.slashed = true
    · rw [startNone startSlashed, ite_eq_left startSlashed]
      exact Nat.le_refl _
    · rw [ite_eq_right startSlashed]
      cases flag : last.slashedHigh with
      | none => exact Nat.zero_le _
      | some s =>
        have capped := below s flag
        simp only [Option.elim]
        omega
  rw [balance, debt, Internal.floorPenaltyDebit_sum] at floor
  split_ifs at penalty ⊢ <;> omega

/-- A state of the balance path of a run is the end of a prefix of the run.

The state inside a slot step comes after the epoch transition and before the upgrades.

It is the end of the step, since no fork upgrade runs when the fork does not rise. -/
theorem balancePath_endpoint {x m y : ForkedBeaconState preset}
    (rp : Run config checks x m) (rest : Run config checks m y) (back : y.fork ≤ x.fork)
    {p : ForkedBeaconState preset} (member : p ∈ rp.balancePath) :
    ∃ (r1 : Run config checks x p) (r2 : Run config checks p y),
      r1.append r2 = rp.append rest := by
  rcases rp.mem_balancePath_split member with
    ⟨rq, rest', eq⟩ | ⟨q, n, rq, ok, rest', adv, eq, -, hp, up⟩
  · subst eq
    exact ⟨rq, rest'.append rest, Run.append_assoc _ _ _⟩
  · subst eq
    have order : n.fork ≤ q.fork :=
      Nat.le_trans (fork_le_of_chainSteps rest'.chainSteps)
        (Nat.le_trans (fork_le_of_chainSteps rest.chainSteps)
          (Nat.le_trans back (fork_le_of_chainSteps rq.chainSteps)))
    have same := processUpgrades_eq_of_fork_le up order
    have pn : p = n := hp.trans same.symm
    subst pn
    exact ⟨rq.snoc (Step.slot ok), rest'.append rest, Run.append_assoc _ _ _⟩

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The guards of the floor trace of a segment of C's run. -/
private theorem segment_guards
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The end `e` of C's run.
    {e : BeaconState preset fork}
    -- The epoch of `e` is at most one past R's epoch.
    (near : (getCurrentEpoch e).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    -- The key and the two ends of the segment.
    (i : ValidatorIndex)
    {wS pS : BeaconState preset fork}
    -- A run from the finalized block reaches the start `wS` of the segment.
    (pre : Run config checks ⟨fork, fin⟩ ⟨fork, wS⟩)
    -- The segment runs from `wS` to `pS`.
    (seg : Run config checks ⟨fork, wS⟩ ⟨fork, pS⟩)
    -- A run from `pS` to `e` follows it.
    (rest : Run config checks ⟨fork, pS⟩ ⟨fork, e⟩)
    -- At each step of the segment, the key's exit or withdrawal is after R's next epoch.
    (retained : ∀ {m n : ForkedBeaconState preset} (before : Run config checks ⟨fork, wS⟩ m)
      (step : Step config checks m n) (after : Run config checks n ⟨fork, pS⟩),
      (before.snoc step).append after = seg → ∀ w,
      n.state.validators.data[i.toNat]? = some w →
      ((getCurrentEpoch pulled).toNat + 1 < w.exitEpoch.toNat ∨
        ∀ u, m.state.validators.data[i.toNat]? = some u →
          (getCurrentEpoch pulled).toNat + 1 < u.withdrawableEpoch.toNat)) :
    -- The epoch of `pS` is at most one past R's epoch.
    (getCurrentEpoch pS).toNat ≤ (getCurrentEpoch pulled).toNat + 1 ∧
      -- Some `quotient` is positive.
      ∃ quotient : ℕ, 0 < quotient ∧
        -- It is the slashing quotient of the fork.
        quotient = (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
        -- Each step of the segment, from `m` to `n`, meets four guards.
        ∀ {m n : ForkedBeaconState preset} (before : Run config checks ⟨fork, wS⟩ m)
          (step : Step config checks m n) (after : Run config checks n ⟨fork, pS⟩),
          (before.snoc step).append after = seg → ∀ w,
          n.state.validators.data[i.toNat]? = some w →
          -- At that step, the key's exit or withdrawal is after R's next epoch.
          ((getCurrentEpoch pulled).toNat + 1 < w.exitEpoch.toNat ∨
            ∀ u, m.state.validators.data[i.toNat]? = some u →
              (getCurrentEpoch pulled).toNat + 1 < u.withdrawableEpoch.toNat) ∧
          -- The step starts before the epoch of `wS` plus the slashings vector less its half.
          (getCurrentEpoch m.state).toNat < (getCurrentEpoch wS).toNat +
            preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
              (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat ∧
          -- The slashing quotient of the fork at the step is at least `quotient`.
          quotient ≤
            (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
          -- No balance event of the step comes from a fork crossing.
          ∀ events, step.balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .crossing := by
  have order := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
  simp only at order
  have endEpoch : (getCurrentEpoch pS).toNat ≤ (getCurrentEpoch pulled).toNat + 1 := by omega
  obtain ⟨positive, guards⟩ := floor_guards h (zs := wS) (y := pS) pre endEpoch
  exact ⟨endEpoch, _, positive, rfl,
    fun before step after cut w found =>
      ⟨retained before step after cut w found, guards before step after⟩⟩

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The potential floor of a segment of C's run, read at the state where the segment starts. -/
theorem segment_potential
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    {e : BeaconState preset fork}
    -- The end `e` is within one epoch after the call.
    (near : (getCurrentEpoch e).toNat ≤ (getCurrentEpoch pulled).toNat + 1) (i : ValidatorIndex)
    -- The key is unslashed at the end.
    (clean : ∀ w, e.validators.data[i.toNat]? = some w → w.slashed = false)
    -- A run from the finalized block to `wS` comes before the segment.
    {wS pS : BeaconState preset fork} (pre : Run config checks ⟨fork, fin⟩ ⟨fork, wS⟩)
    -- The segment runs from `wS` to `pS`, and a run to the end `e` comes after it.
    (seg : Run config checks ⟨fork, wS⟩ ⟨fork, pS⟩) (rest : Run config checks ⟨fork, pS⟩ ⟨fork, e⟩)
    -- The key has the record `valW` at `wS`.
    (valW : Validator) (initialW : wS.validators.data[i.toNat]? = some valW)
    -- After each step of the segment, the key's exit epoch is after R's next epoch.
    (retained : ∀ {m n : ForkedBeaconState preset} (before : Run config checks ⟨fork, wS⟩ m)
      (step : Step config checks m n) (after : Run config checks n ⟨fork, pS⟩),
      (before.snoc step).append after = seg → ∀ w,
      n.state.validators.data[i.toNat]? = some w →
      ((getCurrentEpoch pulled).toNat + 1 < w.exitEpoch.toNat ∨
        -- Or the key's withdrawable epoch at the step's start is after R's next epoch.
        ∀ u, m.state.validators.data[i.toNat]? = some u →
          (getCurrentEpoch pulled).toNat + 1 < u.withdrawableEpoch.toNat))
    -- Take a slack and a penalty rate of `ρn` over `ρd`.
    (slack ρn ρd : ℕ)
    -- At `wS`, the key's effective balance is at most its balance, the downward band and `slack`.
    (start : effectiveAt (⟨fork, wS⟩ : ForkedBeaconState preset) i.toNat ≤
      actualBalanceAt (⟨fork, wS⟩ : ForkedBeaconState preset) i.toNat +
        (preset.downwardBand + slack))
    -- The rate bounds the pass penalties of each step by a fraction of its effective balance.
    (pass : ∀ {m n : ForkedBeaconState preset} (before : Run config checks ⟨fork, wS⟩ m)
      (step : Step config checks m n) (after : Run config checks n ⟨fork, pS⟩),
      (before.snoc step).append after = seg → ∀ evs, step.balanceEvents = .ok evs →
      (evs.map (penaltyDebit i.toNat)).sum ≤ ρn * effectiveAt m i.toNat / ρd)
    {segEvents : List (BalanceEvent preset)}
    -- The replay of the segment, for steps starting by R's next epoch, records `segEvents`.
    (segOk : seg.balanceEvents (getCurrentEpoch pulled).toNat = .ok segEvents) :
    -- Some `D` plus the penalty debits of the segment is its floor penalty and partial debits.
    ∃ D, D + (segEvents.map (penaltyDebit i.toNat)).sum =
        (segEvents.map (floorPenaltyDebit i.toNat)).sum +
          (segEvents.map (floorPartialDebit i)).sum ∧
      -- The rate left after the segment's epochs scales the floor's start plus the band.
      (ρd - ρn * ((getCurrentEpoch pS).toNat - (getCurrentEpoch wS).toNat)) *
          -- The floor's start is the smaller of the key's balance and cap at the segment's start.
          (min (actualBalanceAt (⟨fork, wS⟩ : ForkedBeaconState preset) i.toNat)
              (maxEffectiveBalanceAtFork preset fork valW).toNat +
            preset.downwardBand) ≤
        -- That is at most `ρd` times the balance at `pS`, `D` and the band, plus `ρn * slack`.
        ρd * (actualBalanceAt (⟨fork, pS⟩ : ForkedBeaconState preset) i.toNat + D +
          preset.downwardBand) + ρn * slack := by
  obtain ⟨toFin⟩ := h.toFin
  have small : .glamsterdam ≤ (⟨fork, pS⟩ : ForkedBeaconState preset).fork →
      pS.validators.data.size ≤ 2 ^ 40 :=
    Setting.small h (pre.append seg) (fun _ => Nat.le_refl _)
      (Nat.le_trans
        (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)) near)
  obtain ⟨endEpoch, quotient, positive, -, guards⟩ :=
    segment_guards h near i pre seg rest retained
  exact FloorTrace.run_potential_floor_once_any_fork (toFin.append pre) seg h.genesis h.caps
    (Internal.Setting.delay h) small (.refl fork)
    (.inr (Nat.le_refl _)) h.bands (getCurrentEpoch pulled).toNat endEpoch i valW initialW
    (fun w found => Internal.unslashed_of_run rest found clean) quotient positive guards segOk slack
      ρn ρd
    start pass

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The potential floor of a segment of C's run for a key that is unslashed at its start. -/
private theorem segment_potential_slash
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    {e : BeaconState preset fork}
    -- The end `e` is within one epoch after the call.
    (near : (getCurrentEpoch e).toNat ≤ (getCurrentEpoch pulled).toNat + 1) (i : ValidatorIndex)
    -- A run from the finalized block to `wS` comes before the segment.
    {wS pS : BeaconState preset fork} (pre : Run config checks ⟨fork, fin⟩ ⟨fork, wS⟩)
    -- The segment runs from `wS` to `pS`, and a run to the end `e` comes after it.
    (seg : Run config checks ⟨fork, wS⟩ ⟨fork, pS⟩) (rest : Run config checks ⟨fork, pS⟩ ⟨fork, e⟩)
    -- The key has the record `valW` at `wS`.
    (valW : Validator) (initialW : wS.validators.data[i.toNat]? = some valW)
    -- The key is unslashed at `wS`, but may be slashed at the segment's end or at C's end.
    (unslashed : valW.slashed = false)
    -- After each step of the segment, the key's exit epoch is after R's next epoch.
    (retained : ∀ {m n : ForkedBeaconState preset} (before : Run config checks ⟨fork, wS⟩ m)
      (step : Step config checks m n) (after : Run config checks n ⟨fork, pS⟩),
      (before.snoc step).append after = seg → ∀ w,
      n.state.validators.data[i.toNat]? = some w →
      ((getCurrentEpoch pulled).toNat + 1 < w.exitEpoch.toNat ∨
        -- Or the key's withdrawable epoch at the step's start is after R's next epoch.
        ∀ u, m.state.validators.data[i.toNat]? = some u →
          (getCurrentEpoch pulled).toNat + 1 < u.withdrawableEpoch.toNat))
    -- Take a slack and a penalty rate of `ρn` over `ρd`.
    (slack ρn ρd : ℕ)
    -- At `wS`, the key's effective balance is at most its balance, the downward band and `slack`.
    (start : effectiveAt (⟨fork, wS⟩ : ForkedBeaconState preset) i.toNat ≤
      actualBalanceAt (⟨fork, wS⟩ : ForkedBeaconState preset) i.toNat +
        (preset.downwardBand + slack))
    -- The rate bounds the pass penalties of each step by a fraction of its effective balance.
    (pass : ∀ {m n : ForkedBeaconState preset} (before : Run config checks ⟨fork, wS⟩ m)
      (step : Step config checks m n) (after : Run config checks n ⟨fork, pS⟩),
      (before.snoc step).append after = seg → ∀ evs, step.balanceEvents = .ok evs →
      (evs.map (penaltyDebit i.toNat)).sum ≤ ρn * effectiveAt m i.toNat / ρd)
    {segEvents : List (BalanceEvent preset)}
    -- The replay of the segment, for steps starting by R's next epoch, records `segEvents`.
    (segOk : seg.balanceEvents (getCurrentEpoch pulled).toNat = .ok segEvents) :
    -- Some `D` plus the penalty debits of the segment is its floor penalty and partial debits.
    ∃ D, D + (segEvents.map (penaltyDebit i.toNat)).sum =
        (segEvents.map (floorPenaltyDebit i.toNat)).sum +
          (segEvents.map (floorPartialDebit i)).sum ∧
      -- The closed form is the one of a slash with the fork's quotient, over one more epoch.
      ((EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat - 1) *
          -- It scales the floor's start plus the band by the rate left one epoch after the segment.
          ((ρd - ρn * ((getCurrentEpoch pS).toNat - (getCurrentEpoch wS).toNat + 1)) *
            (min (actualBalanceAt (⟨fork, wS⟩ : ForkedBeaconState preset) i.toNat)
                (maxEffectiveBalanceAtFork preset fork valW).toNat +
              preset.downwardBand)) ≤
        -- That is at most the quotient times the unslashed bound, plus `ρd` times band and slack.
        (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat *
          (ρd * (actualBalanceAt (⟨fork, pS⟩ : ForkedBeaconState preset) i.toNat + D +
          preset.downwardBand) + ρn * slack) + ρd * (preset.downwardBand + slack) := by
  -- A key still unslashed at the end needs no slashing deduction, which this form cannot give.
  obtain ⟨toFin⟩ := h.toFin
  have small : .glamsterdam ≤ (⟨fork, pS⟩ : ForkedBeaconState preset).fork →
      pS.validators.data.size ≤ 2 ^ 40 :=
    Setting.small h (pre.append seg) (fun _ => Nat.le_refl _)
      (Nat.le_trans
        (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)) near)
  obtain ⟨endEpoch, quotient, -, same, guards⟩ :=
    segment_guards h near i pre seg rest retained
  have two : 2 ≤ quotient := same ▸ h.facts.quotient fork
  rw [← same]
  exact FloorTrace.run_potential_floor_slash_any_fork (toFin.append pre) seg h.genesis h.caps
    (Internal.Setting.delay h) small (.refl fork)
    (.inr (Nat.le_refl _)) h.bands (getCurrentEpoch pulled).toNat endEpoch i valW initialW
    unslashed quotient two
    guards segOk slack ρn ρd start pass

/-- A state between two runs is of the fork of the start.

The end of the runs must not be of a later fork than the start.

A run never moves the fork back. -/
theorem fork_eq_of_run {x m y : ForkedBeaconState preset} (r1 : Run config checks x m)
    (r2 : Run config checks m y) (back : y.fork ≤ x.fork) : m.fork = x.fork :=
  Fork.ctorIdx_injective (Nat.le_antisymm
    (Nat.le_trans (fork_le_of_chainSteps r2.chainSteps) back) (fork_le_of_chainSteps r1.chainSteps))

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The balance of a key at every prefix end of C's run is above `floor`. -/
theorem cfloor_balance
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The run is C's from the finalized block to `e`.
    (e : BeaconState preset fork) (wholeRun : Run config checks ⟨fork, fin⟩ ⟨fork, e⟩)
    -- The end `e` is within one epoch after the call.
    (near : (getCurrentEpoch e).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    {events : List (BalanceEvent preset)}
    -- The replay of the run, for steps starting by R's next epoch, records `events`.
    (replayed : wholeRun.balanceEvents (getCurrentEpoch pulled).toNat = .ok events)
    -- The key `i` has the record `val` at the finalized block.
    (i : ValidatorIndex) (val : Validator) (initial : fin.validators.data[i.toNat]? = some val)
    -- The key is unslashed at the end.
    (clean : ∀ w, e.validators.data[i.toNat]? = some w → w.slashed = false)
    -- The floor uses the segment's exit guard at each step of the run.
    (retained : ∀ {m n : ForkedBeaconState preset} (before : Run config checks ⟨fork, fin⟩ m)
      (step : Step config checks m n) (after : Run config checks n ⟨fork, e⟩),
      (before.snoc step).append after = wholeRun → ∀ w,
      n.state.validators.data[i.toNat]? = some w →
      -- After the step, the key's exit epoch is after R's next epoch.
      ((getCurrentEpoch pulled).toNat + 1 < w.exitEpoch.toNat ∨
        -- Or the key's withdrawable epoch at the step's start is after R's next epoch.
        ∀ u, m.state.validators.data[i.toNat]? = some u →
          (getCurrentEpoch pulled).toNat + 1 < u.withdrawableEpoch.toNat))
    -- Take a slack, a penalty rate of `ρn` over `ρd`, and a floor `floor`.
    (slack ρn ρd floor : ℕ)
    -- At the finalized block, the key's effective balance is at most its balance, band and slack.
    (start : effectiveAt (⟨fork, fin⟩ : ForkedBeaconState preset) i.toNat ≤
      actualBalanceAt (⟨fork, fin⟩ : ForkedBeaconState preset) i.toNat +
        (preset.downwardBand + slack))
    -- It also uses a bound on the rate of penalties per pass.
    (pass : ∀ {m n : ForkedBeaconState preset} (before : Run config checks ⟨fork, fin⟩ m)
      (step : Step config checks m n) (after : Run config checks n ⟨fork, e⟩),
      (before.snoc step).append after = wholeRun → ∀ evs,
      step.balanceEvents = .ok evs →
      (evs.map (penaltyDebit i.toNat)).sum ≤ ρn * effectiveAt m i.toNat / ρd)
    -- This hypothesis is the arithmetic that fits the potential floor's closed form to `floor`.
    (arith : ∀ a D k : ℕ,
      -- It holds for each epoch count up to C's.
      k ≤ (getCurrentEpoch e).toNat - (getCurrentEpoch fin).toNat →
      -- It also holds for each debit at most the key's sync and partial debits over the run.
      D ≤ (events.map (Internal.syncDebit i.toNat)).sum + (events.map (floorPartialDebit i)).sum →
      -- The closed form holds for a balance `a`.
      (ρd - ρn * k) * (min (actualBalanceAt (⟨fork, fin⟩ : ForkedBeaconState preset) i.toNat)
          (maxEffectiveBalanceAtFork preset fork val).toNat +
        preset.downwardBand) ≤ ρd * (a + D + preset.downwardBand) + ρn * slack →
      -- Then `a` is at least `floor`.
      floor ≤ a) :
    -- Take each prefix of the run from the finalized block, ending at `p`.
    ∀ {p : ForkedBeaconState preset} (r1 : Run config checks ⟨fork, fin⟩ p)
      (r2 : Run config checks p ⟨fork, e⟩), r1.append r2 = wholeRun →
      -- The potential floor applies at the end of each prefix from the finalized block.
      floor ≤ actualBalanceAt p i.toNat := by
  intro p r1 r2 whole
  obtain ⟨pFork, pState⟩ := p
  obtain rfl : fork = pFork := (Internal.fork_eq_of_run r1 r2 (Nat.le_refl _)).symm
  have order := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps r2.chainSteps)
  simp only at order
  obtain ⟨before, beforeOk, isPrefix⟩ := Run.balanceEvents_prefix r1 r2
    (getCurrentEpoch pulled).toNat events (by rw [whole]; exact replayed)
  obtain ⟨D, split, closed⟩ := Internal.segment_potential h near i clean Run.nil r1 r2 val
      initial
    (fun before' step after cut' w found => retained before' step (after.append r2)
      (by rw [Run.append_assoc, cut', whole]) w found)
    slack ρn ρd start
    (fun before' step after cut' evs ok => pass before' step (after.append r2)
      (by rw [Run.append_assoc, cut', whole]) evs ok)
    beforeOk
  obtain ⟨rest', rfl⟩ := isPrefix
  have window : (getCurrentEpoch pState).toNat - (getCurrentEpoch fin).toNat ≤
      (getCurrentEpoch e).toNat - (getCurrentEpoch fin).toNat :=
    Nat.sub_le_sub_right order _
  exact arith _ D _ window (prefix_debit_le i before rest' D split) closed

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The balance of a key at every prefix end of C's run is above `floor`, less `loss`. -/
private theorem cfloor_balance_slash
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The run is C's from the finalized block to `e`.
    (e : BeaconState preset fork) (wholeRun : Run config checks ⟨fork, fin⟩ ⟨fork, e⟩)
    -- The end `e` is within one epoch after the call.
    (near : (getCurrentEpoch e).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    {events : List (BalanceEvent preset)}
    -- The replay of the run, for steps starting by R's next epoch, records `events`.
    (replayed : wholeRun.balanceEvents (getCurrentEpoch pulled).toNat = .ok events)
    -- The key `i` has the record `val` at the finalized block.
    (i : ValidatorIndex) (val : Validator) (initial : fin.validators.data[i.toNat]? = some val)
    -- The key is unslashed at the finalized block, and it may be slashed on C's run.
    (unslashed : val.slashed = false)
    -- The floor uses the segment's exit guard at each step of the run.
    (retained : ∀ {m n : ForkedBeaconState preset} (before : Run config checks ⟨fork, fin⟩ m)
      (step : Step config checks m n) (after : Run config checks n ⟨fork, e⟩),
      (before.snoc step).append after = wholeRun → ∀ w,
      n.state.validators.data[i.toNat]? = some w →
      -- After the step, the key's exit epoch is after R's next epoch.
      ((getCurrentEpoch pulled).toNat + 1 < w.exitEpoch.toNat ∨
        -- Or the key's withdrawable epoch at the step's start is after R's next epoch.
        ∀ u, m.state.validators.data[i.toNat]? = some u →
          (getCurrentEpoch pulled).toNat + 1 < u.withdrawableEpoch.toNat))
    -- Take a slack, a penalty rate of `ρn` over `ρd`, a floor `floor` and a slashing loss `loss`.
    (slack ρn ρd floor loss : ℕ)
    -- At the finalized block, the key's effective balance is at most its balance, band and slack.
    (start : effectiveAt (⟨fork, fin⟩ : ForkedBeaconState preset) i.toNat ≤
      actualBalanceAt (⟨fork, fin⟩ : ForkedBeaconState preset) i.toNat +
        (preset.downwardBand + slack))
    -- The rate bounds the pass penalties of each step by a fraction of its effective balance.
    (pass : ∀ {m n : ForkedBeaconState preset} (before : Run config checks ⟨fork, fin⟩ m)
      (step : Step config checks m n) (after : Run config checks n ⟨fork, e⟩),
      (before.snoc step).append after = wholeRun → ∀ evs,
      step.balanceEvents = .ok evs →
      (evs.map (penaltyDebit i.toNat)).sum ≤ ρn * effectiveAt m i.toNat / ρd)
    -- This hypothesis fits the closed form to `floor`, and `loss` is the slash's share.
    (arithS : ∀ a D k : ℕ,
      -- It holds for each epoch count up to C's.
      k ≤ (getCurrentEpoch e).toNat - (getCurrentEpoch fin).toNat →
      -- It also holds for each debit at most the key's sync and partial debits over the run.
      D ≤ (events.map (Internal.syncDebit i.toNat)).sum + (events.map (floorPartialDebit i)).sum →
      -- The slash form of the closed form holds for a balance `a`.
      ((EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat - 1) *
        -- It counts one more epoch than an unslashed key needs, even with a zero `loss`.
        ((ρd - ρn * (k + 1)) *
          (min (actualBalanceAt (⟨fork, fin⟩ : ForkedBeaconState preset) i.toNat)
            (maxEffectiveBalanceAtFork preset fork val).toNat + preset.downwardBand)) ≤
        (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat *
          (ρd * (a + D + preset.downwardBand) + ρn * slack) +
          ρd * (preset.downwardBand + slack) →
      -- Then `a` plus `loss` is at least `floor`.
      floor ≤ a + loss) :
    -- Take each prefix of the run from the finalized block, ending at `p`.
    ∀ {p : ForkedBeaconState preset} (r1 : Run config checks ⟨fork, fin⟩ p)
      (r2 : Run config checks p ⟨fork, e⟩), r1.append r2 = wholeRun →
      -- The potential floor, with the loss from slashing, holds at the end of the prefix.
      floor ≤ actualBalanceAt p i.toNat + loss := by
  intro p r1 r2 whole
  obtain ⟨pFork, pState⟩ := p
  obtain rfl : fork = pFork := (Internal.fork_eq_of_run r1 r2 (Nat.le_refl _)).symm
  have order := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps r2.chainSteps)
  simp only at order
  obtain ⟨before, beforeOk, isPrefix⟩ := Run.balanceEvents_prefix r1 r2
    (getCurrentEpoch pulled).toNat events (by rw [whole]; exact replayed)
  obtain ⟨D, split, closed⟩ := segment_potential_slash h near i Run.nil r1 r2 val initial
      unslashed
    (fun before' step after cut' w found => retained before' step (after.append r2)
      (by rw [Run.append_assoc, cut', whole]) w found)
    slack ρn ρd start
    (fun before' step after cut' evs ok => pass before' step (after.append r2)
      (by rw [Run.append_assoc, cut', whole]) evs ok)
    beforeOk
  obtain ⟨rest', rfl⟩ := isPrefix
  have window : (getCurrentEpoch pState).toNat - (getCurrentEpoch fin).toNat ≤
      (getCurrentEpoch e).toNat - (getCurrentEpoch fin).toNat :=
    Nat.sub_le_sub_right order _
  exact arithS _ D _ window (prefix_debit_le i before rest' D split) closed

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The effective balance of a key at a state of C's run is at least the least of three amounts. -/
private theorem cfloor_endpoint_of
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's run goes from the finalized block to its end `e`.
    (e : BeaconState preset fork) (wholeRun : Run config checks ⟨fork, fin⟩ ⟨fork, e⟩)
    -- The key and its record `val`.
    (i : ValidatorIndex) (val : Validator)
    -- The key's record at the finalized block is `val`.
    (initial : fin.validators.data[i.toNat]? = some val)
    -- A lower bound on the key's actual balance.
    (floor : ℕ)
    -- The key's actual balance is at least `floor` at the end of every prefix of the run.
    (endpointFloor : ∀ {p : ForkedBeaconState preset} (r1 : Run config checks ⟨fork, fin⟩ p)
      (r2 : Run config checks p ⟨fork, e⟩), r1.append r2 = wholeRun →
      floor ≤ actualBalanceAt p i.toNat)
    -- A prefix of the run goes from the finalized block to a state `z`.
    {z : ForkedBeaconState preset} (rp : Run config checks ⟨fork, fin⟩ z)
    -- The rest goes from `z` to `e`, and the prefix and the rest make up the run.
    (rest : Run config checks z ⟨fork, e⟩) (cut : rp.append rest = wholeRun) :
    -- The least value takes three amounts, the first the key's effective balance at finalization.
    min (effectiveAt (⟨fork, fin⟩ : ForkedBeaconState preset) i.toNat)
        -- The second is the cap of its record at the finalized block.
        (min (maxEffectiveBalanceAtFork preset fork val).toNat
          -- The third is `floor` rounded down to an increment.
          (floor - floor % preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) ≤
      -- That least value is at most the key's effective balance at `z`.
      effectiveAt z i.toNat := by
  have endIndexable : e.RegistryIndexable := by
    obtain ⟨toFin⟩ := h.toFin
    exact (run_justified_separated (toFin.append wholeRun) h.genesis).1.registryIndexable
  have pathEndpoint : ∀ {p : ForkedBeaconState preset}, p ∈ rp.balancePath →
      ∃ (r1 : Run config checks ⟨fork, fin⟩ p) (r2 : Run config checks p ⟨fork, e⟩),
        r1.append r2 = wholeRun := fun member => by
    obtain ⟨r1, r2, whole⟩ := Internal.balancePath_endpoint rp rest (Nat.le_refl _) member
    exact ⟨r1, r2, whole.trans cut⟩
  have inside : i.toNat < fin.validators.data.size := (Array.getElem?_eq_some_iff.mp initial).1
  refine Internal.Run.effective_floor_rounded rp
    ((registryGrows_of_chainSteps rest.chainSteps).trans endIndexable)
    (Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest.chainSteps) (h.beforePq))
    (.inr ⟨h.altair, (fork_le_of_chainSteps rest.chainSteps : z.fork ≤ fork)⟩) i.toNat
    inside floor
    (maxEffectiveBalanceAtFork preset fork val).toNat ?_ ?_
  · intro p member
    obtain ⟨r1, r2, whole⟩ := pathEndpoint member
    exact endpointFloor r1 r2 whole
  · intro p member
    obtain ⟨r1, r2, -⟩ := pathEndpoint member
    obtain ⟨w, found, mono⟩ := r1.validatorCap_mono h.caps
      i.toNat val initial
    simpa [PinTerms.capAt, found] using UInt64.le_iff_toNat_le.mp mono

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The effective balance of a key at a state of C's run is at least the least of three amounts. -/
theorem cfloor_endpoint
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The run is C's from the finalized block to `e`.
    (e : BeaconState preset fork) (wholeRun : Run config checks ⟨fork, fin⟩ ⟨fork, e⟩)
    -- The end `e` is within one epoch after the call.
    (near : (getCurrentEpoch e).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    {events : List (BalanceEvent preset)}
    -- The replay of the run, for steps starting by R's next epoch, records `events`.
    (replayed : wholeRun.balanceEvents (getCurrentEpoch pulled).toNat = .ok events)
    -- The key `i` has the record `val` at the finalized block.
    (i : ValidatorIndex) (val : Validator) (initial : fin.validators.data[i.toNat]? = some val)
    -- The key is unslashed at the end.
    (clean : ∀ w, e.validators.data[i.toNat]? = some w → w.slashed = false)
    -- The floor uses the segment's exit guard at each step of the run.
    (retained : ∀ {m n : ForkedBeaconState preset} (before : Run config checks ⟨fork, fin⟩ m)
      (step : Step config checks m n) (after : Run config checks n ⟨fork, e⟩),
      (before.snoc step).append after = wholeRun → ∀ w,
      n.state.validators.data[i.toNat]? = some w →
      -- After the step, the key's exit epoch is after R's next epoch.
      ((getCurrentEpoch pulled).toNat + 1 < w.exitEpoch.toNat ∨
        -- Or the key's withdrawable epoch at the step's start is after R's next epoch.
        ∀ u, m.state.validators.data[i.toNat]? = some u →
          (getCurrentEpoch pulled).toNat + 1 < u.withdrawableEpoch.toNat))
    -- Take a slack, a penalty rate of `ρn` over `ρd`, and a floor `floor`.
    (slack ρn ρd floor : ℕ)
    -- At the finalized block, the key's effective balance is at most its balance, band and slack.
    (start : effectiveAt (⟨fork, fin⟩ : ForkedBeaconState preset) i.toNat ≤
      actualBalanceAt (⟨fork, fin⟩ : ForkedBeaconState preset) i.toNat +
        (preset.downwardBand + slack))
    -- The rate bounds the pass penalties of each step by a fraction of its effective balance.
    (pass : ∀ {m n : ForkedBeaconState preset} (before : Run config checks ⟨fork, fin⟩ m)
      (step : Step config checks m n) (after : Run config checks n ⟨fork, e⟩),
      (before.snoc step).append after = wholeRun → ∀ evs,
      step.balanceEvents = .ok evs →
      (evs.map (penaltyDebit i.toNat)).sum ≤ ρn * effectiveAt m i.toNat / ρd)
    -- This hypothesis is the arithmetic that fits the potential floor's closed form to `floor`.
    (arith : ∀ a D k : ℕ,
      -- It holds for each epoch count up to C's.
      k ≤ (getCurrentEpoch e).toNat - (getCurrentEpoch fin).toNat →
      -- It also holds for each debit at most the key's sync and partial debits over the run.
      D ≤ (events.map (Internal.syncDebit i.toNat)).sum + (events.map (floorPartialDebit i)).sum →
      -- The closed form holds for a balance `a`.
      (ρd - ρn * k) * (min (actualBalanceAt (⟨fork, fin⟩ : ForkedBeaconState preset) i.toNat)
          (maxEffectiveBalanceAtFork preset fork val).toNat +
        preset.downwardBand) ≤ ρd * (a + D + preset.downwardBand) + ρn * slack →
      -- Then `a` is at least `floor`.
      floor ≤ a)
    -- A prefix of the run goes from the finalized block to a state `z`.
    {z : ForkedBeaconState preset} (rp : Run config checks ⟨fork, fin⟩ z)
    -- The rest goes from `z` to `e`, and the prefix and the rest make up the run.
    (rest : Run config checks z ⟨fork, e⟩) (cut : rp.append rest = wholeRun) :
    -- The least value takes three amounts, the first the key's effective balance at finalization.
    min (effectiveAt (⟨fork, fin⟩ : ForkedBeaconState preset) i.toNat)
        -- The second is the cap of its record at the finalized block.
        (min (maxEffectiveBalanceAtFork preset fork val).toNat
          -- The third is `floor` rounded down to an increment.
          (floor - floor % preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) ≤
      -- That least value is at most the key's effective balance at `z`.
      effectiveAt z i.toNat := by
  -- The key's actual balance stays at least `floor` at every prefix end.
  exact cfloor_endpoint_of h e wholeRun i val initial floor
    (fun r1 r2 whole => Internal.cfloor_balance h e wholeRun near replayed i val initial
        clean
      retained
      slack ρn ρd floor start pass arith r1 r2 whole) rp rest cut

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The effective balance of a key that C's run may slash is at least the least of three amounts. -/
theorem cfloor_endpoint_slash
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's run goes from the finalized block to its end `e`.
    (e : BeaconState preset fork) (wholeRun : Run config checks ⟨fork, fin⟩ ⟨fork, e⟩)
    -- The epoch of `e` is at most one past R's epoch.
    (near : (getCurrentEpoch e).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    -- A list of balance events.
    {events : List (BalanceEvent preset)}
    -- They are the events of the steps of the run that start at most one epoch past R's epoch.
    (replayed : wholeRun.balanceEvents (getCurrentEpoch pulled).toNat = .ok events)
    -- The key and its record `val`.
    (i : ValidatorIndex) (val : Validator)
    -- The key's record at the finalized block is `val`.
    (initial : fin.validators.data[i.toNat]? = some val)
    -- That record is not slashed.
    (unslashed : val.slashed = false)
    -- At each step of the run, the key's exit or withdrawal is after R's next epoch.
    (retained : ∀ {m n : ForkedBeaconState preset} (before : Run config checks ⟨fork, fin⟩ m)
      (step : Step config checks m n) (after : Run config checks n ⟨fork, e⟩),
      (before.snoc step).append after = wholeRun → ∀ w,
      n.state.validators.data[i.toNat]? = some w →
      ((getCurrentEpoch pulled).toNat + 1 < w.exitEpoch.toNat ∨
        ∀ u, m.state.validators.data[i.toNat]? = some u →
          (getCurrentEpoch pulled).toNat + 1 < u.withdrawableEpoch.toNat))
    -- A slack, a penalty rate `ρn / ρd`, a floor and a slashing loss.
    (slack ρn ρd floor loss : ℕ)
    -- At finalization the effective balance is at most the actual one plus the band and `slack`.
    (start : effectiveAt (⟨fork, fin⟩ : ForkedBeaconState preset) i.toNat ≤
      actualBalanceAt (⟨fork, fin⟩ : ForkedBeaconState preset) i.toNat +
        (preset.downwardBand + slack))
    -- The penalties of each step take at most `ρn / ρd` of the effective balance before it.
    (pass : ∀ {m n : ForkedBeaconState preset} (before : Run config checks ⟨fork, fin⟩ m)
      (step : Step config checks m n) (after : Run config checks n ⟨fork, e⟩),
      (before.snoc step).append after = wholeRun → ∀ evs,
      step.balanceEvents = .ok evs →
      (evs.map (penaltyDebit i.toNat)).sum ≤ ρn * effectiveAt m i.toNat / ρd)
    -- For `k` up to the run's epochs and `D` up to its debits, a bound gives `floor ≤ a + loss`.
    (arithS : ∀ a D k : ℕ,
      k ≤ (getCurrentEpoch e).toNat - (getCurrentEpoch fin).toNat →
      D ≤ (events.map (Internal.syncDebit i.toNat)).sum + (events.map (floorPartialDebit i)).sum →
      ((EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat - 1) *
        ((ρd - ρn * (k + 1)) *
          (min (actualBalanceAt (⟨fork, fin⟩ : ForkedBeaconState preset) i.toNat)
            (maxEffectiveBalanceAtFork preset fork val).toNat + preset.downwardBand)) ≤
        (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat *
          (ρd * (a + D + preset.downwardBand) + ρn * slack) +
          ρd * (preset.downwardBand + slack) →
      floor ≤ a + loss)
    -- A prefix of the run goes from the finalized block to a state `z`.
    {z : ForkedBeaconState preset} (rp : Run config checks ⟨fork, fin⟩ z)
    -- The rest goes from `z` to `e`, and the prefix and the rest make up the run.
    (rest : Run config checks z ⟨fork, e⟩) (cut : rp.append rest = wholeRun) :
    -- The least value takes three amounts, the first the key's effective balance at finalization.
    min (effectiveAt (⟨fork, fin⟩ : ForkedBeaconState preset) i.toNat)
        -- The second is the cap of its record at the finalized block.
        (min (maxEffectiveBalanceAtFork preset fork val).toNat
          -- The third is `floor - loss` rounded down to an increment.
          ((floor - loss) - (floor - loss) % preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) ≤
      -- That least value is at most the key's effective balance at `z`.
      effectiveAt z i.toNat := by
  -- The key's actual balance stays at least `floor - loss` at every prefix end.
  refine cfloor_endpoint_of h e wholeRun i val initial (floor - loss)
      (fun r1 r2 whole => ?_)
    rp rest cut
  have := cfloor_balance_slash h e wholeRun near replayed i val initial unslashed retained
      slack
    ρn ρd floor loss start pass arithS r1 r2 whole
  omega

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- A key's effective balance on C's run is above the floor of its fall, less its sync debits. -/
theorem floorC_at
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- A run goes from the finalized block to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- C's tail is a run from the split to C.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    {events : List (BalanceEvent preset)}
    -- The replay of the two runs, for steps starting by R's next epoch, records `events`.
    (replayed : (fromFin.append tailC).balanceEvents (getCurrentEpoch pulled).toNat = .ok events)
    -- The key `i` has the record `val` at the finalized block.
    (i : ValidatorIndex) (val : Validator) (initial : fin.validators.data[i.toNat]? = some val)
    -- The key is unslashed at C.
    (clean : ∀ w, counted.validators.data[i.toNat]? = some w → w.slashed = false)
    -- The floor uses the segment's exit guard at each step of the two runs.
    (retained : ∀ {m n : ForkedBeaconState preset} (before : Run config checks ⟨fork, fin⟩ m)
      (step : Step config checks m n) (after : Run config checks n ⟨fork, counted⟩),
      (before.snoc step).append after = fromFin.append tailC → ∀ w,
      n.state.validators.data[i.toNat]? = some w →
      -- After the step, the key's exit epoch is after R's next epoch.
      ((getCurrentEpoch pulled).toNat + 1 < w.exitEpoch.toNat ∨
        -- Or the key's withdrawable epoch at the step's start is after R's next epoch.
        ∀ u, m.state.validators.data[i.toNat]? = some u →
          (getCurrentEpoch pulled).toNat + 1 < u.withdrawableEpoch.toNat))
    -- The charge `X` covers leak and gain over the window and due partial withdrawals.
    (base0 X low finEB floorC : ℕ)
    -- The floor starts from the smaller of the key's balance and its cap at the finalized block.
    (hbase0 : base0 = min (actualBalanceAt (⟨fork, fin⟩ : ForkedBeaconState preset) i.toNat)
      (maxEffectiveBalanceAtFork preset fork val).toNat)
    -- `low` is the floor's start less the charge `X`.
    (hlow : low = base0 - X)
    -- `finEB` is the key's effective balance at the finalized block.
    (hfin : finEB = effectiveAt (⟨fork, fin⟩ : ForkedBeaconState preset) i.toNat)
    -- `floorC` is `finEB` when `finEB` and `base0` are at most `low` plus the downward band.
    (hfloorC : floorC = if max finEB base0 ≤ low + preset.downwardBand then finEB
      -- Otherwise it is the smaller of `finEB` and `low` rounded down to an increment.
      else min finEB (low - low % preset.EFFECTIVE_BALANCE_INCREMENT.toNat))
    -- A prefix of the two runs goes from the finalized block to a state `z`.
    {z : ForkedBeaconState preset} (rp : Run config checks ⟨fork, fin⟩ z)
    -- The rest goes from `z` to C, and the prefix and the rest make up the two runs.
    (rest : Run config checks z ⟨fork, counted⟩) (cut : rp.append rest = fromFin.append tailC)
    -- This hypothesis fits the closed form of the potential floor to the floor of the fall.
    (margin : ∃ slack ρn ρd : ℕ,
      effectiveAt (⟨fork, fin⟩ : ForkedBeaconState preset) i.toNat ≤
        actualBalanceAt (⟨fork, fin⟩ : ForkedBeaconState preset) i.toNat +
          (preset.downwardBand + slack) ∧
      (∀ {m n : ForkedBeaconState preset} (before : Run config checks ⟨fork, fin⟩ m)
        (step : Step config checks m n) (after : Run config checks n ⟨fork, counted⟩),
        (before.snoc step).append after = fromFin.append tailC → ∀ evs,
        step.balanceEvents = .ok evs →
        (evs.map (penaltyDebit i.toNat)).sum ≤ ρn * effectiveAt m i.toNat / ρd) ∧
      ∀ a D k : ℕ, k ≤ (getCurrentEpoch counted).toNat - (getCurrentEpoch fin).toNat →
        D ≤ (events.map (Internal.syncDebit i.toNat)).sum + (events.map (floorPartialDebit i)).sum →
        (ρd - ρn * k) * (min (actualBalanceAt (⟨fork, fin⟩ : ForkedBeaconState preset) i.toNat)
            (maxEffectiveBalanceAtFork preset fork val).toNat +
          preset.downwardBand) ≤ ρd * (a + D + preset.downwardBand) + ρn * slack →
        low - (events.map (Internal.syncDebit i.toNat)).sum ≤ a)
    -- If the test holds, the effective balance at `z` is at least its finalized value.
    (stay : max finEB base0 ≤ low + preset.downwardBand →
      -- The test applies when the key takes no sync debits.
      (events.map (Internal.syncDebit i.toNat)).sum = 0 → finEB ≤ effectiveAt z i.toNat) :
    -- `floorC` is at most the key's effective balance at `z` plus its sync debits.
    floorC ≤ effectiveAt z i.toNat + (events.map (Internal.syncDebit i.toNat)).sum +
      -- The bound also adds the rounding band of those sync debits.
      Internal.bandR events i.toNat := by
  obtain ⟨slack, ρn, ρd, start, pass, arith⟩ := margin
  have eff := Internal.cfloor_endpoint h counted (fromFin.append tailC) h.near replayed i
      val
    initial clean
    retained slack ρn ρd
    (low - (events.map (Internal.syncDebit i.toNat)).sum) start pass arith rp rest cut
  have incPos := h.bands.1
  have bandEq := Internal.bandR_eq events i.toNat
  have lowLe : low ≤ (maxEffectiveBalanceAtFork preset fork val).toNat := by
    have := Nat.min_le_right (actualBalanceAt (⟨fork, fin⟩ : ForkedBeaconState preset) i.toNat)
      (maxEffectiveBalanceAtFork preset fork val).toNat
    omega
  rw [hfloorC]
  rw [← hfin] at eff
  have lowMod := Nat.mod_lt low incPos
  have lowModLe := Nat.mod_le low preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  rcases Nat.eq_zero_or_pos (events.map (Internal.syncDebit i.toNat)).sum with zero | positive
  · have same : low - (events.map (Internal.syncDebit i.toNat)).sum = low := by omega
    rw [same] at eff
    have noBand : Internal.bandR events i.toNat = 0 := by
      rw [bandEq]
      simp [zero]
    split
    · next test =>
      have kept := stay test zero
      omega
    · omega
  · have mod := Nat.mod_lt (low - (events.map (Internal.syncDebit i.toNat)).sum) incPos
    have band : Internal.bandR events i.toNat =
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat + preset.downwardBand - 1 := by
      rw [bandEq]
      simp [positive]
    split <;> omega

/-- The floors `q` and `P` of `X` over `a` and `b` satisfy `q * S ≤ P * K`.

This holds if `X * S * b + K * a * b ≤ K * a * X`. -/
private theorem rate_final {X a b q P K S : ℕ} (hq : q * a ≤ X) (hP : X < (P + 1) * b)
    (ha : 0 < a) (hK : 0 < K)
    (key : X * S * b + K * a * b ≤ K * a * X) : q * S ≤ P * K := by
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · simp [h] at hP
    · exact h
  have h1 : q * S * (a * b) ≤ X * S * b := by
    calc q * S * (a * b) = (q * a) * (S * b) := by ring
      _ ≤ X * (S * b) := Nat.mul_le_mul_right _ hq
      _ = X * S * b := by ring
  have h2 : K * a * X < K * a * ((P + 1) * b) := by
    rw [Nat.mul_lt_mul_left (Nat.mul_pos hK ha)]
    exact hP
  have h3 : q * S * (a * b) < P * K * (a * b) := by linarith only [h1, h2, key]
  exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right h3)

/-- Below eighteen increments of the pulled total, a fifth of an increment gives the pin's rate. -/
private theorem rate_small_key {X I a b K S M : ℕ} (hI : 10 ^ 8 ≤ I) (hIX : I ≤ X)
    (hM1 : K * I ≤ M) (hM : I ≤ M) (ha' : M < (a + 1) * (a + 1))
    (hb : b * b ≤ I / 5) (hb' : I / 5 < (b + 1) * (b + 1)) (hK : 1 ≤ K)
    (hS : 2 * S ≤ 3 * K + 2) :
    X * S * b + K * a * b ≤ K * a * X := by
  have hS2 : S ≤ 2 * K := by omega
  have hb5 : 5 * (b * b) ≤ I := by omega
  have hb4472 : 4472 ≤ b := by
    by_contra h
    have : b + 1 ≤ 4472 := by omega
    have : (b + 1) * (b + 1) ≤ 4472 * 4472 := Nat.mul_le_mul this this
    omega
  have ha1e4 : 10 ^ 4 ≤ a := by
    by_contra h
    have : a + 1 ≤ 10 ^ 4 := by omega
    have : (a + 1) * (a + 1) ≤ 10 ^ 4 * 10 ^ 4 := Nat.mul_le_mul this this
    omega
  -- `a² > 4.999 K b²`
  have shift : 10 ^ 4 * (a + 1) ≤ 10001 * a := by omega
  have sq : 10 ^ 4 * (a + 1) * (10 ^ 4 * (a + 1)) ≤ 10001 * a * (10001 * a) :=
    Nat.mul_le_mul shift shift
  have kb : 5 * K * (b * b) ≤ M := by
    have : K * (5 * (b * b)) ≤ K * I := Nat.mul_le_mul_left K hb5
    linarith only [this, hM1]
  have big : 500000000 * K * (b * b) < 100020001 * (a * a) := by
    linarith only [kb, ha', sq]
  have kb1 : b * b ≤ K * (b * b) := Nat.le_mul_of_pos_left _ hK
  have h40 : 40 * b ≤ 19 * a := by
    by_contra h
    have h' : 19 * a < 40 * b := by omega
    have hsq := Nat.mul_self_lt_mul_self h'
    have ha2 : 19 * a * (19 * a) = 361 * (a * a) := by ring
    have hb2 : 40 * b * (40 * b) = 1600 * (b * b) := by ring
    have hbig' : 500000000 * (K * (b * b)) = 500000000 * K * (b * b) := by ring
    rw [ha2, hb2] at hsq
    rw [← hbig'] at big
    omega
  have h20 : 20 * S * b ≤ 19 * K * a := by
    calc 20 * S * b ≤ 20 * (2 * K) * b := by
          have := Nat.mul_le_mul_right b (Nat.mul_le_mul_left 20 hS2)
          exact this
      _ = K * (40 * b) := by ring
      _ ≤ K * (19 * a) := Nat.mul_le_mul_left K h40
      _ = 19 * K * a := by ring
  have h20b : 20 * b ≤ X := by
    have : 20 * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
    omega
  have e1 : X * (20 * S * b) ≤ X * (19 * K * a) := Nat.mul_le_mul_left X h20
  have e2 : K * a * (20 * b) ≤ K * a * X := Nat.mul_le_mul_left (K * a) h20b
  linarith only [e1, e2]

/-- Three of the terms that the floors leave are small against `K * a * X`, for a large total. -/
private theorem rate_big_common {X K a : ℕ} (hK : 12 ≤ K) (s2 : 1000 ≤ a) (hX : 2 ^ 35 ≤ X) :
    1000 * (144 * K * X) ≤ 144 * (K * a * X) ∧ 12000 * (96 * X) ≤ 96 * (K * a * X) ∧
      2 ^ 28 * (96 * K * a) ≤ K * a * X := by
  have Ka : 12000 ≤ K * a := Nat.mul_le_mul hK s2
  refine ⟨?_, ?_, ?_⟩
  · have := Nat.mul_le_mul_left (144 * K * X) s2
    linarith
  · have := Nat.mul_le_mul_left (96 * X) Ka
    linarith
  · have h96 : 2 ^ 28 * 96 ≤ X := by omega
    have := Nat.mul_le_mul_left (K * a) h96
    linarith

/-- With at least `2 ^ 20` increments, the terms that the floors leave fit in `13 * K * a * X`. -/
private theorem rate_big_large {X K a : ℕ} (hK : 2 ^ 20 ≤ K) (s2 : 1000 ≤ a) (hX : 2 ^ 35 ≤ X)
    (s3' : 8 * a ≤ X) :
    144 * K * X + 98 * a * X + 96 * X + 98 * K * a * a + 96 * K * a ≤ 13 * K * a * X := by
  obtain ⟨f1, f2, f3⟩ := rate_big_common (K := K) (by omega) s2 hX
  have f4 : 2 ^ 20 * (98 * a * X) ≤ 98 * (K * a * X) := by
    have := Nat.mul_le_mul_right (98 * a * X) hK
    linarith
  have f5 : 8 * (98 * K * a * a) ≤ 98 * K * a * X := by
    have := Nat.mul_le_mul_left (98 * K * a) s3'
    linarith
  have hu : 0 ≤ K * a * X := Nat.zero_le _
  linarith

/-- With fewer than `2 ^ 20` increments, the terms that the floors leave fit in `13 * K * a * X`. -/
private theorem rate_big_small {X K a : ℕ} (hK : 12 ≤ K) (small : K + 1 ≤ 2 ^ 20) (s2 : 1000 ≤ a)
    (hX : 2 ^ 35 ≤ X) (s4 : a * a < (K + 1) * X) :
    144 * K * X + 98 * a * X + 96 * X + 98 * K * a * a + 96 * K * a ≤ 13 * K * a * X := by
  obtain ⟨f1, f2, f3⟩ := rate_big_common hK s2 hX
  have g4 : 12 * (98 * a * X) ≤ 98 * (K * a * X) := by
    have := Nat.mul_le_mul_right (98 * a * X) hK
    linarith
  have g5 : 490 * a ≤ 3 * X := by
    by_contra h
    have h' : 3 * X < 490 * a := by omega
    have h2 := Nat.mul_self_lt_mul_self h'
    have h3 : a * a < 2 ^ 20 * X := by
      have := Nat.mul_le_mul_right X small
      linarith only [this, s4]
    have h4 : 9 * X * X < 240100 * 2 ^ 20 * X := by linarith only [h2, h3]
    have h5 : 9 * X < 240100 * 2 ^ 20 := by
      exact Nat.lt_of_mul_lt_mul_right h4
    omega
  have g6 : 490 * K * a * a ≤ 3 * K * a * X := by
    have := Nat.mul_le_mul_left (K * a) g5
    linarith
  have hu : 0 ≤ K * a * X := Nat.zero_le _
  linarith

/-- From eighteen increments of the pulled total, a quarter of it gives the pin's rate. -/
private theorem rate_big_key {X I a b K S M T : ℕ} (hX : 2 ^ 35 ≤ X) (hIX : I ≤ X) (hI : 10 ^ 8 ≤ I)
    (hK : 12 ≤ K) (hM1 : K * I ≤ M) (hM2 : M < (K + 1) * I) (ha : a * a ≤ M)
    (ha' : M < (a + 1) * (a + 1)) (hMhi : M < 2 ^ 64) (hb : 4 * (b * b) ≤ T)
    (hT : 2 * T ≤ 3 * M) (hS : 2 * S ≤ 3 * K + 2) :
    X * S * b + K * a * b ≤ K * a * X := by
  have s1 : 80 * b ≤ 49 * a + 48 := by
    by_contra h
    have h1 : 49 * (a + 1) ≤ 80 * b := by omega
    have h2 := Nat.mul_le_mul h1 h1
    linarith only [h2, hb, hT, ha']
  have s2 : 1000 ≤ a := by
    by_contra h
    have h1 : a + 1 ≤ 1000 := by omega
    have h2 := Nat.mul_le_mul h1 h1
    have hKI : 12 * 10 ^ 8 ≤ K * I := Nat.mul_le_mul hK hI
    linarith only [h2, ha', hM1, hKI]
  have s3 : a < 2 ^ 32 := by
    by_contra h
    have h1 : 2 ^ 32 ≤ a := by omega
    have h2 := Nat.mul_le_mul h1 h1
    linarith only [h2, ha, hMhi]
  have s3' : 8 * a ≤ X := by omega
  have s4 : a * a < (K + 1) * X := by
    have := Nat.mul_le_mul_left (K + 1) hIX
    omega
  have T2 : 144 * K * X + 98 * a * X + 96 * X + 98 * K * a * a + 96 * K * a ≤
      13 * K * a * X := by
    by_cases large : 2 ^ 20 ≤ K
    · exact rate_big_large large s2 hX s3'
    · exact rate_big_small hK (by omega) s2 hX s4
  have e1 : (3 * K + 2) * X * (80 * b) ≤ (3 * K + 2) * X * (49 * a + 48) :=
    Nat.mul_le_mul_left _ s1
  have e2 : 2 * K * a * (80 * b) ≤ 2 * K * a * (49 * a + 48) := Nat.mul_le_mul_left _ s1
  have e3 : 2 * S * (X * b) ≤ (3 * K + 2) * (X * b) := Nat.mul_le_mul_right _ hS
  linarith only [e1, e2, e3, T2]

/-- The reward per increment at the total, times the previous stake's increments, is bounded.

It is at most the pin's rate times the total's increments. -/
private theorem rate_arith {I c M T S : ℕ} (scale : 2 ^ 35 ≤ I * c) (size : 10 ^ 8 ≤ I)
    (factor : 1 ≤ c)
    (clamp : I ≤ M) (high : M < 2 ^ 64) (band : 2 * T ≤ 3 * M) (stake : 2 * S ≤ 3 * M) :
    I * c / Nat.sqrt M * (S / I) ≤
      I * c / Nat.sqrt (if 18 * I ≤ T then T / 4 else I / 5) * (M / I) := by
  have hI : 0 < I := by omega
  have hIX : I ≤ I * c := Nat.le_mul_of_pos_right I factor
  have hK1 : M / I * I ≤ M := Nat.div_mul_le_self M I
  have hK2 : M < (M / I + 1) * I := by
    have := Nat.lt_mul_div_succ M hI
    rw [Nat.mul_comm] at this
    exact this
  have hK0 : 1 ≤ M / I := (Nat.le_div_iff_mul_le hI).mpr (by omega)
  have hS : 2 * (S / I) ≤ 3 * (M / I) + 2 := by
    have h1 : S / I * I ≤ S := Nat.div_mul_le_self S I
    have h2 : 2 * (S / I) * I < 3 * (M / I + 1) * I := by linarith only [h1, stake, hK2]
    have := Nat.lt_of_mul_lt_mul_right h2
    omega
  have ha := Nat.sqrt_le M
  have ha' := Nat.lt_succ_sqrt M
  have apos : 0 < Nat.sqrt M := Nat.sqrt_pos.mpr (by omega)
  by_cases big : 18 * I ≤ T
  · simp only [big, ↓reduceIte]
    have bpos : 0 < Nat.sqrt (T / 4) := Nat.sqrt_pos.mpr (by omega)
    have hb := Nat.sqrt_le (T / 4)
    have hK12 : 12 ≤ M / I := (Nat.le_div_iff_mul_le hI).mpr (by omega)
    refine rate_final (Nat.div_mul_le_self _ _) ?_ apos (by omega)
      (rate_big_key (a := Nat.sqrt M) (b := Nat.sqrt (T / 4)) scale hIX size hK12 hK1 hK2 ha
        ha' high (by omega) band hS)
    exact (Nat.lt_mul_div_succ (I * c) bpos).trans_eq (Nat.mul_comm _ _)
  · simp only [big, ↓reduceIte]
    have bpos : 0 < Nat.sqrt (I / 5) := Nat.sqrt_pos.mpr (by omega)
    have hb := Nat.sqrt_le (I / 5)
    have hb' := Nat.lt_succ_sqrt (I / 5)
    refine rate_final (Nat.div_mul_le_self _ _) ?_ apos (by omega)
      (rate_small_key (a := Nat.sqrt M) (b := Nat.sqrt (I / 5)) size hIX hK1 clamp ha' hb hb'
        hK0 hS)
    exact (Nat.lt_mul_div_succ (I * c) bpos).trans_eq (Nat.mul_comm _ _)

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- Under the pin's guard, the previous-epoch stake of a state in the window is within the band. -/
private theorem prevStake_band_of_guard
    -- The genesis `g`, the guarded state `x`, the state `z` and the window's last epoch `high`.
    {g x z : ForkedBeaconState preset} {high : ℕ}
    -- A run goes from `g` to `x`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset has the slots, block roots and RANDAO mixes the safety proofs need.
    (parameters : DirectSafety.Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The pin's guard holds at `x` for `high`, which it never does before Altair.
    (guard : pinGuardAt config x high)
    -- A run goes from `x` to `z`.
    (toZ : Run config checks x z)
    -- The state `z` is before Gloas if `x` is.
    (flag : x.fork < .glamsterdam → z.fork < .glamsterdam)
    -- From Gloas, `z` has at most `2^40` keys.
    (small : .glamsterdam ≤ z.fork → z.state.validators.data.size ≤ 2 ^ 40)
    (pq : PqGuard shared toZ)
    -- The epoch of `z` is at most `high + 1`.
    (zWithin : (getCurrentEpoch z.state).toNat ≤ high + 1) {total : Gwei}
    -- The total active balance of `z` is `total`.
    (totalOk : getTotalActiveBalance z.state = .ok total) :
    -- Twice the effective balance active at the previous epoch is at most three times `total`.
    2 * ∑ i ∈ (getActiveValidatorIndices z.state (getPreviousEpoch z.state)).toFinset,
        effectiveAt z i.toNat ≤ 3 * total.toNat := by
  have ratio := Internal.ratio_of_pinGuard guard
  obtain ⟨low, -⟩ := Internal.total_within_guard shared genesis parameters caps aligned twoSlots
    guard toZ flag small pq zWithin totalOk
  have index : ix x z ≤ high + 1 - (getCurrentEpoch x.state).toNat := by
    simp only [ix]
    omega
  by_cases gloas : .glamsterdam ≤ x.fork
  · -- From Gloas the previous-epoch stake fits the ceiling with the churns of Gloas.
    have on : decide (Fork.glamsterdam ≤ x.fork) = true := decide_eq_true gloas
    have electra : .pectra ≤ x.fork := Nat.le_trans (by decide) gloas
    have apriori := guard.1
    rw [on] at apriori ratio low
    obtain ⟨-, previous, -⟩ := ceilingFloor_electraWith shared toZ high true
      ⟨genesis, parameters, caps, aligned, fun off => absurd off (by decide), zWithin, apriori,
        small, pq⟩ twoSlots electra
    have mono := Internal.stakeCeilingAtWith_mono (config := config) (gloas := true) (x := x)
      (high := high) index
    have anti := Internal.stakeFloorAtWith_anti (config := config) (gloas := true) (x := x)
      (high := high) index
    omega
  have xEarly : x.fork < .glamsterdam := Nat.lt_of_not_le gloas
  have zEarly := flag xEarly
  have apriori := guard.apriori xEarly
  rw [pinFlag_eq_false xEarly] at ratio low
  change 2 * stakeCeilingAt config x high _ ≤ 3 * stakeFloorAt config x high _ at ratio
  change stakeFloorAt config x high _ ≤ _ at low
  have mono := Internal.stakeCeilingAt_mono (config := config) (x := x) (high := high) index
  have anti := Internal.stakeFloorAt_anti (config := config) (x := x) (high := high) index
  by_cases electra : .pectra ≤ x.fork
  · -- From Electra the previous-epoch stake fits the ceiling alone.
    obtain ⟨-, previous, -⟩ := ceilingFloor_electra shared toZ high
      ⟨genesis, parameters, caps, aligned, zEarly, zWithin, apriori⟩ twoSlots electra
    omega
  · -- Before Electra it also counts the stake active only at the previous epoch of `x`.
    obtain ⟨-, previous, -⟩ := DirectSafety.ceilingFloor shared toZ high
      ⟨genesis, parameters, caps, aligned, zEarly, zWithin, apriori⟩ twoSlots
    have before := guard.2 (Nat.lt_of_not_le electra)
    omega

private theorem quarter_toNat (T : Gwei) :
    ((if 18 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ T.toNat then T / 4
      else preset.EFFECTIVE_BALANCE_INCREMENT / 5 : Gwei)).toNat =
      if 18 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ T.toNat then T.toNat / 4
      else preset.EFFECTIVE_BALANCE_INCREMENT.toNat / 5 := by
  split <;> simp [UInt64.toNat_div]

/-- The reward per increment on a run from the finalized state is at most the pin's rate. -/
theorem rate_of_guard
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- A run goes from the finalized state to `m`.
    {m : BeaconState preset fork} (toM : Run config checks ⟨fork, fin⟩ ⟨fork, m⟩)
    -- The epoch of `m` is at most one past R's epoch.
    (inside : (getCurrentEpoch m).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    -- The epoch `epoch` is the previous or the current epoch of `m`.
    {epoch : Epoch} (which : epoch = getPreviousEpoch m ∨ epoch = getCurrentEpoch m)
    -- The pin's rate `pq` is the base reward per increment at a total read off R's total.
    {pq : Gwei} (pqOk : getBaseRewardPerIncrement preset
      -- That total is a quarter of R's total when R's total is at least 18 increments.
      (if 18 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
          ((getTotalActiveBalance pulled).toOption.getD 0).toNat then
        (getTotalActiveBalance pulled).toOption.getD 0 / 4
      -- Otherwise it is a fifth of an increment.
      else preset.EFFECTIVE_BALANCE_INCREMENT / 5) = .ok pq) :
    -- Take the total active balance of `m` and its reward per increment.
    ∀ total perIncrement : Gwei, getTotalActiveBalance m = .ok total →
      getBaseRewardPerIncrement preset total = .ok perIncrement →
      -- That reward times the increments active at `epoch` is at most a bound.
      perIncrement.toNat *
          ((∑ i ∈ (getActiveValidatorIndices m epoch).toFinset,
            effectiveAt (⟨fork, m⟩ : ForkedBeaconState preset) i.toNat) /
              preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ≤
        -- The bound is the pin's rate times the increments of the total.
        pq.toNat * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by
  intro total perIncrement totalOk perOk
  obtain ⟨T, pulledOk⟩ := h.pulledTotal
  obtain ⟨shared⟩ := h.toFin
  have band := (total_band_of_setting h toM (fun _ => Nat.le_refl _) inside totalOk pulledOk).1
  obtain ⟨-, -, value⟩ := getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok totalOk)
  have stake : 2 * ∑ i ∈ (getActiveValidatorIndices m epoch).toFinset,
      effectiveAt (⟨fork, m⟩ : ForkedBeaconState preset) i.toNat ≤ 3 * total.toNat := by
    rcases which with rfl | rfl
    · exact prevStake_band_of_guard shared h.genesis h.parameters h.caps h.aligned h.twoSlots
        h.guard toM id (Setting.small h toM (fun _ => Nat.le_refl _) inside)
        (.of_lt_pq (Setting.beforePq h)) inside totalOk
    · have current := le_max_right preset.EFFECTIVE_BALANCE_INCREMENT.toNat
        (stake (fun index => balanceAt m index.toNat)
          (getActiveValidatorIndices m (getCurrentEpoch m)).toFinset)
      rw [← value] at current
      exact Nat.le_trans (Nat.mul_le_mul_left 2 current) (Nat.mul_le_mul_right _ (by omega))
  have clamp : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ total.toNat := by
    rw [value]
    exact le_max_left _ _
  have high : total.toNat < 2 ^ 64 := total.toNat_lt
  rw [toNat_getBaseRewardPerIncrement perOk]
  simp only [pulledOk, Except.toOption, Option.getD_some] at pqOk
  rw [toNat_getBaseRewardPerIncrement pqOk, quarter_toNat]
  exact rate_arith h.facts.rewardScale h.facts.incrementSize (Internal.PinPresetFacts.reward
    h.facts) clamp high band stake

/-- Adding `S` to a number loses at most `U` of rounding down to a multiple of `inc`.

That holds if `S` is zero, or if `U` is at least `inc - 1`.

It also holds if `S` is below `inc` and `S + U` reaches `inc`.

A shift below `inc` moves the rounded value by `inc` or by nothing. -/
theorem round_add_le {inc x S U : ℕ} (incPos : 0 < inc)
    (slack : S = 0 ∨ inc ≤ U + 1 ∨ (S < inc ∧ inc ≤ S + U)) :
    x + S - (x + S) % inc ≤ x - x % inc + S + U := by
  have := Nat.mod_lt x incPos
  have := Nat.mod_lt (x + S) incPos
  have := Nat.mod_le x inc
  have := Nat.mod_le (x + S) inc
  rcases slack with z | big | ⟨small, need⟩
  · subst z; simp only [Nat.add_zero]; omega
  · omega
  · have up : (x + S) / inc ≤ x / inc + 1 :=
      (Nat.div_le_div_right (by omega : x + S ≤ x + inc)).trans (Nat.add_div_right x incPos).le
    have := Nat.mul_le_mul_left inc up
    rw [Nat.mul_add, Nat.mul_one] at this
    have := Nat.div_add_mod x inc
    have := Nat.div_add_mod (x + S) inc
    omega

/-- An aligned start within the floor of the balance and the cap is within the rounded ceiling. -/
theorem aligned_le_round {inc e a cap c : ℕ} (aligned : e % inc = 0) (capped : e ≤ cap)
    (ceiling : min a cap ≤ c) (floorA : e ≤ a - a % inc) : e ≤ c - c % inc := by
  have within : e ≤ c := by
    have : e ≤ a := Nat.le_trans floorA (Nat.sub_le _ _)
    have := Nat.le_min.mpr ⟨this, capped⟩
    omega
  have rounded := rounded_mono inc within
  rw [aligned] at rounded
  simpa using rounded

/-- A floor start is within the rounded top of R's balance and the slack, from the balance ceiling.

The start is aligned and within the floor of its balance and its cap, so it is within the ceiling.

Rounding the ceiling `H + S` down adds at most the slack, and `H` is within `H` and the band. -/
theorem short_start_floor {inc e a cap H db S U : ℕ} (incPos : 0 < inc)
    (aligned : e % inc = 0) (capped : e ≤ cap) (ceiling : min a cap ≤ H + S)
    (floorA : e ≤ a - a % inc)
    (slack : S = 0 ∨ inc ≤ U + 1 ∨ (S < inc ∧ inc ≤ S + U)) :
    e ≤ (H + db) - (H + db) % inc + S + U := by
  have rounded := Internal.aligned_le_round aligned capped ceiling floorA
  have add := Internal.round_add_le (x := H) incPos slack
  have band := rounded_mono inc (show H ≤ H + db by omega)
  omega

/-- A key that stays on its path has an effective balance within the main regime's rise. -/
theorem rise_arith
    -- The increment, the band, the cap, the top, the balances of the key and the flows `S`, `U`.
    {inc band capFor high finEB start eR eC Bc capHigh S U : Nat}
    -- The increment is positive.
    (incPos : 0 < inc)
    -- The balance `eC` equals `eR`, or one of the two bounds below holds.
    (stay : eC = eR ∨
      -- `eC` is at most `start`, and `start` is at most the cap and the rounded top, plus `S + U`.
      (eC ≤ start ∧ start ≤ capFor + S + U ∧ start ≤ (high + band) - (high + band) % inc + S + U) ∨
      -- Or `eC` is at most `Bc + band` and the greater of `start` and the capped rounded `Bc`.
      (eC ≤ Bc + band ∧ eC ≤ max start (min (Bc - Bc % inc) capHigh)))
    -- The start is at most the greater of `finEB` and `high + S` rounded down to an increment.
    (startLe : start ≤ max finEB ((high + S) - (high + S) % inc))
    -- The balance `eC` is a whole number of increments.
    (aligned : eC % inc = 0)
    -- It is at most the cap plus the flows.
    (capped : eC ≤ capFor + S + U)
    -- The ceiling `Bc` is at most `high + S`.
    (ceiling : Bc ≤ high + S)
    -- `S` is 0, or `U + 1` is at least `inc`, or `S` is below `inc` and `S + U` is at least `inc`.
    (slack : S = 0 ∨ inc ≤ U + 1 ∨ (S < inc ∧ inc ≤ S + U)) :
    -- `eC` is at most `eR` plus the rise to the least of the cap and two tops, plus `S + U`.
    eC ≤ eR + (min capFor (min (high + band - (high + band) % inc)
      (max finEB (high - high % inc))) - eR) + S + U := by
  rcases stay with same | ⟨atStart, -, viaTop⟩ | ⟨boundary, update⟩
  · omega
  -- The caller proves the two bounds of `start` in this case.
  · have b := Internal.round_add_le (x := high) incPos slack
    omega
  · have alignedLe : ∀ x, eC ≤ x → eC ≤ x - x % inc := fun x le => by
      have := rounded_mono inc le
      rw [aligned] at this
      simpa using this
    have first := alignedLe _ (show eC ≤ high + band + S by omega)
    have second : eC ≤ max finEB (high - high % inc) + S + U := by
      have r := rounded_mono inc ceiling
      have b := Internal.round_add_le (x := high) incPos slack
      omega
    have third : eC ≤ high + band - (high + band) % inc + S + U := by
      have b := Internal.round_add_le (x := high + band) incPos slack
      omega
    omega

/-- The effective balance at the end of a run is at most the greater of two values. -/
theorem key_credit_ceiling {n y : ForkedBeaconState preset}
    -- The run goes from `n` to `y`.
    (post : Run config checks n y)
    -- Each position of the registry at the end fits a 64-bit index.
    (indexable : y.state.RegistryIndexable)
    -- The run ends before PQ.
    (beforePq : y.fork < .pq)
    -- The run starts at or after Electra.
    (electra : .pectra ≤ n.fork)
    -- The key at position `i` is in the registry at the start.
    (i : ℕ) (inside : i < n.state.validators.data.size) (high P E : ℕ)
    -- `MAX_EFFECTIVE_BALANCE_ELECTRA` is a whole number of increments.
    (aligned : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat %
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    -- The run starts at a state where the key's effective balance is within the largest one.
    (startCap : effectiveAt n i ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)
    -- At each state of the run, the key's cap is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`.
    (capCeil : ∀ z ∈ post.balancePath,
      PinTerms.capAt z i ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)
    -- At each step's start, the key is not active at the previous epoch, or `P` bounds the rate.
    (rate : ∀ {z w} (st : Step config checks z w), post.Contains st →
      i.toUInt64 ∉ getActiveValidatorIndices z.state (getPreviousEpoch z.state) ∨
      -- The rate reads the total active balance and the base reward per increment there.
      ∀ total perIncrement : Gwei,
        getTotalActiveBalance z.state = .ok total →
        getBaseRewardPerIncrement preset total = .ok perIncrement →
        -- The reward per increment times the previous epoch's active increments is at most this.
        perIncrement.toNat * ((∑ j ∈ (getActiveValidatorIndices z.state
          (getPreviousEpoch z.state)).toFinset, effectiveAt z j.toNat) /
            preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ≤
          -- The bound is `P` times the increments of the total active balance.
          P * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat))
    -- The epoch of `y` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The effective-balance ceiling `E` must cover the rounded bound.
    (fixpoint : max (effectiveAt n i) (min preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
      -- The bound is the key's credit bound along the run, rounded down to an increment.
      (Internal.creditBound post i high E P preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat -
        Internal.creditBound post i high E P preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat %
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) ≤ E) :
    -- The effective balance at `y` is at most the larger of the starting one and a capped bound.
    effectiveAt y i ≤ max (effectiveAt n i) (min
      -- It is the rounded balance bound, within `MAX_EFFECTIVE_BALANCE_ELECTRA`.
      (Internal.creditBound post i high E P preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat -
        Internal.creditBound post i high E P preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat %
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) := by
  obtain ⟨-, -, third, fourth⟩ := Internal.Run.effective_floor_pair post
    indexable beforePq (.inl electra) i
    inside 0 0
    preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat high E P
  -- The starting balance, epoch rewards and other credits bound the actual balance at every state.
  have balances := fourth aligned startCap capCeil rate endEpoch fixpoint
  -- Then the update of the effective balances reads that bound as its ceiling.
  exact (third _ aligned startCap
    (fun z member => balances z member) capCeil).1

/-- A cap above the activation balance belongs to a validator with compounding credentials. -/
private theorem compounding_of_cap {z : ForkedBeaconState preset} {i : ℕ}
    (electra : .pectra ≤ z.fork)
    (large : preset.MIN_ACTIVATION_BALANCE.toNat < PinTerms.capAt z i) :
    ∃ v, z.state.validators.data[i]? = some v ∧ hasCompoundingWithdrawalCredential v = true := by
  unfold PinTerms.capAt at large
  cases found : z.state.validators.data[i]? with
  | none => simp [found] at large
  | some v =>
    refine ⟨v, rfl, ?_⟩
    by_contra not
    have plain : hasCompoundingWithdrawalCredential v = false := by simpa using not
    simp [found, maxEffectiveBalanceAtFork, electra, getMaxEffectiveBalance, plain] at large

/-- The cap of a validator is the largest effective balance if it compounds.

Otherwise it is the activation balance. -/
theorem capAt_of_found {z : ForkedBeaconState preset} {i : ℕ} {v : Validator}
    (electra : .pectra ≤ z.fork) (found : z.state.validators.data[i]? = some v) :
    PinTerms.capAt z i = if hasCompoundingWithdrawalCredential v = true then
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat else preset.MIN_ACTIVATION_BALANCE.toNat := by
  unfold PinTerms.capAt
  rw [found]
  by_cases compounds : hasCompoundingWithdrawalCredential v = true <;>
    simp [maxEffectiveBalanceAtFork, electra, getMaxEffectiveBalance, compounds]

/-- Before Electra, the cap of a key in the registry is `MAX_EFFECTIVE_BALANCE`. -/
theorem capAt_of_found_pre {z : ForkedBeaconState preset} {i : ℕ} {v : Validator}
    (before : z.fork < .pectra) (found : z.state.validators.data[i]? = some v) :
    PinTerms.capAt z i = preset.MAX_EFFECTIVE_BALANCE.toNat := by
  have notElectra : ¬ Fork.pectra ≤ z.fork := Nat.not_le_of_lt before
  simp [PinTerms.capAt, found, maxEffectiveBalanceAtFork, notElectra]

/-- The activation balance and the largest balance are whole numbers of increments. -/
theorem cap_values_aligned (aligned : MaxEffectiveBalancesAligned preset) :
    preset.MIN_ACTIVATION_BALANCE.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 ∧
    preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 :=
  ⟨by simpa [UInt64.toNat_mod] using congrArg UInt64.toNat aligned.2.1,
    by simpa [UInt64.toNat_mod] using congrArg UInt64.toNat aligned.2.2⟩

/-- A key's cap is a whole number of increments, at every fork. -/
theorem capAt_aligned (aligned : MaxEffectiveBalancesAligned preset)
    {z : ForkedBeaconState preset} (i : ℕ) :
    PinTerms.capAt z i % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
  unfold PinTerms.capAt
  cases z.state.validators.data[i]? with
  | none => simp
  | some w =>
    simpa [UInt64.toNat_mod] using
      congrArg UInt64.toNat (maxEffectiveBalanceAtFork_aligned (fork := z.fork) aligned w)

/-- From Electra, a slot keeps whether each validator of its first state compounds.

It keeps the position of each such validator. -/
private theorem slot_compounding_kept {m n : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks m = .ok n) (electra : .pectra ≤ m.fork)
    (beforePq : n.fork < .pq) {i : ℕ} {v : Validator}
    (found : m.state.validators.data[i]? = some v) :
    ∃ w, n.state.validators.data[i]? = some w ∧
      hasCompoundingWithdrawalCredential w = hasCompoundingWithdrawalCredential v := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  rw [processUpgrades_validators_of_electra (s := ⟨m.fork, advanced⟩) electra (.inl beforePq)
    upgraded]
  obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨_, epochOk⟩ | ⟨_, same⟩
  · have altair : .altair ≤ m.fork := Nat.le_trans (by decide) electra
    rw [cachedEq] at epochOk
    rw [processEpoch_of_altair altair] at epochOk
    obtain ⟨later, laterFound, same⟩ := processEpochAltair_credentials epochOk found
    exact ⟨later, laterFound, by unfold hasCompoundingWithdrawalCredential; rw [same]⟩
  · rw [AdvanceSlotRun.result, same, cachedEq]
    exact ⟨v, found, rfl⟩

/-- A consolidation request keeps whether a validator compounds, or makes it compound. -/
private theorem consolidationRequest_flip
    -- The states before and after.
    {s t : BeaconState preset fork}
    -- The fork is Electra or later, and `request` is the consolidation request.
    {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    -- The request takes `s` to `t`.
    (ok : processConsolidationRequest config s electra request = .ok t)
    -- The key's record at `s` is `v`.
    {key : ValidatorIndex} {v : Validator} (found : s.validators.data[key.toNat]? = some v) :
    -- The key has a record `w` at `t`.
    ∃ w, t.validators.data[key.toNat]? = some w ∧
      -- Either `w` compounds exactly when `v` does.
      (hasCompoundingWithdrawalCredential w = hasCompoundingWithdrawalCredential v ∨
        -- Or `w` compounds.
        (hasCompoundingWithdrawalCredential w = true ∧
          -- And then the key's balance at `t` is at most the activation balance.
          actualBalanceAt (⟨fork, t⟩ : ForkedBeaconState preset) key.toNat ≤
            preset.MIN_ACTIVATION_BALANCE.toNat)) := by
  obtain ⟨conv, ledger, -⟩ := BlockLedger.ledger_processConsolidationRequest ok
  by_cases member : key ∈ conv
  · obtain ⟨w, located, compounds⟩ := ledger.switched key member
    have capped := ledger.converted key member
    exact ⟨w, located, .inr ⟨compounds, by simpa using capped⟩⟩
  · obtain ⟨w, located, same⟩ := ledger.kept key v member found
    exact ⟨w, located, .inl same⟩

/-- A fold of consolidation requests that each record an excess event. -/
private theorem excess_fold
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The limits that each request records, and the key.
    (lim : ConsolidationRequest → BeaconState preset fork → Except TransitionError (ℕ × ℕ))
    (key : ValidatorIndex) :
    -- The fold of the requests takes `r` and the events `E` to `rN` and the events `E'`.
    ∀ (requests : List ConsolidationRequest) (r rN : BeaconState preset fork)
      (E E' : List (BalanceEvent preset)),
      requests.foldlM (fun pre request => recordBalance .excess (lim request)
        (processConsolidationRequest config · electra request) pre) (r, E) = .ok (rN, E') →
      -- The fold appends some events `Ec` to `E`.
      ∃ Ec : List (BalanceEvent preset), E' = E ++ Ec ∧
        -- The balance of the key rises by at most the credits of those events.
        actualBalanceAt (⟨fork, rN⟩ : ForkedBeaconState preset) key.toNat ≤
          actualBalanceAt (⟨fork, r⟩ : ForkedBeaconState preset) key.toNat +
            (Ec.map (Internal.keyCredit key.toNat)).sum ∧
        -- The key may switch from plain to compounding credentials in the fold.
        ∀ v, r.validators.data[key.toNat]? = some v →
          hasCompoundingWithdrawalCredential v = false → ∀ w,
          rN.validators.data[key.toNat]? = some w → hasCompoundingWithdrawalCredential w = true →
            -- Then it ends within the activation balance plus the credits of the events.
            actualBalanceAt (⟨fork, rN⟩ : ForkedBeaconState preset) key.toNat ≤
              preset.MIN_ACTIVATION_BALANCE.toNat + (Ec.map (Internal.keyCredit key.toNat)).sum :=
                by
  intro requests
  induction requests with
  | nil =>
    intro r rN E E' ok
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    refine ⟨[], by simp, by simp, fun v found plain w foundW switched => ?_⟩
    have same := Option.some.inj (found.symm.trans foundW)
    subst same
    exact absurd (switched.symm.trans plain) (by decide)
  | cons request rest ih =>
    intro r rN E E' ok
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨⟨after, recorded⟩, step, others⟩ := ok
    obtain ⟨credit, debit, -, actionOk, rfl⟩ :=
      DirectSafety.Apriori.Internal.recordBalance_single step
    obtain ⟨Ec, rfl, rise, later⟩ := ih after rN _ E' others
    refine ⟨⟨.excess, ⟨fork, r⟩, ⟨fork, after⟩, credit, debit⟩ :: Ec, by simp, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, Internal.keyCredit]
      omega
    · intro v found plain w foundW switched
      obtain ⟨v', found', changed⟩ := consolidationRequest_flip actionOk found
      rcases changed with same | ⟨_, capped⟩
      · have bound := later v' found' (same.trans plain) w foundW switched
        simp only [List.map_cons, List.sum_cons, Internal.keyCredit]
        omega
      · simp only [List.map_cons, List.sum_cons, Internal.keyCredit]
        omega

/-- From Electra and before Gloas, a block leaves a switched key within activation balance. -/
private theorem block_flip_balance
    -- The engine, the states before and after, the block and its events.
    {engine : ExecutionEngine preset fork}
    {s t : BeaconState preset fork} {block : BeaconBlock preset fork}
    {events : List (BalanceEvent preset)}
    -- The fork is before Gloas.
    (early : fork < .glamsterdam)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The registry and the balances of `s` have the same length.
    (matched : BalancesMatch s)
    -- The replay of the block takes `s` to `t` and records `events`.
    (replayed : blockBalanceReplay (config := config) (checks := checks) early engine s block =
      .ok (t, events))
    -- The key and its records `v` and `w`.
    (key : ValidatorIndex) {v w : Validator}
    -- The key's record at `s` is `v`.
    (found : s.validators.data[key.toNat]? = some v)
    -- The record `v` has no compounding credential.
    (plain : hasCompoundingWithdrawalCredential v = false)
    -- The key's record at `t` is `w`.
    (foundT : t.validators.data[key.toNat]? = some w)
    -- The record `w` has a compounding credential.
    (switched : hasCompoundingWithdrawalCredential w = true) :
    -- The balance at `t` is at most the activation balance plus the credits of the events.
    actualBalanceAt (⟨fork, t⟩ : ForkedBeaconState preset) key.toNat ≤
      preset.MIN_ACTIVATION_BALANCE.toNat + (events.map (Internal.keyCredit key.toNat)).sum := by
  -- The key switches by a consolidation request, and the events after it add their credits.
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) electra
  unfold blockBalanceReplay at replayed
  dsimp only at replayed
  obtain ⟨⟨u1, E1⟩, h1, replayed⟩ := bind_ok_iff.mp replayed
  rw [dite_eq_left_of_eq_true (eq_true bellatrix)] at replayed
  obtain ⟨⟨u2, E2⟩, h2, replayed⟩ := bind_ok_iff.mp replayed
  obtain ⟨⟨u3, E3⟩, h3, replayed⟩ := bind_ok_iff.mp replayed
  obtain ⟨⟨u4, E4⟩, h4, replayed⟩ := bind_ok_iff.mp replayed
  obtain ⟨_, -, replayed⟩ := bind_ok_iff.mp replayed
  obtain ⟨_, -, replayed⟩ := bind_ok_iff.mp replayed
  obtain ⟨p5, h5, replayed⟩ := bind_ok_iff.mp replayed
  obtain ⟨p6, h6, replayed⟩ := bind_ok_iff.mp replayed
  obtain ⟨p7, h7, replayed⟩ := bind_ok_iff.mp replayed
  obtain ⟨p8, h8, replayed⟩ := bind_ok_iff.mp replayed
  obtain ⟨⟨u9, E9⟩, h9, replayed⟩ := bind_ok_iff.mp replayed
  obtain ⟨⟨u10, E10⟩, h10, replayed⟩ := bind_ok_iff.mp replayed
  rw [dite_eq_left_of_eq_true (eq_true electra)] at replayed
  obtain ⟨⟨u11, E11⟩, h11, replayed⟩ := bind_ok_iff.mp replayed
  obtain ⟨⟨u12, E12⟩, h12, replayed⟩ := bind_ok_iff.mp replayed
  obtain ⟨⟨rN, E13⟩, hfold, replayed⟩ := bind_ok_iff.mp replayed
  -- Before Gloas the block holds its sync aggregate.
  have during : .altair ≤ fork ∧ fork < .pq := ⟨altair, Nat.lt_trans early (by decide)⟩
  rw [dite_eq_left_of_eq_true (eq_true during)] at replayed
  -- The states before the consolidation requests.
  obtain ⟨hu1, -⟩ := Internal.carryBalance_cases h1
  obtain ⟨_, _, -, hu2, -⟩ := DirectSafety.Apriori.Internal.recordBalance_single h2
  obtain ⟨hu3, -⟩ := Internal.carryBalance_cases h3
  obtain ⟨hu4, -⟩ := Internal.carryBalance_cases h4
  have f5 := DirectSafety.Apriori.Internal.recordFold_plain _ _ _ _ _ h5
  have f6 := DirectSafety.Apriori.Internal.recordFold_plain _ _ _ _ _ h6
  have f7 := DirectSafety.Apriori.Internal.recordFold_plain _ _ _ _ _ h7
  have f8 := DirectSafety.Apriori.Internal.recordFold_plain _ _ _ _ _ h8
  obtain ⟨hu9, -⟩ := Internal.carryBalance_cases h9
  obtain ⟨hu10, -⟩ := Internal.carryBalance_cases h10
  obtain ⟨hu11, -⟩ := Internal.carryBalance_cases h11
  obtain ⟨hu12, -⟩ := Internal.carryBalance_cases h12
  have matchedInput : BalancesMatch u4 :=
    ((frame_processBlockHeader hu1).toFrame.trans
      ((frame_processBlockExecution hu2).toFrame.trans
        ((frame_processRandao hu3).toFrame.trans
          (frame_processEth1Data hu4).toFrame))).balancesMatch matched
  obtain ⟨_, executed, -⟩ := BlockLedger.ledger_processBlockExecution hu2
  have toInput : CompoundingKept s u4 :=
    (CompoundingKept.of_ledger (BlockLedger.ledger_processBlockHeader hu1)).trans <|
      (CompoundingKept.of_ledger executed).trans <|
        (CompoundingKept.of_ledger (BlockLedger.ledger_processRandao hu3)).trans
          (CompoundingKept.of_ledger (BlockLedger.ledger_processEth1Data hu4))
  have toRequests : CompoundingKept u4 u12 := BlockCredits.compoundingKept_beforeConsolidations
    early electra matchedInput f5 f6 f7 f8 (by rw [Array.foldlM_toList]; exact hu9) hu10
    (by rw [Array.foldlM_toList]; exact hu11) (by rw [Array.foldlM_toList]; exact hu12)
  obtain ⟨v0, found0, same0⟩ := (toInput.trans toRequests) key v found
  -- The consolidation requests, then the sync aggregate.
  obtain ⟨Ec, rfl, -, switchedBound⟩ := excess_fold (electra := electra) _ key _ _ _ _ _ hfold
  obtain ⟨_, _, -, hu, rfl⟩ := DirectSafety.Apriori.Internal.recordBalance_single replayed
  have kept := (BlockLedger.processSyncAggregate_kept hu).1
  rw [kept] at foundT
  have bound := switchedBound v0 found0 (same0.trans plain) w foundT switched
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Internal.keyCredit]
  omega

/-- A step that makes a registered key compound is not a slot step.

A slot step keeps whether each validator of its first state compounds.

The step starts at or after Electra and ends before PQ. -/
theorem step_flip_not_slot {m n : ForkedBeaconState preset} (step : Step config checks m n)
    (electra : .pectra ≤ m.fork) (beforePq : n.fork < .pq)
    (i : ℕ) (inside : i < m.state.validators.data.size)
    (flat : ¬preset.MIN_ACTIVATION_BALANCE.toNat < PinTerms.capAt m i)
    (large : preset.MIN_ACTIVATION_BALANCE.toNat < PinTerms.capAt n i) :
    ∀ ok : advanceSlotAcross config checks m = .ok n, step ≠ Step.slot ok := by
  intro ok same
  subst same
  have electraM : .pectra ≤ m.fork := Nat.le_trans (by decide) electra
  have electraN : .pectra ≤ n.fork := Nat.le_trans electraM (Step.slot ok).chainStep.fork_le
  obtain ⟨v, found⟩ : ∃ v, m.state.validators.data[i]? = some v :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  obtain ⟨w, foundN, switched⟩ := compounding_of_cap electraN large
  have strict : preset.MIN_ACTIVATION_BALANCE.toNat <
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
    have large' := large
    rw [Internal.capAt_of_found electraN foundN, switched] at large'
    simpa using large'
  have plain : hasCompoundingWithdrawalCredential v = false := by
    by_contra compounds
    have yes : hasCompoundingWithdrawalCredential v = true := by simpa using compounds
    rw [Internal.capAt_of_found electraM found, yes] at flat
    simp at flat
    omega
  obtain ⟨w', found', same⟩ := slot_compounding_kept ok electra beforePq found
  have equal := Option.some.inj (found'.symm.trans foundN)
  subst equal
  simp [switched, plain] at same

/-- A fold of consolidation requests keeps a validator at each occupied position. -/
private theorem excess_fold_found
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The limits that each request records, and the key.
    (lim : ConsolidationRequest → BeaconState preset fork → Except TransitionError (ℕ × ℕ))
    (key : ValidatorIndex) :
    -- The fold of the requests takes `r` and the events `E` to `rN` and the events `E'`.
    ∀ (requests : List ConsolidationRequest) (r rN : BeaconState preset fork)
      (E E' : List (BalanceEvent preset)),
      requests.foldlM (fun pre request => recordBalance .excess (lim request)
        (processConsolidationRequest config · electra request) pre) (r, E) = .ok (rN, E') →
      -- The key holds a record `v` at `r`.
      ∀ v, r.validators.data[key.toNat]? = some v →
        -- Then the key holds a record at `rN`.
        ∃ w, rN.validators.data[key.toNat]? = some w := by
  intro requests
  induction requests with
  | nil =>
    intro r rN E E' ok v found
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨v, found⟩
  | cons request rest ih =>
    intro r rN E E' ok v found
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨⟨after, recorded⟩, step, others⟩ := ok
    obtain ⟨_, _, -, actionOk, -⟩ := DirectSafety.Apriori.Internal.recordBalance_single step
    obtain ⟨v', found', -⟩ := consolidationRequest_flip actionOk found
    exact ih after rN _ E' others v' found'

/-- From one replay pair to a later one, a key's balance rises by the credits of the new events.

Whether each validator compounds is kept. -/
private def Calm {f : Fork} (key : ℕ) (p q : BalanceReplay preset f) : Prop :=
  (∃ extra, q.2 = p.2 ++ extra ∧
    actualBalanceAt (⟨f, q.1⟩ : ForkedBeaconState preset) key ≤
      actualBalanceAt (⟨f, p.1⟩ : ForkedBeaconState preset) key +
        (extra.map (Internal.keyCredit key)).sum) ∧
  CompoundingKept p.1 q.1

/-- Each replay pair is calm to itself. -/
private theorem Calm.refl {f : Fork} (key : ℕ) (p : BalanceReplay preset f) : Calm key p p :=
  ⟨⟨[], by simp, by simp⟩, fun _ validator located => ⟨validator, located, rfl⟩⟩

/-- Two calm moves in a row are calm. -/
private theorem Calm.trans {f : Fork} {key : ℕ} {p q r : BalanceReplay preset f}
    (one : Calm key p q) (two : Calm key q r) : Calm key p r := by
  obtain ⟨⟨x, xEq, xLe⟩, xKept⟩ := one
  obtain ⟨⟨y, yEq, yLe⟩, yKept⟩ := two
  refine ⟨⟨x ++ y, by rw [yEq, xEq, List.append_assoc], ?_⟩, xKept.trans yKept⟩
  simp only [List.map_append, List.sum_append]
  omega

/-- A carried pass is calm when its action raises no balance of the key and keeps compounding. -/
private theorem Calm.carry {f : Fork} {key : ℕ}
    {action : BeaconState preset f → Except TransitionError (BeaconState preset f)}
    {p q : BalanceReplay preset f} (ok : carryBalance action p = .ok q)
    (quiet : action p.1 = .ok q.1 →
      actualBalanceAt (⟨f, q.1⟩ : ForkedBeaconState preset) key ≤
        actualBalanceAt (⟨f, p.1⟩ : ForkedBeaconState preset) key ∧ CompoundingKept p.1 q.1) :
    Calm key p q := by
  obtain ⟨computed, events⟩ := Internal.carryBalance_cases ok
  obtain ⟨le, kept⟩ := quiet computed
  exact ⟨⟨[], by rw [events, List.append_nil], by simpa using le⟩, kept⟩

/-- A recorded pass is calm when its action keeps compounding. -/
private theorem Calm.record {f : Fork} {key : ℕ} {source : BalanceSource}
    {limits : BeaconState preset f → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset f → Except TransitionError (BeaconState preset f)}
    {p q : BalanceReplay preset f} (ok : recordBalance source limits action p = .ok q)
    (kept : action p.1 = .ok q.1 → CompoundingKept p.1 q.1) : Calm key p q := by
  obtain ⟨credit, debit, -, computed, events⟩ := recordBalance_single ok
  refine ⟨⟨_, events, ?_⟩, kept computed⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Internal.keyCredit]
  omega

/-- A pass with a ledger that converts no validator and credits nothing is quiet. -/
private theorem quiet_of_ledger {f : Fork} {s t : BeaconState preset f} {key : ValidatorIndex}
    {paid : Finset ValidatorIndex} {slash : ValidatorIndex → ℕ}
    (ledger : BlockLedger.Ledger s t paid ∅ 0 0 slash) :
    actualBalanceAt (⟨f, t⟩ : ForkedBeaconState preset) key.toNat ≤
      actualBalanceAt (⟨f, s⟩ : ForkedBeaconState preset) key.toNat ∧ CompoundingKept s t := by
  have up := ledger.up key
  simp only [Pi.zero_apply, add_zero] at up
  exact ⟨up, CompoundingKept.of_ledger ledger⟩

/-- From Gloas, a block's replay leaves a switched key within activation balance. -/
private theorem gloas_block_flip_balance
    -- The engine, the states before and after, the block and its events.
    {engine : ExecutionEngine preset fork}
    {s t : BeaconState preset fork} {block : BeaconBlock preset fork}
    {events : List (BalanceEvent preset)}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) (beforePq : fork < .pq)
    -- The replay of the block takes `s` to `t` and records `events`.
    (replayed : gloasBlockBalanceReplay (config := config) (checks := checks) gloas engine s block =
      .ok (t, events))
    -- The key and its records `v` and `w`.
    (key : ValidatorIndex) {v w : Validator}
    -- The key's record at `s` is `v`.
    (found : s.validators.data[key.toNat]? = some v)
    -- The record `v` has no compounding credential.
    (plain : hasCompoundingWithdrawalCredential v = false)
    -- The key's record at `t` is `w`.
    (foundT : t.validators.data[key.toNat]? = some w)
    -- The record `w` has a compounding credential.
    (switched : hasCompoundingWithdrawalCredential w = true) :
    -- The balance at `t` is at most the activation balance plus the credits of the events.
    actualBalanceAt (⟨fork, t⟩ : ForkedBeaconState preset) key.toNat ≤
      preset.MIN_ACTIVATION_BALANCE.toNat + (events.map (Internal.keyCredit key.toNat)).sum := by
  -- The parent's payload is the first pass of the replay, and later events add their credits.
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  have normalized := replayed
  unfold gloasBlockBalanceReplay at normalized
  obtain ⟨paid, paidOk, rest⟩ := bind_ok_iff.mp normalized
  -- Every pass after the payload of the parent is calm for the key.
  obtain ⟨headed, headedOk, rest⟩ := bind_ok_iff.mp rest
  have one : Calm key.toNat paid headed := Calm.carry headedOk fun ok =>
    quiet_of_ledger (BlockLedger.ledger_processBlockHeader ok)
  obtain ⟨withdrawn, withdrawnOk, rest⟩ := bind_ok_iff.mp rest
  have two : Calm key.toNat headed withdrawn := Calm.record withdrawnOk fun ok => by
    obtain ⟨_, ledger, -⟩ := BlockLedger.ledger_processBlockExecution ok
    exact CompoundingKept.of_ledger ledger
  obtain ⟨revealed, revealedOk, rest⟩ := bind_ok_iff.mp rest
  have three : Calm key.toNat withdrawn revealed := Calm.carry revealedOk fun ok =>
    quiet_of_ledger (BlockLedger.ledger_processRandao ok)
  obtain ⟨voted, votedOk, rest⟩ := bind_ok_iff.mp rest
  have four : Calm key.toNat revealed voted := by
    split at votedOk
    · exact Calm.carry votedOk fun ok => quiet_of_ledger (BlockLedger.ledger_processEth1Data ok)
    · cases votedOk
      exact Calm.refl _ _
  obtain ⟨proposed, proposedOk, rest⟩ := bind_ok_iff.mp rest
  have five : Calm key.toNat voted proposed :=
    foldlM_ok_invariant (fun q => Calm key.toNat voted q)
      (fun _ _ _ held ok => held.trans (Calm.record ok fun computed => by
        obtain ⟨_, _, _, _, _, _, _, ledger, -⟩ :=
          BlockLedger.ledger_processProposerSlashing computed
        exact CompoundingKept.of_ledger ledger))
      (Calm.refl _ _) proposedOk
  obtain ⟨slashed, slashedOk, rest⟩ := bind_ok_iff.mp rest
  have six : Calm key.toNat proposed slashed :=
    foldlM_ok_invariant (fun q => Calm key.toNat proposed q)
      (fun _ _ _ held ok => held.trans (Calm.record ok fun computed => by
        obtain ⟨_, _, _, _, _, ledger⟩ := BlockLedger.ledger_processAttesterSlashing computed
        exact CompoundingKept.of_ledger ledger))
      (Calm.refl _ _) slashedOk
  obtain ⟨attested, attestedOk, rest⟩ := bind_ok_iff.mp rest
  have seven : Calm key.toNat slashed attested :=
    foldlM_ok_invariant (fun q => Calm key.toNat slashed q)
      (fun _ _ _ held ok => held.trans (Calm.record ok fun computed =>
        CompoundingKept.of_validators (processAttestation_registry computed).1))
      (Calm.refl _ _) attestedOk
  obtain ⟨exited, exitedOk, rest⟩ := bind_ok_iff.mp rest
  have eight : Calm key.toNat attested exited := Calm.carry exitedOk fun ok => by
    rw [← Array.foldlM_toList] at ok
    exact quiet_of_ledger (foldlM_ok_rel (fun u v => BlockLedger.Ledger u v ∅ ∅ 0 0 0)
      BlockLedger.Ledger.refl
      (fun one two => by simpa only [Finset.empty_union, add_zero] using one.trans two)
      (fun _ _ _ step => BlockLedger.ledger_processVoluntaryExit step) ok)
  obtain ⟨changed, changedOk, rest⟩ := bind_ok_iff.mp rest
  have nine : Calm key.toNat exited changed := Calm.carry changedOk fun ok =>
    quiet_of_ledger (BlockLedger.ledger_processBlsToExecutionChanges ok)
  obtain ⟨present, presentOk, syncOk⟩ := bind_ok_iff.mp rest
  have ten : Calm key.toNat changed present := Calm.carry presentOk fun ok => by
    rw [← Array.foldlM_toList] at ok
    have same := foldlM_ok_invariant (fun u => u = changed.1)
      (fun _ _ _ held step => (processPayloadAttestation_eq step).trans held) rfl ok
    rw [same]
    exact ⟨le_refl _, fun _ validator located => ⟨validator, located, rfl⟩⟩
  rw [dite_eq_left beforePq] at syncOk
  have eleven : Calm key.toNat present (t, events) := Calm.record syncOk fun ok =>
    CompoundingKept.of_validators (BlockLedger.processSyncAggregate_kept ok).1
  have tail := one.trans (two.trans (three.trans (four.trans (five.trans (six.trans
    (seven.trans (eight.trans (nine.trans (ten.trans eleven)))))))))
  obtain ⟨⟨extra, eventsEq, rise⟩, toEnd⟩ := tail
  -- The payload of the parent: only its consolidation requests can make the key compound.
  unfold parentBalanceReplay at paidOk
  obtain ⟨parented, parentedOk, paidOk⟩ := bind_ok_iff.mp paidOk
  dsimp only at paidOk
  split at paidOk
  · -- An empty parent leaves the state as it is, so the key never compounds.
    rename_i empty
    cases paidOk
    rcases processParentExecutionPayload_ok parentedOk with ⟨-, -, rfl⟩ | ⟨full, -⟩
    · obtain ⟨later, laterFound, same⟩ := toEnd key v found
      have equal := Option.some.inj (laterFound.symm.trans foundT)
      subst equal
      rw [same, plain] at switched
      cases switched
    · exact absurd full empty
  obtain ⟨⟨c1, c2⟩, carriedOk, paidOk⟩ := bind_ok_iff.mp paidOk
  obtain ⟨⟨r1, r2⟩, recordedOk, lastOk⟩ := bind_ok_iff.mp paidOk
  -- The payment, then the deposit and withdrawal requests, keep compounding.
  obtain ⟨carried, carriedEvents⟩ := Internal.carryBalance_cases carriedOk
  simp only [bind_ok_iff] at carried
  obtain ⟨settled, settledOk, deposited, depositsOk, withdrawalsOk⟩ := carried
  have toCarried : CompoundingKept s c1 :=
    (CompoundingKept.of_validators (by rw [settleParentPayment_eq settledOk])).trans
      (CompoundingKept.of_ledger
        (BlockLedger.ledger_depositWithdrawalRequests depositsOk withdrawalsOk))
  obtain ⟨v0, found0, same0⟩ := toCarried key v found
  -- The requests of builders and the record of the payload keep the registry and the balances.
  obtain ⟨last, lastEvents⟩ := Internal.carryBalance_cases lastOk
  simp only [bind_ok_iff, liftAccessor_ok] at last
  obtain ⟨builderDeposited, buildersOk, builderExited, exitsOk, registered, registeredOk,
    requested, requestedOk, bits, -, last⟩ := last
  simp only [pure, Except.pure, Except.ok.injEq] at last
  -- Before PQ the voluntary exits of the payload change nothing.
  --
  -- The PQ registrations write only their own records.
  obtain rfl : registered = requested := Except.ok.inj
    ((processParentVoluntaryExits_of_lt_pq beforePq _).symm.trans requestedOk)
  obtain ⟨_, _, rfl⟩ := processParentPqRegistrations_eq registeredOk
  have written : paid.1.validators = builderExited.validators ∧
      paid.1.balances = builderExited.balances := by
    rw [← last]
    exact ⟨rfl, rfl⟩
  have frozen : ∀ {α : Type} {g : BeaconState preset fork → α → Except TransitionError _}
      (each : ∀ x a y, g x a = .ok y → y.validators = x.validators ∧ y.balances = x.balances)
      {items : List α} {x y : BeaconState preset fork}, items.foldlM g x = .ok y →
      y.validators = x.validators ∧ y.balances = x.balances := fun each _ x _ ok =>
    foldlM_ok_invariant (fun y => y.validators = x.validators ∧ y.balances = x.balances)
      (fun _ _ _ held step => ⟨(each _ _ _ step).1.trans held.1, (each _ _ _ step).2.trans held.2⟩)
      ⟨rfl, rfl⟩ ok
  have builders := frozen (fun _ _ _ step => by
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders step
    exact ⟨rfl, rfl⟩) buildersOk
  have exits := frozen (fun _ _ _ step => by
    obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders step
    exact ⟨rfl, rfl⟩) exitsOk
  have paidVals : paid.1.validators = r1.validators := written.1.trans (exits.1.trans builders.1)
  have paidBal : actualBalanceAt (⟨fork, paid.1⟩ : ForkedBeaconState preset) key.toNat =
      actualBalanceAt (⟨fork, r1⟩ : ForkedBeaconState preset) key.toNat := by
    simp only [actualBalanceAt, written.2, exits.2, builders.2]
  -- The key compounds at the end of the consolidation requests, which bound its balance there.
  obtain ⟨w0, found1⟩ := excess_fold_found _ key _ _ _ _ _ recordedOk v0 found0
  obtain ⟨later, laterFound, same⟩ := toEnd key w0 (by rw [paidVals]; exact found1)
  have equal := Option.some.inj (laterFound.symm.trans foundT)
  subst equal
  obtain ⟨Ec, rEq, -, switchedBound⟩ := excess_fold _ key _ _ _ _ _ recordedOk
  have bound := switchedBound v0 found0 (same0.trans plain) w0 found1 (same.symm.trans switched)
  dsimp only at eventsEq rise lastEvents carriedEvents
  rw [eventsEq, lastEvents, rEq, carriedEvents]
  simp only [List.nil_append, List.map_append, List.sum_append]
  omega

/-- A step makes a key compound.

It leaves the balance of the key within the activation balance plus the credits of the step.

The step starts at or after Electra, at a state whose registry positions fit a 64-bit index.

It ends before PQ. -/
private theorem step_flip_balance {m n : ForkedBeaconState preset} (step : Step config checks m n)
    (indexable : m.state.RegistryIndexable) (electra : .pectra ≤ m.fork) (beforePq : n.fork < .pq)
    (sizes : BalancesMatch m.state)
    (i : ℕ) (flat : ¬preset.MIN_ACTIVATION_BALANCE.toNat < PinTerms.capAt m i)
    (large : preset.MIN_ACTIVATION_BALANCE.toNat < PinTerms.capAt n i) :
    actualBalanceAt n i ≤ preset.MIN_ACTIVATION_BALANCE.toNat +
      Internal.stepCredit (fun _ => true) (fun _ => true) i step := by
  obtain ⟨events, replayed⟩ := step.balanceEvents_ok_any_fork
  have base := Internal.step_balance_le_events step i replayed
  have credit : Internal.stepCredit (fun _ => true) (fun _ => true) i step =
      (events.map (Internal.keyCredit i)).sum := by
    cases step <;> simp [Internal.stepCredit, replayed, Except.toOption]
  rw [credit]
  cases found : m.state.validators.data[i]? with
  | none =>
    have out := Array.getElem?_eq_none_iff.mp found
    unfold BalancesMatch at sizes
    have zero : actualBalanceAt m i = 0 := by
      simp [actualBalanceAt,
        Array.getElem?_eq_none (show m.state.balances.data.size ≤ i by omega)]
    omega
  | some v =>
    cases step with
    | slot ok =>
      have inside := (Array.getElem?_eq_some_iff.mp found).1
      exact absurd rfl (Internal.step_flip_not_slot (Step.slot ok) electra
        beforePq i inside flat large ok)
    | @block f s t engine signed due ok =>
      have electraF : .pectra ≤ f := electra
      obtain ⟨w, foundN, switched⟩ := compounding_of_cap electraF large
      have strict : preset.MIN_ACTIVATION_BALANCE.toNat <
          preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
        rw [Internal.capAt_of_found electraF foundN, switched] at large
        simpa using large
      have plain : hasCompoundingWithdrawalCredential v = false := by
        by_contra compounds
        have yes : hasCompoundingWithdrawalCredential v = true := by simpa using compounds
        rw [Internal.capAt_of_found electra found, yes] at flat
        simp at flat
        omega
      have inside : i < s.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
      have bound : i < 2 ^ 64 := inside.trans_le indexable
      obtain ⟨key, hkey⟩ : ∃ key : ValidatorIndex, key.toNat = i :=
        ⟨UInt64.ofNat i, UInt64.toNat_ofNat_of_lt' bound⟩
      subst hkey
      by_cases early : f < .glamsterdam
      · exact block_flip_balance (fork := f) early electra sizes
          (Step.balanceEvents_block early replayed) key found plain foundN switched
      · exact gloas_block_flip_balance (fork := f) (Nat.le_of_not_lt early) beforePq
          (Step.balanceEvents_block_gloas (Nat.le_of_not_lt early) replayed) key found plain foundN
          switched

/-- A step that makes a key compound leaves its balance within the smaller of two bounds.

Those are its balance before the step and the activation balance, each plus the credits of the step.

Both bounds add the same credits, so the smaller of the two bases carries them.

The step starts at or after Electra, at a state whose registry positions fit a 64-bit index.

It ends before PQ. -/
theorem step_flip_min {m n : ForkedBeaconState preset} (step : Step config checks m n)
    (indexable : m.state.RegistryIndexable) (electra : .pectra ≤ m.fork) (beforePq : n.fork < .pq)
    (sizes : BalancesMatch m.state)
    (i : ℕ) (flat : ¬preset.MIN_ACTIVATION_BALANCE.toNat < PinTerms.capAt m i)
    (large : preset.MIN_ACTIVATION_BALANCE.toNat < PinTerms.capAt n i) :
    actualBalanceAt n i ≤ min (actualBalanceAt m i) preset.MIN_ACTIVATION_BALANCE.toNat +
      Internal.stepCredit (fun _ => true) (fun _ => true) i step := by
  obtain ⟨events, replayed⟩ := step.balanceEvents_ok_any_fork
  have base := Internal.step_balance_le_events step i replayed
  have credit : Internal.stepCredit (fun _ => true) (fun _ => true) i step =
      (events.map (Internal.keyCredit i)).sum := by
    cases step <;> simp [Internal.stepCredit, replayed, Except.toOption]
  have flip := step_flip_balance step indexable electra beforePq sizes i flat large
  rw [credit] at flip ⊢
  omega

/-- A step that makes a registered key compound stays in its epoch.

It is a block step, and a block keeps the slot.

The step starts at or after Electra. -/
theorem step_flip_epoch {m n : ForkedBeaconState preset} (step : Step config checks m n)
    (electra : .pectra ≤ m.fork) (beforePq : n.fork < .pq)
    (i : ℕ) (inside : i < m.state.validators.data.size)
    (flat : ¬preset.MIN_ACTIVATION_BALANCE.toNat < PinTerms.capAt m i)
    (large : preset.MIN_ACTIVATION_BALANCE.toNat < PinTerms.capAt n i) :
    (getCurrentEpoch n.state).toNat = (getCurrentEpoch m.state).toNat := by
  cases step with
  | slot ok =>
    exact absurd rfl
      (Internal.step_flip_not_slot (Step.slot ok) electra beforePq i
        inside flat large ok)
  | @block f s t engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have processed := blockRun.processedOk
    have slot := (frame_processBlock processed).slot
    simp only [getCurrentEpoch, slot]

/-- A run on which a key's cap rises above the activation balance splits at the step of the rise. -/
theorem Run.flip_split
    -- A run from `x` to `y`.
    {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    -- The run ends before PQ.
    (beforePq : y.fork < .pq)
    -- The run starts at or after Electra.
    (electra : .pectra ≤ x.fork)
    -- The state `x` has the properties that each valid block keeps.
    (invariant : Invariant x.state)
    -- The key's position.
    (i : ℕ)
    -- The key's cap at `x`, zero outside the registry, is at most the activation balance.
    (flat : PinTerms.capAt x i ≤ preset.MIN_ACTIVATION_BALANCE.toNat)
    -- The key's cap at `y` is above the activation balance.
    (compounding : preset.MIN_ACTIVATION_BALANCE.toNat < PinTerms.capAt y i) :
    -- The run splits into a prefix to `m`, a step from `m` to `n`, and the rest.
    ∃ (m n : ForkedBeaconState preset) (pre : Run config checks x m) (step : Step config checks m n)
      (post : Run config checks n y),
      (pre.snoc step).append post = tail ∧
      -- The key's cap at `m` is at most the activation balance.
      PinTerms.capAt m i ≤ preset.MIN_ACTIVATION_BALANCE.toNat ∧
      -- The key's cap at `n` is above it.
      preset.MIN_ACTIVATION_BALANCE.toNat < PinTerms.capAt n i ∧
      -- The balance at `n` is at most the least of the balance at `m` and the activation balance.
      actualBalanceAt n i ≤ min (actualBalanceAt m i) preset.MIN_ACTIVATION_BALANCE.toNat +
        -- It adds the credits of the step.
        Internal.stepCredit (fun _ => true) (fun _ => true) i step ∧
      -- If the key is in the registry of `x`, the step does not cross an epoch.
      (i < x.state.validators.data.size →
        (getCurrentEpoch n.state).toNat = (getCurrentEpoch m.state).toNat) := by
  -- A key outside the registry has cap zero, so it need not start with plain credentials.
  obtain ⟨m, n, pre, step, post, split, notYet, arrived⟩ := Run.split_at_flip tail
    (fun z => preset.MIN_ACTIVATION_BALANCE.toNat < PinTerms.capAt z i)
    (show ¬preset.MIN_ACTIVATION_BALANCE.toNat < PinTerms.capAt x i by omega) compounding
  have before : ¬preset.MIN_ACTIVATION_BALANCE.toNat < PinTerms.capAt m i := notYet
  have after : preset.MIN_ACTIVATION_BALANCE.toNat < PinTerms.capAt n i := arrived
  have electraM : .pectra ≤ m.fork := Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
  exact ⟨m, n, pre, step, post, split.symm, Nat.le_of_not_lt before, after,
    step_flip_min step (Run.invariant invariant pre).registryIndexable electraM
      (Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) beforePq)
      (Run.invariant invariant pre).balancesMatch i before after,
    fun inside => Internal.step_flip_epoch step electraM
      (Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) beforePq) i
      (Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps)) before after⟩

/-- The penalty rate of a rewards pass at a state of a run from the finalized state is bounded. -/
theorem passRate_le_leakAt
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- A run goes from the finalized state to `m`.
    {m : BeaconState preset fork} (toM : Run config checks ⟨fork, fin⟩ ⟨fork, m⟩)
    -- The epoch of `m` is at most one past R's epoch.
    (inside : (getCurrentEpoch m).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    -- The total active balance of `m` is `total`.
    {total : Gwei} (totalOk : getTotalActiveBalance m = .ok total)
    -- The pin's rate `pq` is the base reward per increment at a total read off R's total.
    {pq : Gwei} (pqOk : getBaseRewardPerIncrement preset
      -- That total is a quarter of R's total when R's total is at least 18 increments.
      (if 18 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
          ((getTotalActiveBalance pulled).toOption.getD 0).toNat then
        (getTotalActiveBalance pulled).toOption.getD 0 / 4
      -- Otherwise it is a fifth of an increment.
      else preset.EFFECTIVE_BALANCE_INCREMENT / 5) = .ok pq)
    -- The key's position.
    (v : ℕ) :
    -- The key's penalty rate at `m` is at most the pin's leak rate at its effective balance there.
    Internal.passPenaltyRate config (⟨fork, m⟩ : ForkedBeaconState preset) v ≤
      (pinTerms config pulled anc fin).leakAt (effectiveAt (⟨fork, m⟩ : ForkedBeaconState preset) v)
        v := by
  obtain ⟨T, pulledOk⟩ := h.pulledTotal
  obtain ⟨shared⟩ := h.toFin
  have altair : .altair ≤ fork := h.altair
  have aligned : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∣
      effectiveAt (⟨fork, m⟩ : ForkedBeaconState preset) v :=
    Nat.dvd_of_mod_eq_zero
      (((shared.append toM).invariant h.genesis.invariant).effective_aligned
        h.aligned v)
  have bandTotal := (total_band_of_setting h toM (fun _ => Nat.le_refl _) inside totalOk pulledOk).1
  have band : 2 * T.toNat ≤ 3 * activeBalanceTotal m := by
    rw [← getTotalActiveBalance_toNat totalOk]
    exact bandTotal
  have fromFinEpoch := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toM.chainSteps)
  simp only at fromFinEpoch
  have scored : (if altair : .altair ≤ fork then
        (((m.inactivityScores altair).data[v]?).map (·.toNat)).getD 0 else 0) +
      config.INACTIVITY_SCORE_BIAS.toNat ≤
      (if altair : .altair ≤ fork then
        (((fin.inactivityScores altair).data[v]?).map (·.toNat)).getD 0 else 0) +
      ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat) *
        config.INACTIVITY_SCORE_BIAS.toNat := by
    simp only [altair, ↓reduceDIte]
    have depth : (getCurrentEpoch m).toNat - (getCurrentEpoch fin).toNat + 1 ≤
        (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat := by omega
    have times := Nat.mul_le_mul_right config.INACTIVITY_SCORE_BIAS.toNat depth
    cases read : (m.inactivityScores altair).data[v]? with
    | none =>
      simp only [Option.map_none, Option.getD_none, Nat.zero_add]
      refine le_trans ?_ (Nat.le_add_left _ _)
      rw [Nat.add_mul, Nat.one_mul] at times
      omega
    | some score =>
      have grown := DirectSafety.Apriori.Internal.runScore_le_start toM altair
        (if e : .pectra ≤ fork then .inl e else .inr (Nat.lt_of_not_le e)) altair (i := v) read
      simp only [Option.map_some, Option.getD_some]
      rw [Nat.add_mul, Nat.one_mul] at times
      simp only at grown
      rw [Nat.mul_comm (_ - _)] at times
      linarith only [grown, times]
  have key := Internal.passPenaltyRate_le_leak (config := config)
    (⟨fork, m⟩ : ForkedBeaconState preset) v T.toNat _ h.facts T.toNat_lt aligned band scored
  dsimp only at key
  refine Nat.le_trans key ?_
  simp only [pinTerms]
  have totalRead : (getTotalActiveBalance pulled).toOption.getD 0 = T := by
    rw [pulledOk]
    rfl
  rw [totalRead] at pqOk ⊢
  rw [pqOk]
  simp only [Except.toOption, Option.getD_some]
  have perIncrement := toNat_getBaseRewardPerIncrement pqOk
  rw [quarter_toNat] at perIncrement
  refine Nat.le_of_eq ?_
  rw [perIncrement]

/-- The reserve counts only validators in R's registry as pending keys.

Each is not yet eligible at R's epoch, and has no activation epoch. -/
theorem pendingRB_iff (config : Config) (pulled anc fin : BeaconState preset fork)
    (i : ℕ) : (pinTerms config pulled anc fin).pendingRB i = true ↔
      ∃ w, pulled.validators.data[i]? = some w ∧
        (getCurrentEpoch pulled).toNat < w.activationEligibilityEpoch.toNat ∧
        w.activationEpoch = FAR_FUTURE_EPOCH := by
  simp only [pinTerms]
  cases pulled.validators.data[i]? <;> simp

/-- The reserve counts only validators in R's registry as late keys.

Each has an eligibility epoch by R's epoch.

Its activation epoch is beyond the seed lookahead of the finalized epoch. -/
theorem lateB_iff (config : Config) (pulled anc fin : BeaconState preset fork) (i : ℕ) :
    (pinTerms config pulled anc fin).lateB i = true ↔ ∃ w, pulled.validators.data[i]? = some w ∧
      w.activationEligibilityEpoch.toNat ≤ (getCurrentEpoch pulled).toNat ∧
      anc.finalizedCheckpoint.epoch.toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
        w.activationEpoch.toNat := by
  simp only [pinTerms]
  cases pulled.validators.data[i]? <;> simp

/-- The reserve reads scheduled exits from validators in R's registry. -/
private theorem exitingB_iff
    -- The config, R, its ancestor, the finalized state and a key.
    (config : Config) (pulled anc fin : BeaconState preset fork)
    (i : ℕ) :
    -- The reserve counts the key as exiting exactly when its record `w` at R meets three facts.
    (pinTerms config pulled anc fin).exitingB i = true ↔
      ∃ w, pulled.validators.data[i]? = some w ∧
        -- The key is active in R's previous epoch or its current one.
        (isActiveAt pulled (getPreviousEpoch pulled) i = true ∨
          isActiveAt pulled (getCurrentEpoch pulled) i = true) ∧
        -- It is unslashed, or withdrawable at least a slashings vector after the finalized epoch.
        (w.slashed = false ∨ anc.finalizedCheckpoint.epoch.toNat +
          preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤ w.withdrawableEpoch.toNat) ∧
        -- Its exit epoch is at most one after R's epoch.
        w.exitEpoch.toNat ≤ (getCurrentEpoch pulled).toNat + 1 := by
  simp only [pinTerms]
  rcases Option.eq_none_or_eq_some (pulled.validators.data[i]?) with none | ⟨w, some⟩
  · simp [none]
  · simp [some]

/-- The reserve counts past exits from validators in R's registry.

The earliest exit it counts is one epoch plus the seed lookahead after the finalized epoch.

Each exit epoch is strictly before R's epoch. -/
private theorem exitedRB_iff (config : Config) (pulled anc fin : BeaconState preset fork)
    (i : ℕ) : (pinTerms config pulled anc fin).exitedRB i = true ↔
      ∃ w, pulled.validators.data[i]? = some w ∧
        anc.finalizedCheckpoint.epoch.toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
          w.exitEpoch.toNat ∧ w.exitEpoch.toNat + 1 ≤ (getCurrentEpoch pulled).toNat := by
  simp only [pinTerms]
  cases pulled.validators.data[i]? <;> simp

/-- The finalized epoch of R is at most its current epoch. -/
theorem finalized_le_current {g : ForkedBeaconState preset}
    {split fin pulled anc counted : BeaconState preset fork} {V : Finset ValidatorIndex}
    (h : Setting config checks g split fin pulled anc counted V) :
    pulled.finalizedCheckpoint.epoch ≤ getCurrentEpoch pulled := by
  obtain ⟨rf⟩ := h.toFin
  obtain ⟨rs⟩ := h.fromFin
  obtain ⟨rp⟩ := h.toPulled
  have valid := Run.invariant (Genesis.invariant h.genesis) ((rf.append rs).append rp)
  exact UInt64.le_trans valid.ordered.1 (UInt64.le_trans valid.ordered.2
    (UInt64.le_trans valid.settled (getPreviousEpoch_le pulled)))

/-- The epochs of the setting, as natural numbers, in the order of its runs. -/
theorem setting_epochs {g : ForkedBeaconState preset}
    -- The states of the two branches and the voter set.
    {split fin pulled anc counted : BeaconState preset fork} {V : Finset ValidatorIndex}
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V) :
    -- The finalized epoch of the ancestor is at most the split's epoch.
    anc.finalizedCheckpoint.epoch.toNat ≤ (getCurrentEpoch split).toNat ∧
      -- The split's epoch is at most R's.
      (getCurrentEpoch split).toNat ≤ (getCurrentEpoch pulled).toNat ∧
      -- C's epoch is at least R's.
      (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch counted).toNat ∧
      -- C's epoch is at most one past R's.
      (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1 ∧
      -- The epoch after R's is below the far future.
      (getCurrentEpoch pulled).toNat + 1 < FAR_FUTURE_EPOCH.toNat ∧
      -- The far future is `2^64 - 1`.
      FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 ∧
      -- Adding one to R's epoch does not overflow.
      (getCurrentEpoch pulled + 1).toNat = (getCurrentEpoch pulled).toNat + 1 ∧
      -- R's finalized epoch is at most its current epoch.
      pulled.finalizedCheckpoint.epoch.toNat ≤ (getCurrentEpoch pulled).toNat := by
  have below := getCurrentEpoch_succ_lt_farFuture h.twoSlots pulled
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  refine ⟨UInt64.le_iff_toNat_le.mp h.finalized, UInt64.le_iff_toNat_le.mp (Internal.Setting.called
    h),
    UInt64.le_iff_toNat_le.mp h.later, h.near, below, farNat, ?_,
    UInt64.le_iff_toNat_le.mp (Internal.finalized_le_current h)⟩
  have one : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_add, one]
  exact Nat.mod_eq_of_lt (by omega)

/-- A joined key in R's registry has no exit, or an exit after the split's lookahead. -/
private theorem joinedKeys_exit_late {g : ForkedBeaconState preset}
    -- The states of the two branches and the voter set.
    {split fin pulled anc counted : BeaconState preset fork} {V : Finset ValidatorIndex}
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The key and its records `w` at R and `u` at C.
    {v : ValidatorIndex}
    {w u : Validator}
    -- The key's record at R is `w`.
    (found : pulled.validators.data[v.toNat]? = some w)
    -- At R the key is active at an epoch exactly when `w` is.
    (rActive : ∀ e : Epoch, isActiveAt pulled e v.toNat = true ↔
      (w.activationEpoch.toNat ≤ e.toNat ∧ e.toNat < w.exitEpoch.toNat))
    -- At C the key is active at an epoch exactly when `u` is.
    (cActive : ∀ e : Epoch, isActiveAt counted e v.toNat = true ↔
      (u.activationEpoch.toNat ≤ e.toNat ∧ e.toNat < u.exitEpoch.toNat))
    -- The exit epoch of `u` is after C's epoch.
    (uExit : (getCurrentEpoch counted).toNat < u.exitEpoch.toNat)
    -- The record `w` is not active at R's epoch.
    (notActive : ¬ (w.activationEpoch.toNat ≤ (getCurrentEpoch pulled).toNat ∧
      (getCurrentEpoch pulled).toNat < w.exitEpoch.toNat)) :
    -- The exit epoch of `w` is the far future.
    w.exitEpoch = FAR_FUTURE_EPOCH ∨
      -- Or it is after the split's epoch plus the seed lookahead.
      (getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < w.exitEpoch.toNat := by
  by_cases far : w.exitEpoch = FAR_FUTURE_EPOCH
  · exact .inl far
  refine .inr ?_
  -- An exit at or before the split's epoch plus the seed lookahead is on the shared prefix.
  by_contra early
  obtain ⟨rf⟩ := h.toFin
  obtain ⟨rs⟩ := h.fromFin
  obtain ⟨rp⟩ := h.toPulled
  have gap := Run.exit_activation_gap ((rf.append rs).append rp) h.genesis
      (h.beforePq) v.toNat w found far
  have called := UInt64.le_iff_toNat_le.mp (Internal.Setting.called h)
  have later := UInt64.le_iff_toNat_le.mp h.later
  -- Both runs then agree on the key's activity up to that exit, so C would not count the key.
  have shareA := Internal.activity_shared h (e := w.activationEpoch) (by omega) v.toNat
  have shareX := Internal.activity_shared h (e := w.exitEpoch) (by omega) v.toNat
  have activeA : isActiveAt pulled w.activationEpoch v.toNat = true :=
    (rActive _).mpr ⟨Nat.le_refl _, by omega⟩
  have atA := (cActive _).mp (shareA.symm.trans activeA)
  have notX : ¬ isActiveAt counted w.exitEpoch v.toNat = true := by
    rw [← shareX]
    intro active
    have := (rActive _).mp active
    omega
  have ended := mt (cActive w.exitEpoch).mpr notX
  omega

/-- A key of the split's registry that R has withdrawable by the finalized epoch is not charged.

The charge would be on C's tail. -/
theorem no_charge_of_settled {g : ForkedBeaconState preset}
    {split fin pulled anc counted : BeaconState preset fork} {V : Finset ValidatorIndex}
    (h : Setting config checks g split fin pulled anc counted V)
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) {i : ℕ} {w : Validator}
    (inside : i < split.validators.data.size) (found : pulled.validators.data[i]? = some w)
    (settled : w.withdrawableEpoch.toNat ≤ anc.finalizedCheckpoint.epoch.toNat) :
    ∀ c ∈ tailC.departureCharges, c.index ≠ i := by
  obtain ⟨rf⟩ := h.toFin
  obtain ⟨rs⟩ := h.fromFin
  obtain ⟨rp⟩ := h.toPulled
  have valid := Run.invariant (Genesis.invariant h.genesis) ((rf.append rs).append rp)
  -- The key's exit is at most its withdrawable epoch.
  --
  -- So R's exit is assigned by the finalized epoch.
  have ordered := UInt64.le_iff_toNat_le.mp
    (valid.exitsOrdered w (Array.mem_of_getElem? found))
  have finSplit := UInt64.le_iff_toNat_le.mp h.finalized
  have below := getCurrentEpoch_succ_lt_farFuture h.twoSlots split
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have oldFound := Array.getElem?_eq_getElem inside
  -- An exit assigned after the split is at least the split's epoch plus one and the seed lookahead.
  --
  -- So the split already holds the exit, and a run never charges an exit twice.
  have assigned : split.validators.data[i].exitEpoch ≠ FAR_FUTURE_EPOCH := by
    intro unset
    have wAssigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
      intro far
      rw [far, farNat] at ordered
      omega
    obtain ⟨c, member, -, epoch⟩ := rp.departure_charge_of_assigned i _ w oldFound found unset
      wAssigned (.inl (h.beforePq))
    have late : (getCurrentEpoch split).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ c.epoch :=
      DirectSafety.Run.departureCharges_epoch_ge_start_of_indexable rp
        (.inl (h.beforePq))
        (Run.steps_indexable rp h.pulledIndexable) c member
    omega
  intro c member
  exact tailC.departure_charge_ne_of_assigned i _ oldFound assigned c member

/-- A deep key of R's registry that activates after R's next epoch is late or pending.

It is deep when the seed lookahead past the finalized epoch is before R's next epoch.

Without an activation epoch it is pending, if it is not yet eligible, and otherwise late.

With one, its eligibility is by the finalized epoch, which the seed lookahead precedes. -/
theorem late_or_pending (h : Setting config checks g split fin pulled anc counted V)
    {i : ℕ} {w : Validator} (found : pulled.validators.data[i]? = some w)
    (deep : anc.finalizedCheckpoint.epoch.toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
      (getCurrentEpoch pulled).toNat + 1)
    (after : (getCurrentEpoch pulled).toNat + 1 < w.activationEpoch.toNat) :
    (pinTerms config pulled anc fin).lateB i = true ∨
      (pinTerms config pulled anc fin).pendingRB i = true := by
  obtain ⟨rf⟩ := h.toFin
  obtain ⟨rs⟩ := h.fromFin
  obtain ⟨rp⟩ := h.toPulled
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have below := getCurrentEpoch_succ_lt_farFuture h.twoSlots pulled
  by_cases far : w.activationEpoch = FAR_FUTURE_EPOCH
  · by_cases elig : (getCurrentEpoch pulled).toNat < w.activationEligibilityEpoch.toNat
    · exact .inr ((Internal.pendingRB_iff config pulled anc fin i).mpr ⟨w, found, elig, far⟩)
    · refine .inl ((Internal.lateB_iff config pulled anc fin i).mpr ⟨w, found, by omega, ?_⟩)
      rw [far, farNat]
      omega
  · have eligible := Run.eligibility_le_finalized ((rf.append rs).append rp) h.genesis i w found far
    have eligNat : w.activationEligibilityEpoch.toNat ≤ pulled.finalizedCheckpoint.epoch.toNat :=
      UInt64.le_iff_toNat_le.mp eligible
    have finCur := UInt64.le_iff_toNat_le.mp (Internal.finalized_le_current h)
    exact .inl ((Internal.lateB_iff config pulled anc fin i).mpr ⟨w, found, by omega, by omega⟩)

/-- A key counted in C and inactive at R, read at R's record, is in one of five classes. -/
theorem joinedKeys_class {g : ForkedBeaconState preset}
    -- The states of the two branches and the voter set.
    {split fin pulled anc counted : BeaconState preset fork} {V : Finset ValidatorIndex}
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V) {v : ValidatorIndex}
    -- The key `v` is active and counted at C but not active at R.
    (member : v ∈ joinedKeys pulled counted) {w : Validator}
    -- The key's record at R is `w`.
    (found : pulled.validators.data[v.toNat]? = some w) :
    -- The key joins at R's next epoch: inactive at R's epoch, active at the next.
    (isActiveAt pulled (getCurrentEpoch pulled) v.toNat = false ∧
        isActiveAt pulled (getCurrentEpoch pulled + 1) v.toNat = true) ∨
      -- Or it activates late.
      (pinTerms config pulled anc fin).lateB v.toNat = true ∨
      -- Or it has exited at R.
      (pinTerms config pulled anc fin).exitedRB v.toNat = true ∨
      -- Or it is exiting at R.
      (pinTerms config pulled anc fin).exitingB v.toNat = true ∨
      -- Or it is not yet eligible at R.
      (pinTerms config pulled anc fin).pendingRB v.toNat = true := by
  classical
  obtain ⟨memberAC, memberQ, notAR⟩ := Finset.mem_filter.mp member
  obtain ⟨rf⟩ := h.toFin
  obtain ⟨rs⟩ := h.fromFin
  obtain ⟨rp⟩ := h.toPulled
  obtain ⟨rc⟩ := h.toCounted
  have chain := (rf.append rs).append rp
  -- Epochs, as natural numbers.
  obtain ⟨finSplit, -, later, near, below, farNat, succNat, -⟩ := Internal.setting_epochs
    h
  -- The records of the key at R and at C, and the activity they give.
  obtain ⟨u, foundU, activeU⟩ := Internal.active_of_activeVoters h.countedIndexable memberAC
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeU
  have uAct := UInt64.le_iff_toNat_le.mp activeU.1
  have uExit := UInt64.lt_iff_toNat_lt.mp activeU.2
  have uUnslashed : u.slashed = false := by
    have := (Finset.mem_filter.mp memberQ).2
    simpa [foundU] using this
  have rActive : ∀ e : Epoch, isActiveAt pulled e v.toNat = true ↔
      (w.activationEpoch.toNat ≤ e.toNat ∧ e.toNat < w.exitEpoch.toNat) := by
    intro e
    simp [isActiveAt, found, isActiveValidator, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  have cActive : ∀ e : Epoch, isActiveAt counted e v.toNat = true ↔
      (u.activationEpoch.toNat ≤ e.toNat ∧ e.toNat < u.exitEpoch.toNat) := by
    intro e
    simp [isActiveAt, foundU, isActiveValidator, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  have notActive : ¬ (w.activationEpoch.toNat ≤ (getCurrentEpoch pulled).toNat ∧
      (getCurrentEpoch pulled).toNat < w.exitEpoch.toNat) := by
    intro both
    apply notAR
    simpa [pulledActiveVoters, activeVoters] using
      mem_getActiveValidatorIndices_of_isActiveAt ((rActive _).mpr both)
  -- The key joins at R's next epoch.
  have joins : w.activationEpoch.toNat = (getCurrentEpoch pulled).toNat + 1 →
      (w.exitEpoch = FAR_FUTURE_EPOCH ∨
        w.activationEpoch.toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ w.exitEpoch.toNat) →
      isActiveAt pulled (getCurrentEpoch pulled) v.toNat = false ∧
        isActiveAt pulled (getCurrentEpoch pulled + 1) v.toNat = true := by
    intro first gap
    refine ⟨Bool.eq_false_iff.mpr fun active => ?_, (rActive _).mpr ⟨by omega, ?_⟩⟩
    · have := (rActive _).mp active
      omega
    · rcases gap with far | gap
      · rw [succNat, far, farNat]
        omega
      · rw [succNat]
        omega
  by_cases hA : (getCurrentEpoch pulled).toNat < w.activationEpoch.toNat
  · -- Not activated at R's epoch.
    by_cases window : (getCurrentEpoch counted).toNat ≤
        (getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
    · -- The key's activity at C's epoch is shared, so R activates it by then.
      have shared := Internal.activity_shared h (e := getCurrentEpoch counted) window v.toNat
      have activeAtC : isActiveAt counted (getCurrentEpoch counted) v.toNat = true :=
        (cActive _).mpr ⟨uAct, uExit⟩
      have atR := (rActive _).mp (shared.trans activeAtC)
      left
      refine joins (by omega) ?_
      by_cases far : w.exitEpoch = FAR_FUTURE_EPOCH
      · exact .inl far
      · exact .inr (Run.exit_activation_gap chain h.genesis
          (h.beforePq) v.toNat w found far)
    · -- Beyond the shared window, the finalized epoch is before R's epoch.
      by_cases first : w.activationEpoch.toNat = (getCurrentEpoch pulled).toNat + 1
      · left
        refine joins first ?_
        by_cases farExit : w.exitEpoch = FAR_FUTURE_EPOCH
        · exact .inl farExit
        · exact .inr (Run.exit_activation_gap chain h.genesis
            (h.beforePq) v.toNat w found farExit)
      · rcases Internal.late_or_pending h found (by omega) (by omega) with late | pending
        · exact .inr (.inl late)
        · exact .inr (.inr (.inr (.inr pending)))
  · -- Exited at R's epoch or before.
    have exited : w.exitEpoch.toNat ≤ (getCurrentEpoch pulled).toNat := by omega
    have exitNear : w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
      intro far
      rw [far, farNat] at exited
      omega
    have gap := Run.exit_activation_gap chain h.genesis
        (h.beforePq) v.toNat w found exitNear
    have afterFin : anc.finalizedCheckpoint.epoch.toNat + 1 +
        preset.MAX_SEED_LOOKAHEAD.toNat ≤ w.exitEpoch.toNat := by
      rcases joinedKeys_exit_late h found rActive cActive uExit notActive with far | late
      · exact absurd far exitNear
      · omega
    by_cases settled : w.exitEpoch.toNat + 1 ≤ (getCurrentEpoch pulled).toNat
    · exact .inr (.inr (.inl ((exitedRB_iff config pulled anc fin v.toNat).mpr
        ⟨w, found, afterFin, settled⟩)))
    · -- The exit is at R's epoch.
      refine .inr (.inr (.inr (.inl ((exitingB_iff config pulled anc fin v.toNat).mpr
        ⟨w, found, .inl ((rActive _).mpr ⟨?_, ?_⟩), ?_, by omega⟩))))
      · rw [getPreviousEpoch_toNat]
        omega
      · rw [getPreviousEpoch_toNat]
        omega
      · by_cases unslashed : w.slashed = false
        · exact .inl unslashed
        · right
          have slashed : w.slashed = true := by simpa using unslashed
          have delayed := Internal.slashed_waits (rf.append rs) h.genesis
            ((rf.append rs).not_legacyKeyCollision_of_lt_pq (h.beforePq))
            rp rc h.caps
            (Internal.Setting.delay h)
            found slashed (by simp [foundU, uUnslashed])
          omega

/-- The reserve charges the rise of keys that join at R's next epoch. -/
theorem joinRise_eq (config : Config) (pulled anc fin : BeaconState preset fork) :
    (pinTerms config pulled anc fin).joinRise =
      ∑ i ∈ (pinTerms config pulled anc fin).positions with
        (isActiveAt pulled (getCurrentEpoch pulled) i = false ∧
          isActiveAt pulled (getCurrentEpoch pulled + 1) i = true),
            (pinTerms config pulled anc fin).rise i := rfl

/-- The window is tight when its depth is at most one more than the seed lookahead. -/
theorem tight_iff (config : Config) (pulled anc fin : BeaconState preset fork) :
    (pinTerms config pulled anc fin).tight = true ↔
      (getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat ≤
        1 + preset.MAX_SEED_LOOKAHEAD.toNat := by
  simp only [pinTerms, decide_eq_true_eq]

/-- Outside the tight window, the pending-key charge includes the pending keys' stake and rise. -/
theorem pendingR_eq
    -- The config, R, its ancestor and the finalized state.
    (config : Config) (pulled anc fin : BeaconState preset fork) :
    -- The pending-key charge is zero inside the tight window.
    (pinTerms config pulled anc fin).pendingR =
      if (pinTerms config pulled anc fin).tight = true then 0 else
        -- Outside it, the charge sums over the pending keys of R's registry.
        ∑ i ∈ (pinTerms config pulled anc fin).positions with
          (pinTerms config pulled anc fin).pendingRB i = true,
          -- Each adds its stake and rise.
          (balanceAt pulled i + (pinTerms config pulled anc fin).rise i +
            -- It adds three rewards, rounded up, on what the finalized balance exceeds them by.
            3 * ((balanceAt fin i - balanceAt pulled i - (pinTerms config pulled anc fin).rise i +
              ((parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat - 1)) /
              (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat)) := rfl

/-- The scheduled-exit charge covers what it reads for the keys marked as exiting.

Before Electra it reads each at the larger of its effective balance and its cap. -/
private theorem sum_le_exiting (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) (S : Finset ValidatorIndex)
    (member : ∀ v ∈ S, (pinTerms config state ancestor finalizedState).exitingB v.toNat = true) :
    ∑ v ∈ S, exitingBalance state v ≤ (pinTerms config state ancestor finalizedState).exiting := by
  have inside : ∀ v ∈ S, v.toNat ∈ (pinTerms config state ancestor finalizedState).positions.filter
      fun i => (pinTerms config state ancestor finalizedState).exitingB i = true := fun v hv => by
    have mark := of_decide_eq_true (member v hv)
    obtain ⟨w, found⟩ := Internal.validator_of_flag (state := state) (Or.inr mark.2.2)
    exact Internal.mem_positions_filter config state ancestor finalizedState found (member v hv)
  unfold exitingBalance pulledBalance
  dsimp only [pinTerms] at inside ⊢
  by_cases electra : .pectra ≤ fork
  · simp only [electra, ↓reduceIte]
    exact voters_sum_le (fun i => balanceAt state i) inside
  · simp only [electra, ↓reduceIte]
    exact voters_sum_le (fun i => max (balanceAt state i) (PinTerms.capAt ⟨fork, state⟩ i)) inside

/-- The exit budget adds two bands for each scheduled exit and each key the queues can exit. -/
private theorem exitingBands_eq (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    (pinTerms config state ancestor finalizedState).exitingBands =
      2 * ((((pinTerms config state ancestor finalizedState).positions.filter fun i =>
        (pinTerms config state ancestor finalizedState).exitingB i = true).card +
        (pinTerms config state ancestor finalizedState).queueKeys)) * preset.upwardBand := by
  dsimp only [pinTerms]
  simp only [decide_eq_true_eq]

/-- The number of marked registry positions bounds any set of keys marked as exiting. -/
theorem card_exitingB_le (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) (S : Finset ValidatorIndex)
    (member : ∀ v ∈ S, (pinTerms config state ancestor finalizedState).exitingB v.toNat = true) :
    S.card ≤ ((pinTerms config state ancestor finalizedState).positions.filter fun i =>
      (pinTerms config state ancestor finalizedState).exitingB i = true).card := by
  refine Finset.card_le_card_of_injOn (fun v : ValidatorIndex => v.toNat) (fun v hv => ?_)
    (fun a _ b _ same => UInt64.toNat_inj.mp same)
  have mark := of_decide_eq_true (member v hv)
  obtain ⟨w, found⟩ := Internal.validator_of_flag (state := state) (Or.inr mark.2.2)
  exact Internal.mem_positions_filter config state ancestor finalizedState found
    (p := fun i => (pinTerms config state ancestor finalizedState).exitingB i = true) (member v hv)

/-- The exit rounding budget covers two more bands for each credited previous-only key. -/
theorem two_bands_le_exitingBands
    -- The config, the states and the voter set.
    (config : Config)
    (pulled anc fin counted : BeaconState preset fork) (V : Finset ValidatorIndex)
    -- C's tail from `x`, and a horizon `highC`.
    {x : ForkedBeaconState preset} (tailC : Run config checks x ⟨fork, counted⟩) (highC : ℕ)
    -- A credited previous-only key that R does not mark as exiting has a departure charge.
    (charged : ∀ v ∈ previousOnlyKeys counted V, (pinTerms config pulled anc fin).exitingB v.toNat =
      false →
      0 < Internal.bandC tailC highC v.toNat → ∃ c ∈ tailC.departureCharges, c.index = v.toNat)
    -- The number of previous-only keys with a departure charge is at most the queues' exit keys.
    (count : ((previousOnlyKeys counted V).filter fun v => ∃ c ∈ tailC.departureCharges,
      c.index = v.toNat).card ≤ (pinTerms config pulled anc fin).queueKeys) :
    -- Twice the bands of the previous-only keys fit in the exit rounding budget.
    2 * (∑ v ∈ previousOnlyKeys counted V, Internal.bandC tailC highC v.toNat) ≤
      (pinTerms config pulled anc fin).exitingBands := by
  have bounded (v : ℕ) : Internal.bandC tailC highC v ≤ preset.upwardBand := by
    unfold Internal.bandC
    split <;> omega
  rw [exitingBands_eq]
  set A := (previousOnlyKeys counted V).filter fun v => (pinTerms config pulled anc fin).exitingB
      v.toNat
    = true
  set B := (previousOnlyKeys counted V).filter fun v => (pinTerms config pulled anc fin).exitingB
      v.toNat
    = false
  have parts : ∑ v ∈ previousOnlyKeys counted V, Internal.bandC tailC highC v.toNat =
      ∑ v ∈ A, Internal.bandC tailC highC v.toNat + ∑ v ∈ B, Internal.bandC tailC highC v.toNat :=
        by
    rw [← Finset.sum_filter_add_sum_filter_not (previousOnlyKeys counted V)
      (fun v => (pinTerms config pulled anc fin).exitingB v.toNat = true)]
    simp [A, B]
  have first : ∑ v ∈ A, Internal.bandC tailC highC v.toNat ≤ A.card * preset.upwardBand := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v _ => bounded _
  have second : ∑ v ∈ B, Internal.bandC tailC highC v.toNat ≤
      (B.filter fun v => ∃ c ∈ tailC.departureCharges, c.index = v.toNat).card *
        preset.upwardBand := by
    have pointwise : ∀ v ∈ B, Internal.bandC tailC highC v.toNat ≤
        (if ∃ c ∈ tailC.departureCharges, c.index = v.toNat then preset.upwardBand else 0) := by
      intro v hv
      by_cases hc : ∃ c ∈ tailC.departureCharges, c.index = v.toNat
      · simp only [hc, ↓reduceIte]
        exact bounded _
      · simp only [hc, ↓reduceIte]
        have notBand : ¬ 0 < Internal.bandC tailC highC v.toNat := fun pos =>
          hc (charged v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2 pos)
        omega
    calc ∑ v ∈ B, Internal.bandC tailC highC v.toNat
        ≤ ∑ v ∈ B, (if ∃ c ∈ tailC.departureCharges, c.index = v.toNat
          then preset.upwardBand else 0) := Finset.sum_le_sum pointwise
      _ = (B.filter fun v => ∃ c ∈ tailC.departureCharges, c.index = v.toNat).card *
          preset.upwardBand := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have inA := Internal.card_exitingB_le config pulled anc fin A fun v hv => (Finset.mem_filter.mp
    hv).2
  have times := Nat.mul_le_mul_right preset.upwardBand inA
  have countB : (B.filter fun v => ∃ c ∈ tailC.departureCharges, c.index = v.toNat).card ≤
      (pinTerms config pulled anc fin).queueKeys :=
    (Finset.card_le_card fun v hv => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1, (Finset.mem_filter.mp hv).2⟩).trans
        count
  have timesB := Nat.mul_le_mul_right preset.upwardBand countB
  rw [parts]
  linarith only [first, second, times, timesB]

/-- A key whose exit C assigned by C's epoch and that R does not read as exiting has a charge. -/
theorem exit_charged
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's tail runs from the split to C.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) {v : ValidatorIndex}
    -- The key's record at C is `u`.
    {u : Validator} (foundU : counted.validators.data[v.toNat]? = some u)
    -- The record `u` has an exit epoch.
    (assignedC : u.exitEpoch ≠ FAR_FUTURE_EPOCH)
    -- That exit epoch is at most C's epoch.
    (exited : u.exitEpoch.toNat ≤ (getCurrentEpoch counted).toNat)
    -- The record `u` is not slashed.
    (unslashedC : u.slashed = false)
    -- If R's record has the exit of C's, the key is active at R's epoch or the one before it.
    (atR : ∀ w, pulled.validators.data[v.toNat]? = some w → w.exitEpoch = u.exitEpoch →
      isActiveAt pulled (getPreviousEpoch pulled) v.toNat = true ∨
        isActiveAt pulled (getCurrentEpoch pulled) v.toNat = true)
    -- R does not mark the key as exiting.
    (flag : (pinTerms config pulled anc fin).exitingB v.toNat = false) :
    -- C's tail holds a departure charge for the key.
    ∃ c ∈ tailC.departureCharges, c.index = v.toNat := by
  obtain ⟨toPulled⟩ := h.toPulled
  obtain ⟨shared⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  -- The charge is on C's run, if the exit is not inherited from the split.
  by_cases inherited : ∃ old, split.validators.data[v.toNat]? = some old ∧
      old.exitEpoch ≠ FAR_FUTURE_EPOCH
  · exfalso
    obtain ⟨old, oldFound, oldAssigned⟩ := inherited
    obtain ⟨uC, foundUC, keptC⟩ :=
      (tailC.registryLifecycle (.inl (h.beforePq))).validators v.toNat old oldFound
    have sameU : uC = u := Option.some.inj (foundUC.symm.trans foundU)
    rw [sameU] at keptC
    obtain ⟨w, foundW, keptP⟩ :=
      (toPulled.registryLifecycle (.inl (h.beforePq))).validators
        v.toNat old oldFound
    have exitU : u.exitEpoch = old.exitEpoch := keptC.exitEpoch oldAssigned
    have exitW : w.exitEpoch = old.exitEpoch := keptP.exitEpoch oldAssigned
    have exitWU : w.exitEpoch = u.exitEpoch := exitW.trans exitU.symm
    have exitWNat : w.exitEpoch.toNat ≤ (getCurrentEpoch counted).toNat := by
      rw [exitWU]
      exact exited
    have nearNat := h.near
    have activeR := atR w foundW exitWU
    have notSlashed : w.slashed = false ∨ anc.finalizedCheckpoint.epoch.toNat +
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤ w.withdrawableEpoch.toNat := by
      cases slashed : w.slashed
      · exact .inl rfl
      · have delayed := Internal.slashed_waits (shared.append fromFin) h.genesis
          ((shared.append fromFin).not_legacyKeyCollision_of_lt_pq (h.beforePq))
          toPulled tailC
          h.caps (Internal.Setting.delay h) foundW slashed (by simp [foundU, unslashedC])
        have := UInt64.le_iff_toNat_le.mp h.finalized
        exact .inr (Nat.le_trans (Nat.add_le_add_right this _) delayed)
    have marked : (pinTerms config pulled anc fin).exitingB v.toNat = true := by
      simp only [pinTerms, decide_eq_true_eq]
      refine ⟨?_, ?_, ?_⟩
      · rcases activeR with active | active <;> simp [active]
      · simpa [foundW] using notSlashed
      · simpa [foundW] using
          (show w.exitEpoch.toNat ≤ (getCurrentEpoch pulled).toNat + 1 by omega)
    rw [flag] at marked
    exact Bool.false_ne_true marked
  · obtain ⟨c, member, index, -⟩ := Internal.Run.charge_of_exit tailC
      h.beforePq v.toNat
      (fun w hw => by
        by_contra far
        exact inherited ⟨w, hw, far⟩) u foundU assignedC
    exact ⟨c, member, index⟩

/-- A previous-only key is unslashed in C's state. -/
theorem previousOnlyKeys_unslashed {v : ValidatorIndex} (member : v ∈ previousOnlyKeys counted V) :
    ∀ w, counted.validators.data[v.toNat]? = some w → w.slashed = false := by
  intro w found
  have inK5 := Finset.mem_filter.mp member
  simp only [countedQuorum, quorumVoters, Finset.mem_filter, List.mem_toFinset,
    List.mem_append] at inK5
  obtain ⟨⟨-, flag⟩, -, -⟩ := inK5
  simpa [slashedFlagAt, found] using flag

/-- A previous-only key is a validator of C's registry active before C's epoch and not now.

It is unslashed. -/
theorem previousOnlyKeys_previous_only (h : Setting config checks g split fin pulled anc counted V)
    {v : ValidatorIndex} (member : v ∈ previousOnlyKeys counted V) :
    ∃ u, counted.validators.data[v.toNat]? = some u ∧
      isActiveValidator u (getPreviousEpoch counted) = true ∧
      isActiveValidator u (getCurrentEpoch counted) = false := by
  have within := h.countedIndexable
  have inK5 := Finset.mem_filter.mp member
  simp only [countedQuorum, quorumVoters, Finset.mem_filter, List.mem_toFinset,
    List.mem_append] at inK5
  obtain ⟨⟨listed, -⟩, notActive, -⟩ := inK5
  have notCurrent : v ∉ getActiveValidatorIndices counted (getCurrentEpoch counted) := fun now =>
    notActive (by simpa [countedActiveVoters, activeVoters] using now)
  rcases listed with now | before
  · exact absurd now notCurrent
  obtain ⟨u, foundU, activeBefore⟩ := (mem_getActiveValidatorIndices_of_indexable within).mp before
  refine ⟨u, foundU, activeBefore, ?_⟩
  cases now : isActiveValidator u (getCurrentEpoch counted)
  · rfl
  · exact absurd ((mem_getActiveValidatorIndices_of_indexable within).mpr ⟨u, foundU, now⟩)
      notCurrent

/-- A previous-only key that R does not read as exiting has a departure charge on C's run.
-/
theorem previousOnlyKeys_charged (h : Setting config checks g split fin pulled anc counted V)
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) {v : ValidatorIndex}
    (member : v ∈ previousOnlyKeys counted V) (flag : (pinTerms config pulled anc fin).exitingB
        v.toNat =
      false) :
    ∃ c ∈ tailC.departureCharges, c.index = v.toNat := by
  obtain ⟨toPulled⟩ := h.toPulled
  obtain ⟨shared⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  obtain ⟨u, foundU, activeBefore, notNow⟩ := previousOnlyKeys_previous_only h member
  have unslashedC := previousOnlyKeys_unslashed member u foundU
  have exitC := (previous_only_iff_exit counted u).mp ⟨activeBefore, notNow⟩
  have notFar := getCurrentEpoch_ne_farFuture h.twoSlots counted
  have assignedC : u.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far =>
    notFar (UInt64.toNat_inj.mp (by rw [← exitC.2, far]))
  refine Internal.exit_charged h tailC foundU assignedC (Nat.le_of_eq exitC.2) unslashedC
    (fun w foundW sameExit => ?_) flag
  have gap := ((shared.append fromFin).append toPulled).exit_activation_gap h.genesis
      (h.beforePq) v.toNat w
    foundW (sameExit ▸ assignedC)
  have exitW : w.exitEpoch.toNat = (getCurrentEpoch counted).toNat := by
    rw [sameExit]
    exact exitC.2
  have actLt : w.activationEpoch.toNat < (getCurrentEpoch counted).toNat := by omega
  have laterNat := UInt64.le_iff_toNat_le.mp h.later
  have nearNat := h.near
  have previous := getPreviousEpoch_toNat pulled
  have activeAt (e : Epoch) (low : w.activationEpoch.toNat ≤ e.toNat)
      (high : e.toNat < w.exitEpoch.toNat) : isActiveAt pulled e v.toNat = true :=
    isActiveAt_eq_true_iff.mpr ⟨w, foundW, by
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
        UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
      exact ⟨low, high⟩⟩
  rcases Nat.lt_or_ge (getCurrentEpoch pulled).toNat (getCurrentEpoch counted).toNat with
    before | same
  · exact .inr (activeAt _ (by omega) (by omega))
  · exact .inl (activeAt _ (by omega) (by omega))

/-- A previous-only key without a departure charge on C's run is one whose exit R reads. -/
theorem previousOnlyKeys_exiting_of_not_charged
    (h : Setting config checks g split fin pulled anc counted V)
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) {v : ValidatorIndex}
    (member : v ∈ previousOnlyKeys counted V) (none : ¬ ∃ c ∈ tailC.departureCharges, c.index =
        v.toNat)
      :
    (pinTerms config pulled anc fin).exitingB v.toNat = true := by
  by_contra flag
  exact none (previousOnlyKeys_charged h tailC member (by simpa using flag))

/-- The scheduled-exit budget covers the stake of keys whose exits R can see. -/
theorem budget_exiting
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- C's tail runs from the split to C.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) :
    -- The stake at R of the keys of `V` inactive at C that R marks as exiting.
    (∑ v ∈ (countedInactiveVoters counted V) with
        (pinTerms config pulled anc fin).exitingB v.toNat = true,
      pulledBalance pulled v) +
      -- The previous-only keys with no charge on C's run, at least at their cap before Electra.
      (∑ v ∈ (previousOnlyKeys counted V) with ¬ ∃ c ∈ tailC.departureCharges, c.index = v.toNat,
        exitingBalance pulled v) +
      -- The stake at R of the joined keys that R marks as exiting.
      (∑ v ∈ (joinedKeys pulled counted) with
          (pinTerms config pulled anc fin).exitingB v.toNat = true,
        -- The three sums are at most the scheduled-exit budget.
        pulledBalance pulled v) ≤ (pinTerms config pulled anc fin).exiting := by
  refine le_trans (Nat.add_le_add (Nat.add_le_add_right (Finset.sum_le_sum fun v _ =>
    pulledBalance_le_exitingBalance pulled v) _) (Finset.sum_le_sum fun v _ =>
      pulledBalance_le_exitingBalance pulled v)) ?_
  have apartVK5 : Disjoint (countedInactiveVoters counted V) (previousOnlyKeys counted V) := by
    rw [Finset.disjoint_left]
    intro v inV inK5
    simp only [countedInactiveVoters, previousOnlyKeys, Finset.mem_filter] at inV inK5
    exact inK5.2.2 inV.1
  have apartVK6 : Disjoint (countedInactiveVoters counted V) (joinedKeys pulled counted) := by
    rw [Finset.disjoint_left]
    intro v inV inK6
    simp only [countedInactiveVoters, joinedKeys, Finset.mem_filter] at inV inK6
    exact inV.2 inK6.1
  have apartK5K6 : Disjoint (previousOnlyKeys counted V) (joinedKeys pulled counted) := by
    rw [Finset.disjoint_left]
    intro v inK5 inK6
    simp only [previousOnlyKeys, joinedKeys, Finset.mem_filter] at inK5 inK6
    exact inK5.2.1 inK6.1
  rw [← Finset.sum_union (Finset.disjoint_filter_filter apartVK5),
    ← Finset.sum_union (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter_filter apartVK6, Finset.disjoint_filter_filter apartK5K6⟩)]
  exact sum_le_exiting config pulled anc fin _ fun v member => by
    rcases Finset.mem_union.mp member with member | member
    · rcases Finset.mem_union.mp member with member | member
      · exact (Finset.mem_filter.mp member).2
      · exact previousOnlyKeys_exiting_of_not_charged h tailC
          (Finset.mem_filter.mp member).1
          (Finset.mem_filter.mp member).2
    · exact (Finset.mem_filter.mp member).2

/-- Outside the tight window, late activations charge triple the effective balance plus the rise. -/
theorem late_eq
    -- The config, R, its ancestor and the finalized state.
    (config : Config) (pulled anc fin : BeaconState preset fork) :
    -- The late-activation charge is zero inside the tight window.
    (pinTerms config pulled anc fin).late =
      if (pinTerms config pulled anc fin).tight = true then 0 else
        -- Outside it, the charge sums over the late keys of R's registry.
        ∑ i ∈ (pinTerms config pulled anc fin).positions with
          (pinTerms config pulled anc fin).lateB i = true,
            -- Each adds three times its effective balance, and its rise.
            (3 * balanceAt pulled i + (pinTerms config pulled anc fin).rise i +
              -- It adds three rewards, rounded up, on what the finalized balance exceeds them by.
              3 * ((balanceAt fin i - balanceAt pulled i - (pinTerms config pulled anc fin).rise i +
                ((parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat - 1)) /
                (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat)) := rfl

/-- From Electra, before Gloas, the queue budget is the window's churn and its two carries. -/
private theorem queueWindow_unfold
    -- The fork is before Gloas.
    (early : fork < .glamsterdam)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The config, the state, its ancestor and the finalized state.
    (config : Config) (state ancestor finalizedState : BeaconState preset fork) :
    -- The queue budget is the depth times the exit and consolidation churns at the wide total.
    (pinTerms config state ancestor finalizedState).queueWindow =
      (pinTerms config state ancestor finalizedState).depth *
        (Apriori.activationExitChurn preset config (PinTerms.wide state) +
          Apriori.consolidationChurn preset config (PinTerms.wide state)) +
        -- The exit carry is the larger of the Electra cap and the activation and exit churn limit.
        max preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
          config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat +
        -- The consolidation carry is the larger of the finalized state's and one epoch's churn.
        max (if electra : .pectra ≤ fork then
          (finalizedState.consolidationBalanceToConsume electra).toNat else 0)
          (Apriori.consolidationChurn preset config (PinTerms.wide state)) := by
  have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
  unfold pinTerms
  simp only [notGloas, electra, ↓reduceIte]

/-- From Gloas, the queue budget is the window's Gloas churn and the two carries. -/
private theorem queueWindow_unfold_gloas
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The config, the state, its ancestor and the finalized state.
    (config : Config) (state ancestor finalizedState : BeaconState preset fork) :
    -- The budget is the depth times the Gloas exit and consolidation churns at the wide total.
    (pinTerms config state ancestor finalizedState).queueWindow =
      (pinTerms config state ancestor finalizedState).depth *
        (PinTerms.exitChurnGloas preset config (PinTerms.wide state) +
          DirectSafety.Apriori.gloasConsolidationChurn preset config (PinTerms.wide state)) +
        -- The exit carry is the larger of the finalized state's carry and one epoch's churn.
        max (finalizedState.exitBalanceToConsume electra).toNat
          (PinTerms.exitChurnGloas preset config (PinTerms.wide state)) +
        -- The consolidation carry is the larger of the finalized state's and one epoch's churn.
        max (finalizedState.consolidationBalanceToConsume electra).toNat
          (DirectSafety.Apriori.gloasConsolidationChurn preset config (PinTerms.wide state)) := by
  unfold pinTerms
  simp only [gloas, electra, ↓reduceIte, ↓reduceDIte]

/-- From Gloas, the consolidation churn of a state is at most the pin's.

The state's total is at most `wide`. -/
private theorem gloasConsRate_le {fork' : Fork} {s : BeaconState preset fork'}
    (gloas : .glamsterdam ≤ fork') {rate : Gwei} (wide : ℕ)
    (band : ∀ t : Gwei, getTotalActiveBalance s = .ok t → t.toNat ≤ wide)
    (computed : getConsolidationChurnLimit config s = .ok rate) :
    rate.toNat ≤ DirectSafety.Apriori.gloasConsolidationChurn preset config wide := by
  obtain ⟨total, read⟩ := DirectSafety.consolidationChurnLimit_total_any_fork computed
  rw [DirectSafety.Apriori.consolidationChurnLimit_eq_gloasConsolidationChurn gloas read computed]
  exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.div_le_div_right (band total read)))

/-- Before Electra, the queue budget is the window's count churn of exits, each at the cap. -/
private theorem queueWindow_unfold_pre
    -- The fork is before Electra.
    (before : fork < .pectra)
    -- The config, the state, its ancestor and the finalized state.
    (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    -- The queue budget is the depth times a count churn of exits.
    (pinTerms config state ancestor finalizedState).queueWindow =
      (pinTerms config state ancestor finalizedState).depth *
        -- The count churn, at least 1, is read on the bound of the active count over the window.
        (max 1 (cohortCap config (Apriori.activeCountPath config
          (activeCount finalizedState +
            Apriori.scheduledActivationCount ⟨fork, finalizedState⟩)
          ((getCurrentEpoch state).toNat + 2 - (getCurrentEpoch finalizedState).toNat))) *
          -- Each exit counts at the largest effective balance before Electra.
          preset.MAX_EFFECTIVE_BALANCE.toNat) := by
  have notGloas : ¬ .glamsterdam ≤ fork := fun later => absurd (Nat.lt_of_lt_of_le before
    (le_trans (by decide) later)) (Nat.lt_irrefl _)
  have notElectra : ¬ .pectra ≤ fork := Nat.not_le_of_lt before
  unfold pinTerms
  simp only [notGloas, notElectra, ↓reduceIte, ↓reduceDIte, Nat.add_zero, max_self]

/-- A state with a total of at most `wide` has an exit churn limit of at most the pin's. -/
private theorem exitRate_le {fork' : Fork} {s : BeaconState preset fork'}
    (early : fork' < .glamsterdam) {rate : Gwei} (wide : ℕ)
    (band : ∀ t : Gwei, getTotalActiveBalance s = .ok t → t.toNat ≤ wide)
    (computed : exitChurnLimitAtFork config s = .ok rate) :
    rate.toNat ≤ Apriori.activationExitChurn preset config wide := by
  obtain ⟨total, read⟩ := DirectSafety.exitChurnLimitAtFork_total_any_fork computed
  exact (Apriori.Internal.exit_rate_le_churn early read computed).trans
    (Apriori.Internal.exit_churn_mono (band total read))

/-- A state with a total of at most `wide` has a consolidation churn limit of at most the pin's.

The pin reads it at `wide`. -/
private theorem consRate_le {fork' : Fork} {s : BeaconState preset fork'}
    (early : fork' < .glamsterdam) {rate : Gwei} (wide : ℕ)
    (band : ∀ t : Gwei, getTotalActiveBalance s = .ok t → t.toNat ≤ wide)
    (computed : getConsolidationChurnLimit config s = .ok rate) :
    rate.toNat ≤ Apriori.consolidationChurn preset config wide := by
  obtain ⟨total, read⟩ := DirectSafety.consolidationChurnLimit_total early computed
  exact (Apriori.Internal.consolidationChurnLimit_le early read computed).trans
    (Apriori.Internal.consolidationChurn_mono (band total read))

/-- A key's first charge by the cutoff is at most the sum of its charges by a later cutoff.

Those charges are the ones with an epoch up to a later one. -/
private theorem exitQ_amount_le (L : List DepartureCharge) (b₀ b v : ℕ) (le : b₀ ≤ b) :
    ((L.find? fun c => c.index == v && decide (c.epoch ≤ b₀)).map (·.amount)).getD 0 ≤
      ((L.filter fun c => c.epoch ≤ b).map fun c => if c.index = v then c.amount else 0).sum := by
  cases found : L.find? fun c => c.index == v && decide (c.epoch ≤ b₀) with
  | none => simp
  | some c =>
    have member := List.mem_of_find?_eq_some found
    have both := List.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at both
    have kept : c ∈ L.filter fun c => c.epoch ≤ b :=
      List.mem_filter.mpr ⟨member, by simpa using both.2.trans le⟩
    have term : c.amount ∈ (L.filter fun c => c.epoch ≤ b).map
        fun c => if c.index = v then c.amount else 0 :=
      List.mem_map.mpr ⟨c, kept, by simp [both.1]⟩
    simpa using List.single_le_sum (fun _ _ => Nat.zero_le _) _ term

/-- From Electra, the run's departure charges bound the charges due by the end for any keys.

Those charges are the ones with an epoch up to one that the run's end does not pass. -/
private theorem sum_exitQ_le {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (electra : .pectra ≤ x.fork)
    (b : ℕ) (le : (getCurrentEpoch y.state).toNat ≤ b) (S : Finset ValidatorIndex) :
    ∑ v ∈ S, Internal.exitQ tail v.toNat ≤
      ((tail.departureCharges.filter fun c => c.epoch ≤ b).map (·.amount)).sum := by
  classical
  have price : Internal.chargePrice preset x.fork = (·.amount) :=
    funext (Internal.chargePrice_of_electra electra)
  have each : ∀ v ∈ S, Internal.exitQ tail v.toNat ≤
      ((tail.departureCharges.filter fun c => c.epoch ≤ b).map
        fun c => if c.index = v.toNat then c.amount else 0).sum := by
    intro v _
    unfold Internal.exitQ
    rw [price]
    exact exitQ_amount_le _ _ b v.toNat le
  refine (Finset.sum_le_sum each).trans ?_
  refine (voters_sum_le (voters := S)
    (positions := S.image fun v : ValidatorIndex => v.toNat)
    (fun n => ((tail.departureCharges.filter fun c => c.epoch ≤ b).map
      fun c => if c.index = n then c.amount else 0).sum)
    fun v member => Finset.mem_image_of_mem _ member).trans ?_
  have swap := Multiset.sum_map_sum
    (m := (tail.departureCharges.filter fun c => c.epoch ≤ b : List DepartureCharge))
    (s := S.image fun v : ValidatorIndex => v.toNat)
    (f := fun (c : DepartureCharge) (n : ℕ) => if c.index = n then c.amount else 0)
  simp only [Multiset.map_coe, Multiset.sum_coe, Finset.sum_ite_eq] at swap
  rw [← swap]
  exact List.sum_le_sum fun c _ => by split <;> simp

/-- Before Electra, the active count where each step of a branch starts is within the pin's path. -/
private theorem branch_counts_pre {g : ForkedBeaconState preset}
    -- The states of the branch.
    {split fin pulled counted : BeaconState preset fork}
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- A run goes from genesis to the finalized block's state.
    (shared : Run config checks g ⟨fork, fin⟩)
    -- A run goes from the finalized block's state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- C's tail runs from the split to C.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    -- C's epoch is at most one past R's epoch.
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1) :
    -- Take a step of C's tail that starts at `u` before Electra.
    ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tailC.Contains step → u.fork < .pectra →
        -- The active count at `u` is within the path from the finalized block's state.
        activeCount u.state ≤
        Apriori.activeCountPath config (activeCount fin +
          Apriori.scheduledActivationCount ⟨fork, fin⟩)
          -- The path runs from the finalized epoch to two epochs past R's epoch.
          ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat) := by
  intro u w step member uBefore
  obtain ⟨pre, -, -, uEpoch⟩ :=
    DirectSafety.Apriori.Internal.Run.contains_step_split_epoch member
  have path := Apriori.Internal.activeCount_le_countPath shared genesis
    (fromFin.append pre) uBefore
  have uEpoch' : (getCurrentEpoch u.state).toNat ≤ (getCurrentEpoch counted).toNat := uEpoch
  refine path.trans ((Apriori.Internal.countPath_start_mono config (Nat.add_le_add_right
    (Apriori.Internal.referenceCount_le_activeCount _) _) _).trans
      (Apriori.Internal.countPath_monotone _ _ ?_))
  change (getCurrentEpoch u.state).toNat - (getCurrentEpoch fin).toNat ≤ _
  omega

/-- Before Electra, the departure charges of a branch fit the window's count churn. -/
theorem charges_le_queueWindow_pre {g : ForkedBeaconState preset}
    -- The states of the two branches.
    {split fin pulled anc counted : BeaconState preset fork}
    -- The fork is before Electra.
    (before : fork < .pectra)
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- A run goes from genesis to the finalized block's state.
    (shared : Run config checks g ⟨fork, fin⟩)
    -- A run goes from the finalized block's state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- C's tail runs from the split to C.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    -- The split is at or after the finalized epoch of the ancestor.
    (finalized : anc.finalizedCheckpoint.epoch.toNat ≤ (getCurrentEpoch split).toNat)
    -- C's epoch, the run's last, is at most one past R's epoch.
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1) :
    -- The charges with an epoch up to the run's last epoch sum to at most the queue budget.
    ((tailC.departureCharges.filter fun c =>
      c.epoch ≤ (getCurrentEpoch counted).toNat - 1 + 1).map (·.amount)).sum ≤
        (pinTerms config pulled anc fin).queueWindow := by
  -- Every state of the branch is within the depth from the finalized block's state.
  have window := pre_electra_charges_le_window (shared.append fromFin) tailC genesis caps
    before ((getCurrentEpoch counted).toNat - 1 + 1) _
    (branch_counts_pre genesis shared fromFin tailC near)
  have depthEq : (pinTerms config pulled anc fin).depth =
      (getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat := rfl
  rw [queueWindow_unfold_pre before, depthEq]
  refine window.trans (Nat.mul_le_mul_right _ ?_)
  change (getCurrentEpoch counted).toNat - 1 + 1 + 1 - (getCurrentEpoch split).toNat ≤ _
  omega

/-- Before Electra, the window's count churn pays one cap for each departure charge of a branch. -/
theorem charges_count_le_queueWindow_pre {g : ForkedBeaconState preset}
    -- The states of the two branches.
    {split fin pulled anc counted : BeaconState preset fork}
    -- The fork is before Electra.
    (before : fork < .pectra)
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- A run goes from genesis to the finalized block's state.
    (shared : Run config checks g ⟨fork, fin⟩)
    -- A run goes from the finalized block's state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- C's tail runs from the split to C.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    -- The split is at or after the finalized epoch of the ancestor.
    (finalized : anc.finalizedCheckpoint.epoch.toNat ≤ (getCurrentEpoch split).toNat)
    -- C's epoch, the run's last, is at most one past R's epoch.
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1) :
    -- Count the charges with an epoch up to the run's last epoch, and at least up to epoch one.
    (tailC.departureCharges.filter fun c =>
      c.epoch ≤ (getCurrentEpoch counted).toNat - 1 + 1).length *
        -- That count times the cap before Electra is at most the queue budget.
        preset.MAX_EFFECTIVE_BALANCE.toNat ≤ (pinTerms config pulled anc fin).queueWindow := by
  have window := pre_electra_charges_count_le_window (shared.append fromFin) tailC genesis caps
    before ((getCurrentEpoch counted).toNat - 1 + 1) _
    (branch_counts_pre genesis shared fromFin tailC near)
  have depthEq : (pinTerms config pulled anc fin).depth =
      (getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat := rfl
  rw [queueWindow_unfold_pre before, depthEq, ← Nat.mul_assoc]
  refine Nat.mul_le_mul_right _ (window.trans (Nat.mul_le_mul_right _ ?_))
  change (getCurrentEpoch counted).toNat - 1 + 1 + 1 - (getCurrentEpoch split).toNat ≤ _
  omega

/-- The minimum counted charge is at most `MAX_EFFECTIVE_BALANCE`, at every fork.

It is at most the new-key floor, which is below that cap. -/
theorem exitFloor_le_cap (h : Setting config checks g split fin pulled anc counted V) :
    (pinTerms config pulled anc fin).exitFloor ≤ preset.MAX_EFFECTIVE_BALANCE.toNat := by
  have newKey := h.facts.newKey fork
  have size := h.facts.incrementSize
  have floorEq : (pinTerms config pulled anc fin).newKeyFloor =
      2 * preset.MAX_EFFECTIVE_BALANCE.toNat / 3 -
        preset.MAX_EFFECTIVE_BALANCE.toNat /
          (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat -
        preset.downwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat := rfl
  have exitEq : (pinTerms config pulled anc fin).exitFloor =
      max 1 (min (config.EJECTION_BALANCE.toNat - preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
        (pinTerms config pulled anc fin).newKeyFloor) := rfl
  have twoThirds : 2 * preset.MAX_EFFECTIVE_BALANCE.toNat / 3 ≤
      preset.MAX_EFFECTIVE_BALANCE.toNat := by omega
  have floorLe : (pinTerms config pulled anc fin).newKeyFloor ≤
      preset.MAX_EFFECTIVE_BALANCE.toNat := by
    rw [floorEq]
    exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans twoThirds))
  rw [← floorEq] at newKey
  rw [exitEq]
  exact max_le (by omega) ((min_le_right _ _).trans floorLe)

/-- Before Electra, the window pays one cap for each key that C's branch charges by its last epoch.

Each key names a due charge, and the window pays one cap for each due charge. -/
theorem card_charged_mul_le_pre (h : Setting config checks g split fin pulled anc counted V)
    (before : fork < .pectra) (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    (S : Finset ValidatorIndex)
    (charged : ∀ v ∈ S, ∃ c ∈ tailC.departureCharges, c.index = v.toNat ∧
      c.epoch ≤ (getCurrentEpoch counted).toNat) :
    S.card * preset.MAX_EFFECTIVE_BALANCE.toNat ≤ (pinTerms config pulled anc fin).queueWindow := by
  classical
  obtain ⟨shared⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  obtain ⟨finalized, -, -, near, -⟩ := Internal.setting_epochs h
  -- Each key names a charge of the window, so the keys are at most the charges.
  set L := tailC.departureCharges.filter fun c =>
    c.epoch ≤ (getCurrentEpoch counted).toNat - 1 + 1 with hL
  have cover : S.image (fun v => v.toNat) ⊆ (L.map (·.index)).toFinset := by
    intro n member
    obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨c, inRun, index, epoch⟩ := charged v inS
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨inRun, ?_⟩, index⟩)
    simp only [decide_eq_true_eq]
    omega
  have injective : Function.Injective (fun v : ValidatorIndex => v.toNat) :=
    fun a b same => UInt64.toNat_inj.mp same
  have card : S.card ≤ L.length := by
    rw [← Finset.card_image_of_injective S injective]
    exact (Finset.card_le_card cover).trans
      ((List.toFinset_card_le _).trans (le_of_eq (List.length_map _)))
  have window := charges_count_le_queueWindow_pre before h.genesis h.caps shared fromFin tailC
    finalized near
  rw [← hL] at window
  exact (Nat.mul_le_mul_right _ card).trans window

/-- Before Electra, the keys that C's branch charges by its last epoch are few.

Each costs the budget one cap, and the minimum counted charge is at most the cap. -/
theorem card_charged_le_pre (h : Setting config checks g split fin pulled anc counted V)
    (before : fork < .pectra) (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    (S : Finset ValidatorIndex)
    (charged : ∀ v ∈ S, ∃ c ∈ tailC.departureCharges, c.index = v.toNat ∧
      c.epoch ≤ (getCurrentEpoch counted).toNat) :
    S.card ≤ (pinTerms config pulled anc fin).queueWindow /
      (pinTerms config pulled anc fin).exitFloor := by
  have positive : 0 < (pinTerms config pulled anc fin).exitFloor := by
    unfold pinTerms
    exact lt_max_of_lt_left Nat.one_pos
  rw [Nat.le_div_iff_mul_le positive]
  exact (Nat.mul_le_mul_left _ (exitFloor_le_cap h)).trans
    (card_charged_mul_le_pre h before tailC S charged)

/-- The departure charges of C's branch fit the window's churn and carries.

They are the charges with an epoch up to the run's last epoch.

From Electra the bound is the churn of the window and the two carries.

Before Electra it is the count churn of the window, each exit at the cap. -/
private theorem charges_le_queueWindow (h : Setting config checks g split fin pulled anc counted V)
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) :
    ((tailC.departureCharges.filter fun c =>
      c.epoch ≤ (getCurrentEpoch counted).toNat - 1 + 1).map (·.amount)).sum ≤
        (pinTerms config pulled anc fin).queueWindow := by
  classical
  obtain ⟨shared⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  obtain ⟨_, pulledOk⟩ := h.pulledTotal
  obtain ⟨finalized, called, later, near, -⟩ := Internal.setting_epochs h
  by_cases electra : .pectra ≤ fork
  swap
  · exact charges_le_queueWindow_pre (Nat.lt_of_not_le electra) h.genesis h.caps shared fromFin
      tailC finalized near
  -- the totals of the states on the runs from the finalized state are within the band
  have band : ∀ (u : ForkedBeaconState preset) (run : Run config checks ⟨fork, fin⟩ u),
      u.fork ≤ fork →
      (getCurrentEpoch u.state).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
      ∀ t : Gwei, getTotalActiveBalance u.state = .ok t → t.toNat ≤ PinTerms.wide pulled := by
    intro u run back uWithin t read
    have := (total_band_of_setting h run (fun _ => back) uWithin read pulledOk).2
    simp only [PinTerms.wide, pulledOk, Except.toOption, Option.getD_some]
    omega
  -- each step of a run in the window starts at the setting's fork and in the window
  have inWindow : ∀ {a e : BeaconState preset fork} (lead : Run config checks ⟨fork, fin⟩ ⟨fork, a⟩)
      (run : Run config checks ⟨fork, a⟩ ⟨fork, e⟩),
      (getCurrentEpoch e).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
      ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w), run.Contains step →
        ∃ _ : Run config checks ⟨fork, fin⟩ u, u.fork ≤ fork ∧ fork ≤ u.fork ∧
          (getCurrentEpoch u.state).toNat ≤ (getCurrentEpoch pulled).toNat + 1 := by
    intro a e lead run within u w step member
    obtain ⟨pre, post, _, uEpoch⟩ :=
      DirectSafety.Apriori.Internal.Run.contains_step_split_epoch member
    exact ⟨lead.append pre, fork_le_of_chainSteps (.head step.chainStep post.chainSteps),
      fork_le_of_chainSteps (lead.append pre).chainSteps, by simp only at uEpoch; omega⟩
  have splitIn : (getCurrentEpoch split).toNat ≤ (getCurrentEpoch pulled).toNat + 1 := by omega
  have countedIn : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1 := by
    omega
  -- the window's churns `E` and `C` and the exit carry `X`, read by fork
  obtain ⟨E, C, X, unfold, exitBound, consTail, exitTerm, consolidationCarry⟩ : ∃ E C X : ℕ,
      (pinTerms config pulled anc fin).queueWindow =
        (pinTerms config pulled anc fin).depth * (E + C) + X +
          max (fin.consolidationBalanceToConsume electra).toNat C ∧
      (∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
        tailC.Contains step → ∀ rate : Gwei, exitChurnLimitAtFork config u.state = .ok rate →
          rate.toNat ≤ E) ∧
      (∀ site ∈ tailC.consolidationSites, ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ C) ∧
      (if (split.earliestExitEpoch electra).toNat ≤ (getCurrentEpoch counted).toNat - 1 + 1
        then (split.exitBalanceToConsume electra).toNat else 0) ≤ X ∧
      (split.consolidationBalanceToConsume electra).toNat ≤
        max (fin.consolidationBalanceToConsume electra).toNat C := by
    -- the consolidation sites of a run in the window are steps of that run
    have consSites : ∀ {a e : BeaconState preset fork}
        (lead : Run config checks ⟨fork, fin⟩ ⟨fork, a⟩)
        (run : Run config checks ⟨fork, a⟩ ⟨fork, e⟩) (C : ℕ),
        (getCurrentEpoch e).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
        (∀ {u : ForkedBeaconState preset}, Run config checks ⟨fork, fin⟩ u → u.fork ≤ fork →
          fork ≤ u.fork → (getCurrentEpoch u.state).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
          ∀ rate : Gwei, getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ C) →
        ∀ site ∈ run.consolidationSites, ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
          getConsolidationChurnLimit config site.state = .ok rate → rate.toNat ≤ C := by
      intro a e lead run C within each site member _ rate computed
      obtain ⟨u, w, step, contained, _, same⟩ := consolidationSite_rate_any_fork run site member
      obtain ⟨pre, back, up, uIn⟩ := inWindow lead run within step contained
      exact each pre back up uIn rate (same rate computed)
    by_cases gloas : .glamsterdam ≤ fork
    · -- From Gloas the churns are those of EIP-8061 at `wide`, and the exit carry has no cap.
      have rateE : ∀ {u : ForkedBeaconState preset}, Run config checks ⟨fork, fin⟩ u →
          u.fork ≤ fork → fork ≤ u.fork →
          (getCurrentEpoch u.state).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
          ∀ rate : Gwei, exitChurnLimitAtFork config u.state = .ok rate →
            rate.toNat ≤ PinTerms.exitChurnGloas preset config (PinTerms.wide pulled) :=
        fun pre back up uIn _ computed =>
          exitChurnLimitAtFork_le_of_total (Nat.le_trans gloas up) _ (band _ pre back uIn) computed
      have rateC : ∀ {u : ForkedBeaconState preset}, Run config checks ⟨fork, fin⟩ u →
          u.fork ≤ fork → fork ≤ u.fork →
          (getCurrentEpoch u.state).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
          ∀ rate : Gwei, getConsolidationChurnLimit config u.state = .ok rate →
            rate.toNat ≤
              DirectSafety.Apriori.gloasConsolidationChurn preset config (PinTerms.wide pulled) :=
        fun pre back up uIn _ computed =>
          gloasConsRate_le (Nat.le_trans gloas up) _ (band _ pre back uIn) computed
      obtain ⟨exitCarry, consolidationCarry⟩ := queueCarry_le_of_tail fromFin electra
        (.of_lt_pq (h.beforePq))
        (DirectSafety.Apriori.gloasConsolidationChurn preset config (PinTerms.wide pulled))
        (PinTerms.exitChurnGloas preset config (PinTerms.wide pulled))
        (Run.steps_indexable fromFin h.splitIndexable)
        (fun step contained rate computed =>
          let ⟨pre, back, up, uIn⟩ := inWindow .nil fromFin splitIn step contained
          rateE pre back up uIn rate computed)
        (consSites .nil fromFin _ splitIn rateC)
      refine ⟨_, _, max (fin.exitBalanceToConsume electra).toNat
          (PinTerms.exitChurnGloas preset config (PinTerms.wide pulled)),
        queueWindow_unfold_gloas gloas electra config pulled anc fin,
        fun step contained rate computed =>
          let ⟨pre, back, up, uIn⟩ := inWindow fromFin tailC countedIn step contained
          rateE pre back up uIn rate computed,
        consSites fromFin tailC _ countedIn rateC,
        ?_, consolidationCarry⟩
      split
      · exact exitCarry
      · exact Nat.zero_le _
    · -- Before Gloas the churns are those of Electra at `wide`, and the exit carry is capped.
      have early : fork < .glamsterdam := Nat.lt_of_not_le gloas
      have rateC : ∀ {u : ForkedBeaconState preset}, Run config checks ⟨fork, fin⟩ u →
          u.fork ≤ fork → fork ≤ u.fork →
          (getCurrentEpoch u.state).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
          ∀ rate : Gwei, getConsolidationChurnLimit config u.state = .ok rate →
            rate.toNat ≤ Apriori.consolidationChurn preset config (PinTerms.wide pulled) :=
        fun pre back _ uIn _ computed =>
          consRate_le (Nat.lt_of_le_of_lt back early) _ (band _ pre back uIn) computed
      obtain ⟨exitCarry, consolidationCarry⟩ :
          (split.exitBalanceToConsume electra).toNat ≤
            config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat ∧
          (split.consolidationBalanceToConsume electra).toNat ≤
            max (fin.consolidationBalanceToConsume electra).toNat
              (Apriori.consolidationChurn preset config (PinTerms.wide pulled)) :=
        queueCarry_le_of_run shared h.genesis fromFin electra early electra _
          (consSites .nil fromFin _ splitIn rateC)
      refine ⟨_, _, max preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
          config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat,
        by rw [queueWindow_unfold early electra]; simp only [electra, ↓reduceDIte],
        fun step contained rate computed =>
          let ⟨pre, back, _, uIn⟩ := inWindow fromFin tailC countedIn step contained
          exitRate_le (Nat.lt_of_le_of_lt back early) _ (band _ pre back uIn) computed,
        consSites fromFin tailC _ countedIn rateC,
        ?_, consolidationCarry⟩
      split <;> omega
  have window := departure_charges_le_window_electra_cap tailC electra
    (.of_lt_pq (h.beforePq)) ((getCurrentEpoch counted).toNat - 1) C E
    (Run.steps_indexable tailC h.countedIndexable) exitBound consTail
  dsimp only at window
  have depthEq : (pinTerms config pulled anc fin).depth =
      (getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat := rfl
  rw [unfold]
  generalize (pinTerms config pulled anc fin).depth = depth at depthEq ⊢
  have firstLe : (getCurrentEpoch counted).toNat - 1 + 2 - max (getCurrentEpoch split).toNat
      (split.earliestExitEpoch electra).toNat ≤ depth := by omega
  have secondLe : (getCurrentEpoch counted).toNat - 1 + 2 - max (getCurrentEpoch split).toNat
      (split.earliestConsolidationEpoch electra).toNat ≤ depth := by omega
  have consolidationTerm : (if (split.earliestConsolidationEpoch electra).toNat ≤
        (getCurrentEpoch counted).toNat - 1 + 1
      then (split.consolidationBalanceToConsume electra).toNat else 0) ≤
      max (fin.consolidationBalanceToConsume electra).toNat C := by
    split <;> omega
  have a := Nat.mul_le_mul_right E firstLe
  have b := Nat.mul_le_mul_right C secondLe
  rw [Nat.mul_add depth E C]
  omega

/-- The departure charge is zero if the run has no charge for the key due by its last epoch.

Otherwise it is the price of a charge that is due by then.

The counted charges are those whose exit epoch is at most the run's last epoch. -/
theorem exitQ_cases {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (v : ℕ) :
    ((∀ c ∈ tail.departureCharges, c.index = v → ¬ c.epoch ≤ (getCurrentEpoch y.state).toNat) ∧
      Internal.exitQ tail v = 0) ∨
    ∃ c ∈ tail.departureCharges, c.index = v ∧ c.epoch ≤ (getCurrentEpoch y.state).toNat ∧
      Internal.exitQ tail v = Internal.chargePrice preset x.fork c := by
  cases found : tail.departureCharges.find? fun c =>
      c.index == v && decide (c.epoch ≤ (getCurrentEpoch y.state).toNat) with
  | none =>
    refine .inl ⟨fun c mem idx le => ?_, by simp [Internal.exitQ, found]⟩
    have := List.find?_eq_none.mp found c mem
    simp [idx, le] at this
  | some c =>
    have both := List.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at both
    exact .inr ⟨c, List.mem_of_find?_eq_some found, both.1, both.2, by simp [Internal.exitQ, found]⟩

/-- The charges due by C's epoch, for any set of keys, fit the window of the queues.

From Electra they are the amounts of the run's due charges.

Before Electra each key with a due charge costs one cap, which the window pays. -/
theorem sum_exitQ_le_queueWindow (h : Setting config checks g split fin pulled anc counted V)
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (S : Finset ValidatorIndex) :
    ∑ v ∈ S, Internal.exitQ tailC v.toNat ≤ (pinTerms config pulled anc fin).queueWindow := by
  classical
  by_cases electra : .pectra ≤ fork
  · exact (sum_exitQ_le tailC electra ((getCurrentEpoch counted).toNat - 1 + 1)
      (by simp only; omega) S).trans (charges_le_queueWindow h tailC)
  -- each key with a due charge costs one cap, and the others none
  have each : ∀ v ∈ S, Internal.exitQ tailC v.toNat ≤
      if ∃ c ∈ tailC.departureCharges, c.index = v.toNat ∧
        c.epoch ≤ (getCurrentEpoch counted).toNat then preset.MAX_EFFECTIVE_BALANCE.toNat
      else 0 := by
    intro v _
    rcases exitQ_cases tailC v.toNat with ⟨-, zero⟩ | ⟨c, inRun, index, epoch, price⟩
    · rw [zero]
      exact Nat.zero_le _
    · rw [price, Internal.chargePrice_of_pre electra,
        ite_eq_left_of_eq_true _ _ (eq_true ⟨c, inRun, index, epoch⟩)]
  refine (Finset.sum_le_sum each).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  exact card_charged_mul_le_pre h (Nat.lt_of_not_le electra) tailC _
    fun v member => (Finset.mem_filter.mp member).2

/-- Divide the queue budget by the minimum counted charge to bound the number of large exits. -/
theorem card_big_charges_le (h : Setting config checks g split fin pulled anc counted V)
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (S : Finset ValidatorIndex) :
    (S.filter fun v => (pinTerms config pulled anc fin).exitFloor ≤ Internal.exitQ tailC
      v.toNat).card ≤
      (pinTerms config pulled anc fin).queueWindow /
        (pinTerms config pulled anc fin).exitFloor := by
  classical
  have positive : 0 < (pinTerms config pulled anc fin).exitFloor := by
    unfold pinTerms
    exact lt_max_of_lt_left Nat.one_pos
  rw [Nat.le_div_iff_mul_le positive]
  have each := Finset.card_nsmul_le_sum
    (S.filter fun v => (pinTerms config pulled anc fin).exitFloor ≤ Internal.exitQ tailC v.toNat)
    (fun v => Internal.exitQ tailC v.toNat) (pinTerms config pulled anc fin).exitFloor
    fun v member => (Finset.mem_filter.mp member).2
  have window := sum_exitQ_le_queueWindow h tailC
    (S.filter fun v => (pinTerms config pulled anc fin).exitFloor ≤ Internal.exitQ tailC v.toNat)
  simp only [smul_eq_mul] at each
  omega

/-- The departure budget bounds exits and consolidations initiated on C's branch.

There are none in the tight window. -/
theorem budget_queues (h : Setting config checks g split fin pulled anc counted V)
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) :
    3 * ((∑ v ∈ (countedInactiveVoters counted V), Internal.exitQ tailC v.toNat) +
      (∑ v ∈ (previousOnlyKeys counted V) with ∃ c ∈ tailC.departureCharges, c.index = v.toNat,
        Internal.exitQ tailC v.toNat)) ≤
      (pinTerms config pulled anc fin).queueExit := by
  classical
  obtain ⟨finalized, -, -, near, -⟩ := Internal.setting_epochs h
  -- the two sets are disjoint
  have apart : Disjoint (countedInactiveVoters counted V)
      ((previousOnlyKeys counted V).filter fun v =>
        ∃ c ∈ tailC.departureCharges, c.index = v.toNat) := by
    refine Finset.disjoint_left.mpr fun v first second => ?_
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp second).1).2.2
      (Finset.mem_filter.mp first).1
  have queueExit_eq : (pinTerms config pulled anc fin).queueExit =
      if (pinTerms config pulled anc fin).tight = true then 0 else
        3 * (pinTerms config pulled anc fin).queueWindow := rfl
  rw [← Finset.sum_union apart, queueExit_eq]
  by_cases tight : (pinTerms config pulled anc fin).tight = true
  · -- the tight window has no exit of a counting key
    simp only [tight, ↓reduceIte]
    have tightLe : (pinTerms config pulled anc fin).depth ≤ 1 + preset.MAX_SEED_LOOKAHEAD.toNat :=
      of_decide_eq_true tight
    have depthEq : (pinTerms config pulled anc fin).depth =
        (getCurrentEpoch pulled).toNat + 2 - anc.finalizedCheckpoint.epoch.toNat := rfl
    rw [depthEq] at tightLe
    have none : ∀ v : ValidatorIndex, Internal.exitQ tailC v.toNat = 0 := by
      intro v
      have missing : (tailC.departureCharges.find? fun c =>
          c.index == v.toNat && decide (c.epoch ≤ (getCurrentEpoch counted).toNat)) = none := by
        rw [List.find?_eq_none]
        intro c member
        have far : (getCurrentEpoch split).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ c.epoch :=
          DirectSafety.Run.departureCharges_epoch_ge_start_of_indexable tailC
            (.inl (h.beforePq))
            (Run.steps_indexable tailC h.countedIndexable) c member
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and]
        intro _
        omega
      simp [Internal.exitQ, missing]
    simp [none]
  · simp only [tight, Bool.false_eq_true, ↓reduceIte]
    have window := sum_exitQ_le_queueWindow h tailC ((countedInactiveVoters counted V) ∪
      ((previousOnlyKeys counted V).filter fun v => ∃ c ∈ tailC.departureCharges, c.index =
        v.toNat))
    omega

/-- The deposit credits of a set of keys, as events, fit any per-event bound on them.

An event counts for a key only when `keep` holds there.

The bound reads the credits of the keys that the event keeps. -/
private theorem deposits_sum_le (V : Finset ValidatorIndex) (events : List (BalanceEvent preset))
    (keep : BalanceEvent preset → ℕ → Prop) [∀ e i, Decidable (keep e i)]
    (T : BalanceEvent preset → ℕ)
    (each : ∀ e ∈ events, e.source = .deposits →
      ∑ v ∈ V.filter fun v => keep e v.toNat, Internal.keyCredit v.toNat e ≤ T e) :
    ∑ v ∈ V, ((events.filter fun e => e.source = .deposits ∧ keep e v.toNat).map
      (Internal.keyCredit v.toNat)).sum ≤ (events.map T).sum := by
  induction events with
  | nil => simp
  | cons e rest ih =>
    have tail := ih fun e' member => each e' (List.mem_cons_of_mem _ member)
    by_cases dep : e.source = .deposits
    · have head := each e List.mem_cons_self dep
      have split : ∑ v ∈ V, (((e :: rest).filter fun e => e.source = .deposits ∧
            keep e v.toNat).map (Internal.keyCredit v.toNat)).sum =
          ∑ v ∈ V.filter (fun v => keep e v.toNat), Internal.keyCredit v.toNat e +
            ∑ v ∈ V, ((rest.filter fun e => e.source = .deposits ∧ keep e v.toNat).map
              (Internal.keyCredit v.toNat)).sum := by
        rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases kept : keep e v.toNat <;> simp [dep, kept]
      simp only [List.map_cons, List.sum_cons]
      omega
    · have same : ∑ v ∈ V, (((e :: rest).filter fun e => e.source = .deposits ∧
            keep e v.toNat).map (Internal.keyCredit v.toNat)).sum =
          ∑ v ∈ V, ((rest.filter fun e => e.source = .deposits ∧ keep e v.toNat).map
            (Internal.keyCredit v.toNat)).sum :=
        Finset.sum_congr rfl fun v _ => by simp [dep]
      simp only [List.map_cons, List.sum_cons]
      omega

/-- From Electra, the deposit budget counts the window's churn and carry thrice.

It reads the deposit cap of the fork. -/
private theorem queueDep_eq (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) (electra : .pectra ≤ fork) :
    (pinTerms config state ancestor finalizedState).queueDep =
      3 * (((getCurrentEpoch state).toNat + 2 - (getCurrentEpoch finalizedState).toNat) *
          (if .glamsterdam ≤ fork then config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat
            else config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat) +
        (finalizedState.depositBalanceToConsume electra).toNat) := by
  dsimp only [pinTerms]
  simp only [electra, ↓reduceIte, ↓reduceDIte]

/-- The deposit churn of a state is at most the cap that the pin's deposit term reads.

From Gloas it is the activation cap of EIP-8061, and before it the cap of Electra. -/
private theorem depositChurnLimitAtFork_le_pinCap {f : Fork} {s : BeaconState preset f}
    {churn : Gwei}
    (computed : depositChurnLimitAtFork config s = .ok churn) :
    churn.toNat ≤ if .glamsterdam ≤ f then config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat
      else config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat := by
  by_cases gloas : .glamsterdam ≤ f
  · rw [depositChurnLimitAtFork_of_gloas gloas] at computed
    simp only [getActivationChurnLimit, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
      at computed
    obtain ⟨exit, -, rfl⟩ := computed
    rw [ite_eq_left gloas, UInt64.toNat_min]
    exact Nat.min_le_left _ _
  · rw [ite_eq_right gloas]
    exact DirectSafety.Apriori.depositChurnLimitAtFork_le_depositCapFor (gloas := false)
      (fun _ => Nat.lt_of_not_le gloas) computed

/-- The funding credits of the deposit events of a run from the split fit the deposit churn. -/
private theorem deposit_events_le
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- A run goes from the split to `e`.
    {e : BeaconState preset fork} (tail : Run config checks ⟨fork, split⟩ ⟨fork, e⟩)
    -- The run ends within one epoch of R's.
    (within : (getCurrentEpoch e).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    -- A horizon `high`.
    (high : ℕ)
    -- The end of the run allows that horizon: its epoch is at most `high + 1`.
    (endEpoch : (getCurrentEpoch e).toNat ≤ high + 1)
    -- The events of the run, read at that horizon, are `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- Three times the funding credits of the deposit events are at most the deposit churn.
    3 * (events.map DirectSafety.funding_deposit_credit).sum ≤
      -- That churn is the finalized block's carry and a churn for each epoch from it.
      (pinTerms config pulled anc fin).queueDep := by
  obtain ⟨toFin⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  -- Every step of the run starts within the epochs of `pulled`, so `high` can be that epoch.
  have same := DirectSafety.Apriori.Internal.balanceEvents_eq_of_endpoint_le tail endEpoch within
  have tailOk : tail.balanceEvents (getCurrentEpoch pulled).toNat = .ok events := by
    rw [← same]
    exact replayed
  obtain ⟨ef, efOk⟩ := fromFin.balanceEvents_ok_any_fork (getCurrentEpoch pulled).toNat
  have fullOk := DirectSafety.Apriori.Internal.balanceEvents_append fromFin tail
    (getCurrentEpoch pulled).toNat efOk tailOk
  -- Each step of the run is at the setting's fork, so it reads the pin's deposit cap.
  have capacity := DirectSafety.funding_deposit_capacity_rate toFin (fromFin.append tail)
    h.genesis (fun late => absurd late (Nat.not_le_of_lt (h.beforePq)))
    (getCurrentEpoch pulled).toNat within (ef ++ events) fullOk
    (if .glamsterdam ≤ fork then config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat
      else config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat)
    (fun {a _} toA _ _ aFork _ _ _ _ _ _ _ churnOk => by
      have same : a.fork = fork := Fork.ctorIdx_injective (Nat.le_antisymm
        (show a.fork ≤ fork from aFork)
        (show fork ≤ a.fork from fork_le_of_chainSteps toA.chainSteps))
      have := depositChurnLimitAtFork_le_pinCap churnOk
      rw [same] at this
      exact this)
  have bound : ((ef ++ events).map DirectSafety.funding_deposit_credit).sum ≤
      (if electra : .pectra ≤ fork then (fin.depositBalanceToConsume electra).toNat else 0) +
        ((getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat) *
          (if .glamsterdam ≤ fork then config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat
            else config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat) := capacity
  rw [List.map_append, List.sum_append] at bound
  simp only [electra, ↓reduceDIte] at bound
  rw [queueDep_eq config pulled anc fin electra]
  omega

/-- A deposit event credits a set of keys at most its funding credit, when none is withdrawable.

Each key of the set that is present before the event must not be withdrawable there.

A key absent before the event has no balance after it either, since its balances match. -/
private theorem deposit_each_le (e : BalanceEvent preset) (S : Finset ValidatorIndex)
    (dep : e.source = .deposits) (electra : .pectra ≤ e.before.fork)
    (matched : BalancesMatch e.after.state)
    (held : ∀ v ∈ S, ∀ w, e.before.state.validators.data[v.toNat]? = some w →
      (getCurrentEpoch e.before.state).toNat < w.withdrawableEpoch.toNat) :
    ∑ v ∈ S, Internal.keyCredit v.toNat e ≤ DirectSafety.funding_deposit_credit e := by
  have inj : Set.InjOn (fun v : ValidatorIndex => v.toNat) S := fun a _ b _ same =>
    UInt64.toNat_inj.mp same
  have image := selected_deposit_le (S.image fun v => v.toNat) e matched fun i member => by
    obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp member
    cases found : e.before.state.validators.data[v.toNat]? with
    | none => rfl
    | some w => simpa using held v inS w found
  rw [Finset.sum_image inj] at image
  simpa [DirectSafety.funding_deposit_credit, dep, electra, Internal.keyCredit] using image

/-- The deposits credited to two sets of keys on C's run fit the window's deposit churn. -/
private theorem deposits_scan_le
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- C's tail runs from the split to C, and `highC` is a horizon.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- C's epoch is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The events of C's tail, read at that horizon, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The two sets of keys.
    (S P : Finset ValidatorIndex)
    -- Each deposit event credits `S` and the keys of `P` unslashed before it at most its funding.
    (each : ∀ e ∈ eventsC, e.source = .deposits →
      ∑ v ∈ S, Internal.keyCredit v.toNat e +
        ∑ v ∈ P.filter (fun v => ¬ slashedFlagAt e.before.state v.toNat = some true),
          Internal.keyCredit v.toNat e ≤ DirectSafety.funding_deposit_credit e) :
    -- The credits of `S` are read as the scan of the deposit events.
    3 * (∑ v ∈ S, (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) v.toNat
      highC
      tailC) +
      -- Those of `P` are the deposits of events whose before-state does not hold the key slashed.
      ∑ v ∈ P, Internal.depPre eventsC v.toNat) ≤
      -- Three times their sum is at most the window's deposit churn.
      (pinTerms config pulled anc fin).queueDep
        := by
  obtain ⟨X, hX⟩ : ∃ X : BalanceEvent preset → ℕ, ∀ e, X e =
      ∑ v ∈ P.filter (fun v => ¬ slashedFlagAt e.before.state v.toNat = some true),
        Internal.keyCredit v.toNat e := ⟨_, fun _ => rfl⟩
  have scan := Internal.creditScan_sum_le S UInt64.toNat (fun _ => false) (fun s => decide (s =
    .deposits))
    highC (fun e => DirectSafety.funding_deposit_credit e - X e) tailC replayedC
    fun e member selected => by
      have := each e member (by simpa using selected)
      have := hX e
      omega
  have pre := deposits_sum_le P eventsC (fun e i => ¬ slashedFlagAt e.before.state i = some true)
    (fun e => if e.source = .deposits then X e else 0) fun e _ dep => by simp [dep, hX e]
  have capacity := deposit_events_le h electra tailC h.near highC endEpochC replayedC
  have chain : (eventsC.map fun e => if (false = true ∨ decide (e.source = .deposits) = true)
        then DirectSafety.funding_deposit_credit e - X e else 0).sum +
      (eventsC.map fun e => if e.source = .deposits then X e else 0).sum ≤
        (eventsC.map DirectSafety.funding_deposit_credit).sum := by
    rw [← List.sum_map_add]
    refine List.sum_le_sum fun e member => ?_
    by_cases dep : e.source = .deposits
    · have := each e member dep
      have := hX e
      simp only [dep, decide_true, or_true, ↓reduceIte]
      omega
    · simp [dep]
  have exchange : ∑ v ∈ P, Internal.depPre eventsC v.toNat ≤
      (eventsC.map fun e => if e.source = .deposits then X e else 0).sum := pre
  omega

/-- A key that a step slashes is not yet withdrawable at the first state of that step.

A key that has exited is not withdrawable, since a withdrawable key is not slashed.

A key that has not exited has a withdrawable epoch at or after its exit, which is later. -/
theorem newly_slashed_unwithdrawable {g m n : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (caps : CapOrder preset) (toM : Run config checks g m)
    (step : Step config checks m n) {i : ℕ} {old new : Validator}
    (foundOld : m.state.validators.data[i]? = some old)
    (foundNew : n.state.validators.data[i]? = some new)
    (clean : old.slashed = false) (marked : new.slashed = true) :
    (getCurrentEpoch m.state).toNat < old.withdrawableEpoch.toNat := by
  by_cases exited : old.exitEpoch ≤ getCurrentEpoch m.state
  · exact UInt64.lt_iff_toNat_lt.mp
      ((Run.nil.snoc step).newly_slashed_initial_exited_unwithdrawable caps i old new foundOld
          foundNew clean marked exited)
  · have ordered := UInt64.le_iff_toNat_le.mp
      ((Run.invariant genesis.invariant toM).exitsOrdered old (Array.mem_of_getElem? foundOld))
    have before := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp exited)
    omega

/-- A key slashed at C and not slashed at the start of a deposit event is not withdrawable there. -/
private theorem slashed_deposit_held
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- C's tail runs from the split to C.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    -- A slot advance takes `u` to `w`.
    {u w : ForkedBeaconState preset} (ok : advanceSlotAcross config checks u = .ok w)
    -- That step is a step of C's tail.
    (contained : tailC.Contains (Step.slot ok)) {es : List (BalanceEvent preset)}
    -- The balance events of the step are `es`.
    (replayedEs : (Step.slot ok : Step config checks u w).balanceEvents = .ok es)
    -- The event `e` is one of them.
    {e : BalanceEvent preset} (inStep : e ∈ es)
    -- It is a deposit event.
    (dep : e.source = .deposits)
    -- At the event's start, each validator withdraws no earlier than it exits.
    (ordered : ExitsOrdered e.before.state)
    -- The registry of C keeps each validator of the event's start, with its assigned epochs.
    (life : RegistryLifecycle e.before.state counted)
    -- The key at position `i` is slashed at C.
    {i : ℕ} (slashedC : ∃ b, counted.validators.data[i]? = some b ∧ b.slashed = true)
    -- Its record at the event's start is `a`.
    {a : Validator} (found : e.before.state.validators.data[i]? = some a)
    -- That record is not slashed.
    (clean : a.slashed = false) :
    -- The epoch at the event's start is before the withdrawable epoch of `a`.
    (getCurrentEpoch e.before.state).toNat < a.withdrawableEpoch.toNat := by
  obtain ⟨toFin⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  obtain ⟨pre, post, rfl⟩ := Run.contains_split tailC (Step.slot ok) contained
  have electraU : .pectra ≤ u.fork := Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
  have toU := (toFin.append fromFin).append pre
  obtain ⟨-, wdKept, -, size, persist, sameEpoch⟩ := Internal.Run.events_kept
    (toU.invariant h.genesis.invariant) (Run.nil.snoc (Step.slot ok))
    electraU ok (.last .nil _)
    (Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) (h.beforePq))
    replayedEs e inStep dep
  obtain ⟨au, foundU⟩ : ∃ au, u.state.validators.data[i]? = some au :=
    ⟨_, Array.getElem?_eq_getElem
      (lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp found).1 size.le)⟩
  have cleanU : au.slashed = false := by
    cases flag : au.slashed
    · rfl
    · obtain ⟨x, read, marked⟩ := persist i au foundU flag
      obtain rfl := Option.some.inj (read.symm.trans found)
      simp [clean] at marked
  obtain ⟨m, n, preR, step, postR, -, notM, isN⟩ := Run.split_at_flip
    ((Run.nil.snoc (Step.slot ok)).append post)
    (fun z => ∃ b, z.state.validators.data[i]? = some b ∧ b.slashed = true)
    (by
      rintro ⟨b, read, marked⟩
      obtain rfl := Option.some.inj (foundU.symm.trans read)
      simp [cleanU] at marked) slashedC
  have toM := toU.append preR
  obtain ⟨bn, foundN, slashedN⟩ := isN
  obtain ⟨bm, foundM⟩ : ∃ bm, m.state.validators.data[i]? = some bm := by
    by_cases inside : i < m.state.validators.data.size
    · exact ⟨_, Array.getElem?_eq_getElem inside⟩
    · have nEarly : n.fork < .pq :=
        Nat.lt_of_le_of_lt (fork_le_of_chainSteps postR.chainSteps) (h.beforePq)
      have := Internal.fresh_unslashed toM step h.genesis
        (toM.not_legacyKeyCollision_of_lt_pq (Nat.lt_of_le_of_lt step.chainStep.fork_le nEarly))
        (.of_lt_pq nEarly) (Nat.le_of_not_lt inside) foundN
      simp [this] at slashedN
  have cleanM : bm.slashed = false := by
    cases flag : bm.slashed
    · rfl
    · exact absurd ⟨bm, foundM, flag⟩ notM
  -- At the step that slashes it, the key is slashable, so it is not yet withdrawable.
  have lateM : (getCurrentEpoch m.state).toNat < bm.withdrawableEpoch.toNat :=
    Internal.newly_slashed_unwithdrawable h.genesis h.caps toM step foundM foundN cleanM
      slashedN
  have epochs : (getCurrentEpoch u.state).toNat ≤ (getCurrentEpoch m.state).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps preR.chainSteps)
  have sameNat := congrArg UInt64.toNat sameEpoch
  -- Until then its withdrawable epoch is the one at the event's start, or its exit is far off.
  by_cases unset : au.exitEpoch = FAR_FUTURE_EPOCH
  · have bound := UInt64.le_iff_toNat_le.mp (ordered a (Array.mem_of_getElem? found))
    have far := getCurrentEpoch_succ_lt_farFuture h.twoSlots e.before.state
    by_cases assigned : a.exitEpoch = FAR_FUTURE_EPOCH
    · rw [assigned] at bound
      omega
    · obtain ⟨wc, readC, bC⟩ := slashedC
      obtain ⟨later, readL, lifeL⟩ := life.validators i a found
      obtain rfl : later = wc := Option.some.inj (readL.symm.trans readC)
      have exitC := congrArg UInt64.toNat (lifeL.exitEpoch assigned)
      obtain ⟨charge, member, -, charged⟩ := Run.departure_charge_of_assigned
        ((Run.nil.snoc (Step.slot ok)).append post) i au later foundU readC unset
        (by rw [lifeL.exitEpoch assigned]; exact assigned) (.inl (h.beforePq))
      have late := DirectSafety.Run.departureCharges_epoch_ge_start_of_indexable
        ((Run.nil.snoc (Step.slot ok)).append post) (.inl (h.beforePq))
        (Run.steps_indexable _ h.countedIndexable) charge
        member
      omega
  · have keptM := Run.registryKept (toU.invariant h.genesis.invariant) preR
      (.inl (Nat.lt_of_le_of_lt (Nat.le_trans step.chainStep.fork_le
        (fork_le_of_chainSteps postR.chainSteps)) (h.beforePq)))
    obtain ⟨le1, moved1⟩ := wdKept i au a foundU found unset
    obtain ⟨le2, moved2⟩ := keptM.withdrawable i au bm foundU foundM unset
    have e1 := UInt64.le_iff_toNat_le.mp le1
    have e2 := UInt64.le_iff_toNat_le.mp le2
    have eq1 : a.withdrawableEpoch = au.withdrawableEpoch := moved1.resolve_left (by simp [clean])
    have eq2 : bm.withdrawableEpoch = au.withdrawableEpoch := moved2.resolve_left (by simp [cleanM])
    have := congrArg UInt64.toNat eq1
    have := congrArg UInt64.toNat eq2
    omega

/-- The deposits credited to keys active at C's end, and to keys slashed there, fit the churn. -/
theorem deposits_active_le
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- C's tail runs from the split to C.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- The epoch of C is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The replay of C's tail, for steps starting by epoch `highC + 1`, records `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The key sets `S` and `P` are disjoint.
    (S P : Finset ValidatorIndex) (apart : Disjoint S P)
    -- Each key of `S` has a record at C.
    (active : ∀ v ∈ S, ∃ w, counted.validators.data[v.toNat]? = some w ∧
      -- Its exit is after C's epoch, so it is not withdrawable at any deposit event of C's run.
      (getCurrentEpoch counted).toNat < w.exitEpoch.toNat)
    -- Each key of `P` is slashed at C.
    (slashedC : ∀ v ∈ P, ∃ b, counted.validators.data[v.toNat]? = some b ∧ b.slashed = true) :
    -- Take the deposits that the slot steps of C's tail by epoch `highC + 1` credit to `S`.
    3 * (∑ v ∈ S, (Internal.creditScan (fun _ => false) (fun s => decide (s = .deposits)) v.toNat
      highC
      -- Add the deposits to `P` from the events of C's tail that do not hold the key slashed.
      tailC) + ∑ v ∈ P, Internal.depPre eventsC v.toNat) ≤ (pinTerms config pulled anc fin).queueDep
        := by
  obtain ⟨toFin⟩ := h.toFin
  obtain ⟨fromFin⟩ := h.fromFin
  have located := (Internal.run_located tailC (h.beforePq) electra highC
    replayedC).1
  refine deposits_scan_le h electra tailC highC endEpochC replayedC S P fun e member dep => ?_
  rcases located e member dep with unconditional | ⟨u, w, ok, es, contained, replayedEs, inStep, -⟩
  -- An event that raises no balance credits nothing.
  · have zero (i : ℕ) : Internal.keyCredit i e = 0 := by
      have := unconditional i
      simp only [Internal.keyCredit]
      omega
    simp [zero]
  have forkLe := ((toFin.append fromFin).withdrawnConsolidationCredit_eq_zero tailC h.genesis
    (.of_lt_pq (h.beforePq)) (absurd · (Nat.not_le_of_lt
      (h.beforePq))) (absurd · (Nat.not_le_of_lt (h.beforePq)))
    (Internal.Setting.delay h) replayedC e member).2.2
  obtain ⟨-, life, life', ordered, matched, -, epoch⟩ := replay_event_provenance_any_fork
    (toFin.append fromFin) tailC h.genesis (.refl fork) highC endEpochC _ replayedC e member
  have union := deposit_each_le e
    (S ∪ P.filter fun v => ¬ slashedFlagAt e.before.state v.toNat = some true) dep
    (Nat.le_trans electra forkLe) matched fun v inUnion a found => ?_
  · rwa [Finset.sum_union (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) apart)]
      at union
  rcases Finset.mem_union.mp inUnion with inS | inP
  -- A set exit epoch stays, and the exit epoch bounds the withdrawable epoch.
  · obtain ⟨wC, foundC, late⟩ := active v inS
    obtain ⟨u, foundU, lifeU⟩ := (life.trans life').validators v.toNat a found
    obtain rfl : u = wC := Option.some.inj (foundU.symm.trans foundC)
    have epoch' : (getCurrentEpoch e.before.state).toNat ≤ (getCurrentEpoch counted).toNat := epoch
    have bound := UInt64.le_iff_toNat_le.mp (ordered a (Array.mem_of_getElem? found))
    have far := getCurrentEpoch_succ_lt_farFuture h.twoSlots e.before.state
    by_cases unset : a.exitEpoch = FAR_FUTURE_EPOCH
    · rw [unset] at bound
      omega
    · have same := congrArg UInt64.toNat (lifeU.exitEpoch unset)
      omega
  · obtain ⟨inP, clean⟩ := Finset.mem_filter.mp inP
    simp only [slashedFlagAt, found, Option.map_some, Option.some.injEq,
      Bool.not_eq_true] at clean
    exact slashed_deposit_held h electra tailC ok contained replayedEs inStep dep ordered
      (life.trans life') (slashedC v inP) found clean

/-- A step with a key that has no exit at its start and one at its end charges that key.

It holds at every fork: the upgrade to PQ is part of a step. -/
theorem step_charges_of_exits {m n : ForkedBeaconState preset}
    (step : Step config checks m n) {i : ℕ} {u w : Validator}
    (foundM : m.state.validators.data[i]? = some u)
    (foundN : n.state.validators.data[i]? = some w) (unset : u.exitEpoch = FAR_FUTURE_EPOCH)
    (assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    step.departureCharges.any (·.index == i) = true := by
  obtain ⟨d, dMember, dIndex⟩ :=
    (Run.nil.snoc step).departure_charged_of_assigned i u w foundM foundN unset assigned
  exact List.any_eq_true.mpr
    ⟨d, by simpa [Run.departureCharges] using dMember, by simpa using dIndex⟩

/-- Two charges of a run at one position are the same charge. -/
theorem charge_unique {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    {c d : DepartureCharge} (hc : c ∈ tail.departureCharges) (hd : d ∈ tail.departureCharges)
    (same : c.index = d.index) : c = d :=
  List.inj_on_of_nodup_map (DirectSafety.departureCharges_run_indices tail) hc hd same

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- The slashing credits of C's run are paid for each key by its envelope or its charge. -/
theorem slashing_charge
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- A run goes from the finalized block's state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- C's tail runs from the split to C, and `highC` is a horizon.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (highC : ℕ)
    -- C's epoch is at most `highC + 1`.
    (endEpochC : (getCurrentEpoch counted).toNat ≤ highC + 1)
    -- The events of C's tail, read at that horizon, are `eventsC`.
    {eventsC : List (BalanceEvent preset)} (replayedC : tailC.balanceEvents highC = .ok eventsC)
    -- The envelope of each position, and the charge that its exit leaves.
    (env cr : ℕ → ℕ)
    -- A key of the split's registry slashed on the tail has its effective balance within `env`.
    (registry : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tailC.Contains step → ∀ i, i < split.validators.data.size →
        (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
          (b.state.validators.data[i]?.map (·.slashed)).getD false) = true →
        effectiveAt a i ≤ env i)
    -- A key past the split's registry slashed on the tail has its whistleblower reward in `cr`.
    (created : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tailC.Contains step → ∀ i, split.validators.data.size ≤ i →
        (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
          (b.state.validators.data[i]?.map (·.slashed)).getD false) = true →
        effectiveAt a i / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat ≤ cr i) :
    -- The credit limits of the slashing events of the tail are at most a sum over keys.
    (eventsC.map fun e => if e.source = .slashings then e.creditLimit else 0).sum ≤
      -- The keys are those of C's registry unslashed or absent at the split and slashed at C.
      ∑ i ∈ (Finset.range counted.validators.data.size).filter (fun i =>
          (split.validators.data[i]?.map (·.slashed)).getD false = false ∧
            (counted.validators.data[i]?.map (·.slashed)).getD false = true),
        -- A key of the split's registry pays its envelope over the quotient, a new key its charge.
        (if i < split.validators.data.size then
          env i / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat else cr i) := by
  classical
  obtain ⟨shared⟩ := h.toFin
  refine slashing_credits_le (shared.append fromFin) tailC h.genesis h.caps.compounding
    highC endEpochC (.inl (h.beforePq)) _ _ ?_ replayedC
  intro a b step member i inside flag
  obtain ⟨pre, post, -, -⟩ :=
    DirectSafety.Apriori.Internal.Run.contains_step_split_epoch member
  have sameFork : a.fork = fork :=
    Internal.fork_eq_of_run pre ((Run.nil.snoc step).append post) (Nat.le_refl _)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at flag
  obtain ⟨unslashedA, slashedB⟩ := flag
  have insideCounted : i < counted.validators.data.size :=
    Nat.lt_of_lt_of_le (Finset.mem_range.mp inside) post.validators_size_le
  have unslashedSplit : (split.validators.data[i]?.map (·.slashed)).getD false = false := by
    cases found : split.validators.data[i]? with
    | none => rfl
    | some w =>
      simp [Internal.unslashed_of_run pre found (fun u read => by simpa [read] using unslashedA)]
  have slashedCounted : (counted.validators.data[i]?.map (·.slashed)).getD false = true := by
    cases found : b.state.validators.data[i]? with
    | none => simp [found] at slashedB
    | some w =>
      have marked : w.slashed = true := by simpa [found] using slashedB
      obtain ⟨u, read, kept⟩ := post.slashedPersistence i w found marked
      simp [read, kept]
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr insideCounted, unslashedSplit,
    slashedCounted⟩, ?_⟩
  by_cases registered : i < split.validators.data.size
  · simp only [registered, ↓reduceIte, sameFork]
    exact Nat.div_le_div_right (registry step member i registered
      (by simp [unslashedA, slashedB]))
  · simp only [registered, ↓reduceIte, sameFork]
    exact created step member i (Nat.le_of_not_lt registered)
      (by simp [unslashedA, slashedB])

/-- The price of the departure charge of a key on a run, or 0.

From Electra it is the charge's amount, the effective balance before the step that assigns the exit.

Before Electra it is the cap, which the window pays for each exit.

The price is read at the fork of the run's start, so the pin drift reads it on runs in one fork. -/
def chargeAmt {x y : ForkedBeaconState preset} (tail : Run config checks x y) (i : ℕ) :
    ℕ :=
  ((tail.departureCharges.find? fun c => c.index == i).map
    (Internal.chargePrice preset x.fork)).getD 0

/-- A charge that meets a test, and is the only one that does, is the first that does. -/
theorem find_charge {l : List DepartureCharge} {p : DepartureCharge → Bool}
    {c : DepartureCharge} (member : c ∈ l) (hp : p c = true)
    (unique : ∀ d ∈ l, p d = true → d = c) : l.find? p = some c := by
  obtain ⟨d, chosen⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨c, member, hp⟩)
  obtain rfl := unique d (List.mem_of_find?_eq_some chosen) (List.find?_some chosen)
  exact chosen

/-- Before Electra, a key's effective balance is at most the cap on a state reached from genesis. -/
theorem effectiveAt_le_cap_pre {g0 x : ForkedBeaconState preset} (shared : Run config checks g0 x)
    (genesis : Genesis (config := config) (checks := checks) g0) (caps : CapOrder preset)
    (before : ¬ .pectra ≤ x.fork) (i : ℕ) :
    effectiveAt x i ≤ preset.MAX_EFFECTIVE_BALANCE.toNat := by
  cases found : x.state.validators.data[i]? with
  | none => simp [effectiveAt, found]
  | some v =>
    have capped := DirectSafety.Apriori.Internal.effectiveAt_le_withdrawalMax shared genesis caps
      found
    simpa [maxEffectiveBalanceAtFork, before] using capped

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- A key that a step slashes with no exit is charged its effective balance before the step. -/
theorem slash_exit_charge
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- A run goes from the finalized block's state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- C's tail runs from the split to C.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    -- A step goes from `a` to `b`.
    {a b : ForkedBeaconState preset} (step : Step config checks a b)
    -- The step is a step of C's tail.
    (member : tailC.Contains step)
    -- The key's position and its records before and after the step.
    (i : ℕ) (old new : Validator)
    -- The key's record at `a` is `old`.
    (foundA : a.state.validators.data[i]? = some old)
    -- The key's record at `b` is `new`.
    (foundB : b.state.validators.data[i]? = some new)
    -- The record `old` has no exit epoch.
    (unset : old.exitEpoch = FAR_FUTURE_EPOCH)
    -- The record `new` is slashed.
    (slashed : new.slashed = true) :
    -- The key's effective balance at `a` is at most its charge on C's tail.
    effectiveAt a i ≤ Internal.chargeAmt tailC i := by
  -- The slashing assigns its exit, so the step records a departure charge of that amount.
  classical
  unfold Internal.chargeAmt
  obtain ⟨shared⟩ := h.toFin
  obtain ⟨pre, post, cut, -⟩ :=
    DirectSafety.Apriori.Internal.Run.contains_step_split_epoch member
  have assigned : new.exitEpoch ≠ FAR_FUTURE_EPOCH :=
    run_slashed_exit_assigned (((shared.append fromFin).append pre).snoc step) h.genesis
      h.caps (Internal.Setting.delay h) i new foundB slashed
  have inStep : (⟨i, new.exitEpoch.toNat, old.effectiveBalance.toNat⟩ : DepartureCharge) ∈
      step.departureCharges := by
    apply List.mem_filterMap.mpr
    refine ⟨(old, i), ?_, ?_⟩
    · simpa only [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] using foundA
    · simp [foundB, unset, assigned]
  have inRun : (⟨i, new.exitEpoch.toNat, old.effectiveBalance.toNat⟩ : DepartureCharge) ∈
      tailC.departureCharges := by
    rw [cut, Run.departureCharges_append]
    simp [Run.departureCharges, inStep]
  -- The charge of the run at the key is that one.
  rw [Internal.find_charge inRun (by simp)
    (fun d inD hd => Internal.charge_unique tailC inD inRun (by simpa using hd))]
  -- Its price is at least that balance: the balance from Electra, the cap before.
  by_cases electra : .pectra ≤ fork
  · simp [effectiveAt, foundA, Internal.chargePrice, electra]
  -- before Electra the price is the cap, which bounds every effective balance
  have aFork : a.fork ≤ fork :=
    Nat.le_trans step.chainStep.fork_le (fork_le_of_chainSteps post.chainSteps)
  refine le_of_le_of_eq (Internal.effectiveAt_le_cap_pre ((shared.append fromFin).append pre)
    h.genesis h.caps (fun later => electra (Nat.le_trans later aFork)) i) ?_
  simp [Internal.chargePrice, electra]

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- A key beyond the split's registry is charged the amount of its exit and what it gains after. -/
theorem created_charge
    -- The states form the setting of the pin reserve.
    (h : Setting config checks g split fin pulled anc counted V)
    -- A run goes from the finalized block's state to the split.
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    -- C's tail runs from the split to C, and `extra` bounds what each position gains.
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (extra : ℕ → ℕ)
    -- A new key whose exit is set at `a` has effective balance at most its charge plus `extra`.
    (earlier : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tailC.Contains step → ∀ (i : ℕ), split.validators.data.size ≤ i → ∀ (old : Validator),
        a.state.validators.data[i]? = some old → old.exitEpoch ≠ FAR_FUTURE_EPOCH →
          effectiveAt a i ≤ Internal.chargeAmt tailC i + extra i)
    -- A step goes from `a` to `b`.
    {a b : ForkedBeaconState preset} (step : Step config checks a b)
    -- The step is a step of C's tail.
    (member : tailC.Contains step)
    -- The key's position is past the split's registry.
    (i : ℕ) (created : split.validators.data.size ≤ i)
    -- The step slashes the key: unslashed at `a`, slashed at `b`.
    (flag : (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
      (b.state.validators.data[i]?.map (·.slashed)).getD false) = true) :
    -- The key's effective balance at `a` is at most its charge on C's tail plus `extra`.
    effectiveAt a i ≤ Internal.chargeAmt tailC i + extra i := by
  -- An exit that a step assigns by the slashing is the charge of that step.
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at flag
  obtain ⟨-, slashedB⟩ := flag
  cases foundA : a.state.validators.data[i]? with
  | none => simp [effectiveAt, foundA]
  | some old =>
    by_cases unset : old.exitEpoch = FAR_FUTURE_EPOCH
    · cases foundB : b.state.validators.data[i]? with
      | none => simp [foundB] at slashedB
      | some new =>
        have marked : new.slashed = true := by simpa [foundB] using slashedB
        exact (Internal.slash_exit_charge h fromFin tailC step member i old new foundA foundB unset
          marked).trans (Nat.le_add_right _ _)
    · exact earlier step member i created old foundA unset

/-- The keys whose exit is charged within the run's epochs pay at most the window of the queues.

For such a key the charge due by the end of the run is its full departure charge. -/
theorem charge_amounts_le_queueWindow
    (h : Setting config checks g split fin pulled anc counted V)
    (tailC : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) (S : Finset ValidatorIndex)
    (charged : ∀ v ∈ S, ∃ c ∈ tailC.departureCharges,
      c.index = v.toNat ∧ c.epoch ≤ (getCurrentEpoch counted).toNat) :
    ∑ v ∈ S, Internal.chargeAmt tailC v.toNat ≤ (pinTerms config pulled anc fin).queueWindow := by
  classical
  have same : ∀ v ∈ S, Internal.chargeAmt tailC v.toNat = Internal.exitQ tailC v.toNat := by
    intro v member
    obtain ⟨c, inRun, index, epoch⟩ := charged v member
    have unique : ∀ d ∈ tailC.departureCharges, d.index = v.toNat → d = c := fun d inD same =>
      Internal.charge_unique tailC inD inRun (same.trans index.symm)
    unfold Internal.chargeAmt Internal.exitQ
    rw [Internal.find_charge inRun (by simp [index]) (fun d inD hd => unique d inD (by simpa using
      hd)),
      Internal.find_charge inRun (by simp [index, epoch])
        (fun d inD hd => unique d inD (by simp at hd; exact hd.1))]
  rw [Finset.sum_congr rfl same]
  exact sum_exitQ_le_queueWindow h tailC S

open DirectSafety.Apriori DirectSafety.Apriori.Internal in
/-- A charge of a run is the charge of the stop at its position, on the run after a prefix.

The stop is the state before the step that assigns the exit, and the charge reads its balance. -/
theorem stop_of_charge {x s y : ForkedBeaconState preset} (fromX : Run config checks x s)
    (tail : Run config checks s y) {c0 : DepartureCharge} (member : c0 ∈ tail.departureCharges)
    {i : ℕ} (index : c0.index = i) :
    ∃ stop : Stop (fromX.append tail) i, stop.charge = some c0 := by
  subst index
  have inTail : c0 ∈ (fromX.append tail).departureCharges := by
    rw [Run.departureCharges_append]
    exact List.mem_append_right _ member
  obtain ⟨stop⟩ := Stop.exists (fromX.append tail) c0.index
  obtain ⟨c, chosen⟩ : ∃ c, stop.charge = some c := by
    cases hc : stop.charge with
    | none =>
      have selected := stop.selected
      rw [hc] at selected
      exact absurd rfl (selected.2 c0 inTail)
    | some c => exact ⟨c, rfl⟩
  have selected := stop.selected
  rw [chosen] at selected
  have cEq : c = c0 := Internal.charge_unique _ selected.1 inTail selected.2.1
  subst cEq
  exact ⟨stop, chosen⟩

/-- The rise scan records exactly those positions that the run charges. -/
theorem riseScan_fst {x : ForkedBeaconState preset} (v high : ℕ)
    {y : ForkedBeaconState preset} (tail : Run config checks x y) :
    (Internal.riseScan (config := config) (checks := checks) v high tail).1 = true ↔
      ∃ c ∈ tail.departureCharges, c.index = v := by
  induction tail with
  | nil => simp [Internal.riseScan, Run.departureCharges]
  | snoc pre step ih =>
    simp only [Internal.riseScan, Run.departureCharges, Bool.or_eq_true, ih, List.any_eq_true,
      List.mem_append, beq_iff_eq]
    constructor
    · rintro (⟨c, member, same⟩ | ⟨c, member, same⟩)
      · exact ⟨c, .inl member, same⟩
      · exact ⟨c, .inr member, same⟩
    · rintro ⟨c, member | member, same⟩
      · exact .inl ⟨c, member, same⟩
      · exact .inr ⟨c, member, same⟩

/-- The charge adds one upward band to the rise recorded after it. -/
theorem riseQ_eq_of_seen {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high i : ℕ) (seen : (Internal.riseScan i high tail).1 = true) :
    Internal.riseQ tail high i = preset.upwardBand + (Internal.riseScan i high tail).2 := by
  simp only [Internal.riseQ, seen, ↓reduceIte]

/-- A key with no charge on the run has no rise after its exit. -/
theorem riseQ_eq_zero {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high v : ℕ) (none : ∀ c ∈ tail.departureCharges, c.index ≠ v) : Internal.riseQ tail high v = 0
      := by
  have unseen : (Internal.riseScan (config := config) (checks := checks) v high tail).1 ≠ true :=
    fun seen =>
    let ⟨c, member, same⟩ := (Internal.riseScan_fst v high tail).mp seen
    none c member same
  simp [Internal.riseQ, unseen]

/-- A key with no charge on a run has no charge amount. -/
theorem chargeAmt_eq_zero {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    {i : ℕ} (none : ¬ ∃ c ∈ tail.departureCharges, c.index = i) : Internal.chargeAmt tail i = 0 :=
      by
  unfold Internal.chargeAmt
  rw [List.find?_eq_none.mpr fun c member same => none ⟨c, member, by simpa using same⟩]
  rfl

/-- Before Electra, a key with a charge on a run is priced at the cap. -/
theorem chargeAmt_of_pre {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (before : ¬ .pectra ≤ x.fork) {i : ℕ} (charged : ∃ c ∈ tail.departureCharges, c.index = i) :
    Internal.chargeAmt tail i = preset.MAX_EFFECTIVE_BALANCE.toNat := by
  obtain ⟨c, member, index⟩ := charged
  have isSome : (tail.departureCharges.find? fun c => c.index == i).isSome :=
    List.find?_isSome.mpr ⟨c, member, by simp [index]⟩
  obtain ⟨d, found⟩ := Option.isSome_iff_exists.mp isSome
  unfold Internal.chargeAmt
  rw [found]
  simp [Internal.chargePrice, before]

/-- A previous-only key that has a charge on the run exits by the run's last epoch. -/
theorem charge_epoch_le_of_previousOnlyKeys
    (h : Setting config checks g split fin pulled anc counted V)
    {x : ForkedBeaconState preset} (tail : Run config checks x ⟨fork, counted⟩)
    {v : ValidatorIndex} (member : v ∈ previousOnlyKeys counted V) :
    ∀ c ∈ tail.departureCharges, c.index = v.toNat →
      c.epoch ≤ (getCurrentEpoch counted).toNat := by
  intro c charged same
  obtain ⟨w, found, assigned, epoch⟩ :=
    Run.departure_charge_exit tail c charged (.inl (h.beforePq))
  obtain ⟨u, foundU, activeBefore, notNow⟩ := previousOnlyKeys_previous_only h member
  rw [same] at found
  have equal : u = w := Option.some.inj (foundU.symm.trans found)
  subst equal
  have previous := getPreviousEpoch_toNat counted
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeBefore
  simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not] at notNow
  have low := UInt64.le_iff_toNat_le.mp activeBefore.1
  rw [← epoch]
  rcases notNow with notLow | notHigh
  · exact absurd (UInt64.le_iff_toNat_le.mpr (by omega)) notLow
  · have : ¬ (getCurrentEpoch counted).toNat < u.exitEpoch.toNat :=
      fun lt => notHigh (UInt64.lt_iff_toNat_lt.mpr lt)
    omega

end Internal

end Terms
end PinDrift
end EthLib.Consensus.Models.Network
