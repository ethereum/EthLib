module

public import EthLib.Consensus.Proofs.Transition.Totality.Potential
public import EthLib.Consensus.Proofs.Transition.Totality.PotentialSteps
public import EthLib.Consensus.Proofs.Transition.Totality.Signers
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.Totality.EffectiveBalances
import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoad

/-!
# Proofs: the steps of an epoch move the supply potential

These steps read the supply potential without the slashed balances, at one epoch.

It is the pending deposits and the shares of the validators.

The rewards raise it by at most their sum, since a share rises by at most the rise of its balance.

The other steps after the rewards do not raise it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base EpochStage

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- The shares of the validators in the supply potential, at an epoch. -/
def shareSum (state : BeaconState preset fork) (epoch : Nat) : Nat :=
  ((List.range state.validators.data.size).map (potentialShareAt state epoch)).sum

/-- The supply potential without the slashed balances, at an epoch.

It is the pending deposits and the share of each validator. -/
def sharedPotential (state : BeaconState preset fork) (epoch : Nat) : Nat :=
  pendingDepositSum state + shareSum state epoch

/-- The supply potential is the slashed balances and the rest. -/
theorem supplyPotential_eq_shared (state : BeaconState preset fork) (epoch : Nat) :
    supplyPotential state epoch = slashedBalanceSum state + sharedPotential state epoch := by
  rw [supplyPotential_eq, sharedPotential, shareSum, Nat.add_assoc]

/-- The rest reads only the registry, the balances and the queue of pending deposits. -/
theorem readsSupply_shared (epoch : Nat) :
    ReadsSupply (preset := preset) (fork := fork) (sharedPotential · epoch) :=
  fun {a b} validators balances pending => by
    have shares : potentialShareAt b epoch = potentialShareAt a epoch := funext fun j => by
      unfold potentialShareAt
      rw [validators, balances]
    simp only [sharedPotential, shareSum, shares, validators,
      pendingDepositSum_eq_of_pendingDeposits pending]

/-- The deltas at one position raise the rest by at most the reward there. -/
theorem deltasRaise_shared (epoch : Nat) :
    DeltasRaise (preset := preset) (fork := fork) (sharedPotential · epoch) :=
  fun {rewards penalties index state _} computed => by
    obtain ⟨_, _, _, inside, fits, rfl⟩ := applyDeltas_eq_ok_iff.mp computed
    have bound := supplyPotential_putBalance state inside
      (Uint64.saturatingSub (state.balances.data[index] + rewards.getD index 0)
        (penalties.getD index 0)) epoch
    rw [Uint64.toNat_saturatingSub, UInt64.toNat_add, Nat.mod_eq_of_lt fits,
      supplyPotential_eq_shared, supplyPotential_eq_shared] at bound
    -- A new balance keeps the slashed balances.
    have same (balance : Gwei) :
        slashedBalanceSum (state.putBalance index inside balance) = slashedBalanceSum state := rfl
    simp only [same] at bound ⊢
    omega

/-- A step that keeps the size of the registry and the queue, and lowers each share. -/
theorem sharedPotential_le_of_shares {a b : BeaconState preset fork} {epoch : Nat}
    (size : b.validators.data.size = a.validators.data.size)
    (pending : b.pendingDeposits = a.pendingDeposits)
    (each : ∀ j < a.validators.data.size, potentialShareAt b epoch j ≤ potentialShareAt a epoch j) :
    sharedPotential b epoch ≤ sharedPotential a epoch := by
  unfold sharedPotential shareSum
  rw [pendingDepositSum_eq_of_pendingDeposits pending, size]
  exact Nat.add_le_add_left (sum_map_le_sum_map fun j member => each j (List.mem_range.mp member)) _

/-- A share does not rise when the balance falls. -/
theorem potentialShare_mono (validator : Validator) {low high : Nat} (le : low ≤ high)
    (epoch : Nat) : potentialShare validator low epoch ≤ potentialShare validator high epoch := by
  simpa [Nat.sub_eq_zero_of_le le] using potentialShare_le_add validator high low epoch

/-- A record that keeps the flag and the stake, and the exit and withdrawal of an exiting one.

Its withdrawal may move only when it is slashed. -/
theorem potentialShare_le_of_kept {old new : Validator} (slashed : new.slashed = old.slashed)
    (effective : new.effectiveBalance = old.effectiveBalance)
    (exited : old.exitEpoch ≠ FAR_FUTURE_EPOCH → new.exitEpoch = old.exitEpoch ∧
      (new.slashed = true ∨ new.withdrawableEpoch = old.withdrawableEpoch))
    (balance epoch : Nat) :
    potentialShare new balance epoch ≤ potentialShare old balance epoch := by
  by_cases far : old.exitEpoch = FAR_FUTURE_EPOCH
  · exact potentialShare_le_of_far far slashed effective balance epoch
  obtain ⟨exit, flag | withdrawable⟩ := exited far
  · simp [potentialShare, flag]
  · exact Nat.le_of_eq (potentialShare_congr slashed exit withdrawable effective balance epoch)

/-- An effective balance set to at most the balance does not raise the share. -/
theorem potentialShare_setEffective_le (validator : Validator) {effectiveBalance : Gwei}
    {balance : Nat} (below : effectiveBalance.toNat ≤ balance) (epoch : Nat) :
    potentialShare { validator with effectiveBalance } balance epoch ≤
      potentialShare validator balance epoch := by
  unfold potentialShare
  dsimp only
  split
  · exact Nat.zero_le _
  · split <;> omega

/-! ## The steps after the rewards -/

/-- The registry updates do not raise the rest of the supply potential.

An ejection starts an exit, and an activation writes only epochs that no share reads. -/
theorem sharedPotential_processRegistryUpdates {a b : BeaconState preset fork} {epoch : Nat}
    (computed : processRegistryUpdates config a = .ok b) :
    sharedPotential b epoch ≤ sharedPotential a epoch := by
  have load := loadKeptLaws.processRegistryUpdates computed
  refine sharedPotential_le_of_shares load.1 load.2 fun j inside => ?_
  have found := Array.getElem?_eq_getElem inside
  obtain ⟨w, read, same⟩ := (processRegistryUpdates_kept computed).1 j _ found
  obtain ⟨w', read', life⟩ :=
    (registryLifecycle_processRegistryUpdates computed).validators j _ found
  rw [read, Option.some.injEq] at read'
  subst read'
  unfold potentialShareAt
  rw [processRegistryUpdates_balances computed, found, read]
  simp only [Option.map_some, Option.getD_some]
  refine potentialShare_le_of_kept same.2.2.2 same.2.1 (fun exiting => ⟨life.exitEpoch exiting,
    (withdrawableKept_processRegistryUpdates computed j _ _ found read exiting).2⟩) _ epoch

/-- The slashings do not raise the rest of the supply potential, since they only lower balances.
-/
theorem sharedPotential_processSlashings {a b : BeaconState preset fork} {epoch : Nat}
    (computed : processSlashings a = .ok b) :
    sharedPotential b epoch ≤ sharedPotential a epoch := by
  have frame := processSlashings_frame computed
  have validators : b.validators = a.validators := by rw [frame]
  have pending : b.pendingDeposits = a.pendingDeposits := by rw [frame]
  refine sharedPotential_le_of_shares (by rw [validators]) pending fun j _ => ?_
  unfold potentialShareAt
  rw [validators]
  cases a.validators.data[j]? with
  | none => exact Nat.le_refl _
  | some validator =>
    simp only [Option.map_some, Option.getD_some]
    cases later : b.balances.data[j]? with
    | none => exact potentialShare_mono validator (Nat.zero_le _) epoch
    | some low =>
      obtain ⟨high, earlier, le⟩ := balanceNotRaised_processSlashings computed j low later
      rw [earlier]
      exact potentialShare_mono validator (UInt64.le_iff_toNat_le.mp le) epoch

/-- The update of the effective balances does not raise the rest of the supply potential.

A new effective balance is the old one, or at most the balance. -/
theorem sharedPotential_processEffectiveBalanceUpdates {a b : BeaconState preset fork}
    {epoch : Nat} (computed : processEffectiveBalanceUpdates a = .ok b) :
    sharedPotential b epoch ≤ sharedPotential a epoch := by
  have load := loadKeptLaws.processEffectiveBalanceUpdates computed
  refine sharedPotential_le_of_shares load.1 load.2 fun j inside => ?_
  have found := Array.getElem?_eq_getElem inside
  obtain ⟨balance, owned⟩ := processEffectiveBalanceUpdates_owned computed found
  obtain ⟨effectiveBalance, read, choice⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance computed found owned
  unfold potentialShareAt
  rw [found, read, processEffectiveBalanceUpdates_balances computed, owned]
  simp only [Option.map_some, Option.getD_some]
  rcases choice with same | ⟨below, -⟩
  · rw [same]
  · exact potentialShare_setEffective_le _ (UInt64.le_iff_toNat_le.mp below) epoch

/-- A pending deposit raises the shares by at most its amount.

A deposit to a known validator raises its balance by the amount.

A new validator has a share at most its balance, which is the amount. -/
theorem shareSum_applyPendingDeposit {s t : BeaconState preset fork} {deposit : PendingDeposit}
    {epoch : Nat} (matched : BalancesMatch s)
    (computed : applyPendingDeposit config checks s deposit = .ok t) :
    shareSum t epoch ≤ shareSum s epoch + deposit.amount.toNat := by
  have moved : t.slashings = s.slashings ∧ t.pendingDeposits = s.pendingDeposits ∧
      supplyPotential t epoch ≤ supplyPotential s epoch + deposit.amount.toNat := by
    rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨-, added⟩
    · exact ⟨rfl, rfl, Nat.le_add_right _ _⟩
    · exact (increaseBalance_potential raised epoch).2
    · exact addValidatorToRegistry_potential matched added epoch
  obtain ⟨slashings, pending, bound⟩ := moved
  rw [supplyPotential_eq_shared, supplyPotential_eq_shared] at bound
  -- The slashed balances stay, and so does the queue.
  have same : slashedBalanceSum t = slashedBalanceSum s := by
    unfold slashedBalanceSum
    rw [slashings]
  unfold sharedPotential at bound
  rw [pendingDepositSum_eq_of_pendingDeposits pending] at bound
  omega

/-- From Electra, the pending deposits do not raise the rest of the supply potential.

An applied deposit moves its amount from the queue to the shares, or less.

A postponed deposit stays in the queue. -/
theorem sharedPotential_processPendingDeposits {a b : BeaconState preset fork} {epoch : Nat}
    {electra : .pectra ≤ fork} (matched : BalancesMatch a)
    (computed : processPendingDeposits config checks a electra = .ok b) :
    sharedPotential b epoch ≤ sharedPotential a epoch := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  -- Deposits applied in order raise the shares by at most their amounts.
  have raised := foldlM_ok_weighted
    (fun (s : BeaconState preset fork) c =>
      BalancesMatch s ∧ shareSum s epoch ≤ shareSum a epoch + c)
    (·.amount.toNat)
    (fun _ _ _ _ ⟨holds, bound⟩ step => ⟨(applyPendingDeposit_kept step).1 holds,
      by have := shareSum_applyPendingDeposit (epoch := epoch) holds step; omega⟩)
    (c := 0) ⟨matched, by omega⟩ run.applies
  have amounts := (run.perm.map (·.amount.toNat)).sum_nat
  have shares : shareSum run.result epoch = shareSum run.next epoch := rfl
  unfold sharedPotential
  rw [shares]
  unfold pendingDepositSum
  simp only [electra, ↓reduceDIte]
  change pendingAmount run.pending.data.toList + _ ≤ _
  rw [run.split, run.pushed]
  simp only [pendingAmount, List.map_append, List.sum_append_nat] at amounts raised ⊢
  omega

/-- A share stays its balance for a validator with an exit that can withdraw by the epoch. -/
theorem potentialShare_of_withdrawable {validator : Validator}
    (unslashed : validator.slashed = false)
    (exiting : validator.exitEpoch ≠ FAR_FUTURE_EPOCH) {epoch : Nat}
    (withdrawable : validator.withdrawableEpoch.toNat ≤ epoch) (balance : Nat) :
    potentialShare validator balance epoch = balance := by
  simp [potentialShare, unslashed, exiting, withdrawable]

/-- One consolidation moves an amount from a source whose share is its balance to a target. -/
theorem shareSum_consolidate
    -- A state, the state after the source is lowered, and the state after the target is raised.
    {s lowered raised : BeaconState preset fork}
    -- A consolidation, its source validator, the balance of the source and an epoch.
    {consolidation : PendingConsolidation} {source : Validator} {balance : Gwei} {epoch : Nat}
    -- The source index reads `source` in `s`.
    (found : getValidator s consolidation.sourceIndex = .ok source)
    -- The source is not slashed.
    (unslashed : source.slashed = false)
    -- The source has an exit epoch.
    (exiting : source.exitEpoch ≠ FAR_FUTURE_EPOCH)
    -- The withdrawable epoch of the source is at or before `epoch`.
    (withdrawable : source.withdrawableEpoch.toNat ≤ epoch)
    -- The balance of the source is `balance`.
    (held : getBalance s consolidation.sourceIndex = .ok balance)
    -- The source loses the lesser of its balance and its effective balance.
    (loweredOk : decreaseBalance s consolidation.sourceIndex
      (min balance source.effectiveBalance) = .ok lowered)
    -- The target gains that same amount.
    (raisedOk : increaseBalance lowered consolidation.targetIndex
      (min balance source.effectiveBalance) = .ok raised) :
    -- The sum of the shares at `epoch` does not rise.
    shareSum raised epoch ≤ shareSum s epoch := by
  obtain ⟨inside, stored⟩ := Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)
  have read : s.balances.data[consolidation.sourceIndex.toNat]? = some balance := by
    unfold getBalance at held
    split at held
    · rename_i read
      cases held
      exact read
    · cases held
  obtain ⟨insideBalance, rfl⟩ := decreaseBalance_eq_ok_iff.mp loweredOk
  have balanceEq : s.balances.data[consolidation.sourceIndex.toNat] = balance := by
    rw [Array.getElem?_eq_getElem insideBalance] at read
    exact Option.some.inj read
  have moved : (min balance source.effectiveBalance).toNat ≤ balance.toNat :=
    UInt64.le_iff_toNat_le.mp Std.min_le_left
  -- The source gives up the moved amount from a share that is its balance.
  have lowers := shares_le_of_one (a := s)
    (b := s.putBalance consolidation.sourceIndex.toNat insideBalance
      (Uint64.saturatingSub s.balances.data[consolidation.sourceIndex.toNat]
        (min balance source.effectiveBalance)))
    (epoch := epoch) (i := consolidation.sourceIndex.toNat)
    (c := (min balance source.effectiveBalance).toNat) (d := 0) rfl
    (fun j apart => by
      unfold potentialShareAt
      simp only [BeaconState.putBalance, Array.getElem?_set_ne insideBalance (Ne.symm apart)]
      exact Nat.le_refl _)
    (by
      unfold potentialShareAt
      simp only [BeaconState.putBalance, Array.getElem?_set_self insideBalance,
        Array.getElem?_eq_getElem inside, stored, Option.map_some, Option.getD_some, read,
        Nat.add_zero, potentialShare_of_withdrawable unslashed exiting withdrawable,
        Uint64.toNat_saturatingSub, balanceEq]
      omega)
    (.inl inside)
  -- The target takes at most the moved amount.
  obtain ⟨_, slashings, pending, bound⟩ := increaseBalance_potential raisedOk epoch
  rw [supplyPotential_eq_shared, supplyPotential_eq_shared] at bound
  have same : slashedBalanceSum raised = slashedBalanceSum
      (s.putBalance consolidation.sourceIndex.toNat insideBalance
        (Uint64.saturatingSub s.balances.data[consolidation.sourceIndex.toNat]
          (min balance source.effectiveBalance))) := by
    unfold slashedBalanceSum
    rw [slashings]
  unfold sharedPotential at bound
  rw [pendingDepositSum_eq_of_pendingDeposits pending] at bound
  unfold shareSum at bound ⊢
  omega

/-- One pass over the pending consolidations does not raise the shares. -/
theorem shareSum_passPendingConsolidations
    -- The next epoch, and an epoch at which the shares are read.
    {nextEpoch : Epoch} {epoch : Nat}
    -- The next epoch is at or before `epoch`.
    (late : nextEpoch.toNat ≤ epoch) :
    -- For a list of consolidations, a state and the result of the pass.
    ∀ {consolidations : List PendingConsolidation} {s : BeaconState preset fork} {result},
      -- The source of each consolidation is in the registry, and it has an exit epoch.
      (∀ c ∈ consolidations, ∃ validator,
        s.validators.data[c.sourceIndex.toNat]? = some validator ∧
          validator.exitEpoch ≠ FAR_FUTURE_EPOCH) →
      -- The pass over the consolidations, from `s`, gives `result`.
      passPendingConsolidations nextEpoch s consolidations = .ok result →
      -- The sum of the shares at `epoch` does not rise.
      shareSum result.1 epoch ≤ shareSum s epoch
  | [], _, _, _, computed => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact Nat.le_refl _
  | consolidation :: rest, s, result, sources, computed => by
    unfold passPendingConsolidations at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    rename_i source found
    split at computed
    · split at computed
      · cases computed
      rename_i recur
      cases computed
      have later := shareSum_passPendingConsolidations late
        (fun c member => sources c (List.mem_cons_of_mem _ member)) recur
      exact later
    split at computed
    · cases computed
      exact Nat.le_refl _
    split at computed
    · cases computed
    rename_i balance held
    split at computed
    · cases computed
    rename_i lowered loweredOk
    split at computed
    · cases computed
    rename_i raised raisedOk
    split at computed
    · cases computed
    rename_i recur
    cases computed
    -- The source is unslashed, has an exit and can withdraw by the next epoch.
    have read := liftAccessor_ok.mp found
    have unslashed : source.slashed = false := by simpa using ‹¬source.slashed = true›
    have withdrawable : source.withdrawableEpoch.toNat ≤ epoch := by
      have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp ‹¬nextEpoch < source.withdrawableEpoch›)
      omega
    obtain ⟨validator, stored, exiting⟩ := sources consolidation List.mem_cons_self
    obtain ⟨inside, atIndex⟩ := Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp read)
    have same : validator = source := by
      rw [Array.getElem?_eq_getElem inside, atIndex] at stored
      exact (Option.some.inj stored).symm
    have loweredEq := liftAccessor_ok.mp loweredOk
    have raisedEq := liftAccessor_ok.mp raisedOk
    have step := shareSum_consolidate read unslashed (same ▸ exiting) withdrawable
      (liftAccessor_ok.mp held) loweredEq raisedEq
    -- The pass keeps the registry, so the other sources still have an exit.
    have kept : raised.validators = s.validators :=
      (increaseBalance_validators raisedEq).trans (decreaseBalance_validators loweredEq)
    have later := shareSum_passPendingConsolidations late (fun c member => by
      rw [kept]
      exact sources c (List.mem_cons_of_mem _ member)) recur
    exact later.trans step

/-- From Electra, the pending consolidations do not raise the rest of the supply potential.

The epoch must be at least the next one, where the pass reads the withdrawable epochs. -/
theorem sharedPotential_processPendingConsolidations {a b : BeaconState preset fork}
    {epoch : Nat} {electra : .pectra ≤ fork}
    (consolidations : PendingConsolidationInvariant config a)
    (late : (getCurrentEpoch a).toNat + 1 ≤ epoch)
    (computed : processPendingConsolidations a electra = .ok b) :
    sharedPotential b epoch ≤ sharedPotential a epoch := by
  have pending := (processPendingConsolidations_effectiveSupply_eq computed).2
  obtain ⟨fits, _, _, _, passed, -, rfl⟩ := processPendingConsolidations_eq computed
  -- The next epoch that the pass reads is the sum, since it fits in 64 bits.
  have next : (getCurrentEpoch a + 1).toNat ≤ epoch := by
    rw [Uint64.toNat_add_of_lt (by simpa using fits)]
    simpa using late
  -- Each source has an exit in the registry.
  have shares := shareSum_passPendingConsolidations next (fun consolidation member =>
    let ⟨validator, found, _, _, exited⟩ := (consolidations electra).2 consolidation member
    ⟨validator, found, exited⟩) passed
  unfold sharedPotential
  rw [pending]
  exact Nat.add_le_add_left shares _

/-! ## The epoch -/

/-- The facts that the steps of an epoch keep.

The invariant of the pending consolidations holds, and each validator has a balance.

The epoch stays the one before the steps. -/
structure EpochShape (config : Config) (current : Epoch) (s : BeaconState preset fork) :
    Prop where
  /-- The invariant of the pending consolidations holds. -/
  consolidations : PendingConsolidationInvariant config s
  /-- Each validator has a balance. -/
  matched : BalancesMatch s
  /-- The state is at the epoch. -/
  epoch : getCurrentEpoch s = current

/-- A stage other than justification keeps the facts.

Every stage keeps the invariant of the pending consolidations and the slot. -/
theorem EpochShape.of_edge {current : Epoch} {stage : EpochStage} {a b : BeaconState preset fork}
    (edge : Edge config checks stage a b) (other : stage ≠ .justification)
    (shape : EpochShape config current a) : EpochShape config current b := by
  refine ⟨edge.pendingConsolidationInvariant shape.consolidations,
    edge.balancesMatch_of_not_justification other shape.matched, ?_⟩
  rw [← shape.epoch]
  simp only [getCurrentEpoch, edge.slot_eq]

/-- Justification, the update of the scores and the rewards keep the facts. -/
theorem EpochShape.head {current : Epoch} {a b : BeaconState preset fork}
    (trace : EpochTrace (action config checks) [.justification, .inactivity, .rewards] a b)
    (shape : EpochShape config current a) : EpochShape config current b := by
  obtain _ | ⟨justifiedOk, trace⟩ := trace
  obtain _ | ⟨scoredOk, trace⟩ := trace
  obtain _ | ⟨rewardedOk, trace⟩ := trace
  cases trace
  rename_i justified scored
  -- Justification changes only the checkpoints and their bits.
  have kept : EpochShape config current justified := by
    rw [processJustificationAndFinalization_eq (action_cases.mp justifiedOk)]
    exact ⟨shape.consolidations, shape.matched, shape.epoch⟩
  exact (kept.of_edge (action_cases.mp scoredOk) nofun).of_edge (action_cases.mp rewardedOk) nofun

/-- A stage after the rewards does not raise the rest of the supply potential.

The epoch must be at least the next one. -/
theorem sharedPotential_edge {current : Epoch} {epoch : Nat} {stage : EpochStage}
    {a b : BeaconState preset fork} (member : stage ∈ stagesAfter .rewards)
    (shape : EpochShape config current a) (late : current.toNat + 1 ≤ epoch)
    (edge : Edge config checks stage a b) : sharedPotential b epoch ≤ sharedPotential a epoch := by
  cases stage
  case justification | inactivity | rewards => exact absurd member (by decide)
  case registry => exact sharedPotential_processRegistryUpdates edge
  case slashings => exact sharedPotential_processSlashings edge
  case pendingDeposits =>
    simp only [Edge] at edge
    split at edge
    · exact sharedPotential_processPendingDeposits shape.matched edge
    · subst edge
      exact Nat.le_refl _
  case pendingConsolidations =>
    simp only [Edge] at edge
    split at edge
    · exact sharedPotential_processPendingConsolidations shape.consolidations
        (by rw [shape.epoch]; exact late) edge
    · subst edge
      exact Nat.le_refl _
  case effectiveBalances => exact sharedPotential_processEffectiveBalanceUpdates edge
  -- The other stages keep the registry, the balances and the queue.
  case payments =>
    have records := edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
    have pending : b.pendingDeposits = a.pendingDeposits := by
      simp only [Edge] at edge
      split at edge
      · rw [processBuilderPendingPayments_eq edge]
      · rw [edge]
    exact Nat.le_of_eq (readsSupply_shared epoch records.1 records.2.1 pending)
  case participation =>
    have records := edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
    have pending : b.pendingDeposits = a.pendingDeposits := by
      simp only [Edge] at edge
      split at edge
      · subst edge
        rfl
      · cases edge
        rfl
    exact Nat.le_of_eq (readsSupply_shared epoch records.1 records.2.1 pending)
  all_goals
    have records := edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
    have load := loadKeptLaws.epochEdge (by exact ⟨nofun, nofun, nofun, nofun⟩)
      (action_cases.mpr edge)
    exact Nat.le_of_eq (readsSupply_shared epoch records.1 records.2.1 load.2)

/-- The stages after the rewards do not raise the rest of the supply potential.

The epoch must be at least the next one. -/
theorem sharedPotential_tail {current : Epoch} {epoch : Nat} {a b : BeaconState preset fork}
    (shape : EpochShape config current a) (late : current.toNat + 1 ≤ epoch)
    (trace : EpochTrace (action config checks) (stagesAfter .rewards) a b) :
    sharedPotential b epoch ≤ sharedPotential a epoch := by
  have carried := trace.transport (fun s t => EpochShape config current s →
      EpochShape config current t ∧ sharedPotential t epoch ≤ sharedPotential s epoch)
    (fun _ shape => ⟨shape, Nat.le_refl _⟩)
    (fun one two shape => by
      obtain ⟨middle, first⟩ := one shape
      obtain ⟨last, second⟩ := two middle
      exact ⟨last, second.trans first⟩)
    (fun stage member _ _ ok shape => by
      have edge := action_cases.mp ok
      refine ⟨shape.of_edge edge ?_, sharedPotential_edge member shape late edge⟩
      rintro rfl
      exact absurd member (by decide))
  exact (carried shape).2

/-- The potential without the slashed balances is at most the supply plus the effective balances.

Each validator has a balance. -/
theorem sharedPotential_le_supply (state : BeaconState preset fork) (epoch : Nat)
    (matched : BalancesMatch state) :
    sharedPotential state epoch ≤
      balanceSum state + pendingDepositSum state + effectiveBalanceSum state := by
  -- The balances, read at each position of the registry, sum to the balances.
  have balances : balanceSum state = ((List.range state.validators.data.size).map fun j =>
      ((state.balances.data[j]?).map (·.toNat)).getD 0).sum := by
    unfold balanceSum
    rw [← matched]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i first second
      simp [Array.getElem?_eq_getElem (by simpa using first)]
  -- Each share is at most the balance plus the effective balance.
  have shares : shareSum state epoch ≤ ((List.range state.validators.data.size).map fun j =>
      ((state.balances.data[j]?).map (·.toNat)).getD 0 +
        ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0).sum := by
    refine sum_map_le_sum_map fun j _ => ?_
    unfold potentialShareAt
    cases state.validators.data[j]? with
    | none => exact Nat.zero_le _
    | some validator =>
      simp only [Option.map_some, Option.getD_some]
      unfold potentialShare
      split
      · exact Nat.zero_le _
      · split <;> omega
  rw [List.sum_map_add, ← balances, ← effectiveBalanceSum_eq_sum_range] at shares
  unfold sharedPotential
  omega

end EthLib.Consensus
