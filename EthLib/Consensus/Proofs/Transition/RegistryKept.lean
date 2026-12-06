module

public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.SlashedPersistence
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.BranchLedger
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.PendingConsolidations
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.Totality.EffectiveBalances

/-!
# Proofs: what a run keeps of the registry

A run keeps each assigned exit epoch and each slash at its registry index.

The withdrawable epoch of a key with an assigned exit only rises, and only for a slashed key.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- What a chain of steps keeps of the registry, at any forks.

Assigned exits stay, and a slash stays.

The withdrawable epoch of a key with an exit set only rises, and only for a slashed key. -/
structure RegistryKept {f g : Fork} (s : BeaconState preset f) (t : BeaconState preset g) :
    Prop where
  life : RegistryLifecycle s t
  slashed : SlashedPersistence s t
  withdrawable : WithdrawableKept s t

/-- Two successive registry transports compose. -/
theorem RegistryKept.trans {f g h : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    {u : BeaconState preset h} (one : RegistryKept s t) (two : RegistryKept t u)
      : RegistryKept s u where
  life := one.life.trans two.life
  slashed := one.slashed.trans two.slashed
  withdrawable i v w found read far := by
    -- The first lifecycle fixes the exit, and the second persistence keeps the slash.
    obtain ⟨m, mFound, step⟩ := one.life.validators i v found
    have mFar : m.exitEpoch ≠ FAR_FUTURE_EPOCH := by rw [step.exitEpoch far]; exact far
    obtain ⟨le1, moved1⟩ := one.withdrawable i v m found mFound far
    obtain ⟨le2, moved2⟩ := two.withdrawable i m w mFound read mFar
    refine ⟨UInt64.le_trans le1 le2, ?_⟩
    rcases moved2 with flag | same
    · exact .inl flag
    · rcases moved1 with flag | same1
      · obtain ⟨w', read', marked⟩ := two.slashed i m mFound flag
        rw [read, Option.some.injEq] at read'
        subst read'
        exact .inl marked
      · exact .inr (same.trans same1)

/-- Equal validator arrays preserve the registry facts. -/
theorem RegistryKept.of_data {f g : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    (same : t.validators.data = s.validators.data) : RegistryKept s t where
  life := .of_data same
  slashed := .of_data same
  withdrawable i v w found read _ := by
    rw [same, found, Option.some.injEq] at read
    subst read
    exact ⟨UInt64.le_refl _, .inr rfl⟩

/-- A step that keeps the lifecycle, the slashes and each withdrawable epoch keeps everything. -/
private theorem RegistryKept.of_withdrawable {f g : Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} (life : RegistryLifecycle s t) (slashed : SlashedPersistence s t)
    (same : ∀ (i : ℕ) (v : Validator), s.validators.data[i]? = some v →
      ∃ w, t.validators.data[i]? = some w ∧ w.withdrawableEpoch = v.withdrawableEpoch) :
    RegistryKept s t where
  life := life
  slashed := slashed
  withdrawable i v w found read _ := by
    obtain ⟨w', read', equal⟩ := same i v found
    rw [read, Option.some.injEq] at read'
    subst read'
    exact ⟨UInt64.le_of_eq equal.symm, .inr equal⟩

/-- The update of the effective balances keeps the withdrawable epoch of each validator. -/
private theorem effectiveUpdates_withdrawable {fork : Fork} {s t : BeaconState preset fork}
    (ok : processEffectiveBalanceUpdates s = .ok t) (i : ℕ) (v : Validator)
    (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧ w.withdrawableEpoch = v.withdrawableEpoch := by
  obtain ⟨_, owned⟩ := processEffectiveBalanceUpdates_owned ok found
  obtain ⟨_, read, -⟩ := processEffectiveBalanceUpdates_effectiveBalance_eq ok found owned
  exact ⟨_, read, rfl⟩

/-- Each epoch stage preserves the registry facts. -/
theorem EpochStage.Edge.registryKept {fork : Fork} {k : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks k s t) : RegistryKept s t := by
  cases k
  case registry =>
    simp only [EpochStage.Edge] at edge
    exact ⟨registryLifecycle_processRegistryUpdates edge,
      .of_frame (frame_processRegistryUpdates edge).toFrame,
      withdrawableKept_processRegistryUpdates edge⟩
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact RegistryKept.of_withdrawable (registryLifecycle_processPendingDeposits edge)
        (.of_frame (frame_processPendingDeposits edge).toFrame)
        fun i v found => ⟨v, processPendingDeposits_getElem? edge i v found, rfl⟩
    · exact edge ▸ RegistryKept.of_data rfl
  case effectiveBalances =>
    simp only [EpochStage.Edge] at edge
    exact RegistryKept.of_withdrawable (registryLifecycle_processEffectiveBalanceUpdates edge)
      (.of_frame (frame_processEffectiveBalanceUpdates edge).toFrame)
      (effectiveUpdates_withdrawable edge)
  all_goals exact RegistryKept.of_data (congrArg (·.data) (edge.validators_eq ⟨nofun,
    nofun, nofun⟩))

/-- A whole epoch transition keeps the registry. -/
private theorem kept_processEpoch {fork : Fork} {s t : BeaconState preset fork}
    (ok : processEpoch config checks s = .ok t) : RegistryKept s t :=
  (processEpoch_trace ok).transport (fun a b => RegistryKept a b)
    (fun _ => RegistryKept.of_data rfl)
    (fun one two => one.trans two)
    (fun _ _ _ _ computed => (EpochStage.action_cases.mp computed).registryKept)

/-- A write that keeps the withdrawable epoch keeps it at every position. -/
private theorem withdrawable_setValidatorAt {fork : Fork} {s t : BeaconState preset fork}
    {i : ℕ} {old v : Validator} (found : getValidatorAt s i = .ok old)
    (set : s.setValidatorAt i v = .ok t) (same : v.withdrawableEpoch = old.withdrawableEpoch)
    (j : ℕ) (u : Validator) (read : s.validators.data[j]? = some u) :
    ∃ w, t.validators.data[j]? = some w ∧ w.withdrawableEpoch = u.withdrawableEpoch := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : s.validators.data[i] = old := by simpa [getValidatorAt, inside] using found
  by_cases here : j = i
  · subst j
    have eq : u = old := by simpa [Array.getElem?_eq_getElem inside, oldEq] using read.symm
    subst u
    exact ⟨v, by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      inside], same⟩
  · exact ⟨u, by simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, here, Ne.symm here] using read, rfl⟩

/-- An upgrade keeps the registry.

The upgrade to Electra writes effective balances and eligibility epochs only.

The upgrade must end before PQ, whose upgrade lowers the exit epochs of unregistered validators.
-/
private theorem kept_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) (early : post.val.fork < .pq) :
    RegistryKept pre.state post.val.state := by
  refine RegistryKept.of_withdrawable (registryLifecycle_upgradeNext ok early)
    (.of_upgradeFrame (upgradeFrame_upgradeNext ok)) ?_
  -- Every upgrade but the one to Electra keeps the validators.
  have ofData (same : post.val.state.validators.data = pre.state.validators.data) :
      ∀ (i : ℕ) (v : Validator), pre.state.validators.data[i]? = some v →
        ∃ w, post.val.state.validators.data[i]? = some w ∧
          w.withdrawableEpoch = v.withdrawableEpoch :=
    fun _ v found => ⟨v, by rw [same]; exact found, rfl⟩
  by_cases electra : .pectra ≤ pre.fork
  · exact ofData (upgradeNext_validators_of_electra electra ok early)
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact ofData (upgradeToAltair_spec upgraded).1
  · subst ok
    exact ofData rfl
  · subst ok
    exact ofData rfl
  · subst ok
    exact ofData rfl
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, -, _, -, _, -, _, -, _, queued, compounded⟩ := upgraded
    -- Each queued entry keeps its withdrawable epoch.
    have first := foldlM_ok_invariant (fun s : BeaconState preset .pectra =>
        ∀ (i : ℕ) (v : Validator), state.validators.data[i]? = some v →
          ∃ w, s.validators.data[i]? = some w ∧ w.withdrawableEpoch = v.withdrawableEpoch)
      (fun a _ b prior step => by
        simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
          Except.ok.injEq] at step
        obtain ⟨validator, found, _, -, _, -, _, set₁, _, set₂, rfl⟩ := step
        obtain ⟨_, rfl⟩ := setBalance_ok set₁
        rw [getValidator_eq_getValidatorAt] at found
        rw [setValidator_eq_setValidatorAt] at set₂
        intro i v read
        obtain ⟨w, middle, same⟩ := prior i v read
        obtain ⟨z, final, same'⟩ :=
          withdrawable_setValidatorAt (old := validator) (by exact found) set₂ rfl i w middle
        exact ⟨z, final, same'.trans same⟩)
      (fun _ v read => ⟨v, read, rfl⟩) queued
    -- The excess balances leave the validators unchanged.
    exact foldlM_ok_invariant (fun s : BeaconState preset .pectra =>
        ∀ (i : ℕ) (v : Validator), state.validators.data[i]? = some v →
          ∃ w, s.validators.data[i]? = some w ∧ w.withdrawableEpoch = v.withdrawableEpoch)
      (fun a _ b prior step => by
        have same : b.validators.data = a.validators.data := by
          unfold queueCompoundingExcess at step
          split at step
          · split at step
            · rw [queueExcessActiveBalance_validators (liftAccessor_ok.mp step)]
            · cases step
              rfl
          · cases step
            rfl
        intro i v read
        obtain ⟨w, middle, equal⟩ := prior i v read
        exact ⟨w, by rw [same]; exact middle, equal⟩)
      first compounded
  all_goals exact absurd (by dsimp only; decide) electra

/-- A slot of a run keeps the registry, when it does not cross into PQ. -/
private theorem kept_slot {u w : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks u = .ok w) (within : PqUncrossed u.fork w.fork) :
    RegistryKept u.state w.state := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  obtain ⟨run, afterEq⟩ := advanceSlot_steps slotOk
  have cachedKept : RegistryKept u.state run.cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact RegistryKept.of_data rfl
  have epochKept : RegistryKept run.cached run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact kept_processEpoch epochedOk
    · rw [same]
      exact RegistryKept.of_data rfl
  have advancedKept : RegistryKept u.state advanced := by
    rw [afterEq]
    exact cachedKept.trans (epochKept.trans (RegistryKept.of_data rfl))
  exact processUpgrades_induction_within (forked := ⟨u.fork, advanced⟩)
    (property := fun z => RegistryKept u.state z.state)
    (fun held more later => held.trans (kept_upgradeNext more later)) advancedKept upgrades within

/-- A block keeps an assigned exit at its epoch and keeps a slashed key slashed.

The withdrawable epoch of a key with an assigned exit can only rise, and only for a slashed key.

The block is a checked signed block that succeeds, with no upgrade due.

Its input has matching validator and balance arrays. -/
private theorem kept_block {fork : Fork} {a t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    {due : upgradeDue config ⟨fork, a⟩ = false}
    {ok : applySignedBlock config checks engine a signed true = .ok t}
    (matched : BalancesMatch a) :
    RegistryKept a t := by
  obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
  have processed := blockRun.processedOk
  have frame := frame_processBlock processed
  refine ⟨registryLifecycle_processBlock processed, .of_frame frame, ?_⟩
  exact Run.withdrawableKept_of_same_epoch (Run.nil.snoc (Step.block engine signed due ok))
    (by simp only [getCurrentEpoch, frame.slot]) matched

/-- A run keeps an assigned exit at its epoch and keeps a slashed key slashed.

The withdrawable epoch of a key with an assigned exit can only rise, and only for a slashed key.

The state invariant holds at the start.

The run must not cross into PQ, whose upgrade lowers the exit epochs of unregistered validators.
-/
theorem Run.registryKept {x y : ForkedBeaconState preset}
    (holds : Invariant x.state) (tail : Run config checks x y)
    (within : PqUncrossed x.fork y.fork) :
    RegistryKept x.state y.state := by
  induction tail with
  | nil => exact RegistryKept.of_data rfl
  | @snoc middle last pre step ih =>
    obtain ⟨preWithin, stepWithin⟩ :=
      within_pq_split (fork_le_of_chainSteps pre.chainSteps) step.chainStep.fork_le within
    refine (ih preWithin).trans ?_
    cases step with
    | slot ok => exact kept_slot ok stepWithin
    | block engine signed due ok =>
      -- The invariant at the block's input gives matching validator and balance arrays.
      exact kept_block (engine := engine) (signed := signed) (due := due) (ok := ok)
        (pre.invariant holds).balancesMatch

end EthLib.Consensus
