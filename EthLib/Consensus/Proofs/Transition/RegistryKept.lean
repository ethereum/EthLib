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
# Proofs: what a run keeps of the registry from Electra

A run from Electra keeps each assigned exit epoch and each slash at its registry index.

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

/-- Each epoch stage from Electra preserves the registry facts. -/
theorem EpochStage.Edge.registryKept {fork : Fork} {k : EpochStage} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (edge : EpochStage.Edge config checks k s t) : RegistryKept
      s t := by
  cases k
  case registry =>
    simp only [EpochStage.Edge] at edge
    exact ⟨registryLifecycle_processRegistryUpdates edge,
      .of_frame (frame_processRegistryUpdates edge).toFrame,
      withdrawableKept_processRegistryUpdates electra edge⟩
  case pendingDeposits =>
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact RegistryKept.of_withdrawable (registryLifecycle_processPendingDeposits edge)
      (.of_frame (frame_processPendingDeposits edge).toFrame)
      fun i v found => ⟨v, processPendingDeposits_getElem? edge i v found, rfl⟩
  case effectiveBalances =>
    simp only [EpochStage.Edge] at edge
    exact RegistryKept.of_withdrawable (registryLifecycle_processEffectiveBalanceUpdates edge)
      (.of_frame (frame_processEffectiveBalanceUpdates edge).toFrame)
      (effectiveUpdates_withdrawable edge)
  all_goals exact RegistryKept.of_data (congrArg (·.data) (edge.validators_eq ⟨nofun,
    nofun, nofun⟩))

/-- From Electra, a whole epoch transition keeps the registry. -/
private theorem kept_processEpoch {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (ok : processEpoch config checks s = .ok t) : RegistryKept s t :=
  (processEpoch_trace ok).transport (fun a b => RegistryKept a b)
    (fun _ => RegistryKept.of_data rfl)
    (fun one two => one.trans two)
    (fun _ _ _ _ computed => (EpochStage.action_cases.mp computed).registryKept electra)

/-- From Electra, a slot of a run keeps the registry. -/
private theorem kept_slot {u w : ForkedBeaconState preset} (electra : .pectra ≤ u.fork)
    (ok : advanceSlotAcross config checks u = .ok w) : RegistryKept u.state w.state := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  obtain ⟨_, cached, epoched, _, cachedOk, epochedOk, afterEq⟩ := advanceSlot_ok slotOk
  have cachedKept : RegistryKept u.state cached := by
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact RegistryKept.of_data rfl
  have epochKept : RegistryKept cached epoched := by
    unfold epochIfLast at epochedOk
    split at epochedOk
    · exact kept_processEpoch electra epochedOk
    · simp only [pure, Except.pure, Except.ok.injEq] at epochedOk
      exact epochedOk ▸ RegistryKept.of_data rfl
  have advancedKept : RegistryKept u.state advanced := by
    rw [afterEq]
    exact cachedKept.trans (epochKept.trans (RegistryKept.of_data rfl))
  -- Each upgrade from Electra keeps the validators as the same sequence.
  exact (processUpgrades_induction (forked := ⟨u.fork, advanced⟩)
    (property := fun z => .pectra ≤ z.fork ∧ RegistryKept u.state z.state)
    (fun {_ post} held more => ⟨Nat.le_trans held.1 (Nat.le_of_lt post.property),
      held.2.trans (RegistryKept.of_data (upgradeNext_validators_of_electra held.1 more))⟩)
    ⟨electra, advancedKept⟩ upgrades).2

/-- A block keeps an assigned exit at its epoch and keeps a slashed key slashed.

The withdrawable epoch of a key with an assigned exit can only rise, and only for a slashed key.

The block is a checked signed block that succeeds from Electra, with no upgrade due.

Its input has matching validator and balance arrays. -/
private theorem kept_block {fork : Fork} {a t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    {due : upgradeDue config ⟨fork, a⟩ = false}
    {ok : applySignedBlock config checks engine a signed true = .ok t}
    (electra : .pectra ≤ fork) (matched : BalancesMatch a) :
    RegistryKept a t := by
  have processed := (applySignedBlock_ok ok).2.1
  have frame := frame_processBlock processed
  refine ⟨registryLifecycle_processBlock processed, .of_frame frame, ?_⟩
  exact Run.withdrawableKept_of_same_epoch (Run.nil.snoc (Step.block engine signed due ok))
    electra (by simp only [getCurrentEpoch, frame.slot]) matched

/-- A run keeps an assigned exit at its epoch and keeps a slashed key slashed.

The withdrawable epoch of a key with an assigned exit can only rise, and only for a slashed key.

The state invariant holds at the start, at or after Electra. -/
theorem Run.registryKept {x y : ForkedBeaconState preset}
    (holds : Invariant x.state) (electra : .pectra ≤ x.fork) (tail : Run config checks x y) :
    RegistryKept x.state y.state := by
  induction tail with
  | nil => exact RegistryKept.of_data rfl
  | @snoc middle last pre step ih =>
    have electraMiddle : .pectra ≤ middle.fork :=
      Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
    refine ih.trans ?_
    cases step with
    | slot ok => exact kept_slot electraMiddle ok
    | block engine signed due ok =>
      -- The invariant at the block's input gives matching validator and balance arrays.
      exact kept_block (engine := engine) (signed := signed) (due := due) (ok := ok)
        electraMiddle (pre.invariant holds).balancesMatch

end EthLib.Consensus
