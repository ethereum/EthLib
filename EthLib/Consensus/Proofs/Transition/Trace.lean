module

public import EthLib.Consensus.Proofs.Transition.Chain
public import EthLib.Consensus.Transition.Genesis
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Genesis
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.PayloadInputs

/-!
# Proofs: a trace of the steps of a chain, with their inputs

A step of a chain says that one state follows from another, but it does not keep the block.

A run keeps each step with its inputs: the slot step, or the signed block and its engine.

So a theorem about a run can name the blocks of that run and the attestations in them.

Each step of a run is a step of a chain, so the invariants of chains hold along a run.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A genesis state built from deposits.

It need not be valid for launch. -/
def Genesis (config : Config) (checks : SignatureChecks) (g : ForkedBeaconState preset) : Prop :=
  ∃ hash time deposits phase0,
    initializeBeaconStateFromEth1 config checks hash time deposits phase0 = .ok g.state

/-- A genesis state built from deposits is at Phase 0. -/
theorem Genesis.phase0 {g : ForkedBeaconState preset} (genesis : Genesis config checks g) :
    g.fork = .phase0 :=
  let ⟨_, _, _, phase0, _⟩ := genesis
  phase0

/-- A genesis state built from deposits is before Altair. -/
theorem Genesis.before {g : ForkedBeaconState preset} (genesis : Genesis config checks g) :
    g.fork < .altair :=
  lt_altair_of_phase0 genesis.phase0

/-- A genesis state valid for launch has at least the minimum count of active validators. -/
theorem Genesis.active_of_isValidGenesisState {g : ForkedBeaconState preset}
    -- The state is built at Phase 0 from an eth1 block and deposits.
    (genesis : Genesis config checks g)
    -- The candidate genesis state passes the launch check.
    (valid : isValidGenesisState config g.state = true) :
    -- The active validators at the current epoch meet the minimum launch count.
    config.MIN_GENESIS_ACTIVE_VALIDATOR_COUNT.toNat ≤
      (getActiveValidatorIndices g.state (getCurrentEpoch g.state)).length := by
  obtain ⟨_, _, _, _, computed⟩ := genesis
  exact initializeBeaconStateFromEth1_active_of_isValidGenesisState computed valid

private theorem header_deposit {fork : Fork} {before after : BeaconState preset fork}
    {early : fork < .hegota} {deposit : Deposit}
    (ok : processDeposit config checks early before deposit = .ok after) :
    after.latestBlockHeader = before.latestBlockHeader := by
  obtain ⟨_, _, _, _, applied⟩ := processDeposit_ok ok
  exact (frame_applyDeposit applied).latestBlockHeader

/-- A genesis state built from deposits has its latest block header at slot zero.

The state root of that header is zero. -/
theorem genesis_header {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) :
    g.state.latestBlockHeader.slot = 0 ∧
      g.state.latestBlockHeader.stateRoot = Vector.replicate 32 0 := by
  obtain ⟨hash, time, deposits, phase0, initialized⟩ := genesis
  obtain ⟨time, root, deposited, activated, finalRoot, dep, act, stateEq⟩ :=
    initializeBeaconStateFromEth1_ok initialized
  have depositedHeader : deposited.latestBlockHeader =
      (emptyGenesisState config (lt_altair_of_phase0 phase0) time hash deposits.size.toUInt64
        root).latestBlockHeader :=
    foldlM_ok_invariant (fun s => s.latestBlockHeader =
      (emptyGenesisState config (lt_altair_of_phase0 phase0) time hash deposits.size.toUInt64
        root).latestBlockHeader)
      (fun _ _ _ same ok => by
        simp only [genesisDeposit, bind_ok_iff] at ok
        obtain ⟨_, _, ok⟩ := ok
        exact (header_deposit ok).trans same) rfl dep
  have activatedHeader : activated.latestBlockHeader = deposited.latestBlockHeader :=
    foldlM_ok_invariant (fun s => s.latestBlockHeader = deposited.latestBlockHeader)
      (fun _ _ _ same ok => by
        obtain ⟨_, _, -, -, -, set⟩ := activateAtGenesis_ok_iff.mp ok
        exact (payloadInputs_setValidatorAt set).latestBlockHeader.trans same) rfl act
  rw [stateEq]
  change activated.latestBlockHeader.slot = 0 ∧
    activated.latestBlockHeader.stateRoot = Vector.replicate 32 0
  rw [activatedHeader, depositedHeader]
  exact ⟨rfl, rfl⟩

/-- One step of a run: a slot, or a signed block applied with its state root checked. -/
inductive Step (config : Config) (checks : SignatureChecks) :
    ForkedBeaconState preset → ForkedBeaconState preset → Type where
  | slot {before after} (ok : advanceSlotAcross config checks before = .ok after) :
      Step config checks before after
  | block {fork : Fork} {before after : BeaconState preset fork}
      (engine : ExecutionEngine preset fork) (signed : SignedBeaconBlock preset fork)
      -- A block step of a run is applied on a state with no upgrade due.
      (due : upgradeDue config ⟨fork, before⟩ = false)
      (ok : applySignedBlock config checks engine before signed true = .ok after) :
      Step config checks ⟨fork, before⟩ ⟨fork, after⟩

/-- A sequence of steps from `first`, which keeps the input of each step. -/
inductive Run (config : Config) (checks : SignatureChecks) (first : ForkedBeaconState preset) :
    ForkedBeaconState preset → Type where
  | nil : Run config checks first first
  | snoc {middle last} (pre : Run config checks first middle)
      (step : Step config checks middle last) : Run config checks first last

/-- The steps of `pre`, then the steps of `tail`. -/
def Run.append {first middle last : ForkedBeaconState preset}
    (pre : Run config checks first middle) (tail : Run config checks middle last) :
    Run config checks first last :=
  match tail with
  | .nil => pre
  | .snoc tail step => .snoc (pre.append tail) step

/-- A step is in a run, with its inputs, not only its two states. -/
inductive Run.Contains {first : ForkedBeaconState preset} :
    {last before after : ForkedBeaconState preset} → Run config checks first last →
      Step config checks before after → Prop where
  | last {middle after} (pre : Run config checks first middle)
      (step : Step config checks middle after) : Contains (.snoc pre step) step
  | earlier {middle last before after} {pre : Run config checks first middle}
      {step : Step config checks before after} (member : Contains pre step)
      (next : Step config checks middle last) : Contains (.snoc pre next) step

/-- A step of a run is a step of a chain. -/
theorem Step.chainStep {x y : ForkedBeaconState preset} (step : Step config checks x y) :
    ChainStep config checks x y := by
  cases step with
  | slot ok => exact .slot ok
  | block engine signed _ ok => exact .block engine signed true ok

/-- A step that crosses an epoch is the slot that ends it: a block keeps the slot. -/
theorem Step.eq_slot_of_crossing {x y : ForkedBeaconState preset} (step : Step config checks x y)
    (crossing : getCurrentEpoch x.state < getCurrentEpoch y.state) :
    ∃ ok : advanceSlotAcross config checks x = .ok y, step = .slot ok := by
  cases step with
  | slot ok => exact ⟨ok, rfl⟩
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact absurd (by simp only [getCurrentEpoch, (frame_processBlock
      blockRun.processedOk).slot]) (UInt64.ne_of_lt crossing).symm

/-- A run is a sequence of steps of a chain. -/
theorem Run.chainSteps {x y : ForkedBeaconState preset} (run : Run config checks x y) :
    Relation.ReflTransGen (ChainStep config checks) x y := by
  induction run with
  | nil => exact .refl
  | snoc _ step ih => exact ih.tail step.chainStep

/-- After a run from the start, the rest of a span that does not cross into PQ does not either. -/
theorem Run.pqUncrossed_suffix {x middle y : ForkedBeaconState preset}
    (pre : Run config checks x middle) (within : PqUncrossed x.fork y.fork) :
    PqUncrossed middle.fork y.fork :=
  within.suffix (fork_le_of_chainSteps pre.chainSteps)

/-- Before a run to the end, the start of a span that does not cross into PQ does not either. -/
theorem Run.pqUncrossed_prefix {x middle y : ForkedBeaconState preset}
    (tail : Run config checks middle y) (within : PqUncrossed x.fork y.fork) :
    PqUncrossed x.fork middle.fork :=
  within.prefix (fork_le_of_chainSteps tail.chainSteps)

/-- A state of a run from genesis is before PQ when its epoch is before the PQ fork epoch. -/
theorem Run.beforePq {g x : ForkedBeaconState preset} (run : Run config checks g x)
    (genesis : Genesis config checks g)
    (early : (getCurrentEpoch x.state).toNat < config.PQ_FORK_EPOCH.toNat) : x.fork < .pq :=
  fork_lt_pq_of_epoch run.chainSteps (Nat.lt_trans genesis.before (by decide)) early

/-- The first state of a run is before PQ when its last state is before Gloas. -/
theorem Run.fork_lt_pq_of_lt_gloas {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (early : y.fork < .glamsterdam) : x.fork < .pq :=
  Nat.lt_of_le_of_lt (fork_le_of_chainSteps run.chainSteps) (Nat.lt_trans early (by decide))

/-- The first state of a run is before PQ when its last state is. -/
theorem Run.fork_lt_pq_of_lt_pq {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (beforePq : y.fork < .pq) : x.fork < .pq :=
  Nat.lt_of_le_of_lt (fork_le_of_chainSteps run.chainSteps) beforePq

/-- Prepending the empty run leaves a run unchanged. -/
theorem Run.nil_append {x y : ForkedBeaconState preset} (r : Run config checks x y) :
    Run.nil.append r = r := by
  induction r with
  | nil => rfl
  | snoc r step ih => exact congrArg (fun run => run.snoc step) ih

/-- Appending runs is associative. -/
theorem Run.append_assoc {a b c d : ForkedBeaconState preset} (one : Run config checks a b)
    (two : Run config checks b c) (three : Run config checks c d) :
    one.append (two.append three) = (one.append two).append three := by
  induction three with
  | nil => rfl
  | snoc three step ih => exact congrArg (fun run => run.snoc step) ih

/-- A run split at a step is the run before it and the run from the step. -/
theorem Run.snoc_append_eq {x a b c : ForkedBeaconState preset}
    (pre : Run config checks x a) (step : Step config checks a b)
    (post : Run config checks b c) :
    (pre.snoc step).append post = pre.append ((Run.nil.snoc step).append post) := by
  rw [Run.append_assoc]
  rfl

/-- A run from a state without a property to a state with it splits at a step that gains it. -/
theorem Run.split_at_flip {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (P : ForkedBeaconState preset → Prop) (missing : ¬P x) (held : P y) :
    ∃ (m n : ForkedBeaconState preset) (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n y),
      tail = (pre.snoc step).append post ∧ ¬P m ∧ P n := by
  induction tail with
  | nil => exact absurd held missing
  | @snoc middle last pre step ih =>
    by_cases inside : P middle
    · obtain ⟨m, n, a, one, rest, split, hm, hn⟩ := ih inside
      refine ⟨m, n, a, one, rest.snoc step, ?_, hm, hn⟩
      rw [split]
      rfl
    · exact ⟨middle, last, pre, step, .nil, rfl, inside, held⟩

/-- One step of a chain moves the current epoch on by at most one. -/
theorem ChainStep.epoch_le_succ {a b : ForkedBeaconState preset}
    (step : ChainStep config checks a b) :
    (getCurrentEpoch b.state).toNat ≤ (getCurrentEpoch a.state).toNat + 1 := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    simp only [processUpgrades_slot upgrades, advanceSlot_slot slotOk]
    rw [Nat.succ_div]
    split <;> omega
  | block engine signed validate ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    simp only [getCurrentEpoch, (frame_processBlock blockRun.processedOk).slot]
    exact Nat.le_succ _

/-- A run from an epoch to a later one has a slot step that leaves a given epoch between them. -/
theorem Run.cross_split {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (k : Nat) (low : (getCurrentEpoch x.state).toNat ≤ k)
    (high : k < (getCurrentEpoch y.state).toNat) :
    ∃ (z n : ForkedBeaconState preset) (pre : Run config checks x z)
      (ok : advanceSlotAcross config checks z = .ok n) (rest : Run config checks n y),
      tail = (pre.snoc (Step.slot ok)).append rest ∧ (getCurrentEpoch z.state).toNat = k ∧
        (getCurrentEpoch n.state).toNat = k + 1 := by
  obtain ⟨m, n, pre, step, post, split, hm, hn⟩ :=
    Run.split_at_flip tail (fun z => k < (getCurrentEpoch z.state).toNat) (by omega) high
  have bound := step.chainStep.epoch_le_succ
  have crossing : getCurrentEpoch m.state < getCurrentEpoch n.state :=
    UInt64.lt_iff_toNat_lt.mpr (by omega)
  obtain ⟨ok, rfl⟩ := step.eq_slot_of_crossing crossing
  exact ⟨m, n, pre, ok, post, split, by omega, by omega⟩

/-- A run that starts at or before an epoch and ends at or after it passes a state of that epoch. -/
theorem Run.exists_epoch_split {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (k : Nat)
    (low : (getCurrentEpoch x.state).toNat ≤ k) (high : k ≤ (getCurrentEpoch y.state).toNat) :
    ∃ (z : ForkedBeaconState preset) (pre : Run config checks x z) (post : Run config checks z y),
      (getCurrentEpoch z.state).toNat = k ∧ tail = pre.append post := by
  by_cases last : k = (getCurrentEpoch y.state).toNat
  · exact ⟨y, tail, .nil, last.symm, rfl⟩
  · obtain ⟨z, n, pre, ok, rest, split, hz, -⟩ := Run.cross_split tail k low (by omega)
    exact ⟨z, pre, (Run.nil.snoc (Step.slot ok)).append rest, hz,
      split.trans (pre.snoc_append_eq (Step.slot ok) rest)⟩

/-- A step of two appended runs is a step of one of them. -/
theorem Run.contains_append {g x y u v : ForkedBeaconState preset}
    (pre : Run config checks g x) (tail : Run config checks x y)
    (step : Step config checks u v) :
    (pre.append tail).Contains step ↔ pre.Contains step ∨ tail.Contains step := by
  induction tail with
  | nil =>
    constructor
    · exact Or.inl
    · rintro (member | member)
      · exact member
      · cases member
  | snoc tail next ih =>
    constructor
    · intro member
      cases member with
      | last => exact .inr (.last _ _)
      | earlier member =>
        rcases ih.mp member with member | member
        · exact .inl member
        · exact .inr (.earlier member next)
    · rintro (member | member)
      · exact .earlier (ih.mpr (.inl member)) next
      · cases member with
        | last => exact .last _ _
        | earlier member => exact .earlier (ih.mpr (.inr member)) next

/-- A step of a run splits it into the run before the step, the step and the run after it. -/
theorem Run.contains_split {g a x y : ForkedBeaconState preset}
    (run : Run config checks g a) (step : Step config checks x y) (member : run.Contains step) :
    ∃ (pre : Run config checks g x) (post : Run config checks y a),
      run = (pre.snoc step).append post := by
  induction member with
  | last pre step => exact ⟨pre, .nil, rfl⟩
  | earlier member next ih =>
    obtain ⟨pre, post, same⟩ := ih
    exact ⟨pre, post.snoc next, congrArg (fun run => run.snoc next) same⟩

/-- Each step of a run starts with 64-bit registry positions when the run ends with them.

The registry only grows along a run. -/
theorem Run.steps_indexable {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (indexable : y.state.RegistryIndexable) :
    ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w), tail.Contains step →
      u.state.RegistryIndexable := fun step member =>
  let ⟨_, post, _⟩ := tail.contains_split step member
  Nat.le_trans (registryGrows_of_chainSteps (.head step.chainStep post.chainSteps)) indexable

/-- Each step of a run starts at the fork of the first state of the run or a later one. -/
theorem Run.fork_le_of_contains {x y u w : ForkedBeaconState preset}
    (run : Run config checks x y) {step : Step config checks u w} (member : run.Contains step) :
    x.fork ≤ u.fork :=
  let ⟨pre, _, _⟩ := run.contains_split step member
  fork_le_of_chainSteps pre.chainSteps

/-- A step of a run starts at a fork no later than the fork of the last state of the run. -/
theorem Run.fork_le_last_of_contains {g a x y : ForkedBeaconState preset}
    (run : Run config checks g a) {step : Step config checks x y} (member : run.Contains step) :
    x.fork ≤ a.fork := by
  obtain ⟨-, post, -⟩ := run.contains_split step member
  exact Nat.le_trans step.chainStep.fork_le (fork_le_of_chainSteps post.chainSteps)

/-- Two steps of a run are one step, or one of them comes before the other.

A run then leads from the last state of the earlier step to the first state of the later one. -/
theorem Run.contains_same_or_before {x y u₁ v₁ u₂ v₂ : ForkedBeaconState preset}
    {run : Run config checks x y} {one : Step config checks u₁ v₁}
    {two : Step config checks u₂ v₂} (first : run.Contains one) (second : run.Contains two) :
    (u₁ = u₂ ∧ v₁ = v₂ ∧ HEq one two) ∨ Nonempty (Run config checks v₁ u₂) ∨
      Nonempty (Run config checks v₂ u₁) := by
  obtain ⟨pre, post, rfl⟩ := run.contains_split two second
  rcases (Run.contains_append _ post one).mp first with inPre | inPost
  · cases inPre with
    | last => exact .inl ⟨rfl, rfl, HEq.rfl⟩
    | earlier inner =>
      obtain ⟨-, middle, -⟩ := pre.contains_split one inner
      exact .inr (.inl ⟨middle⟩)
  · obtain ⟨between, -, -⟩ := post.contains_split one inPost
    exact .inr (.inr ⟨between⟩)

/-- A step that leaves an epoch at or after that of `x` lies on the part of a run after `x`. -/
theorem Run.contains_append_right_of_le_epoch {g x y u v : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    {step : Step config checks u v} (member : (shared.append tail).Contains step)
    (moves : getCurrentEpoch u.state < getCurrentEpoch v.state)
    (late : getCurrentEpoch x.state ≤ getCurrentEpoch u.state) : tail.Contains step := by
  rcases (Run.contains_append shared tail step).mp member with before | after
  · -- Before `x`, the step ends at most at the epoch of `x`, so it cannot leave one from there.
    obtain ⟨-, post, -⟩ := shared.contains_split step before
    have ends := currentEpoch_le_of_chainSteps post.chainSteps
    exact absurd (UInt64.lt_of_lt_of_le moves ends) (UInt64.not_lt.mpr late)
  · exact after

namespace DirectSafety.Apriori.Internal

/-- A segment of a run that starts in an epoch either stays in it or ends it with one slot. -/
theorem segment_slot_cases
    -- The segment `mid`, a run from `m` to `n`.
    {m n : ForkedBeaconState preset} (mid : Run config checks m n)
    -- Every step of the segment starts at the epoch of `m`.
    (starts : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      mid.Contains step → getCurrentEpoch u.state = getCurrentEpoch m.state) :
    -- Either the segment ends in the epoch of `m`.
    getCurrentEpoch n.state = getCurrentEpoch m.state ∨
      -- Or it is an inner run to some `u`, then the slot step from `u` to `n`.
      ∃ (u : ForkedBeaconState preset) (inner : Run config checks m u)
        (boundary : advanceSlotAcross config checks u = .ok n),
        mid = inner.snoc (.slot boundary) ∧
        -- That slot starts in the epoch of `m`.
        getCurrentEpoch u.state = getCurrentEpoch m.state ∧
        -- And it ends in a later epoch.
        getCurrentEpoch u.state < getCurrentEpoch n.state := by
  by_cases same : getCurrentEpoch n.state = getCurrentEpoch m.state
  · exact .inl same
  right
  cases mid with
  | nil => exact absurd rfl same
  | @snoc u _ inner step =>
  have uEpoch : getCurrentEpoch u.state = getCurrentEpoch m.state := starts step (.last _ _)
  have crossing : getCurrentEpoch u.state < getCurrentEpoch n.state :=
    UInt64.lt_of_le_of_ne step.chainStep.currentEpoch_le
      (fun equal => same (equal.symm.trans uEpoch))
  -- The last step leaves the epoch, so it is the slot that ends it.
  obtain ⟨boundary, rfl⟩ := step.eq_slot_of_crossing crossing
  exact ⟨u, inner, boundary, rfl, uEpoch, crossing⟩

/-- A step of a run splits it, and its input epoch is at most the run's end epoch, at every fork. -/
theorem Run.contains_step_split_epoch {x y u v : ForkedBeaconState preset}
    {tail : Run config checks x y} {step : Step config checks u v} (member : tail.Contains step) :
    ∃ (pre : Run config checks x u) (post : Run config checks v y),
      tail = (pre.snoc step).append post ∧
        (getCurrentEpoch u.state).toNat ≤ (getCurrentEpoch y.state).toNat := by
  obtain ⟨pre, post, split⟩ := tail.contains_split step member
  exact ⟨pre, post, split, UInt64.le_iff_toNat_le.mp
    (currentEpoch_le_of_chainSteps ((Run.nil.snoc step).append post).chainSteps)⟩

/-- A step of a pre-Gloas run is pre-Gloas, and its input epoch is at most the run's end epoch. -/
theorem Run.contains_step_facts {x y u v : ForkedBeaconState preset}
    {tail : Run config checks x y} {step : Step config checks u v} (member : tail.Contains step)
    (early : y.fork < .glamsterdam) :
    ∃ (pre : Run config checks x u) (post : Run config checks v y),
      tail = (pre.snoc step).append post ∧ u.fork < .glamsterdam ∧
        (getCurrentEpoch u.state).toNat ≤ (getCurrentEpoch y.state).toNat := by
  obtain ⟨pre, post, split, epoch⟩ := Run.contains_step_split_epoch member
  exact ⟨pre, post, split, Nat.lt_of_le_of_lt
    (Nat.le_trans step.chainStep.fork_le (fork_le_of_chainSteps post.chainSteps)) early, epoch⟩

end DirectSafety.Apriori.Internal

/-- The number of block steps of a run. -/
def Run.blockCount {first last : ForkedBeaconState preset} :
    Run config checks first last → Nat
  | .nil => 0
  | .snoc pre (.slot _) => pre.blockCount
  | .snoc pre (.block ..) => pre.blockCount + 1

/-- The blocks of two runs in sequence are the blocks of each. -/
theorem Run.blockCount_append {a b c : ForkedBeaconState preset}
    (pre : Run config checks a b) (tail : Run config checks b c) :
    (pre.append tail).blockCount = pre.blockCount + tail.blockCount := by
  induction tail with
  | nil => rfl
  | snoc tail step ih =>
    cases step <;> simp only [Run.append, Run.blockCount, ih, Nat.add_assoc]

/-- The values that `f` gives at each step of a run, in the order of the steps. -/
def Run.stepList {γ : Type}
    (f : ∀ {x y : ForkedBeaconState preset}, Step config checks x y → List γ)
    {first : ForkedBeaconState preset} :
    {last : ForkedBeaconState preset} → Run config checks first last → List γ
  | _, .nil => []
  | _, .snoc pre step => pre.stepList f ++ f step

/-- The values of two runs in sequence are the values of each, in order. -/
theorem Run.stepList_append {γ : Type}
    (f : ∀ {x y : ForkedBeaconState preset}, Step config checks x y → List γ)
    {a b c : ForkedBeaconState preset} (pre : Run config checks a b)
    (tail : Run config checks b c) :
    (pre.append tail).stepList f = pre.stepList f ++ tail.stepList f := by
  induction tail with
  | nil => simp [Run.append, Run.stepList]
  | snoc tail step ih => simp [Run.append, Run.stepList, ih]

/-- The values that `f` gives at a step that a run contains are values of the run. -/
theorem Run.mem_stepList_of_contains {γ : Type}
    (f : ∀ {x y : ForkedBeaconState preset}, Step config checks x y → List γ)
    {first last before after : ForkedBeaconState preset} {run : Run config checks first last}
    {step : Step config checks before after} (member : run.Contains step) {value : γ}
    (inStep : value ∈ f step) : value ∈ run.stepList f := by
  induction member with
  | last pre step => exact List.mem_append_right _ inStep
  | earlier member next ih => exact List.mem_append_left _ (ih inStep)

/-- Each value of a run is a value that `f` gives at some step of the run. -/
theorem Run.exists_of_mem_stepList {γ : Type}
    (f : ∀ {x y : ForkedBeaconState preset}, Step config checks x y → List γ)
    {first : ForkedBeaconState preset} :
    ∀ {last : ForkedBeaconState preset} {run : Run config checks first last} {value : γ},
      value ∈ run.stepList f →
        ∃ (x y : ForkedBeaconState preset) (step : Step config checks x y),
          run.Contains step ∧ value ∈ f step
  | _, .nil, _, member => by simp [Run.stepList] at member
  | _, .snoc pre step, _, member => by
    rcases List.mem_append.mp member with earlier | last
    · obtain ⟨x, y, earlierStep, contained, inStep⟩ := Run.exists_of_mem_stepList f earlier
      exact ⟨x, y, earlierStep, .earlier contained step, inStep⟩
    · exact ⟨_, _, step, .last pre step, last⟩

/-- Each value of a run's list has a property, when `f` gives no value at a slot. -/
theorem Run.of_mem_stepList
    -- The values have the type `γ`.
    {γ : Type}
    -- The function `f` lists values for each step, and `P` is a property of values.
    (f : ∀ {x y : ForkedBeaconState preset}, Step config checks x y → List γ) {P : γ → Prop}
    -- Assume that `f` gives no value at a slot.
    (slot : ∀ {x y : ForkedBeaconState preset} (ok : advanceSlotAcross config checks x = .ok y),
      f (.slot ok) = [])
    -- Assume that each value that `f` gives at a block has the property.
    (each : ∀ {fork : Fork} {before after : BeaconState preset fork}
      (engine : ExecutionEngine preset fork) (signed : SignedBeaconBlock preset fork)
      (due : upgradeDue config ⟨fork, before⟩ = false)
      (ok : applySignedBlock config checks engine before signed true = .ok after),
      ∀ value ∈ f (.block engine signed due ok), P value)
    -- A run and a value.
    {first last : ForkedBeaconState preset} {run : Run config checks first last} {value : γ}
    -- The value is in the list of the run.
    (member : value ∈ run.stepList f) :
    -- The value has the property.
    P value := by
  obtain ⟨_, _, step, -, inStep⟩ := Run.exists_of_mem_stepList f member
  cases step with
  | slot ok => simp [slot ok] at inStep
  | block engine signed due ok => exact each engine signed due ok _ inStep

/-- A run gives at most `bound` values for each of its blocks, when `f` gives none at a slot. -/
theorem Run.length_stepList_le {γ : Type}
    -- The function `f` lists values for each step, and `bound` is a count of values.
    (f : ∀ {x y : ForkedBeaconState preset}, Step config checks x y → List γ) (bound : Nat)
    -- Assume that `f` gives no value at a slot.
    (slot : ∀ {x y : ForkedBeaconState preset} (ok : advanceSlotAcross config checks x = .ok y),
      f (.slot ok) = [])
    -- Assume that `f` gives at most `bound` values at each block.
    (each : ∀ {fork : Fork} {before after : BeaconState preset fork}
      (engine : ExecutionEngine preset fork) (signed : SignedBeaconBlock preset fork)
      (due : upgradeDue config ⟨fork, before⟩ = false)
      (ok : applySignedBlock config checks engine before signed true = .ok after),
      (f (.block engine signed due ok)).length ≤ bound)
    {first : ForkedBeaconState preset} :
    -- The bound holds for every run from `first`.
    ∀ {last : ForkedBeaconState preset} (run : Run config checks first last),
      -- The list of the run has at most `bound` values for each block of the run.
      (run.stepList f).length ≤ run.blockCount * bound
  | _, .nil => by simp [Run.stepList]
  | _, .snoc pre step => by
    have earlier := Run.length_stepList_le f bound slot each pre
    cases step with
    | slot ok => simpa [Run.stepList, Run.blockCount, slot ok] using earlier
    | block engine signed due ok =>
      have here := each engine signed due ok
      simp only [Run.stepList, Run.blockCount, List.length_append, Nat.add_mul, Nat.one_mul]
      omega

/-- A run of empty slots, when the last of them stays before the next fork. -/
private theorem run_of_advanceSlots
    -- A fork and a count of slots.
    {fork : Fork} (count : Nat)
    -- The states before and after the slots.
    {state after : BeaconState preset fork}
    -- The empty slots take `state` to `after`.
    (advanced : advanceSlots config checks count state = .ok after)
    -- The slot of `after` is before the first slot of the next fork, if any.
    (before : ∀ next ∈ config.nextConsensusFork fork,
      after.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    -- There is a run from `state` to `after`, and it has no block step.
    ∃ run : Run config checks ⟨fork, state⟩ ⟨fork, after⟩, run.blockCount = 0 ∧
      -- For each state `mid` that the first `k < count` slots reach.
      ∀ k < count, ∀ {mid : BeaconState preset fork},
        advanceSlots config checks k state = .ok mid →
        -- The run contains the slot step from `mid`, so an epoch call can name it.
        ∃ (stepped : ForkedBeaconState preset)
          (across : advanceSlotAcross config checks ⟨fork, mid⟩ = .ok stepped),
          run.Contains (.slot across) := by
  induction count generalizing state with
  | zero =>
    cases advanced
    exact ⟨.nil, rfl, fun k below => absurd below (Nat.not_lt_zero k)⟩
  | succ count ih =>
    obtain ⟨next, stepped, rest⟩ := bind_ok_iff.mp advanced
    have slotsEq := advanceSlots_slot count rest
    have nextSlot := advanceSlot_slot stepped
    -- No upgrade is due at the slot the step reaches, so the step stays in the fork.
    have across : advanceSlotAcross config checks ⟨fork, state⟩ = .ok ⟨fork, next⟩ := by
      rw [advanceSlotAcross_of_before (fun nextConsensusFork scheduled => by
        have := before nextConsensusFork scheduled
        omega), stepped]
      rfl
    obtain ⟨tail, none, slots⟩ := ih rest
    refine ⟨(Run.nil.snoc (.slot across)).append tail, ?_, fun k below mid reached => ?_⟩
    · rw [Run.blockCount_append, none]
      rfl
    cases k with
    | zero =>
      -- No slot yet: the step from `state` is the first step of the run.
      simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at reached
      subst reached
      exact ⟨_, across, (Run.contains_append _ tail _).mpr (.inl (.last _ _))⟩
    | succ k =>
      -- The first slot leads to `next`, and the rest of the walk is that of the later slots.
      simp only [advanceSlots, bind_ok_iff, stepped, Except.ok.injEq, exists_eq_left'] at reached
      obtain ⟨stepped', across', member⟩ := slots k (by omega) reached
      exact ⟨stepped', across', (Run.contains_append _ tail _).mpr (.inr member)⟩

/-- A run from a state to the state at a later slot, when the slot stays before the next fork. -/
theorem run_of_processSlots {fork : Fork} {state after : BeaconState preset fork} {slot : Slot}
    (processed : processSlots config checks state slot = .ok after)
    (before : ∀ next ∈ config.nextConsensusFork fork,
      slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    Nonempty (Run config checks ⟨fork, state⟩ ⟨fork, after⟩) := by
  have lastSlot := (processSlots_slot processed).2
  obtain ⟨_, advanced⟩ := processSlots_ok_iff.mp processed
  obtain ⟨run, -⟩ := run_of_advanceSlots _ advanced (by simpa only [lastSlot] using before)
  exact ⟨run⟩

/-- Slots that advance a state across forks form a run.

Unlike the slots of one fork, they may cross an upgrade. -/
theorem run_of_advanceSlotsAcross :
    ∀ (count : Nat) {x y : ForkedBeaconState preset},
      advanceSlotsAcross config checks count x = .ok y → Nonempty (Run config checks x y) :=
  fun _ => relation_of_advanceSlotsAcross (fun x y => Nonempty (Run config checks x y))
    (fun _ => ⟨.nil⟩) (fun ⟨head⟩ ⟨tail⟩ => ⟨head.append tail⟩)
    (fun ok => ⟨Run.nil.snoc (.slot ok)⟩)

/-- The slots up to a block and the block, when its slot is before the next fork. -/
theorem run_of_stateTransition
    -- A fork, and the states before and after the transition.
    {fork : Fork} {state after : BeaconState preset fork}
    -- An execution engine and a signed block.
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    -- The transition with the block takes `state` to `after`.
    (transitioned : stateTransition config checks engine state signed true = .ok after)
    -- The slot of the block is before the first slot of the next fork, if any.
    (before : ∀ next ∈ config.nextConsensusFork fork,
      signed.message.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    -- The slots form a run to the state `advanced` that the block applies to.
    ∃ (advanced : BeaconState preset fork)
      (slots : Run config checks ⟨fork, state⟩ ⟨fork, advanced⟩)
      -- No upgrade is due there, so the block is one step of a run after them.
      (_ : upgradeDue config ⟨fork, advanced⟩ = false)
      -- The signed block takes `advanced` to `after`.
      (_ : applySignedBlock config checks engine advanced signed true = .ok after),
      -- The run of the slots has no block step.
      slots.blockCount = 0 ∧
      -- For each state `mid` that the first `k` slots reach, with `k` below the slot gap.
      ∀ k < signed.message.slot.toNat - state.slot.toNat, ∀ {mid : BeaconState preset fork},
        advanceSlots config checks k state = .ok mid →
        -- The run contains the slot step from `mid`.
        ∃ (stepped : ForkedBeaconState preset)
          (across : advanceSlotAcross config checks ⟨fork, mid⟩ = .ok stepped),
          slots.Contains (.slot across) := by
  obtain ⟨steps, rfl⟩ := stateTransition_steps transitioned
  obtain ⟨_, run⟩ := processSlots_ok_iff.mp steps.advancedOk
  obtain ⟨slots, walk⟩ :=
    run_of_advanceSlots _ run (by simpa only [steps.advanced_slot] using before)
  exact ⟨steps.advanced, slots, upgradeDue_of_before fun next scheduled =>
    steps.advanced_slot ▸ before next scheduled, steps.applied, walk⟩

/-- Each block spends its state's free slot, and each slot step supplies at most one more.

A slot is free when the latest block header is before it.

The count takes the free slot of the last state, and the bound that of the first. -/
theorem Run.blockCount_add_le {first last : ForkedBeaconState preset}
    (run : Run config checks first last) :
    run.blockCount +
      (if last.state.latestBlockHeader.slot < last.state.slot then 1 else 0) +
        first.state.slot.toNat ≤ last.state.slot.toNat +
          (if first.state.latestBlockHeader.slot < first.state.slot then 1 else 0) := by
  induction run with
  | nil =>
    simp only [Run.blockCount]
    omega
  | @snoc middle last pre step ih =>
    cases step with
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      have moved : last.state.slot.toNat = middle.state.slot.toNat + 1 :=
        (congrArg UInt64.toNat (processUpgrades_slot upgraded)).trans (advanceSlot_slot advancedOk)
      simp only [Run.blockCount]
      split at ih <;> split <;> omega
    | @block fork before after engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have processed := blockRun.processedOk
      obtain ⟨atSlot, newer, -⟩ := processBlock_parentRoot processed
      obtain ⟨_, _, kept⟩ := latestBlockHeader_processBlock processed
      have slot := (frame_processBlock processed).slot
      -- The block uses the free slot of the state before it, and leaves none after it.
      have free : before.latestBlockHeader.slot < before.slot := atSlot ▸ newer
      have spent : ¬ blockRun.result.latestBlockHeader.slot < blockRun.result.slot := by
        rw [kept, slot, ← atSlot]
        exact UInt64.lt_irrefl _
      have slotNat : blockRun.result.slot.toNat = before.slot.toNat := congrArg UInt64.toNat slot
      simp only [Run.blockCount, spent, ↓reduceIte]
      simp only [free, ↓reduceIte] at ih
      omega

/-- A run has at most one block step for each slot of its range. -/
theorem Run.blocks_le_slots {first last : ForkedBeaconState preset}
    (run : Run config checks first last) {a b : Nat} (low : a ≤ first.state.slot.toNat)
    (high : last.state.slot.toNat ≤ b) : run.blockCount ≤ b - a + 1 := by
  have := run.blockCount_add_le
  split at this <;> split at this <;> omega

/-- A run has at most one block for each slot of the epochs that it touches. -/
theorem Run.blockCount_le_epochs {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) :
    tail.blockCount ≤
      ((getCurrentEpoch y.state).toNat + 1 - (getCurrentEpoch x.state).toNat) *
        preset.SLOTS_PER_EPOCH.toNat := by
  rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, Nat.sub_mul]
  have low := Nat.div_mul_le_self x.state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
  have high := Nat.lt_mul_div_succ y.state.slot.toNat positive
  rw [Nat.mul_comm] at high
  have blocks := tail.blocks_le_slots low (b :=
    (y.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat - 1) (by omega)
  have startLe := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat] at startLe
  have ordered := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat startLe
  rw [Nat.add_mul, Nat.one_mul] at blocks ⊢
  omega

/-- A later epoch of the same period is the same epoch, or it does not start a period. -/
private theorem epoch_same_or_not_start {period earlier later : Nat} (le : earlier ≤ later)
    (same : later / max 1 period = earlier / max 1 period) :
    later = earlier ∨ later % period ≠ 0 := by
  by_cases start : later % period = 0
  · left
    rcases Nat.eq_zero_or_pos period with zero | positive
    · subst zero
      simp only [Nat.mod_zero] at start
      omega
    · have divides := Nat.div_add_mod later period
      have rest := Nat.div_add_mod earlier period
      have same' : later / period = earlier / period := by
        simpa only [Nat.max_eq_right (Nat.succ_le_of_lt positive)] using same
      rw [start, same'] at divides
      omega
  · exact .inr start

/-- Induct over a run inside one period of epochs, with the run so far. -/
theorem Run.induction_of_same_period
    -- The start `x` of the runs, and the length of a period in epochs.
    {x : ForkedBeaconState preset} (period : Epoch)
    -- The property of a run from `x` to its end.
    (motive : (z : ForkedBeaconState preset) → Run config checks x z → Prop)
    -- It holds of the empty run.
    (start : motive x .nil)
    -- It goes from a run to that run followed by a block.
    (blockStep : ∀ {f : Fork} {s t : BeaconState preset f} (engine : ExecutionEngine preset f)
      (signed : SignedBeaconBlock preset f) (due : upgradeDue config ⟨f, s⟩ = false)
      (ok : applySignedBlock config checks engine s signed true = .ok t)
      (pre : Run config checks x ⟨f, s⟩), motive ⟨f, s⟩ pre →
        motive ⟨f, t⟩ (pre.snoc (.block engine signed due ok)))
    -- It goes from a run to that run followed by a slot.
    (slotStep : ∀ {middle last : ForkedBeaconState preset} (pre : Run config checks x middle)
      (ok : advanceSlotAcross config checks middle = .ok last),
      -- The slot stays in its epoch, or it reaches an epoch that does not start a period.
      (getCurrentEpoch last.state = getCurrentEpoch middle.state ∨
        getCurrentEpoch last.state % period ≠ 0) →
      motive middle pre → motive last (pre.snoc (.slot ok)))
    -- A run `tail` from `x` to `y`.
    {y : ForkedBeaconState preset} (tail : Run config checks x y)
    -- Its end is in the same period as its start, a zero period counting as one epoch.
    (same : (getCurrentEpoch y.state).toNat / max 1 period.toNat =
      (getCurrentEpoch x.state).toNat / max 1 period.toNat) :
    -- The property holds of `tail`.
    motive y tail := by
  induction tail with
  | nil => exact start
  | @snoc middle last pre step ih =>
    have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have high := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    have midSame : (getCurrentEpoch middle.state).toNat / max 1 period.toNat =
        (getCurrentEpoch x.state).toNat / max 1 period.toNat := by
      have above := Nat.div_le_div_right (c := max 1 period.toNat) high
      have below := Nat.div_le_div_right (c := max 1 period.toNat) low
      omega
    have prior := ih midSame
    cases step with
    | block engine signed due ok => exact blockStep engine signed due ok pre prior
    | slot ok =>
      refine slotStep pre ok ?_ prior
      rcases epoch_same_or_not_start high (same.trans midSame.symm) with equal | inside
      · exact .inl (UInt64.toNat_inj.mp equal)
      · refine .inr fun zero => inside ?_
        simpa only [UInt64.toNat_mod, UInt64.toNat_zero] using congrArg UInt64.toNat zero

end EthLib.Consensus
