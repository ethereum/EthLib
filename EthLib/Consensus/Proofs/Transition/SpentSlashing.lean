module

public import EthLib.Consensus.Proofs.Transition.SlashedPersistence
public import EthLib.Consensus.Proofs.Transition.ValidatorStep
import EthLib.Consensus.Proofs.Transition.AttesterSlashingAccepted

/-!
# Slashing evidence spent across a run

A slashing in a block is spent at every later state of a run, in any fork.

The proposer of a proposer slashing stays slashed.

The proposer slashings of a valid block name distinct proposers that are not yet slashed.

Each activated validator named in both attestations of an attester slashing is not slashable.

The gossip checks of the p2p interface specification read the head, so such evidence fails there.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Internal

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The validator at a position is spent: slashed, or exited and able to withdraw. -/
private def SpentSlashingDone {f : Fork} (s : BeaconState preset f) (n : Nat) : Prop :=
  ∃ w, s.validators.data[n]? = some w ∧ (w.slashed = true ∨
    w.slashed = false ∧ w.exitEpoch ≤ getCurrentEpoch s ∧ w.withdrawableEpoch ≤ getCurrentEpoch s)

/-- A step keeps each spent validator spent. -/
private def SpentSlashingKeeps {f h : Fork} (s : BeaconState preset f)
    (t : BeaconState preset h) : Prop :=
  ∀ n, SpentSlashingDone s n → SpentSlashingDone t n

private theorem spentSlashingKeeps_of {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} (step : CapStep config s t)
    (kept : SlashedPersistence s t) : SpentSlashingKeeps s t := by
  rintro n ⟨v, found, flag | ⟨unslashed, exited, withdrawn⟩⟩
  · obtain ⟨w, read, slashed⟩ := kept n v found flag
    exact ⟨w, read, .inl slashed⟩
  · obtain ⟨w, read, -⟩ := step.monotone n v found
    obtain ⟨same, exit, withdrawable⟩ :=
      step.retired n v w found read exited unslashed withdrawn
    exact ⟨w, read, .inr ⟨same, exit ▸ UInt64.le_trans exited step.forward,
      withdrawable ▸ UInt64.le_trans withdrawn step.forward⟩⟩

private theorem spentSlashingKeeps_cap {s t : BeaconState preset fork}
    (step : CapStep config s t) (frame : Frame s t) : SpentSlashingKeeps s t :=
  spentSlashingKeeps_of step (.of_frame frame)

private theorem spentSlashingKeeps_data {s t : BeaconState preset fork}
    (same : t.validators = s.validators) (slot : t.slot = s.slot) : SpentSlashingKeeps s t := by
  rintro n ⟨v, found, rest⟩
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by
    rw [getCurrentEpoch, getCurrentEpoch, slot]
  exact ⟨v, by rw [same]; exact found, by rw [epoch]; exact rest⟩

/-- What the folds of slashings keep. -/
private structure SlashingFoldKeeps (s t : BeaconState preset fork) : Prop where
  frame : BlockFrame s t
  life : RegistryLifecycle s t
  keeps : SpentSlashingKeeps s t

private theorem SlashingFoldKeeps.refl (s : BeaconState preset fork) : SlashingFoldKeeps s s :=
  ⟨.refl s, .refl s, fun _ => id⟩

private theorem SlashingFoldKeeps.trans {s t u : BeaconState preset fork}
    (one : SlashingFoldKeeps s t) (two : SlashingFoldKeeps t u) : SlashingFoldKeeps s u :=
  ⟨one.frame.trans two.frame, one.life.trans two.life, fun n held => two.keeps n (one.keeps n held)⟩

private theorem slashingFoldKeeps_proposer {s t : BeaconState preset fork}
    {slashing : ProposerSlashing} (ok : processProposerSlashing config checks s slashing = .ok t) :
    SlashingFoldKeeps s t :=
  ⟨frame_processProposerSlashing ok, registryLifecycle_processProposerSlashing ok,
    spentSlashingKeeps_cap (CapStep.proposerSlashing ok).1
      (frame_processProposerSlashing ok).toFrame⟩

private theorem slashingFoldKeeps_attester {s t : BeaconState preset fork}
    {slashing : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks s slashing = .ok t) : SlashingFoldKeeps s t :=
  ⟨frame_processAttesterSlashing ok, registryLifecycle_processAttesterSlashing ok,
    spentSlashingKeeps_cap (CapStep.attesterSlashing ok).1
      (frame_processAttesterSlashing ok).toFrame⟩

/-- A fold reaches each of its items, with what the slashings keep before it and after it. -/
private theorem slashingFold_at {α ε : Type} {f : BeaconState preset fork → α → Except ε _}
    (each : ∀ s x t, f s x = .ok t → SlashingFoldKeeps s t) {items : List α}
    {s t : BeaconState preset fork} (ok : items.foldlM f s = .ok t) {x : α} (member : x ∈ items) :
    ∃ a b, SlashingFoldKeeps s a ∧ f a x = .ok b ∧ SlashingFoldKeeps b t := by
  obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp member
  obtain ⟨a, b, before, here, after⟩ :=
    (foldlM_ok_steps SlashingFoldKeeps SlashingFoldKeeps.refl SlashingFoldKeeps.trans each ok).2
      i inside
  exact ⟨a, b, foldlM_ok_rel _ SlashingFoldKeeps.refl SlashingFoldKeeps.trans each before, here,
    after⟩

private theorem spentSlashingKeeps_requests (caps : CapOrder preset)
    {s t : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (ok : processExecutionRequests config s body electra = .ok t) : SpentSlashingKeeps s t :=
  processExecutionRequests_step_of SpentSlashingKeeps (fun _ _ => id)
    (fun one two n held => two n (one n held))
    (fun ok => by
      obtain ⟨_, rfl⟩ := processDepositRequest_ok ok
      exact spentSlashingKeeps_data rfl rfl)
    (fun ok => spentSlashingKeeps_cap (CapStep.withdrawalRequest ok).1
      (frame_processWithdrawalRequest ok).toFrame)
    (fun ok => spentSlashingKeeps_cap (CapStep.consolidationRequest caps.compounding ok).1
      (frame_processConsolidationRequest ok).toFrame) ok

private theorem slashedFlag_spentDone {f : Fork} {s : BeaconState preset f} {i : ValidatorIndex}
    (flag : slashedFlag s i = .ok true) : SpentSlashingDone s i.toNat := by
  unfold slashedFlag at flag
  cases read : getValidator s i with
  | error => rw [read] at flag; cases flag
  | ok v =>
    rw [read] at flag
    exact ⟨v, getValidator_eq_ok_iff.mp read, .inl (Except.ok.inj flag)⟩

private theorem spentDone_unslashable {f : Fork} {s : BeaconState preset f} {i : ValidatorIndex}
    (held : SpentSlashingDone s i.toNat) {w : Validator} (found : getValidator s i = .ok w) :
    isSlashableValidator w (getCurrentEpoch s) = false := by
  obtain ⟨v, read, rest⟩ := held
  obtain rfl := Option.some.inj (read.symm.trans (getValidator_eq_ok_iff.mp found))
  rcases rest with flag | ⟨-, -, withdrawn⟩
  · simp [isSlashableValidator, flag]
  · have late : ¬ getCurrentEpoch s < v.withdrawableEpoch := UInt64.not_lt.mpr withdrawn
    simp [isSlashableValidator, late]

/-- After a block, each activated validator its attester slashings name in both is spent. -/
private theorem spentDone_after_block
    -- The preset balance caps are ordered.
    (caps : CapOrder preset)
    {engine : ExecutionEngine preset fork} {s t : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    -- Every validator in `s` exits no later than it can withdraw.
    (ordered : ExitsOrdered s)
    -- The block succeeds on `s` and produces `t`.
    (ok : processBlock config checks engine s block = .ok t) :
    -- Each validator named in both attestations of one, if activated at `s`, is spent in `t`.
    ∀ a ∈ block.body.attesterSlashings.data.toList, ∀ i ∈ slashingIndices a, ∀ v,
      s.validators.data[i.toNat]? = some v → v.activationEpoch ≠ FAR_FUTURE_EPOCH →
      v.activationEpoch ≤ getCurrentEpoch s → SpentSlashingDone t i.toNat := by
  obtain ⟨run, rfl⟩ := processBlock_ok ok
  have started := OperationsInput.of_run run.input
  have operated := run.operatedOk
  have tail : SpentSlashingKeeps run.operated run.result :=
    run.syncedStep_of SpentSlashingKeeps (fun _ _ => id) fun _ syncOk => by
      obtain ⟨_, eq⟩ := processSyncAggregate_eq syncOk
      exact spentSlashingKeeps_data (congrArg (·.validators) eq) (congrArg (·.slot) eq)
  obtain ⟨mid, slashed, attested, proposersOk, attestersOk, votesOk, rest⟩ :=
    processOperations_folds_of (SpentSlashingKeeps (preset := preset) (f := fork) (h := fork))
      (fun _ _ => id) (fun one two n held => two n (one n held))
      (fun ok => spentSlashingKeeps_cap (CapStep.processDeposit ok).1
        (frame_processDeposit ok).toFrame)
      (fun ok => spentSlashingKeeps_cap (CapStep.exit (processVoluntaryExit_initiates ok)).1
        (frame_initiateValidatorExit (processVoluntaryExit_initiates ok)).toFrame)
      (fun ok => spentSlashingKeeps_cap (CapStep.blsChange ok).1
        (frame_processBlsToExecutionChange ok).toFrame)
      (fun ok => spentSlashingKeeps_requests caps ok) operated
  have votes : SpentSlashingKeeps slashed attested :=
    foldlM_ok_rel SpentSlashingKeeps (fun _ _ => id) (fun one two n held => two n (one n held))
      (fun _ _ _ ok => spentSlashingKeeps_data (processAttestation_registry ok).1
        (frame_processAttestation ok).slot) votesOk
  have finish : SpentSlashingKeeps slashed run.result :=
    fun n held => tail n (rest n (votes n held))
  have first : SlashingFoldKeeps run.input.result mid :=
    foldlM_ok_rel SlashingFoldKeeps SlashingFoldKeeps.refl SlashingFoldKeeps.trans
      (fun _ _ _ ok => slashingFoldKeeps_proposer ok) proposersOk
  intro a member i named v found set activated
  obtain ⟨m, b, before, here, later⟩ :=
    slashingFold_at (fun _ _ _ ok => slashingFoldKeeps_attester ok) attestersOk member
  have frame := (frame_operationsInput started).toFrame.trans (first.trans before).frame.toFrame
  obtain ⟨w, read, life⟩ := ((registryLifecycle_operationsInput started).trans
    (first.trans before).life).validators _ v found
  have epoch : getCurrentEpoch m = getCurrentEpoch s := frame.epochs.1
  have activatedAtMid : w.activationEpoch ≤ getCurrentEpoch m := by
    rw [life.activationEpoch set, epoch]
    exact activated
  refine finish _ (later.keeps _ ?_)
  by_cases slashable : isSlashableValidator w (getCurrentEpoch m) = true
  · exact slashedFlag_spentDone (processAttesterSlashing_slashed_of_slashable here named
      (getValidator_eq_ok_iff.mpr read) slashable)
  · refine (slashingFoldKeeps_attester here).keeps _ ⟨w, read, ?_⟩
    cases flag : w.slashed with
    | true => exact .inl rfl
    | false =>
      have withdrawn : w.withdrawableEpoch ≤ getCurrentEpoch m := by
        refine UInt64.not_lt.mp fun early => slashable ?_
        simp [isSlashableValidator, flag, activatedAtMid, early]
      have order := frame.exitsOrdered ordered w (Array.mem_of_getElem? read)
      exact .inr ⟨rfl, UInt64.le_trans order withdrawn, withdrawn⟩

/-- The proposer indices in the order of the proposer slashings, with every occurrence. -/
def BeaconBlock.proposerSlashingIndices (block : BeaconBlock preset fork) : List ValidatorIndex :=
  block.body.proposerSlashings.data.toList.map (·.signedHeader1.message.proposerIndex)

/-- A successful fold of proposer slashings takes distinct proposers not yet slashed. -/
private theorem proposerSlashingFold_nodup {s t : BeaconState preset fork}
    {items : List ProposerSlashing}
    (ok : items.foldlM (processProposerSlashing config checks) s = .ok t) :
    (items.map (·.signedHeader1.message.proposerIndex)).Nodup ∧
      ∀ i ∈ items.map (·.signedHeader1.message.proposerIndex), slashedFlag s i ≠ .ok true := by
  induction items generalizing s with
  | nil => simp
  | cons item items ih =>
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨mid, first, rest⟩ := ok
    obtain ⟨distinct, fresh⟩ := ih rest
    rw [List.map_cons, List.nodup_cons]
    -- The first proposer is already slashed when the remaining checks begin.
    refine ⟨⟨fun mem => fresh _ mem (processProposerSlashing_slashed first), distinct⟩, ?_⟩
    intro i mem marked
    rcases List.mem_cons.mp mem with rfl | later
    · obtain ⟨run, -⟩ := processProposerSlashing_steps first
      exact Bool.noConfusion (run.slashable.symm.trans
        (spentDone_unslashable (slashedFlag_spentDone marked) run.proposerOk))
    · exact fresh _ later ((SlashedPersistence.of_frame
        (frame_processProposerSlashing first).toFrame).slashedFlag_true marked)

/-- The proposer slashings of a valid block name distinct indices with no prior slashed flag. -/
theorem proposerSlashingIndices_nodup_fresh_of_processBlock
    {engine : ExecutionEngine preset fork} {s t : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine s block = .ok t) :
    block.proposerSlashingIndices.Nodup ∧
      ∀ i ∈ block.proposerSlashingIndices, slashedFlagAt s i.toNat ≠ some true := by
  obtain ⟨run, rfl⟩ := processBlock_ok ok
  obtain ⟨_, _, _, proposers, -⟩ := processOperations_folds run.operatedOk
  obtain ⟨distinct, fresh⟩ := proposerSlashingFold_nodup proposers
  refine ⟨distinct, fun i mem marked => fresh i mem ?_⟩
  have kept := SlashedPersistence.of_frame (frame_operationsInput
    (OperationsInput.of_run run.input)).toFrame
  obtain ⟨v, read, flag⟩ := Option.map_eq_some_iff.mp (kept.slashedFlagAt_true marked)
  rw [slashedFlag, getValidator_eq_ok_iff.mpr read]
  exact congrArg Except.ok flag

/-- **A proposer that a block slashes stays slashed at every later state of a run.** -/
theorem proposerSlashing_slashed_of_run
    {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {signed : SignedBeaconBlock preset fork} {validate : Bool}
    -- The signed block is applied to `state` and produces `after`.
    (included : applySignedBlock config checks engine state signed validate = .ok after)
    -- A run of slots and blocks leads from `after` to `last`, in any fork.
    {last : ForkedBeaconState preset} (run : Run config checks ⟨fork, after⟩ last)
    {old : ProposerSlashing}
    -- `old` is a proposer slashing included in the block.
    (member : old ∈ signed.message.body.proposerSlashings.data.toList) :
    -- Its proposer is slashed at `last.state`.
    slashedFlag last.state old.signedHeader1.message.proposerIndex = .ok true := by
  obtain ⟨applied, rfl⟩ := applySignedBlock_steps included
  obtain ⟨blockRun, result⟩ := processBlock_ok applied.processedOk
  have onward : SlashedPersistence blockRun.result last.state := by
    rw [← result]
    exact run.slashedPersistence
  obtain ⟨mid, slashed, attested, proposersOk, attestersOk, votesOk, rest⟩ :=
    processOperations_folds_of (fun s t => SlashedPersistence s t) SlashedPersistence.refl
      (fun one two => one.trans two)
      (fun ok => .of_frame (frame_processDeposit ok).toFrame)
      (fun ok =>
        .of_frame (frame_initiateValidatorExit (processVoluntaryExit_initiates ok)).toFrame)
      (fun ok => .of_frame (frame_processBlsToExecutionChange ok).toFrame)
      (fun ok => .of_frame (frame_processExecutionRequests ok).toFrame) blockRun.operatedOk
  obtain ⟨_, _, _, here, later⟩ :=
    slashingFold_at (fun _ _ _ ok => slashingFoldKeeps_proposer ok) proposersOk member
  have attesters : SlashedPersistence mid slashed :=
    foldlM_ok_rel (fun s t => SlashedPersistence s t) SlashedPersistence.refl
      (fun one two => one.trans two)
      (fun _ _ _ ok => .of_frame (frame_processAttesterSlashing ok).toFrame) attestersOk
  have votes : SlashedPersistence slashed attested :=
    foldlM_ok_rel (fun s t => SlashedPersistence s t) SlashedPersistence.refl
      (fun one two => one.trans two)
      (fun _ _ _ ok => .of_frame (frame_processAttestation ok)) votesOk
  have tail : SlashedPersistence blockRun.operated blockRun.result :=
    blockRun.syncedStep_of (fun s t => SlashedPersistence s t) SlashedPersistence.refl
      fun _ ok => .of_frame (frame_processSyncAggregate ok).toFrame
  exact ((SlashedPersistence.of_frame later.frame.toFrame).trans (attesters.trans
    (votes.trans (rest.trans (tail.trans onward))))).slashedFlag_true
    (processProposerSlashing_slashed here)

/-- **An activated validator in both attestations of a slashing of a block is not slashable later.**

It was slashed by the block or before it, or it had exited and could withdraw.

A validator not yet activated at the block can become slashable later. -/
theorem attesterSlashing_unslashable_of_run
    -- The preset balance caps are ordered.
    (caps : CapOrder preset)
    {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {signed : SignedBeaconBlock preset fork} {validate : Bool}
    -- Every validator in `state` exits no later than it can withdraw, as on every run from genesis.
    (ordered : ExitsOrdered state)
    -- The signed block is applied to `state` and produces `after`.
    (included : applySignedBlock config checks engine state signed validate = .ok after)
    -- A run of slots and blocks leads from `after` to `last`, in any fork.
    {last : ForkedBeaconState preset} (run : Run config checks ⟨fork, after⟩ last)
    {old : AttesterSlashing preset fork}
    -- `old` is an attester slashing included in the block.
    (member : old ∈ signed.message.body.attesterSlashings.data.toList)
    -- `old` names the validator at `index` in both of its attestations.
    {index : ValidatorIndex} (named : index ∈ slashingIndices old)
    -- `validator` is the entry at `index` in `state`.
    {validator : Validator} (found : state.validators.data[index.toNat]? = some validator)
    -- Its activation epoch is assigned.
    (assigned : validator.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- It is activated at the epoch of `state`.
    (activated : validator.activationEpoch ≤ getCurrentEpoch state)
    -- `current` is the entry at `index` in `last.state`.
    {current : Validator} (now : getValidator last.state index = .ok current) :
    -- It is not slashable at the epoch of `last.state`.
    isSlashableValidator current (getCurrentEpoch last.state) = false := by
  obtain ⟨applied, rfl⟩ := applySignedBlock_steps included
  have done := spentDone_after_block caps ordered applied.processedOk old member index named
    validator found assigned activated
  exact spentDone_unslashable
    (spentSlashingKeeps_of (CapStep.run run caps).1 run.slashedPersistence _ done) now

/-- Later in a run, a valid attester slashing only on activated validators the block named fails. -/
theorem processAttesterSlashing_noneSlashed_of_run
    -- The preset balance caps are ordered.
    (caps : CapOrder preset)
    {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {signed : SignedBeaconBlock preset fork} {validate : Bool}
    -- Every validator in `state` exits no later than it can withdraw, as on every run from genesis.
    (ordered : ExitsOrdered state)
    -- The signed block is applied to `state` and produces `after`.
    (included : applySignedBlock config checks engine state signed validate = .ok after)
    -- A run of slots and blocks leads from `after` to `last`, in any fork.
    {last : ForkedBeaconState preset} (run : Run config checks ⟨fork, after⟩ last)
    {old : AttesterSlashing preset fork}
    -- `old` is an attester slashing included in the block.
    (member : old ∈ signed.message.body.attesterSlashings.data.toList)
    {new : AttesterSlashing preset last.fork}
    -- `new` names in both attestations only validators that `old` names in both.
    (inside : ∀ i ∈ slashingIndices new, i ∈ slashingIndices old)
    -- Every validator that `new` names in both was activated at `state`.
    (activated : ∀ i ∈ slashingIndices new, ∃ v, state.validators.data[i.toNat]? = some v ∧
      v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧ v.activationEpoch ≤ getCurrentEpoch state)
    -- The two attestations of `new` conflict.
    (conflict : isSlashableAttestationData new.attestation1.data new.attestation2.data = true)
    -- The first indexed attestation is valid at `last.state`.
    (one : isValidIndexedAttestation config checks last.state new.attestation1 = .ok true)
    -- The second indexed attestation is valid at `last.state`.
    (two : isValidIndexedAttestation config checks last.state new.attestation2 = .ok true) :
    -- `new` fails with `noneSlashed`.
    processAttesterSlashing config checks last.state new =
      .error (.noneSlashed (slashingIndices new).length) := by
  refine (processAttesterSlashing_eq_noneSlashed_iff conflict one two).mpr fun i named w found => ?_
  obtain ⟨v, read, assigned, active⟩ := activated i named
  exact attesterSlashing_unslashable_of_run caps ordered included run member (inside i named) read
    assigned active found

/-- Later in a run, a well-formed proposer slashing on a proposer the block slashed fails. -/
theorem processProposerSlashing_notSlashable_of_run
    {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {signed : SignedBeaconBlock preset fork} {validate : Bool}
    -- The signed block is applied to `state` and produces `after`.
    (included : applySignedBlock config checks engine state signed validate = .ok after)
    -- A run of slots and blocks leads from `after` to `last`, in any fork.
    {last : ForkedBeaconState preset} (run : Run config checks ⟨fork, after⟩ last)
    {old : ProposerSlashing}
    -- `old` is a proposer slashing included in the block.
    (member : old ∈ signed.message.body.proposerSlashings.data.toList)
    {new : ProposerSlashing}
    -- `new` names the same proposer as `old`.
    (same : new.signedHeader1.message.proposerIndex = old.signedHeader1.message.proposerIndex)
    -- The two headers of `new` share the same slot.
    (slots : new.signedHeader1.message.slot = new.signedHeader2.message.slot)
    -- The two headers of `new` share the same proposer index.
    (indices : new.signedHeader1.message.proposerIndex = new.signedHeader2.message.proposerIndex)
    -- The two headers of `new` are distinct.
    (distinct : new.signedHeader1.message ≠ new.signedHeader2.message) :
    -- `new` fails with `notSlashable`.
    processProposerSlashing config checks last.state new =
      .error (.notSlashable new.signedHeader1.message.proposerIndex) := by
  have flag := proposerSlashing_slashed_of_run included run member
  rw [← same] at flag
  have held := slashedFlag_spentDone flag
  have ⟨w, read, _⟩ := held
  have found : getValidator last.state new.signedHeader1.message.proposerIndex = .ok w :=
    getValidator_eq_ok_iff.mpr read
  have quiet := spentDone_unslashable held found
  rw [indices] at found
  simp [processProposerSlashing, ensure, slots, indices, distinct, liftAccessor, found, quiet,
    bind, Except.bind, Except.mapError]

end EthLib.Consensus
