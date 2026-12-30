module

public import EthLib.Consensus.Proofs.Transition.FfgRoots

/-!
# Proofs: a chain of beacon states keeps its justified checkpoints slack-justified

The genesis checkpoint is slack-justified, and each step of a chain keeps both justified ones so.

So along a chain from the genesis state built from deposits, both are slack-justified in the model.

That genesis state exists only at Phase 0, so a chain from another fork is out of scope.

Each step needs hypotheses on the states before and after it.

The theorem takes the sets and weights of the model as parameters, matched where a step may justify.

One choice of them can serve a whole chain, as a set of weights holds the balances of many states.

Gasper §4.4, Definitions 4.5 and 4.6, justify a checkpoint by a supermajority link.

The paper is [arXiv 2003.03052v3](https://arxiv.org/abs/2003.03052v3).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models Models.Ffg

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {β : Type*} [Preorder β]
  {V U : Models.Ffg.Checkpoint β → Finset ValidatorIndex}
  {W : Models.Ffg.Checkpoint β → Set (ValidatorIndex → ℕ)} {genesis : β}
  {attested : Set (ValidatorIndex × AttestationData)} {block : Root → β}

/-- The votes that a block step from one state to the next casts.

They are those of the attestations of a block whose application takes the first to the second.

The committees are those of the first state.

A block accepts an attestation only when the signature checks accept its aggregate signature. -/
def blockStepVotes (config : Config) (checks : SignatureChecks)
    (forked after : ForkedBeaconState preset) : Set (ValidatorIndex × AttestationData) :=
  {vote | ∃ (engine : ExecutionEngine preset forked.fork)
    (signed : SignedBeaconBlock preset forked.fork) (validateResult : Bool)
    (state : BeaconState preset forked.fork),
    after = ⟨forked.fork, state⟩ ∧
      applySignedBlock config checks engine forked.state signed validateResult = .ok state ∧
      vote ∈ blockVotes forked.state signed.message}

/-- The state on which an attestation checks its indexed form, and the check. -/
private theorem processAttestation_checked {fork : Fork} {state after : BeaconState preset fork}
    {parentSlot : Slot} {attestation : Attestation preset fork}
    -- The attestation takes `state` to `after`.
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    -- The attestation has an indexed form, read on its input from Altair and on its output before.
    ∃ indexed,
      getIndexedAttestation (if .altair ≤ fork then state else after) attestation =
        .ok indexed ∧
      -- The indexed form is valid on that same state.
      isValidIndexedAttestation config checks (if .altair ≤ fork then state else after)
        indexed = .ok true := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨run, -⟩ := processAttestationAltair_steps computed
    simp only [altair, ↓reduceIte]
    exact ⟨run.indexed, run.indexedOk, run.validOk⟩
  · obtain ⟨_, _, _, _, _, _, indexed, indexedOk, validOk⟩ :=
      processAttestation_records (Nat.lt_of_not_le altair) computed
    simp only [altair, ↓reduceIte]
    exact ⟨indexed, indexedOk, validOk⟩

/-- Where the operations of a block check an indexed attestation, and on which state.

The operations start at the given state, and the attestations read the given parent slot. -/
inductive AttestationSite (config : Config) (checks : SignatureChecks) {fork : Fork}
    (input : BeaconState preset fork) (body : BeaconBlockBody preset fork) (parentSlot : Slot) :
    BeaconState preset fork → IndexedAttestation preset fork → Prop where
  -- An attester slashing checks both of its attestations on the state before it.
  | slashing {proposersDone checked next : BeaconState preset fork}
      {pre post : List (AttesterSlashing preset fork)} {slashing : AttesterSlashing preset fork}
      {indexed : IndexedAttestation preset fork}
      (split : body.attesterSlashings.data.toList = pre ++ slashing :: post)
      (proposers : body.proposerSlashings.data.toList.foldlM
        (processProposerSlashing config checks) input = .ok proposersDone)
      (earlier : pre.foldlM (processAttesterSlashing config checks) proposersDone = .ok checked)
      (processed : processAttesterSlashing config checks checked slashing = .ok next)
      (which : indexed = slashing.attestation1 ∨ indexed = slashing.attestation2) :
      AttestationSite config checks input body parentSlot checked indexed
  -- From Altair an attestation is checked on the state before it.
  --
  -- Before Altair it is checked on the state after its pending attestation is recorded.
  --
  -- That state is the one that the attestation returns.
  | attestation {proposersDone slashingsDone mid next : BeaconState preset fork}
      {pre post : List (Attestation preset fork)} {attestation : Attestation preset fork}
      {indexed : IndexedAttestation preset fork}
      (split : body.attestations.data.toList = pre ++ attestation :: post)
      (proposers : body.proposerSlashings.data.toList.foldlM
        (processProposerSlashing config checks) input = .ok proposersDone)
      (slashings : body.attesterSlashings.data.toList.foldlM
        (processAttesterSlashing config checks) proposersDone = .ok slashingsDone)
      (earlier : pre.foldlM (processAttestation config checks · parentSlot ·) slashingsDone =
        .ok mid)
      (processed : processAttestation config checks mid parentSlot attestation = .ok next)
      (indexedOk : getIndexedAttestation (if .altair ≤ fork then mid else next) attestation =
        .ok indexed) :
      AttestationSite config checks input body parentSlot
        (if .altair ≤ fork then mid else next) indexed

/-- The state where a block checks an indexed attestation follows from the input of its operations.

The steps between them are slashings and attestations, so they form a frame. -/
theorem AttestationSite.frame {fork : Fork} {input checked : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    {indexed : IndexedAttestation preset fork}
    (site : AttestationSite config checks input body parentSlot checked indexed) :
    Frame input checked := by
  cases site with
  | slashing _ proposers earlier =>
    exact (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok)
      proposers).toFrame.trans
        (BlockFrame.foldlM (fun _ _ _ ok => frame_processAttesterSlashing ok) earlier).toFrame
  | attestation _ proposers slashings earlier processed =>
    have mid : Frame input _ :=
      (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok)
        proposers).toFrame.trans <|
      (BlockFrame.foldlM (fun _ _ _ ok => frame_processAttesterSlashing ok)
        slashings).toFrame.trans
          (Frame.foldlM (fun _ _ _ ok => frame_processAttestation ok) earlier)
    -- Before Altair the check runs after the attestation, on the state that it returns.
    split
    · exact mid
    · exact mid.trans (frame_processAttestation processed)

/-- The state where a block checks an indexed attestation has the sizes of the input state. -/
theorem AttestationSite.sameSizes {fork : Fork} {input checked : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    {indexed : IndexedAttestation preset fork}
    (site : AttestationSite config checks input body parentSlot checked indexed) :
    SameSizes input checked := by
  have proposersSized {s t : BeaconState preset fork}
      (ok : body.proposerSlashings.data.toList.foldlM (processProposerSlashing config checks) s =
        .ok t) : SameSizes s t :=
    foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans
      (fun _ _ _ step => sameSizes_processProposerSlashing step) ok
  have attestersSized {xs : List (AttesterSlashing preset fork)} {s t : BeaconState preset fork}
      (ok : xs.foldlM (processAttesterSlashing config checks) s = .ok t) : SameSizes s t :=
    foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans
      (fun _ _ _ step => sameSizes_processAttesterSlashing step) ok
  cases site with
  | slashing _ proposers earlier => exact (proposersSized proposers).trans (attestersSized earlier)
  | attestation _ proposers slashings earlier processed =>
    have mid : SameSizes input _ := (proposersSized proposers).trans <|
      (attestersSized slashings).trans <|
        foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans
          (fun _ _ _ step => sameSizes_processAttestation step) earlier
    -- Before Altair the check runs after the attestation, on the state that it returns.
    split
    · exact mid
    · exact mid.trans (sameSizes_processAttestation processed)

/-- An attestation targets a recent epoch, the epoch of its slot, and is included late enough. -/
private theorem processAttestation_window {fork : Fork}
    {state after : BeaconState preset fork} {parentSlot : Slot}
    {attestation : Attestation preset fork}
    -- At any fork, the attestation takes `state` to `after`.
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    -- The target is the previous or the current epoch of `state`.
    (attestation.data.target.epoch = getPreviousEpoch state ∨
        attestation.data.target.epoch = getCurrentEpoch state) ∧
      -- The target is the epoch of the slot of the attestation.
      attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot ∧
      -- The slot of `state` is at least the least inclusion delay after that slot.
      attestation.data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤
        state.slot.toNat := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨run, -⟩ := processAttestationAltair_steps computed
    exact ⟨run.recentOk, run.slotEpochOk, run.delayOk⟩
  · obtain ⟨recent, epoch, early, -⟩ := processAttestation_checks (Nat.lt_of_not_le altair) computed
    exact ⟨recent, epoch, early⟩

/-- A block checks each of its attestations, and accepts it. -/
theorem processBlock_attestation_checked
    -- There must be more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {block : BeaconBlock preset fork} {attestation : Attestation preset fork}
    -- The block applies to `state` and gives `after`, under any signature checks.
    (computed : processBlock config checks engine state block = .ok after)
    -- The attestation is one of the attestations of the block.
    (included : attestation ∈ block.body.attestations.data) :
    -- Two states inside the block and an indexed form witness the check.
    ∃ (input checked : BeaconState preset fork) (indexed : IndexedAttestation preset fork),
      -- The operations of the block start at the state `input`.
      OperationsInput config checks engine state block input ∧
      -- The check runs on the state `checked` inside the block, after the operations start.
      AttestationSite config checks input block.body state.latestBlockHeader.slot checked
        indexed ∧
      -- The state before the block reads the same indexed form, since the attesters agree.
      getIndexedAttestation state attestation = .ok indexed ∧
      -- The indexed form is valid on the state `checked`.
      isValidIndexedAttestation config checks checked indexed = .ok true ∧
      -- The attestation targets the previous or the current epoch of the state before the block.
      (attestation.data.target.epoch = getPreviousEpoch state ∨
        attestation.data.target.epoch = getCurrentEpoch state) ∧
      -- The target epoch of the attestation is the epoch of its slot.
      attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot ∧
      -- The attestation was included at least the least inclusion delay after its slot.
      attestation.data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤
        state.slot.toNat := by
  obtain ⟨input, proposersDone, slashingsDone, _, started, proposers, slashings, folded, -⟩ :=
    processBlock_folds computed
  -- The attestation sits at a position of the attestations of the block.
  obtain ⟨pre, post, mid, next, split, earlier, processedA⟩ :=
    foldlM_ok_of_mem (Array.mem_toList_iff.mpr included) folded
  have same := getAttestingIndices_attestationsStart apart started proposers slashings folded
    (Array.mem_toList_iff.mpr included)
  -- Up to the attestation, the registry and the mixes are those where the attestations start.
  have midKept : mid.validators = slashingsDone.validators ∧
      mid.randaoMixes = slashingsDone.randaoMixes :=
    foldlM_ok_rel (fun a b : BeaconState preset fork =>
        b.validators = a.validators ∧ b.randaoMixes = a.randaoMixes)
      (fun _ => ⟨rfl, rfl⟩) (fun one two => ⟨two.1.trans one.1, two.2.trans one.2⟩)
      (fun _ _ _ ok => processAttestation_registry ok) earlier
  have kept : (if .altair ≤ fork then mid else next).validators = slashingsDone.validators ∧
      (if .altair ≤ fork then mid else next).randaoMixes = slashingsDone.randaoMixes := by
    by_cases altair : Fork.altair ≤ fork
    · simp only [altair, ↓reduceIte]
      exact midKept
    · simp only [altair, ↓reduceIte]
      exact ⟨(processAttestation_registry processedA).1.trans midKept.1,
        (processAttestation_registry processedA).2.trans midKept.2⟩
  -- The attesters at the check are those of the state before the block.
  obtain ⟨indexed, indexedOk, valid⟩ := processAttestation_checked processedA
  have attesters : getAttestingIndices (if .altair ≤ fork then mid else next) attestation =
      getAttestingIndices state attestation :=
    (getAttestingIndices_eq_of_eq (congrArg (·.data) kept.1)
      (congrArg (·.elements) kept.2) attestation).trans same
  have before : getIndexedAttestation state attestation = .ok indexed := by
    rw [← indexedOk]
    simp only [getIndexedAttestation, attesters]
  have site : AttestationSite config checks input block.body state.latestBlockHeader.slot
      (if .altair ≤ fork then mid else next) indexed :=
    .attestation split proposers slashings earlier processedA indexedOk
  -- The attestation reads the slot of the state before the block, which the site's frame keeps.
  have slot : mid.slot = state.slot := by
    have checkedSlot := site.frame.slot.trans (frame_operationsInput started).slot
    by_cases altair : Fork.altair ≤ fork
    · simpa only [altair, ↓reduceIte] using checkedSlot
    · simp only [altair, ↓reduceIte] at checkedSlot
      exact (frame_processAttestation processedA).slot.symm.trans checkedSlot
  refine ⟨input, _, indexed, started, site, before, valid, ?_⟩
  have window := processAttestation_window processedA
  simp only [getPreviousEpoch, getCurrentEpoch, slot] at window
  exact window

/-- A vote of a block that applies is in an indexed attestation that the block checked. -/
theorem blockVotes_verified
    -- There must be more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {block : BeaconBlock preset fork} {vote : ValidatorIndex × AttestationData}
    -- The block applies to `state` and gives `after`, under any signature checks.
    (computed : processBlock config checks engine state block = .ok after)
    -- The attestations of the block cast the vote, in the committees of `state`.
    (cast : vote ∈ blockVotes state block) :
    -- Two states inside the block and an indexed form witness the check.
    ∃ (input checked : BeaconState preset fork) (indexed : IndexedAttestation preset fork),
      -- The operations of the block start at the state `input`.
      OperationsInput config checks engine state block input ∧
      -- The check runs on the state `checked`, at an attestation or an attester slashing.
      AttestationSite config checks input block.body state.latestBlockHeader.slot checked
        indexed ∧
      -- The voter is among the attesters of the indexed form.
      vote.1 ∈ indexed.attestingIndices.data.toList ∧
      -- The data of the indexed form is the data of the vote.
      indexed.data = vote.2 ∧
      -- The check ran on a state inside the block, and it accepted.
      isValidIndexedAttestation config checks checked indexed = .ok true := by
  obtain ⟨attestation, included, dataEq, indices, indicesOk, iMem⟩ := cast
  obtain ⟨input, checked, indexed, started, site, indexedOk, valid, -⟩ :=
    processBlock_attestation_checked apart computed included
  -- The indexed form lists the attesters that the vote used.
  obtain ⟨indexed', indexedOk', listed, indexedData, -⟩ :=
    getIndexedAttestation_of_getAttestingIndices indicesOk
  have indexedEq : indexed' = indexed := Except.ok.inj (indexedOk'.symm.trans indexedOk)
  subst indexedEq
  refine ⟨input, checked, indexed', started, site, ?_, ?_, valid⟩
  · rw [listed]
    simpa using iMem
  · rw [indexedData, ← dataEq]

/-- For any signature checks, a vote of a block step is in an indexed attestation it checked. -/
theorem blockStepVotes_verified
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {forked after : ForkedBeaconState preset} {vote : ValidatorIndex × AttestationData}
    -- The step from `forked` to `after` casts the vote.
    (cast : vote ∈ blockStepVotes config checks forked after) :
    -- A signed block, the states it passes through and an indexed attestation exist.
    ∃ (engine : ExecutionEngine preset forked.fork)
      (signed : SignedBeaconBlock preset forked.fork) (validateResult : Bool)
      (state input checked : BeaconState preset forked.fork)
      (indexed : IndexedAttestation preset forked.fork),
      -- The state `after` is `state`, at the same fork.
      after = ⟨forked.fork, state⟩ ∧
      -- The signed block takes the state of `forked` to `state`.
      applySignedBlock config checks engine forked.state signed validateResult = .ok state ∧
      -- The operations of the block start at `input`.
      OperationsInput config checks engine forked.state signed.message input ∧
      -- The operations check the indexed attestation on the state `checked`.
      AttestationSite config checks input signed.message.body
        forked.state.latestBlockHeader.slot checked indexed ∧
      -- The voter is among the attesters of the indexed attestation.
      vote.1 ∈ indexed.attestingIndices.data.toList ∧
      -- The data of the indexed attestation is the data of the vote.
      indexed.data = vote.2 ∧
      -- The indexed attestation is valid on `checked`.
      isValidIndexedAttestation config checks checked indexed = .ok true := by
  obtain ⟨engine, signed, validateResult, state, afterEq, applied, voted⟩ := cast
  obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
  have processed := run.processedOk
  obtain ⟨input, checked, indexed, started, site, signs, dataEq, valid⟩ :=
    blockVotes_verified apart processed voted
  exact ⟨engine, signed, validateResult, _, input, checked, indexed, afterEq, applied,
    started, site, signs, dataEq, valid⟩

/-- The properties of a state that the steps of a chain keep.

- The state keeps the invariant of valid blocks.
- In the first two epochs, its two justified checkpoints are equal.
- Once justification runs, its previous justified epoch is below its previous epoch.
- Its target flags and pending attestations come from votes of a set for their links.
- Its justified checkpoints are below the roots it records from their epochs on.
- Its two justified checkpoints are slack-justified in the model, for the votes of that set. -/
structure SlackChainInvariant (V U : Models.Ffg.Checkpoint β → Finset ValidatorIndex)
    (W : Models.Ffg.Checkpoint β → Set (ValidatorIndex → ℕ)) (genesis : β)
    (attested : Set (ValidatorIndex × AttestationData)) (block : Root → β)
    (forked : ForkedBeaconState preset) : Prop where
  /-- The invariant of valid blocks. -/
  invariant : Invariant forked.state
  /-- In the first two epochs, the two justified checkpoints are equal. -/
  early : JustifiedEarly forked.state
  /-- Once justification runs, the previous justified epoch is below the previous epoch. -/
  separated : JustifiedSeparated forked.state
  /-- From Altair, each target flag comes from a vote of the set for its link. -/
  flagsVoted : TargetFlagsVoted attested forked.state
  /-- Before Altair, each pending attestation is a vote of the set for its link. -/
  pendingVoted : PendingVoted attested forked.state
  /-- The justified checkpoints are below the roots recorded from their epochs on. -/
  roots : RootsAbove block forked.state
  /-- The two justified checkpoints are slack-justified in the model, for the votes of the set. -/
  slack : SlackJustifiedCheckpoints V U W genesis (ffgVotes block attested) block forked.state

/-- The bounds that one step of a chain needs, apart from its sets, weights and votes.

The order of the blocks of the model is an assumption on the map from roots to blocks.

The meaningful choice orders the roots by the links that the states of the chains record. -/
structure SlackStepBounds (block : Root → β) (forked after : ForkedBeaconState preset) : Prop where
  /-- At the end of an epoch, the active stake is more than one and a half increments.

  That stake is the active stake of the current epoch.

  It is asked only of a step that moves the slot, when that slot ends an epoch. -/
  large : after.state.slot ≠ forked.state.slot →
    (forked.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 →
    3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      2 * stake (fun index => balanceAt forked.state index.toNat)
        (getActiveValidatorIndices forked.state (getCurrentEpoch forked.state)).toFinset
  /-- The map from roots to blocks keeps the roots of consecutive slots after the step in order.

  It also keeps the zero root before the root of slot zero. -/
  links : ∀ link ∈ rootLinks after.state, block link.1 ≤ block link.2

/-- The hypotheses that one step of a chain needs, on the states before and after it.

They are the bounds of a step, and two conditions on the sets, weights and votes.

The meaningful sets are the active sets of the epoch and the next one.

The meaningful weights are the effective balances. -/
structure SlackStepHypotheses (config : Config) (checks : SignatureChecks)
    (V U : Models.Ffg.Checkpoint β → Finset ValidatorIndex)
    (W : Models.Ffg.Checkpoint β → Set (ValidatorIndex → ℕ))
    (attested : Set (ValidatorIndex × AttestationData)) (block : Root → β)
    (forked after : ForkedBeaconState preset) : Prop extends SlackStepBounds block forked after
    where
  /-- The set holds each vote that the step casts, when the step is a block. -/
  applied : blockStepVotes config checks forked after ⊆ attested
  /-- At the end of an epoch, the sets and weights match the state for both recent epochs.

  The rules of finalization read both as justified, even when the step keeps neither. -/
  sets : after.state.slot ≠ forked.state.slot →
    (forked.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 → ∀ current : Bool,
      TargetSetsMatch V U W block forked.state
        (if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state)

/-- One step of a chain that meets the hypotheses of a step. -/
def SlackStep (config : Config) (checks : SignatureChecks)
    (V U : Models.Ffg.Checkpoint β → Finset ValidatorIndex)
    (W : Models.Ffg.Checkpoint β → Set (ValidatorIndex → ℕ))
    (attested : Set (ValidatorIndex × AttestationData)) (block : Root → β)
    (forked after : ForkedBeaconState preset) : Prop :=
  ChainStep config checks forked after ∧
    SlackStepHypotheses config checks V U W attested block forked after

/-- A slot step of a chain moves the slot, which the upgrades keep. -/
theorem advanceSlotAcross_slot_ne {forked after : ForkedBeaconState preset}
    (computed : advanceSlotAcross config checks forked = .ok after) :
    after.state.slot ≠ forked.state.slot := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  intro same
  have next := advanceSlot_slot advancedOk
  rw [← processUpgrades_slot upgraded, same] at next
  omega

/-- A slot step keeps the target flags and the pending attestations backed by a set of votes. -/
theorem votedParticipation_advanceSlotAcross
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of block roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {forked after : ForkedBeaconState preset}
    -- In the first two epochs, the two justified checkpoints of the state are equal.
    (early : JustifiedEarly forked.state)
    -- From Altair, each target flag of the state comes from a vote of the set.
    (flagsVoted : TargetFlagsVoted attested forked.state)
    -- Before Altair, each pending attestation of the state comes from votes of the set.
    (pendingVoted : PendingVoted attested forked.state)
    -- The slot step, with the upgrades due, takes `forked` to `after`.
    (computed : advanceSlotAcross config checks forked = .ok after) :
    -- The target flags of `after` still come from votes of the set.
    TargetFlagsVoted attested after.state ∧
      -- The pending attestations of `after` still come from votes of the set.
      PendingVoted attested after.state := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  have pending : PendingVoted attested advanced := by
    by_cases before : forked.fork < .altair
    · exact pendingVoted.of_advanceSlot before apart early advancedOk
    · exact fun before' => absurd before' before
  have flags := flagsVoted.of_advanceSlot positive window early advancedOk
  refine ⟨?_, pending.of_processUpgrades upgraded⟩
  -- Before Altair the upgrade builds the target flags from the pending attestations.
  by_cases altair : .altair ≤ forked.fork
  · exact TargetFlagsVoted.of_processUpgrades (forked := ⟨forked.fork, advanced⟩) altair
      flags upgraded
  · exact TargetFlagsVoted.of_processUpgrades_of_lt_altair (forked := ⟨forked.fork, advanced⟩)
      (Nat.lt_of_not_le altair) pending upgraded

/-- A block keeps the target flags and the pending attestations backed by a set of votes. -/
theorem votedParticipation_processBlock
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    -- The target flags of `state` come from votes of the set.
    (flagsVoted : TargetFlagsVoted attested state)
    -- The pending attestations of `state` come from votes of the set.
    (pendingVoted : PendingVoted attested state)
    -- The set holds the votes of the block, in the committees of `state`.
    (sub : blockVotes state block ⊆ attested)
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- The target flags of `after` come from votes of the set.
    TargetFlagsVoted attested after ∧
      -- The pending attestations of `after` come from votes of the set.
      PendingVoted attested after :=
  ⟨(flagsVoted.of_voteFrame (voteFrame_processBlock apart computed)).mono
      (Set.union_subset subset_rfl sub),
    fun before => (PendingVoted.of_processBlock before apart pendingVoted computed).mono
      (Set.union_subset subset_rfl sub) before⟩

/-- One step of a chain keeps the state invariant and the justified checkpoints apart.

In the first two epochs the two justified checkpoints are equal.

Later the previous justified checkpoint is before the previous epoch. -/
theorem invariant_justified_of_chainStep {forked after : ForkedBeaconState preset}
    (holds : Invariant forked.state) (early : JustifiedEarly forked.state)
    (separated : JustifiedSeparated forked.state) (step : ChainStep config checks forked after) :
    Invariant after.state ∧ JustifiedEarly after.state ∧ JustifiedSeparated after.state := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    exact ⟨(advanceSlotAcross_invariant holds computed).1,
      (early.of_advanceSlot advancedOk).of_processUpgrades upgraded,
      (separated.of_advanceSlot early holds.settled advancedOk).of_processUpgrades upgraded⟩
  | block engine signed _ applied =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
    have blockOk := run.processedOk
    have frame := frame_processBlock blockOk
    exact ⟨frame.invariant holds, early.of_frame frame, separated.of_frame frame⟩

/-- The votes of all blocks between the two states suffice to back the new participation. -/
theorem votedParticipation_chainStep
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of block roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {forked after : ForkedBeaconState preset}
    -- In the first two epochs the justified checkpoints agree.
    (early : JustifiedEarly forked.state)
    -- Both kinds of participation come from the given votes before the step.
    (backed : PendingVoted attested forked.state ∧ TargetFlagsVoted attested forked.state)
    -- Include the votes of any block between the two states.
    (appliedVotes : blockStepVotes config checks forked after ⊆ attested)
    -- The step is a step of a chain from `forked` to `after`.
    (step : ChainStep config checks forked after) :
    -- Both kinds of participation still come from the given votes.
    PendingVoted attested after.state ∧ TargetFlagsVoted attested after.state := by
  cases step with
  | slot computed =>
    exact (votedParticipation_advanceSlotAcross positive window apart early
      backed.2 backed.1 computed).symm
  | @block _ pre _ engine signed validateResult applied =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
    have sub : blockVotes pre signed.message ⊆ attested := fun _ member =>
      appliedVotes ⟨engine, signed, validateResult, _, rfl, applied, member⟩
    exact (votedParticipation_processBlock apart backed.2 backed.1 sub
      run.processedOk).symm

/-- A step keeps justification when the votes back participation in the next state. -/
theorem SlackChainInvariant.of_participation
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of block roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {forked after : ForkedBeaconState preset}
    -- The state before the step has the properties.
    (holds : SlackChainInvariant V U W genesis attested block forked)
    -- The step meets the stake bound and orders the recorded roots.
    (bounds : SlackStepBounds block forked after)
    -- At an epoch boundary the weights and sets match both recent epochs.
    (sets : after.state.slot ≠ forked.state.slot →
      (forked.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 → ∀ current : Bool,
        TargetSetsMatch V U W block forked.state
          (if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state))
    -- The pending attestations and target flags after this step come from the chosen votes.
    (backed : PendingVoted attested after.state ∧ TargetFlagsVoted attested after.state)
    -- The step is a step of a chain from `forked` to `after`.
    (step : ChainStep config checks forked after) :
    -- The state after the step has the properties.
    SlackChainInvariant V U W genesis attested block after := by
  obtain ⟨invariant, early, separated⟩ :=
    invariant_justified_of_chainStep holds.invariant holds.early holds.separated step
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    have moved := advanceSlotAcross_slot_ne computed
    obtain ⟨previousKept, currentKept⟩ := processUpgrades_justified upgraded
    have slack := advanceSlot_slackJustifiedCheckpoints window holds.flagsVoted
      holds.pendingVoted (bounds.large moved) block subset_rfl
      holds.invariant.settled
      holds.separated (fun ne => by
        obtain ⟨recent | recent, -, boundary⟩ :=
          advanceSlot_getBlockRoot_currentJustified_of_ne window advancedOk ne
        · rw [recent]
          exact sets moved boundary false
        · rw [recent]
          exact sets moved boundary true)
      -- Each justified block is in the chain of the block of its recent epoch.
      (fun _ => holds.roots.le_of_getBlockRoot) holds.slack advancedOk
    refine ⟨invariant, early, separated, backed.2, backed.1,
      RootsAbove.of_chainStep positive window holds.roots bounds.links (.slot computed), ?_⟩
    · unfold SlackJustifiedCheckpoints
      rw [previousKept, currentKept]
      exact slack
  | @block _ pre _ engine signed validateResult applied =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
    have blockOk := run.processedOk
    have frame := frame_processBlock blockOk
    refine ⟨invariant, early, separated, backed.2, backed.1,
      RootsAbove.of_chainStep positive window holds.roots bounds.links
        (.block engine signed validateResult applied), ?_⟩
    unfold SlackJustifiedCheckpoints
    rw [frame.previousJustified, frame.currentJustified]
    exact holds.slack

/-- One step of a chain keeps the properties of its states. -/
theorem SlackChainInvariant.of_chainStep
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of block roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {forked after : ForkedBeaconState preset}
    -- The state before the step has the properties.
    (holds : SlackChainInvariant V U W genesis attested block forked)
    -- The step meets its hypotheses on bounds, sets, weights and votes.
    (hypotheses : SlackStepHypotheses config checks V U W attested block forked after)
    -- The step is a step of a chain from `forked` to `after`.
    (step : ChainStep config checks forked after) :
    -- The state after the step has the properties.
    SlackChainInvariant V U W genesis attested block after :=
  holds.of_participation positive window hypotheses.toSlackStepBounds hypotheses.sets
    (votedParticipation_chainStep positive window apart holds.early
      ⟨holds.pendingVoted, holds.flagsVoted⟩ hypotheses.applied step) step

/-- A chain keeps the properties of its states, from its first state to its last.

Each step must meet its hypotheses. -/
theorem SlackChainInvariant.of_chain (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {first last : ForkedBeaconState preset}
    (holds : SlackChainInvariant V U W genesis attested block first)
    (steps : Relation.ReflTransGen (SlackStep config checks V U W attested block) first last) :
    SlackChainInvariant V U W genesis attested block last := by
  induction steps with
  | refl => exact holds
  | tail _ step ih => exact ih.of_chainStep positive window apart step.2 step.1

/-- The genesis state has the properties of the states of a chain. -/
theorem initializeBeaconStateFromEth1_slackChainInvariant {fork : Fork}
    -- The genesis state, the eth1 block and the deposits it starts from, at Phase 0.
    {state : BeaconState preset fork} {eth1BlockHash : Hash32} {eth1Timestamp : UInt64}
    {deposits : Array Deposit}
    -- The genesis fork is Phase 0.
    {phase0 : fork = .phase0}
    -- The genesis state is built from the eth1 block and the deposits.
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state) :
    -- The state has the properties, with the block of the zero root as genesis.
    SlackChainInvariant V U W (block (Vector.replicate 32 0)) attested block
      ⟨fork, state⟩ := by
  have before := lt_altair_of_phase0 phase0
  have holds := initializeBeaconStateFromEth1_invariant computed
  obtain ⟨-, previous, current⟩ := initializeBeaconStateFromEth1_checkpoints computed
  refine ⟨holds, JustifiedEarly.of_initializeBeaconStateFromEth1 computed,
    JustifiedSeparated.of_initializeBeaconStateFromEth1 computed,
    fun altair => absurd altair (Nat.not_le_of_lt before), fun _ current pending member => ?_,
    RootsAbove.of_initializeBeaconStateFromEth1 computed, ?_⟩
  · rw [initializeBeaconStateFromEth1_pending computed] at member
    simp at member
  · unfold SlackJustifiedCheckpoints
    rw [previous, current]
    exact ⟨JustifiedBy.root, JustifiedBy.root⟩

/-- Along a chain from genesis, the two justified checkpoints are slack-justified in the model. -/
theorem slackJustifiedCheckpoints_of_chain
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of block roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The genesis state, the eth1 block and the deposits it starts from, at Phase 0.
    {fork : Fork} {state : BeaconState preset fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The genesis fork is Phase 0.
    {phase0 : fork = .phase0}
    -- The genesis state is built from the eth1 block and the deposits.
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state)
    {last : ForkedBeaconState preset}
    -- Steps that meet their hypotheses lead from genesis to `last`.
    (steps :
      Relation.ReflTransGen (SlackStep config checks V U W attested block) ⟨fork, state⟩ last) :
    -- With the block of the zero root as genesis, the checkpoints of `last` are slack-justified.
    SlackJustifiedCheckpoints V U W (block (Vector.replicate 32 0)) (ffgVotes block attested) block
      last.state :=
  -- The votes of the model are those of a set of votes of the beacon chain.
  --
  -- The target flags and pending attestations of each state come from votes of that set.
  --
  -- Each block step must cast only votes of that set, with the committees of the state before it.
  --
  -- The set of all votes meets these hypotheses.
  --
  -- The smaller the set, the more the theorem says.
  --
  -- The votes of the run are the smallest choice.
  --
  -- The meaningful set holds the votes that the block steps of the chain cast, and no others.
  --
  -- The theorem takes the sets and weights as parameters, matched where a step may justify.
  --
  -- One choice of them can serve a whole chain.
  --
  -- A set of weights can hold the balances of many states.
  --
  -- Nothing bounds them from below, so a choice far from the active sets and balances gives little.
  --
  -- The meaningful ones are the active sets and the effective balances.
  --
  -- Another module instantiates them with the active sets and balances that the chain reads.
  --
  -- An empty second set, or the zero weights, makes every ordered link a slack link.
  (SlackChainInvariant.of_chain positive window apart
    (initializeBeaconStateFromEth1_slackChainInvariant computed) steps).slack

/-- Along a run of chain steps from genesis, the two justified checkpoints are slack-justified. -/
theorem slackJustifiedCheckpoints_of_chainSteps
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of block roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead leaves room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The genesis state, the eth1 block and the deposits it starts from, at Phase 0.
    {fork : Fork} {state : BeaconState preset fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The genesis fork is Phase 0.
    {phase0 : fork = .phase0}
    -- The genesis state is built from the eth1 block and the deposits.
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state)
    {last : ForkedBeaconState preset}
    -- Steps of a chain lead from genesis to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ last)
    -- Each step between genesis and `last` meets its hypotheses, on any run, not only on one.
    (meets : ∀ forked after,
      Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ forked →
      ChainStep config checks forked after →
      Relation.ReflTransGen (ChainStep config checks) after last →
      SlackStepHypotheses config checks V U W attested block forked after) :
    -- With the block of the zero root as genesis, the checkpoints of `last` are slack-justified.
    SlackJustifiedCheckpoints V U W (block (Vector.replicate 32 0)) (ffgVotes block attested) block
      last.state :=
  -- A block that the state transition accepts is such a run.
  slackJustifiedCheckpoints_of_chain positive window apart computed (chainSteps_and steps meets)

end EthLib.Consensus
