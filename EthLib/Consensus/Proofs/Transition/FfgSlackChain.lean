module

public import EthLib.Consensus.Proofs.Transition.FfgRoots
import EthLib.Consensus.Proofs.Participation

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

Before PQ a block accepts an attestation only when the signature checks accept its signature. -/
def blockStepVotes (config : Config) (checks : SignatureChecks)
    (forked after : ForkedBeaconState preset) : Set (ValidatorIndex × AttestationData) :=
  {vote | ∃ (engine : ExecutionEngine preset forked.fork)
    (signed : SignedBeaconBlock preset forked.fork) (validateResult : Bool)
    (state : BeaconState preset forked.fork),
    after = ⟨forked.fork, state⟩ ∧
      applySignedBlock config checks engine forked.state signed validateResult = .ok state ∧
      vote ∈ blockVotes config forked.state signed.message}

/-- The state on which an attestation checks its indexed form, and the check.

Before Altair it is the state that the attestation returns, and from Altair its input.

This holds before PQ, while attestations carry a BLS signature. -/
private theorem processAttestation_checked {fork : Fork} {state after : BeaconState preset fork}
    {parentSlot : Slot} {attestation : Attestation preset fork} (before : fork < .pq)
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    ∃ indexed,
      getIndexedAttestation config (if .altair ≤ fork then state else after) attestation
        (.absent before) = .ok indexed ∧
      isValidIndexedAttestation config checks (if .altair ≤ fork then state else after)
        indexed = .ok true := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair, processAttestationAltair_eq_ok_iff] at computed
    obtain ⟨-, _, _, _, _, _, _, _, -, signed, -⟩ := computed
    simp only [altair, ↓reduceIte]
    exact signed before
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
      -- Before PQ an attestation carries a signature, which the block checks.
      (before : fork < .pq)
      (indexedOk : getIndexedAttestation config (if .altair ≤ fork then mid else next) attestation
        (.absent before) = .ok indexed) :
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

/-- An attestation targets a recent epoch, the epoch of its slot, and is included late enough.

Its target is the current or the previous epoch.

It is included at least the least inclusion delay after its slot.

That holds at every fork, as `process_attestation` checks it. -/
private theorem processAttestation_window {fork : Fork}
    {state after : BeaconState preset fork} {parentSlot : Slot}
    {attestation : Attestation preset fork}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    (attestation.data.target.epoch = getPreviousEpoch state ∨
        attestation.data.target.epoch = getCurrentEpoch state) ∧
      attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot ∧
      attestation.data.slot.toNat + (minAttestationInclusionDelay preset fork).toNat ≤
        state.slot.toNat := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair, processAttestationAltair_eq_ok_iff] at computed
    obtain ⟨⟨recent, epoch, early, -⟩, -⟩ := computed
    exact ⟨recent, epoch, early⟩
  · obtain ⟨recent, epoch, early, -⟩ := processAttestation_checks (Nat.lt_of_not_le altair) computed
    -- Before Altair, and so before PQ, the least delay is `MIN_ATTESTATION_INCLUSION_DELAY`.
    rw [minAttestationInclusionDelay_of_lt_pq
      (Nat.lt_trans (Nat.lt_of_not_le altair) (by decide))]
    exact ⟨recent, epoch, early⟩

/-- A block accepts each of its attestations, and before PQ it checks each of them.

Its target is the current or the previous epoch of the state before the block.

That target is also the epoch of its slot.

The attestation was included at least the least inclusion delay after its slot.

Before PQ the check runs on a state inside the block, after the operations start.

It checks the indexed form that the state before the block reads, since the attesters agree.

It holds for any signature checks.

There must be more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes. -/
theorem processBlock_attestation_checked
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {block : BeaconBlock preset fork} {attestation : Attestation preset fork}
    (computed : processBlock config checks engine state block = .ok after)
    (included : attestation ∈ block.body.attestations.data) :
    ∃ input : BeaconState preset fork,
      OperationsInput config checks engine state block input ∧
      (attestation.data.target.epoch = getPreviousEpoch state ∨
        attestation.data.target.epoch = getCurrentEpoch state) ∧
      attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot ∧
      -- The attestation was included at least the least inclusion delay after its slot.
      attestation.data.slot.toNat + (minAttestationInclusionDelay preset fork).toNat ≤
        state.slot.toNat ∧
      -- Before PQ the block checks its indexed form, with the signature, at a site.
      ∀ before : fork < .pq, ∃ (checked : BeaconState preset fork)
        (indexed : IndexedAttestation preset fork),
        AttestationSite config checks input block.body state.latestBlockHeader.slot checked
          indexed ∧
        -- The check reads the indexed form that the state before the block reads.
        --
        -- The two forms agree, since the attesters agree.
        getIndexedAttestation config state attestation (.absent before) = .ok indexed ∧
        isValidIndexedAttestation config checks checked indexed = .ok true := by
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
  have attesters : getAttestingIndices config (if .altair ≤ fork then mid else next) attestation =
      getAttestingIndices config state attestation :=
    (getAttestingIndices_eq_of_eq (congrArg (·.data) kept.1)
      (congrArg (·.elements) kept.2) attestation).trans same
  -- The attestation reads the slot of the state before the block, which the steps before keep.
  have midFrame : Frame input mid :=
    (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok)
      proposers).toFrame.trans <|
    (BlockFrame.foldlM (fun _ _ _ ok => frame_processAttesterSlashing ok)
      slashings).toFrame.trans
        (Frame.foldlM (fun _ _ _ ok => frame_processAttestation ok) earlier)
  have slot : mid.slot = state.slot := midFrame.slot.trans (frame_operationsInput started).slot
  have window := processAttestation_window processedA
  simp only [getPreviousEpoch, getCurrentEpoch, slot] at window
  obtain ⟨recent, epochEq, late⟩ := window
  refine ⟨input, started, recent, epochEq, late, fun before => ?_⟩
  obtain ⟨indexed, indexedOk, valid⟩ := processAttestation_checked before processedA
  have fromState : getIndexedAttestation config state attestation (.absent before) =
      .ok indexed := by
    rw [← indexedOk]
    simp only [getIndexedAttestation, attesters]
  exact ⟨_, indexed, .attestation split proposers slashings earlier processedA before indexedOk,
    fromState, valid⟩

/-- A vote of a block that applies is in an indexed attestation that the block checked.

The voter is among its attesters, and its data is the data of the vote.

The check ran on a state inside the block, and it accepted.

The result also says where in the block the check ran: at an attestation or an attester slashing.

It holds for any signature checks.

There must be more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes.

This holds before PQ, while attestations carry a BLS signature. -/
theorem blockVotes_verified
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {block : BeaconBlock preset fork} {vote : ValidatorIndex × AttestationData}
    (before : fork < .pq)
    (computed : processBlock config checks engine state block = .ok after)
    (cast : vote ∈ blockVotes config state block) :
    ∃ (input checked : BeaconState preset fork) (indexed : IndexedAttestation preset fork),
      OperationsInput config checks engine state block input ∧
      AttestationSite config checks input block.body state.latestBlockHeader.slot checked
        indexed ∧
      vote.1 ∈ indexed.attestingIndices.data.toList ∧ indexed.data = vote.2 ∧
      -- The check ran on a state inside the block, and it accepted.
      isValidIndexedAttestation config checks checked indexed = .ok true := by
  obtain ⟨attestation, included, dataEq, indices, indicesOk, iMem⟩ := cast
  obtain ⟨input, started, -, -, -, checkedAt⟩ :=
    processBlock_attestation_checked apart computed included
  obtain ⟨checked, indexed, site, indexedOk, valid⟩ := checkedAt before
  -- The indexed form lists the attesters that the vote used.
  obtain ⟨indexed', indexedOk', listed, indexedData, -⟩ :=
    getIndexedAttestation_of_getAttestingIndices (.absent before) indicesOk
  have indexedEq : indexed' = indexed := Except.ok.inj (indexedOk'.symm.trans indexedOk)
  subst indexedEq
  refine ⟨input, checked, indexed', started, site, ?_, ?_, valid⟩
  · rw [listed]
    simpa using iMem
  · rw [indexedData, ← dataEq]

/-- A vote that a block step casts is in an indexed attestation that the block checked.

The step applies a signed block, and the check ran inside that block and accepted.

The voter is among its attesters, and its data is the data of the vote.

It holds for any signature checks.

There must be more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes.

This holds before PQ, while attestations carry a BLS signature. -/
theorem blockStepVotes_verified
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {forked after : ForkedBeaconState preset} {vote : ValidatorIndex × AttestationData}
    (before : forked.fork < .pq)
    (cast : vote ∈ blockStepVotes config checks forked after) :
    ∃ (engine : ExecutionEngine preset forked.fork)
      (signed : SignedBeaconBlock preset forked.fork) (validateResult : Bool)
      (state input checked : BeaconState preset forked.fork)
      (indexed : IndexedAttestation preset forked.fork),
      after = ⟨forked.fork, state⟩ ∧
      applySignedBlock config checks engine forked.state signed validateResult = .ok state ∧
      OperationsInput config checks engine forked.state signed.message input ∧
      AttestationSite config checks input signed.message.body
        forked.state.latestBlockHeader.slot checked indexed ∧
      vote.1 ∈ indexed.attestingIndices.data.toList ∧ indexed.data = vote.2 ∧
      isValidIndexedAttestation config checks checked indexed = .ok true := by
  obtain ⟨engine, signed, validateResult, state, afterEq, applied, voted⟩ := cast
  obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
  have processed := run.processedOk
  obtain ⟨input, checked, indexed, started, site, signs, dataEq, valid⟩ :=
    blockVotes_verified apart before processed voted
  exact ⟨engine, signed, validateResult, _, input, checked, indexed, afterEq, applied,
    started, site, signs, dataEq, valid⟩

/-- The properties of a state that the steps of a chain keep.

- The state keeps the invariant of valid blocks.
- In the first two epochs, its two justified checkpoints are equal.
- Once justification runs, its previous justified epoch is below its previous epoch.
- Its target flags and pending attestations come from votes of a set for their links.
- Its justified checkpoints are below the roots it records from their epochs on.
- Its two justified checkpoints are slack-justified in the model, for the votes of that set. -/
structure SlackChainInvariant (config : Config) (V U : Models.Ffg.Checkpoint β →
  Finset ValidatorIndex)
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
  pendingVoted : PendingVoted config attested forked.state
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

/-- A slot step keeps the target flags and the pending attestations backed by a set of votes.

An epoch must have at least one slot, and the buffer of roots must cover two epochs.

The seed lookahead must leave room in the buffer of RANDAO mixes.

In the first two epochs the two justified checkpoints of the state must be equal. -/
theorem votedParticipation_advanceSlotAcross (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {forked after : ForkedBeaconState preset} (early : JustifiedEarly forked.state)
    (flagsVoted : TargetFlagsVoted attested forked.state)
    (pendingVoted : PendingVoted config attested forked.state)
    (computed : advanceSlotAcross config checks forked = .ok after) :
    TargetFlagsVoted attested after.state ∧ PendingVoted config attested after.state := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  have pending : PendingVoted config attested advanced := by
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

/-- A block keeps the target flags and the pending attestations backed by a set of votes.

The set must hold the votes of the block.

The seed lookahead must leave room in the buffer of RANDAO mixes. -/
theorem votedParticipation_processBlock
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    (flagsVoted : TargetFlagsVoted attested state)
      (pendingVoted : PendingVoted config attested state)
    (sub : blockVotes config state block ⊆ attested)
    (computed : processBlock config checks engine state block = .ok after) :
    TargetFlagsVoted attested after ∧ PendingVoted config attested after :=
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

/-- One step of a chain keeps the properties of its states.

An epoch must have at least one slot, and the buffer of roots must cover two epochs.

The seed lookahead must leave room in the buffer of RANDAO mixes. -/
theorem SlackChainInvariant.of_chainStep (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {forked after : ForkedBeaconState preset}
    (holds : SlackChainInvariant config V U W genesis attested block forked)
    (hypotheses : SlackStepHypotheses config checks V U W attested block forked after)
    (step : ChainStep config checks forked after) :
    SlackChainInvariant config V U W genesis attested block after := by
  obtain ⟨invariant, early, separated⟩ :=
    invariant_justified_of_chainStep holds.invariant holds.early holds.separated step
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    have moved := advanceSlotAcross_slot_ne computed
    obtain ⟨previousKept, currentKept⟩ := processUpgrades_justified upgraded
    obtain ⟨flags, pending⟩ := votedParticipation_advanceSlotAcross positive window apart
      holds.early holds.flagsVoted holds.pendingVoted computed
    have slack := advanceSlot_slackJustifiedCheckpoints window holds.flagsVoted
      holds.pendingVoted (hypotheses.large moved) block subset_rfl
      holds.invariant.settled
      holds.separated (fun ne => by
        obtain ⟨recent | recent, -, boundary⟩ :=
          advanceSlot_getBlockRoot_currentJustified_of_ne window advancedOk ne
        · rw [recent]
          exact hypotheses.sets moved boundary false
        · rw [recent]
          exact hypotheses.sets moved boundary true)
      -- Each justified block is in the chain of the block of its recent epoch.
      (fun _ => holds.roots.le_of_getBlockRoot) holds.slack advancedOk
    refine ⟨invariant, early, separated, flags, pending,
      RootsAbove.of_chainStep positive window holds.roots hypotheses.links (.slot computed), ?_⟩
    · unfold SlackJustifiedCheckpoints
      rw [previousKept, currentKept]
      exact slack
  | @block _ pre _ engine signed validateResult applied =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
    have blockOk := run.processedOk
    have frame := frame_processBlock blockOk
    have sub : blockVotes config pre signed.message ⊆ attested := fun vote member =>
      hypotheses.applied ⟨engine, signed, validateResult, _, rfl, applied, member⟩
    obtain ⟨flags, pending⟩ :=
      votedParticipation_processBlock apart holds.flagsVoted holds.pendingVoted sub blockOk
    refine ⟨invariant, early, separated, flags, pending,
      RootsAbove.of_chainStep positive window holds.roots hypotheses.links
        (.block engine signed validateResult applied), ?_⟩
    unfold SlackJustifiedCheckpoints
    rw [frame.previousJustified, frame.currentJustified]
    exact holds.slack

/-- A chain keeps the properties of its states, from its first state to its last.

Each step must meet its hypotheses. -/
theorem SlackChainInvariant.of_chain (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {first last : ForkedBeaconState preset}
    (holds : SlackChainInvariant config V U W genesis attested block first)
    (steps : Relation.ReflTransGen (SlackStep config checks V U W attested block) first last) :
    SlackChainInvariant config V U W genesis attested block last := by
  induction steps with
  | refl => exact holds
  | tail _ step ih => exact ih.of_chainStep positive window apart step.2 step.1

/-- The genesis state has the properties of the states of a chain.

The genesis block of the model is the block of the zero root, the root of its checkpoints. -/
theorem initializeBeaconStateFromEth1_slackChainInvariant {fork : Fork}
    {state : BeaconState preset fork} {eth1BlockHash : Hash32} {eth1Timestamp : UInt64}
    {deposits : Array Deposit}
    {phase0 : fork = .phase0}
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state) :
    SlackChainInvariant config V U W (block (Vector.replicate 32 0)) attested block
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

/-- Along a chain from genesis, the two justified checkpoints are slack-justified in the model.

Each step must meet its hypotheses.

The genesis block of the model is the block of the zero root.

The sets and weights are bounded from one side only.

So the result is meaningful for the active sets and the effective balances.

Each block step must cast only votes of the set, and this set holds every one of them.

The meaningful set holds the votes that the block steps of the chain cast, and no others. -/
theorem slackJustifiedCheckpoints_of_chain (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {state : BeaconState preset fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    {phase0 : fork = .phase0}
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state)
    {last : ForkedBeaconState preset}
    (steps :
      Relation.ReflTransGen (SlackStep config checks V U W attested block) ⟨fork, state⟩ last) :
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

/-- Along a run of steps of a chain from genesis, the two justified checkpoints are slack-justified.

Each step must meet its hypotheses when a run from genesis reaches it and it reaches the last state.

That is every step between the two, on any run, not only the steps of one run.

The genesis block of the model is the block of the zero root. -/
theorem slackJustifiedCheckpoints_of_chainSteps (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {state : BeaconState preset fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    {phase0 : fork = .phase0}
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state)
    {last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ last)
    (meets : ∀ forked after,
      Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ forked →
      ChainStep config checks forked after →
      Relation.ReflTransGen (ChainStep config checks) after last →
      SlackStepHypotheses config checks V U W attested block forked after) :
    SlackJustifiedCheckpoints V U W (block (Vector.replicate 32 0)) (ffgVotes block attested) block
      last.state :=
  -- A block that the state transition accepts is such a run.
  slackJustifiedCheckpoints_of_chain positive window apart computed (chainSteps_and steps meets)

end EthLib.Consensus
