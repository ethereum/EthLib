module

public import EthLib.Consensus.Proofs.BeaconApi.LightClientBootstrap
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.LightClient.BestUpdates
import EthLib.Consensus.Proofs.Transition.ChainRoots

/-!
# Proofs: the light client data that a full node derives along one run

A run applies at most one block per slot, so slots fix the data derived from its block steps.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The attested slot of a derived update is the slot of its attested block. -/
private theorem createLightClientUpdate_attestedSlot {signatureFork fork finalizedFork : Fork}
    {state : BeaconState preset signatureFork} {block : SignedBeaconBlock preset signatureFork}
    {attestedState : BeaconState preset fork} {attestedBlock : SignedBeaconBlock preset fork}
    {finalizedBlock : Option (SignedBeaconBlock preset finalizedFork)}
    -- The finalized fork is no later than the attested fork.
    {finalizedEarlier : finalizedFork ≤ fork} {update : LightClientUpdate preset fork}
    -- The update is derived from these blocks and states.
    (created : createLightClientUpdate config state block attestedState attestedBlock
      finalizedBlock finalizedEarlier = .ok update) :
    -- The attested header slot equals the attested block slot.
    update.attestedHeader.beacon.slot = attestedBlock.message.slot := by
  obtain ⟨_, -, beacon⟩ :=
    BeaconApi.blockToLightClientHeader_beacon (createLightClientUpdate_fromBlocks created).1
  rw [beacon]

/-- Two updates from one run with the same signature and attested slots give one optimistic update.

This holds whatever finalized blocks the two derivations were given.

The signature block names its attested block only by root, so the attested slot is a premise. -/
theorem createLightClientOptimisticUpdate_eq_of_run {first last : ForkedBeaconState preset}
    {run : Run config checks first last}
    {signatureFork₁ fork₁ finalizedFork₁ signatureFork₂ fork₂ finalizedFork₂ : Fork}
    {before₁ state₁ : BeaconState preset signatureFork₁}
    {engine₁ : ExecutionEngine preset signatureFork₁}
    {block₁ : SignedBeaconBlock preset signatureFork₁}
    -- No fork upgrade is due at `before₁`.
    {due₁ : upgradeDue config ⟨signatureFork₁, before₁⟩ = false}
    -- The first signature block takes `before₁` to `state₁`.
    {ok₁ : applySignedBlock config checks engine₁ before₁ block₁ true = .ok state₁}
    {attestedBefore₁ attestedState₁ : BeaconState preset fork₁}
    {attestedEngine₁ : ExecutionEngine preset fork₁}
    {attestedBlock₁ : SignedBeaconBlock preset fork₁}
    -- No fork upgrade is due at `attestedBefore₁`.
    {attestedDue₁ : upgradeDue config ⟨fork₁, attestedBefore₁⟩ = false}
    -- The first attested block takes `attestedBefore₁` to `attestedState₁`.
    {attestedOk₁ : applySignedBlock config checks attestedEngine₁ attestedBefore₁
      attestedBlock₁ true = .ok attestedState₁}
    {finalized₁ : Option (SignedBeaconBlock preset finalizedFork₁)}
    -- The first finalized fork is no later than `fork₁`.
    {earlier₁ : finalizedFork₁ ≤ fork₁} {update₁ : LightClientUpdate preset fork₁}
    {before₂ state₂ : BeaconState preset signatureFork₂}
    {engine₂ : ExecutionEngine preset signatureFork₂}
    {block₂ : SignedBeaconBlock preset signatureFork₂}
    -- No fork upgrade is due at `before₂`.
    {due₂ : upgradeDue config ⟨signatureFork₂, before₂⟩ = false}
    -- The second signature block takes `before₂` to `state₂`.
    {ok₂ : applySignedBlock config checks engine₂ before₂ block₂ true = .ok state₂}
    {attestedBefore₂ attestedState₂ : BeaconState preset fork₂}
    {attestedEngine₂ : ExecutionEngine preset fork₂}
    {attestedBlock₂ : SignedBeaconBlock preset fork₂}
    -- No fork upgrade is due at `attestedBefore₂`.
    {attestedDue₂ : upgradeDue config ⟨fork₂, attestedBefore₂⟩ = false}
    -- The second attested block takes `attestedBefore₂` to `attestedState₂`.
    {attestedOk₂ : applySignedBlock config checks attestedEngine₂ attestedBefore₂
      attestedBlock₂ true = .ok attestedState₂}
    {finalized₂ : Option (SignedBeaconBlock preset finalizedFork₂)}
    -- The second finalized fork is no later than `fork₂`.
    {earlier₂ : finalizedFork₂ ≤ fork₂} {update₂ : LightClientUpdate preset fork₂}
    -- The first signature block is a block step of the run.
    (signed₁ : run.Contains (.block engine₁ block₁ due₁ ok₁))
    -- The first attested block is a block step of the run.
    (attested₁ : run.Contains (.block attestedEngine₁ attestedBlock₁ attestedDue₁ attestedOk₁))
    -- The first update is derived from those blocks and post-states.
    (created₁ : createLightClientUpdate config state₁ block₁ attestedState₁ attestedBlock₁
      finalized₁ earlier₁ = .ok update₁)
    -- The second signature block is a block step of the run.
    (signed₂ : run.Contains (.block engine₂ block₂ due₂ ok₂))
    -- The second attested block is a block step of the run.
    (attested₂ : run.Contains (.block attestedEngine₂ attestedBlock₂ attestedDue₂ attestedOk₂))
    -- The second update is derived from those blocks and post-states.
    (created₂ : createLightClientUpdate config state₂ block₂ attestedState₂ attestedBlock₂
      finalized₂ earlier₂ = .ok update₂)
    -- Both updates have the same signature slot.
    (signatureSlot : update₁.signatureSlot = update₂.signatureSlot)
    -- Both updates have the same attested slot.
    (attestedSlot : update₁.attestedHeader.beacon.slot = update₂.attestedHeader.beacon.slot) :
    -- Both updates produce the same optimistic update.
    (⟨fork₁, createLightClientOptimisticUpdate update₁⟩ :
        (fork : Fork) × LightClientOptimisticUpdate preset fork) =
      ⟨fork₂, createLightClientOptimisticUpdate update₂⟩ := by
  obtain ⟨made₁, slot₁, _, aggregate₁⟩ := createLightClientUpdate_fromBlocks created₁
  obtain ⟨made₂, slot₂, _, aggregate₂⟩ := createLightClientUpdate_fromBlocks created₂
  obtain ⟨-, stateEq, blockEq⟩ := Run.block_eq_of_slot_eq signed₁ signed₂
    (slot₁.symm.trans (signatureSlot.trans slot₂))
  obtain ⟨-, attestedStateEq, attestedBlockEq⟩ := Run.block_eq_of_slot_eq attested₁ attested₂
    ((createLightClientUpdate_attestedSlot created₁).symm.trans
      (attestedSlot.trans (createLightClientUpdate_attestedSlot created₂)))
  cases stateEq
  cases blockEq
  cases attestedStateEq
  cases attestedBlockEq
  have header : update₁.attestedHeader = update₂.attestedHeader :=
    Except.ok.inj (made₁.symm.trans made₂)
  exact congrArg (Sigma.mk fork₁) (by
    unfold createLightClientOptimisticUpdate
    rw [header, aggregate₁.trans aggregate₂.symm, signatureSlot])

/-- Two updates from one run with the same signature and attested slots are one update.

This needs the same finalized block, or none, in both derivations. -/
theorem createLightClientUpdate_eq_of_run {first last : ForkedBeaconState preset}
    {run : Run config checks first last}
    {signatureFork₁ fork₁ finalizedFork₁ signatureFork₂ fork₂ finalizedFork₂ : Fork}
    {before₁ state₁ : BeaconState preset signatureFork₁}
    {engine₁ : ExecutionEngine preset signatureFork₁}
    {block₁ : SignedBeaconBlock preset signatureFork₁}
    -- No fork upgrade is due at `before₁`.
    {due₁ : upgradeDue config ⟨signatureFork₁, before₁⟩ = false}
    -- The first signature block takes `before₁` to `state₁`.
    {ok₁ : applySignedBlock config checks engine₁ before₁ block₁ true = .ok state₁}
    {attestedBefore₁ attestedState₁ : BeaconState preset fork₁}
    {attestedEngine₁ : ExecutionEngine preset fork₁}
    {attestedBlock₁ : SignedBeaconBlock preset fork₁}
    -- No fork upgrade is due at `attestedBefore₁`.
    {attestedDue₁ : upgradeDue config ⟨fork₁, attestedBefore₁⟩ = false}
    -- The first attested block takes `attestedBefore₁` to `attestedState₁`.
    {attestedOk₁ : applySignedBlock config checks attestedEngine₁ attestedBefore₁
      attestedBlock₁ true = .ok attestedState₁}
    {finalized₁ : Option (SignedBeaconBlock preset finalizedFork₁)}
    -- The first finalized fork is no later than `fork₁`.
    {earlier₁ : finalizedFork₁ ≤ fork₁} {update₁ : LightClientUpdate preset fork₁}
    {before₂ state₂ : BeaconState preset signatureFork₂}
    {engine₂ : ExecutionEngine preset signatureFork₂}
    {block₂ : SignedBeaconBlock preset signatureFork₂}
    -- No fork upgrade is due at `before₂`.
    {due₂ : upgradeDue config ⟨signatureFork₂, before₂⟩ = false}
    -- The second signature block takes `before₂` to `state₂`.
    {ok₂ : applySignedBlock config checks engine₂ before₂ block₂ true = .ok state₂}
    {attestedBefore₂ attestedState₂ : BeaconState preset fork₂}
    {attestedEngine₂ : ExecutionEngine preset fork₂}
    {attestedBlock₂ : SignedBeaconBlock preset fork₂}
    -- No fork upgrade is due at `attestedBefore₂`.
    {attestedDue₂ : upgradeDue config ⟨fork₂, attestedBefore₂⟩ = false}
    -- The second attested block takes `attestedBefore₂` to `attestedState₂`.
    {attestedOk₂ : applySignedBlock config checks attestedEngine₂ attestedBefore₂
      attestedBlock₂ true = .ok attestedState₂}
    {finalized₂ : Option (SignedBeaconBlock preset finalizedFork₂)}
    -- The second finalized fork is no later than `fork₂`.
    {earlier₂ : finalizedFork₂ ≤ fork₂} {update₂ : LightClientUpdate preset fork₂}
    -- The first signature block is a block step of the run.
    (signed₁ : run.Contains (.block engine₁ block₁ due₁ ok₁))
    -- The first attested block is a block step of the run.
    (attested₁ : run.Contains (.block attestedEngine₁ attestedBlock₁ attestedDue₁ attestedOk₁))
    -- The first update is derived from those blocks and post-states.
    (created₁ : createLightClientUpdate config state₁ block₁ attestedState₁ attestedBlock₁
      finalized₁ earlier₁ = .ok update₁)
    -- The second signature block is a block step of the run.
    (signed₂ : run.Contains (.block engine₂ block₂ due₂ ok₂))
    -- The second attested block is a block step of the run.
    (attested₂ : run.Contains (.block attestedEngine₂ attestedBlock₂ attestedDue₂ attestedOk₂))
    -- The second update is derived from those blocks and post-states.
    (created₂ : createLightClientUpdate config state₂ block₂ attestedState₂ attestedBlock₂
      finalized₂ earlier₂ = .ok update₂)
    -- Both updates have the same signature slot.
    (signatureSlot : update₁.signatureSlot = update₂.signatureSlot)
    -- Both updates have the same attested slot.
    (attestedSlot : update₁.attestedHeader.beacon.slot = update₂.attestedHeader.beacon.slot)
    -- Both derivations received the same finalized block, or none.
    (finalizedEq : (⟨finalizedFork₁, finalized₁⟩ :
        (fork : Fork) × Option (SignedBeaconBlock preset fork)) = ⟨finalizedFork₂, finalized₂⟩) :
    -- Both derivations produce the same update.
    (⟨fork₁, update₁⟩ : AnyLightClientUpdate preset) = ⟨fork₂, update₂⟩ := by
  obtain ⟨-, slot₁, -⟩ := createLightClientUpdate_fromBlocks created₁
  obtain ⟨-, slot₂, -⟩ := createLightClientUpdate_fromBlocks created₂
  obtain ⟨-, stateEq, blockEq⟩ := Run.block_eq_of_slot_eq signed₁ signed₂
    (slot₁.symm.trans (signatureSlot.trans slot₂))
  obtain ⟨-, attestedStateEq, attestedBlockEq⟩ := Run.block_eq_of_slot_eq attested₁ attested₂
    ((createLightClientUpdate_attestedSlot created₁).symm.trans
      (attestedSlot.trans (createLightClientUpdate_attestedSlot created₂)))
  cases stateEq
  cases blockEq
  cases attestedStateEq
  cases attestedBlockEq
  cases finalizedEq
  exact congrArg (Sigma.mk fork₁) (Except.ok.inj (created₁.symm.trans created₂))

/-- Two bootstraps from block steps of one run whose headers share a slot are one bootstrap. -/
theorem createLightClientBootstrap_eq_of_run {first last : ForkedBeaconState preset}
    {run : Run config checks first last} {fork₁ fork₂ : Fork}
    {before₁ state₁ : BeaconState preset fork₁} {before₂ state₂ : BeaconState preset fork₂}
    {engine₁ : ExecutionEngine preset fork₁} {engine₂ : ExecutionEngine preset fork₂}
    {block₁ : SignedBeaconBlock preset fork₁} {block₂ : SignedBeaconBlock preset fork₂}
    -- No fork upgrade is due at `before₁`.
    {due₁ : upgradeDue config ⟨fork₁, before₁⟩ = false}
    -- No fork upgrade is due at `before₂`.
    {due₂ : upgradeDue config ⟨fork₂, before₂⟩ = false}
    -- The first block takes `before₁` to `state₁`.
    {ok₁ : applySignedBlock config checks engine₁ before₁ block₁ true = .ok state₁}
    -- The second block takes `before₂` to `state₂`.
    {ok₂ : applySignedBlock config checks engine₂ before₂ block₂ true = .ok state₂}
    {bootstrap₁ : LightClientBootstrap preset fork₁}
    {bootstrap₂ : LightClientBootstrap preset fork₂}
    -- The first block is a block step of the run.
    (one : run.Contains (.block engine₁ block₁ due₁ ok₁))
    -- The second block is a block step of the run.
    (two : run.Contains (.block engine₂ block₂ due₂ ok₂))
    -- The first bootstrap is derived from the first block and post-state.
    (created₁ : createLightClientBootstrap config state₁ block₁ = .ok bootstrap₁)
    -- The second bootstrap is derived from the second block and post-state.
    (created₂ : createLightClientBootstrap config state₂ block₂ = .ok bootstrap₂)
    -- Both bootstrap headers have the same slot.
    (sameSlot : bootstrap₁.header.beacon.slot = bootstrap₂.header.beacon.slot) :
    -- Both derivations produce the same bootstrap.
    (⟨fork₁, bootstrap₁⟩ : (fork : Fork) × LightClientBootstrap preset fork) =
      ⟨fork₂, bootstrap₂⟩ := by
  obtain ⟨_, -, beacon₁⟩ :=
    BeaconApi.blockToLightClientHeader_beacon (createLightClientBootstrap_header created₁)
  obtain ⟨_, -, beacon₂⟩ :=
    BeaconApi.blockToLightClientHeader_beacon (createLightClientBootstrap_header created₂)
  rw [beacon₁, beacon₂] at sameSlot
  obtain ⟨-, stateEq, blockEq⟩ := Run.block_eq_of_slot_eq one two sameSlot
  cases stateEq
  cases blockEq
  exact congrArg (Sigma.mk fork₁) (Except.ok.inj (created₁.symm.trans created₂))


/-! ## One best update per period for the candidates of one run -/

/-- A candidate update that a node derives from two block steps of one run.

The node passes the finalized block that `finalizedOf` gives for the attested post-state. -/
def AnyLightClientUpdate.OfRun {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (finalizedOf :
      ForkedBeaconState preset → (fork : Fork) × Option (SignedBeaconBlock preset fork))
    (candidate : AnyLightClientUpdate preset) : Prop :=
  -- The signature block takes `before` to `state`, with no fork upgrade due at `before`.
  ∃ (signatureFork : Fork) (before state : BeaconState preset signatureFork)
    (engine : ExecutionEngine preset signatureFork) (block : SignedBeaconBlock preset signatureFork)
    (due : upgradeDue config ⟨signatureFork, before⟩ = false)
    (ok : applySignedBlock config checks engine before block true = .ok state)
    -- The attested block, at the fork of the candidate, takes `attestedBefore` to `attestedState`.
    (attestedBefore attestedState : BeaconState preset candidate.1)
    (attestedEngine : ExecutionEngine preset candidate.1)
    (attestedBlock : SignedBeaconBlock preset candidate.1)
    (attestedDue : upgradeDue config ⟨candidate.1, attestedBefore⟩ = false)
    (attestedOk : applySignedBlock config checks attestedEngine attestedBefore attestedBlock true =
      .ok attestedState)
    -- The finalized fork that `finalizedOf` gives is no later than the attested fork.
    (earlier : (finalizedOf ⟨candidate.1, attestedState⟩).1 ≤ candidate.1),
    -- The signature block is a block step of the run.
    run.Contains (.block engine block due ok) ∧
      -- The attested block is a block step of the run, not its start.
      run.Contains (.block attestedEngine attestedBlock attestedDue attestedOk) ∧
      -- The candidate is the update derived from those blocks and post-states.
      createLightClientUpdate config state block attestedState attestedBlock
        (finalizedOf ⟨candidate.1, attestedState⟩).2 earlier = .ok candidate.2

/-- Two candidate lists from one run with the same members keep the same update for each period.

The finalized block that the node passes depends only on the attested post-state. -/
theorem bestUpdatesByPeriod_eq_of_mem_iff_of_run {first last : ForkedBeaconState preset}
    {run : Run config checks first last}
    -- The finalized block, or none, that the node passes for each attested post-state.
    {finalizedOf :
      ForkedBeaconState preset → (fork : Fork) × Option (SignedBeaconBlock preset fork)}
    {one two : List (AnyLightClientUpdate preset)}
    {best₁ best₂ : Std.TreeMap UInt64 (AnyLightClientUpdate preset)}
    -- Each candidate of the first list is derived from block steps of the run.
    (fromRun₁ : ∀ candidate ∈ one, candidate.OfRun run finalizedOf)
    -- Each candidate of the second list is derived from block steps of the run.
    (fromRun₂ : ∀ candidate ∈ two, candidate.OfRun run finalizedOf)
    -- Both lists contain the same candidate updates.
    (same : ∀ candidate, candidate ∈ one ↔ candidate ∈ two)
    -- Selection succeeds on the first list.
    (ok₁ : bestUpdatesByPeriod config one = .ok best₁)
    -- Selection succeeds on the second list.
    (ok₂ : bestUpdatesByPeriod config two = .ok best₂)
    -- Let `period` be any sync committee period.
    (period : UInt64) :
    -- Both selections keep the same update for `period`, or none.
    best₁[period]? = best₂[period]? := by
  have present := bestUpdatesByPeriod_isSome_eq_of_mem_iff same ok₁ ok₂ period
  cases found₁ : best₁[period]? with
  | none =>
    rw [found₁] at present
    cases found₂ : best₂[period]? with
    | none => rfl
    | some _ => simp [found₂] at present
  | some kept₁ =>
    rw [found₁] at present
    obtain ⟨kept₂, found₂⟩ := Option.isSome_iff_exists.mp present.symm
    rw [found₂]
    -- Both kept updates have one rank, so one attested slot and one signature slot.
    obtain ⟨attestedSlot, signatureSlot⟩ := LightClientUpdate.slots_eq_of_updateRank_eq
      (bestUpdatesByPeriod_rank_eq_of_mem_iff same ok₁ ok₂ found₁ found₂)
    obtain ⟨fork₁, update₁⟩ := kept₁
    obtain ⟨fork₂, update₂⟩ := kept₂
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, signed₁, attested₁, created₁⟩ :=
      fromRun₁ _ (bestUpdatesByPeriod_mem ok₁ found₁)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, signed₂, attested₂, created₂⟩ :=
      fromRun₂ _ (bestUpdatesByPeriod_mem ok₂ found₂)
    -- One attested slot on one run gives one attested post-state, so one finalized block.
    have states := (Run.block_eq_of_slot_eq attested₁ attested₂
      ((createLightClientUpdate_attestedSlot created₁).symm.trans
        (attestedSlot.trans (createLightClientUpdate_attestedSlot created₂)))).2.1
    exact congrArg some (createLightClientUpdate_eq_of_run signed₁ attested₁ created₁ signed₂
      attested₂ created₂ signatureSlot attestedSlot (congrArg finalizedOf states))

end EthLib.Consensus
