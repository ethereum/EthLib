module

public import EthLib.Consensus.Proofs.BeaconApi.LightClient
public import EthLib.Consensus.Proofs.BeaconApi.LightClientBootstrap
public import EthLib.Consensus.Proofs.LightClient.BestUpdates
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.ChainRoots

/-!
# Proofs: one light client update per signature slot on a chain

On one run, two block steps at the same slot are one step.

So two updates from block steps of the run with the same signature and attested slots agree.

Two bootstraps from block steps of the run whose headers have the same slot also agree.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Two block steps of a run whose blocks share a slot have the same post-state and block. -/
private theorem block_step_unique {first last : ForkedBeaconState preset}
    {run : Run config checks first last} {fork₁ fork₂ : Fork}
    {before₁ after₁ : BeaconState preset fork₁} {before₂ after₂ : BeaconState preset fork₂}
    {engine₁ : ExecutionEngine preset fork₁} {engine₂ : ExecutionEngine preset fork₂}
    {block₁ : SignedBeaconBlock preset fork₁} {block₂ : SignedBeaconBlock preset fork₂}
    -- No fork upgrade is due at `before₁`.
    {due₁ : upgradeDue config ⟨fork₁, before₁⟩ = false}
    -- No fork upgrade is due at `before₂`.
    {due₂ : upgradeDue config ⟨fork₂, before₂⟩ = false}
    -- The first block takes `before₁` to `after₁`, with validation on.
    {ok₁ : applySignedBlock config checks engine₁ before₁ block₁ true = .ok after₁}
    -- The second block takes `before₂` to `after₂`, with validation on.
    {ok₂ : applySignedBlock config checks engine₂ before₂ block₂ true = .ok after₂}
    -- The run contains the first block step.
    (one : run.Contains (.block engine₁ block₁ due₁ ok₁))
    -- The run contains the second block step.
    (two : run.Contains (.block engine₂ block₂ due₂ ok₂))
    -- Both blocks have the same slot.
    (sameSlot : block₁.message.slot = block₂.message.slot) :
    -- Both steps reach the same post-state.
    (⟨fork₁, after₁⟩ : ForkedBeaconState preset) = ⟨fork₂, after₂⟩ ∧
      -- Both steps apply the same signed block.
      (⟨fork₁, block₁⟩ : (fork : Fork) × SignedBeaconBlock preset fork) = ⟨fork₂, block₂⟩ := by
  rcases Run.contains_same_or_before one two with same | ⟨⟨mid⟩⟩ | ⟨⟨mid⟩⟩
  · obtain ⟨beforeEq, afterEq, stepEq⟩ := same
    cases beforeEq
    cases afterEq
    cases stepEq
    exact ⟨rfl, rfl⟩
  · exact absurd (congrArg UInt64.toNat sameSlot) (Nat.ne_of_lt (Run.block_slot_lt ok₁ mid ok₂))
  · exact absurd (congrArg UInt64.toNat sameSlot).symm
      (Nat.ne_of_lt (Run.block_slot_lt ok₂ mid ok₁))

/-- Peel one existential step from a bind chain. -/
private theorem peel {α : Type} {p q : α → Prop} {r : Prop} (chain : ∃ a, p a ∧ q a)
    (next : ∀ a, p a → q a → r) : r :=
  let ⟨a, fact, rest⟩ := chain
  next a fact rest

/-- A derived update holds the attested header, the sync aggregate and the signature slot. -/
private theorem createLightClientUpdate_parts {signatureFork fork finalizedFork : Fork}
    {state : BeaconState preset signatureFork} {block : SignedBeaconBlock preset signatureFork}
    {attestedState : BeaconState preset fork} {attestedBlock : SignedBeaconBlock preset fork}
    {finalizedBlock : Option (SignedBeaconBlock preset finalizedFork)}
    -- The finalized fork is no later than the attested fork.
    {finalizedEarlier : finalizedFork ≤ fork} {update : LightClientUpdate preset fork}
    -- The update is derived from these blocks and states.
    (created : createLightClientUpdate config state block attestedState attestedBlock
      finalizedBlock finalizedEarlier = .ok update) :
    -- The attested header is built from the attested block.
    blockToLightClientHeader config attestedBlock = .ok update.attestedHeader ∧
      -- The signature slot is the slot of the signature block.
      update.signatureSlot = block.message.slot ∧
      -- The sync aggregate comes from the signature block.
      ∃ altair : .altair ≤ signatureFork,
        update.syncAggregate = block.message.body.syncAggregate altair := by
  cases finalizedBlock
  all_goals
    unfold createLightClientUpdate at created
    simp only [bind_ok_iff] at created
    obtain ⟨_, -, ⟨signatureAltair⟩, -, tail⟩ := created
    repeat (refine peel tail fun _ _ tail => ?_)
    split_ifs at tail
    all_goals simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw, throwThe,
      MonadExceptOf.throw, reduceCtorEq, false_and, and_false, exists_false] at tail
    all_goals repeat (refine peel tail fun _ _ tail => ?_)
    all_goals
      subst tail
      exact ⟨(by assumption), rfl, signatureAltair, rfl⟩

/-- The attested slot of a derived update is the slot of its attested block. -/
private theorem createLightClientUpdate_attested_slot {signatureFork fork finalizedFork : Fork}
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
  obtain ⟨_, -, beacon⟩ := blockToLightClientHeader_beacon (createLightClientUpdate_parts created).1
  rw [beacon]

/-- A derived bootstrap holds the header of its block. -/
private theorem createLightClientBootstrap_header {fork : Fork} {state : BeaconState preset fork}
    {block : SignedBeaconBlock preset fork} {bootstrap : LightClientBootstrap preset fork}
    (created : createLightClientBootstrap config state block = .ok bootstrap) :
    blockToLightClientHeader config block = .ok bootstrap.header := by
  unfold createLightClientBootstrap at created
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at created
  repeat (refine peel created fun _ _ created => ?_)
  subst created
  assumption

/-- Two updates from one run with the same signature and attested slots give one optimistic update.

This holds whatever finalized blocks the two derivations were given. -/
theorem createLightClientUpdate_optimistic_eq_of_run {first last : ForkedBeaconState preset}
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
  obtain ⟨made₁, slot₁, _, aggregate₁⟩ := createLightClientUpdate_parts created₁
  obtain ⟨made₂, slot₂, _, aggregate₂⟩ := createLightClientUpdate_parts created₂
  obtain ⟨stateEq, blockEq⟩ := block_step_unique signed₁ signed₂
    (slot₁.symm.trans (signatureSlot.trans slot₂))
  obtain ⟨attestedStateEq, attestedBlockEq⟩ := block_step_unique attested₁ attested₂
    ((createLightClientUpdate_attested_slot created₁).symm.trans
      (attestedSlot.trans (createLightClientUpdate_attested_slot created₂)))
  cases stateEq
  cases blockEq
  cases attestedStateEq
  cases attestedBlockEq
  have header : update₁.attestedHeader = update₂.attestedHeader :=
    Except.ok.inj (made₁.symm.trans made₂)
  exact congrArg (Sigma.mk fork₁) (by
    unfold createLightClientOptimisticUpdate
    rw [header, aggregate₁.trans aggregate₂.symm, signatureSlot])

/-- Two updates from one run with the same slots and finalized block are one update. -/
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
  obtain ⟨-, slot₁, -⟩ := createLightClientUpdate_parts created₁
  obtain ⟨-, slot₂, -⟩ := createLightClientUpdate_parts created₂
  obtain ⟨stateEq, blockEq⟩ := block_step_unique signed₁ signed₂
    (slot₁.symm.trans (signatureSlot.trans slot₂))
  obtain ⟨attestedStateEq, attestedBlockEq⟩ := block_step_unique attested₁ attested₂
    ((createLightClientUpdate_attested_slot created₁).symm.trans
      (attestedSlot.trans (createLightClientUpdate_attested_slot created₂)))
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
    blockToLightClientHeader_beacon (createLightClientBootstrap_header created₁)
  obtain ⟨_, -, beacon₂⟩ :=
    blockToLightClientHeader_beacon (createLightClientBootstrap_header created₂)
  rw [beacon₁, beacon₂] at sameSlot
  obtain ⟨stateEq, blockEq⟩ := block_step_unique one two sameSlot
  cases stateEq
  cases blockEq
  exact congrArg (Sigma.mk fork₁) (Except.ok.inj (created₁.symm.trans created₂))

end EthLib.Consensus.BeaconApi
