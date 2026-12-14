module

public import EthLib.Consensus.Proofs.Transition.BuilderDebtOperations
public import EthLib.Consensus.Proofs.Transition.BuilderDebtWithdrawals
public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.TargetSlots
import EthLib.Base.Proofs.List

/-!
# Proofs: blocks and slots keep each builder's debt covered

The balance of each builder covers its debt, from the upgrade to Gloas on.

A block keeps it as a whole.

The slots and the fork upgrades keep it too.

[EIP-7732] adds the builders, their bids, their payments and their withdrawals.

[EIP-7732]: https://eips.ethereum.org/EIPS/eip-7732#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- The mainnet and minimal presets have at least two slots in an epoch. -/
theorem twoSlotsPerEpoch_presets :
    2 ≤ Preset.mainnet.SLOTS_PER_EPOCH.toNat ∧ 2 ≤ Preset.minimal.SLOTS_PER_EPOCH.toNat := by
  decide

/-! ## The upgrades -/

/-- A state with no pending payment, no queued withdrawal and a latest bid of no value is covered.
-/
private theorem BuilderDebtCovered.of_empty {gloas : .glamsterdam ≤ fork}
    (payments : (state.builderPendingPayments gloas).elements = Vector.replicate _ .empty)
    (withdrawals : (state.builderPendingWithdrawals gloas).data = #[])
    (value : (state.latestExecutionPayloadBid gloas).value = 0) :
    BuilderDebtCovered state gloas := by
  have total : ∀ index, pendingBuilderTotal state gloas index = 0 := fun _ => by
    simp [pendingBuilderTotal, owedBy, payments, withdrawals, BuilderPendingPayment.empty]
  have late : ∀ index, lateBidValue state gloas index = 0 := fun _ => by
    simp [lateBidValue, value]
  have empty : ∀ k, paymentAt state gloas k = .empty := paymentAt_of_replicate payments
  refine ⟨fun index => ?_, fun index _ _ _ => ?_, fun position _ => ?_, fun k _ => empty k⟩
  · rw [total, late]
    exact Nat.zero_le _
  · rw [total, late]
  · rw [empty]
    exact ⟨rfl, .inl rfl⟩

/-- The upgrade to Gloas starts with each builder's debt covered. -/
theorem builderDebtCovered_upgradeToGloas {pre : BeaconState preset .fusaka}
    {post : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok post) :
    BuilderDebtCovered post (by decide) :=
  -- The upgrade starts with no debt, no payment and a latest bid of no value.
  have ⟨payments, withdrawals, value⟩ := upgradeToGloas_builderFields computed
  .of_empty payments withdrawals value

/-- The upgrade to Heze keeps each builder's debt covered. -/
theorem BuilderDebtCovered.upgradeToHeze {pre : BeaconState preset .glamsterdam}
    {post : BeaconState preset .hegota} (holds : BuilderDebtCovered pre (by decide))
    (computed : upgradeToHeze config pre = .ok post) : BuilderDebtCovered post (by decide) := by
  obtain rfl := upgradeToHeze_ok_iff.mp computed
  -- The upgrade copies every field that the invariant reads, and the bid keeps its value.
  have position : parentPaymentPosition (upgradeHezeFields config pre) =
      parentPaymentPosition pre := rfl
  have total : ∀ index, pendingBuilderTotal (upgradeHezeFields config pre) (by decide) index =
      pendingBuilderTotal pre (by decide) index := fun _ => rfl
  have late : ∀ index, lateBidValue (upgradeHezeFields config pre) (by decide) index =
      lateBidValue pre (by decide) index := fun _ => by
    simp only [lateBidValue, latePaymentOpen, position]
    rfl
  have balance : ∀ index, builderBalance (upgradeHezeFields config pre) (by decide) index =
      builderBalance pre (by decide) index := fun _ => rfl
  refine ⟨fun index => ?_, fun index builder found exited => ?_, fun p found => ?_,
    fun k later => ?_⟩
  · rw [total, late, balance]
    exact holds.covered index
  · rw [total, late]
    exact holds.exitedClear index builder found exited
  · exact holds.parentFresh p (position ▸ found)
  · exact holds.laterEmpty k fun parent found => later parent (position ▸ found)

/-! ## Blocks -/

/-- The parent payload keeps or grows the registry of builders.

It adds at most one builder for each builder deposit request that a payload may carry. -/
private theorem builders_size_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    (state.builders gloas).data.size ≤ (after.builders gloas).data.size ∧
      (after.builders gloas).data.size ≤ (state.builders gloas).data.size +
        preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk,
      exitsOk, -, rfl⟩
  · exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
  have paid := settleParentPayment_builders settledOk
  -- The requests of validators keep the builder fields.
  have frame := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
  -- Each builder deposit adds at most one builder, and each exit none.
  have grown := foldlM_ok_invariant
    (fun s => (state.builders gloas).data.size ≤ (s.builders gloas).data.size)
    (fun _ _ _ before ok => Nat.le_trans before (processBuilderDepositRequest_buildersGrow ok))
    (Nat.le_of_eq (by rw [frame.builders, paid])) buildersOk
  have deposited := foldlM_ok_le_add_sum (fun s => (s.builders gloas).data.size) (fun _ => 1)
    (fun _ _ _ ok => processBuilderDepositRequest_builders_le ok) buildersOk
  have exited := foldlM_ok_le_add_sum (fun s => (s.builders gloas).data.size) (fun _ => 0)
    (fun _ _ _ ok => Nat.le_of_eq (processBuilderExitRequest_builders_size ok)) exitsOk
  have kept := foldlM_ok_invariant
    (fun s => (state.builders gloas).data.size ≤ (s.builders gloas).data.size)
    (fun _ _ _ before ok => Nat.le_trans before (processBuilderExitRequest_buildersGrow ok))
    grown exitsOk
  -- A payload holds at most its limit of builder deposit requests.
  have few := ((body.parentExecutionRequests gloas).builderDeposits gloas).bound
  simp only [List.map_const', List.sum_replicate_nat, Nat.mul_one, Nat.mul_zero, Nat.add_zero,
    Array.length_toList] at deposited exited
  rw [frame.builders, paid] at deposited
  exact ⟨kept, Nat.le_trans exited (by omega)⟩

/-- The sync aggregate keeps the builder fields, the slot and the slot of the latest block. -/
private theorem builderFrame_processSyncAggregate {altair : .altair ≤ fork}
    {aggregate : SyncAggregate preset}
    (computed : processSyncAggregate config checks state altair aggregate = .ok after) :
    BuilderFrame state after := by
  obtain ⟨run, rfl⟩ := processSyncAggregate_ok computed
  have folded := run.nextOk
  rw [← Array.foldlM_toList] at folded
  refine BuilderFrame.foldlM (fun _ member _ ok => ?_) folded
  cases signed : member.2
  · exact builderFrame_decreaseBalance ((applySyncReward_ok_iff_of_unsigned signed).mp ok)
  · obtain ⟨step, rfl⟩ := applySyncReward_ok_of_signed signed ok
    exact (builderFrame_increaseBalance step.raisedOk).trans
      (builderFrame_increaseBalance step.paidOk)

/-- From Gloas, a block runs its parent, header, withdrawal and bid steps, then the rest. -/
theorem processBlock_gloas_steps (gloas : .glamsterdam ≤ fork)
    {block : BeaconBlock preset fork}
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    ∃ parented headed withdrawn bidded voted operated, ∃ payload,
      Consensus.processParentExecutionPayload config checks state gloas block.body =
        .ok parented ∧
      processBlockHeader parented block = .ok headed ∧
      processWithdrawals headed (Nat.le_trans (by decide) gloas) payload = .ok withdrawn ∧
      processExecutionPayloadBid config checks withdrawn gloas
        (block.body.signedExecutionPayloadBid gloas) = .ok bidded ∧
      -- The steps between the bid and the operations keep the builder fields and the two slots.
      BuilderFrame bidded voted ∧
      processOperations config checks voted block.body state.latestBlockHeader.slot =
        .ok operated ∧
      -- So do the steps after the operations.
      BuilderFrame operated after ∧
      -- The validators after the header are at most those after the block.
      headed.validators.data.size ≤ after.validators.data.size ∧
      -- The number of builders after the header is that after the block.
      (headed.builders gloas).data.size = (after.builders gloas).data.size := by
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) gloas
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  -- The execution part runs the withdrawals, then the bid step, which gives its result.
  obtain ⟨execution, -, revealedOk⟩ := run.exists_execution bellatrix
  have withdrawnOk := execution.withdrawnOk (Nat.le_trans (by decide) gloas)
  have biddedOk := execution.bidOk gloas
  have revealedFrame : BuilderFrame execution.result run.input.revealed := by
    obtain ⟨_, revealed⟩ := processRandao_eq revealedOk
    rw [revealed]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- Heze drops the vote on the deposit contract.
  have votedFrame : BuilderFrame run.input.revealed run.input.voted ∧
      BlockFrame run.input.revealed run.input.voted := by
    by_cases before : fork < .hegota
    · refine ⟨?_, frame_processEth1Data (run.input.votedOk before)⟩
      obtain ⟨_, _, rest⟩ := processEth1Data_eq (run.input.votedOk before)
      rw [← rest]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [run.input.votedSkipped (Nat.le_of_not_lt before)]
      exact ⟨BuilderFrame.refl _, BlockFrame.refl _⟩
  -- Here, from Altair, the sync aggregate runs.
  have synced := run.syncedOk (Nat.le_trans (by decide) gloas)
  have syncedFrame := builderFrame_processSyncAggregate synced
  have grows := Nat.le_trans (frame_processWithdrawals withdrawnOk).registryGrows <|
    Nat.le_trans (frame_processExecutionPayloadBid biddedOk).registryGrows <|
    Nat.le_trans (frame_processRandao revealedOk).registryGrows <|
    Nat.le_trans votedFrame.2.registryGrows <|
    Nat.le_trans (frame_processOperations run.operatedOk).registryGrows
      (frame_processSyncAggregate synced).registryGrows
  refine ⟨run.input.parented, run.input.headed, execution.withdrawn, execution.result,
    run.input.voted, run.operated, _, run.input.parentedOk gloas, run.input.headedOk,
    withdrawnOk, biddedOk, revealedFrame.trans votedFrame.1, run.operatedOk, syncedFrame, grows,
    ?_⟩
  rw [← processWithdrawals_builders_size (gloas := gloas) withdrawnOk, syncedFrame.builders,
    processOperations_builders gloas run.operatedOk, votedFrame.1.builders, revealedFrame.builders,
    processExecutionPayloadBid_builders gloas biddedOk]

/-- From Gloas, a block keeps or grows the registry of builders.

It adds at most one builder for each builder deposit request that a payload may carry. -/
private theorem builders_size_processBlock (gloas : .glamsterdam ≤ fork)
    {block : BeaconBlock preset fork}
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    (state.builders gloas).data.size ≤ (after.builders gloas).data.size ∧
      (after.builders gloas).data.size ≤ (state.builders gloas).data.size +
        preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat := by
  obtain ⟨parented, headed, _, _, _, _, _, parentOk, headedOk, -, -, -, -, -, -, size⟩ :=
    processBlock_gloas_steps gloas computed
  have kept : headed.builders = parented.builders := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
    rfl
  rw [← size, kept]
  exact builders_size_processParentExecutionPayload parentOk

/-- From Gloas, a block never shrinks the registry of builders. -/
theorem processBlock_buildersGrow (gloas : .glamsterdam ≤ fork) {block : BeaconBlock preset fork}
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    (state.builders gloas).data.size ≤ (after.builders gloas).data.size :=
  (builders_size_processBlock gloas computed).1

/-- The parent payload adds at most one builder per builder deposit request it may carry. -/
theorem processParentExecutionPayload_builders_le {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    (after.builders gloas).data.size ≤
      (state.builders gloas).data.size + preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat :=
  (builders_size_processParentExecutionPayload computed).2

/-- From Gloas, a block adds at most one builder per builder deposit request a payload may carry. -/
theorem processBlock_builders_le (gloas : .glamsterdam ≤ fork) {block : BeaconBlock preset fork}
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    (after.builders gloas).data.size ≤
      (state.builders gloas).data.size + preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat :=
  (builders_size_processBlock gloas computed).2

/-- Before a block, the latest block is older than the slot of the state.

The header of the block requires it, and the payload of the parent keeps both slots. -/
theorem latestBlockHeader_slot_lt_of_processBlockHeader {gloas : .glamsterdam ≤ fork}
    {block : BeaconBlock preset fork} {parented headed : BeaconState preset fork}
    (parentOk : Consensus.processParentExecutionPayload config checks state gloas block.body =
      .ok parented)
    (headedOk : processBlockHeader parented block = .ok headed) :
    state.latestBlockHeader.slot < state.slot := by
  have inputs := payloadInputs_processParentExecutionPayload parentOk
  obtain ⟨same, newer, -⟩ := processBlockHeader_checks headedOk
  rw [← inputs.slot, ← inputs.latestBlockHeader, ← same]
  exact newer

/-- From Gloas, after the parent payload and the header, the builder debt is settled.

The latest block is then at the slot of the state, which is not the first slot. -/
theorem BuilderDebtCovered.headed {gloas : .glamsterdam ≤ fork}
    {block : BeaconBlock preset fork} {parented headed : BeaconState preset fork}
    (holds : BuilderDebtCovered state gloas)
    (parentOk : Consensus.processParentExecutionPayload config checks state gloas block.body =
      .ok parented)
    (headedOk : processBlockHeader parented block = .ok headed) :
    BuilderDebtSettled headed gloas ∧ headed.latestBlockHeader.slot = headed.slot ∧
      headed.slot ≠ 0 := by
  have older := latestBlockHeader_slot_lt_of_processBlockHeader parentOk headedOk
  obtain ⟨settled, placed⟩ :=
    (holds.processParentExecutionPayload older parentOk).processBlockHeader headedOk
  refine ⟨settled, placed, ?_⟩
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
  show parented.slot ≠ 0
  rw [(payloadInputs_processParentExecutionPayload parentOk).slot]
  intro zero
  rw [zero] at older
  exact absurd older (by simp)

/-- From Gloas, a block as a whole keeps each builder's debt covered.

The preset needs a positive payment quorum and at least two slots in an epoch.

Each registry must hold at most 2^40 entries after the block. -/
theorem BuilderDebtCovered.processBlock (positive : preset.PaymentQuorumPositive)
    -- An epoch must have at least two slots.
    --
    -- Then the current epoch is never the far future one.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {gloas : .glamsterdam ≤ fork}
    {block : BeaconBlock preset fork} (holds : BuilderDebtCovered state gloas)
    -- Each registry must hold at most 2^40 entries, so that a withdrawal index names one builder.
    --
    -- The state transition does not bound the registries, so the theorems assume both bounds.
    --
    -- They assume them after the block or at the end of a chain, since no step shrinks a registry.
    (validatorsFit : after.validators.data.size ≤ 2 ^ 40)
    (buildersFit : (after.builders gloas).data.size ≤ 2 ^ 40)
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    BuilderDebtCovered after gloas := by
  obtain ⟨parented, headed, withdrawn, bidded, voted, operated, _, parentOk, headedOk,
    withdrawnOk, biddedOk, votedFrame, operatedOk, syncedFrame, grows, size⟩ :=
    processBlock_gloas_steps gloas computed
  -- The parent payload settles the parent payment and weakens the invariant.
  obtain ⟨settled, placed, started⟩ := holds.headed parentOk headedOk
  -- The withdrawals keep the form inside a block, and the bid restores the invariant.
  have withdrawnInputs := payloadInputs_processWithdrawals withdrawnOk
  have paid := settled.processWithdrawals (Nat.le_trans grows validatorsFit)
    (by rw [size]; exact buildersFit) (getCurrentEpoch_ne_farFuture twoSlots headed) withdrawnOk
  have bidInputs := payloadInputs_processExecutionPayloadBid biddedOk
  have bidSlot : bidded.slot = headed.slot := bidInputs.slot.trans withdrawnInputs.slot
  have bidHeader : bidded.latestBlockHeader = headed.latestBlockHeader :=
    bidInputs.latestBlockHeader.trans withdrawnInputs.latestBlockHeader
  have bidHolds := paid.processExecutionPayloadBid positive
    (by rw [withdrawnInputs.latestBlockHeader, withdrawnInputs.slot]; exact placed) biddedOk
  -- The operations then keep it, and so do the steps around them.
  have operatedHolds := (bidHolds.of_frame votedFrame).processOperations positive
    (by rw [votedFrame.headerSlot, votedFrame.slot, bidHeader, bidSlot]; exact placed)
    (by rw [votedFrame.slot, bidSlot]; exact started) operatedOk
  -- The sync aggregate keeps it too.
  exact operatedHolds.of_frame syncedFrame

/-- From Gloas, after a full parent, a block's withdrawals lower each builder's balance.

They lower it by what they take.

They run on the state after the parent payload and the header of the block.

Each registry must hold at most 2^40 entries after the block. -/
theorem BuilderDebtCovered.processBlock_builderBalance {gloas : .glamsterdam ≤ fork}
    {block : BeaconBlock preset fork} (holds : BuilderDebtCovered state gloas)
    (validatorsFit : after.validators.data.size ≤ 2 ^ 40)
    (buildersFit : (after.builders gloas).data.size ≤ 2 ^ 40)
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    ∃ paid headed,
      Consensus.processParentExecutionPayload config checks state gloas block.body = .ok paid ∧
      processBlockHeader paid block = .ok headed ∧
      ∀ (capella : .shapella ≤ fork)
        (payload : Until .glamsterdam fork (ExecutionPayload preset fork))
        (withdrawn : BeaconState preset fork) (expected : ExpectedWithdrawals),
        isParentBlockFull headed gloas = true →
        getExpectedWithdrawals headed capella = .ok expected →
        Consensus.processWithdrawals headed capella payload = .ok withdrawn →
        ∀ index : BuilderIndex, index.toNat < (headed.builders gloas).data.size →
          -- No builder withdrawal falls short.
          --
          -- This holds in a block from a covered state after a full parent.
          builderBalance withdrawn gloas index +
              withdrawnFrom expected.withdrawals (convertBuilderIndexToValidatorIndex index) =
            builderBalance headed gloas index := by
  obtain ⟨parented, headed, _, _, _, _, _, parentOk, headedOk, -, -, -, -, -, grows, size⟩ :=
    processBlock_gloas_steps gloas computed
  obtain ⟨settled, -, -⟩ := holds.headed parentOk headedOk
  refine ⟨parented, headed, parentOk, headedOk,
    fun _ _ _ _ full expectedOk withdrawnOk _ member => ?_⟩
  exact settled.processWithdrawals_builderBalance (Nat.le_trans grows validatorsFit)
    (by rw [size]; exact buildersFit) full expectedOk withdrawnOk member

/-! ## Slots and the state transition

The slots keep the invariant too, under a payment quorum of at least one gwei.
-/

/-- A run of slots never shrinks the registry of validators. -/
theorem processSlots_registryGrows {slot : Slot}
    (computed : processSlots config checks state slot = .ok after) :
    state.validators.data.size ≤ after.validators.data.size := by
  simp only [Consensus.processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨-, -, advanced⟩ := computed
  exact advanceSlots_registryGrows advanced

/-- From Gloas, each valid block keeps each builder's debt covered, with the slots before it.

The preset needs a positive payment quorum and at least two slots in an epoch.

Each registry must hold at most 2^40 entries after the block. -/
theorem BuilderDebtCovered.stateTransition (positive : preset.PaymentQuorumPositive)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {gloas : .glamsterdam ≤ fork}
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    (holds : BuilderDebtCovered state gloas)
    (validatorsFit : after.validators.data.size ≤ 2 ^ 40)
    (buildersFit : (after.builders gloas).data.size ≤ 2 ^ 40)
    (computed : Consensus.stateTransition config checks engine state signed validateResult =
      .ok after) :
    BuilderDebtCovered after gloas := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  exact (holds.processSlots positive run.advancedOk).processBlock positive twoSlots validatorsFit
    buildersFit run.block.processedOk

/-- A chain of valid blocks never shrinks the registry of validators. -/
private theorem stateTransitions_registryGrows {validateResult : Bool} :
    ∀ {blocks : List (SignedBeaconBlock preset fork)} {state after : BeaconState preset fork},
      blocks.foldlM (fun state signed =>
        Consensus.stateTransition config checks engine state signed validateResult) state =
          .ok after →
      state.validators.data.size ≤ after.validators.data.size
  | [], _, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact Nat.le_refl _
  | _ :: _, _, _, computed => by
    rw [List.foldlM_cons] at computed
    obtain ⟨_, stepOk, restOk⟩ := bind_ok_iff.mp computed
    obtain ⟨run, rfl⟩ := stateTransition_steps stepOk
    exact Nat.le_trans (Nat.le_trans (processSlots_registryGrows run.advancedOk)
      (frame_processBlock run.block.processedOk).registryGrows)
      (stateTransitions_registryGrows restOk)

/-- From Gloas, a chain of valid blocks never shrinks the registry of builders. -/
theorem stateTransitions_buildersGrow (gloas : .glamsterdam ≤ fork) {validateResult : Bool} :
    ∀ {blocks : List (SignedBeaconBlock preset fork)} {state after : BeaconState preset fork},
      blocks.foldlM (fun state signed =>
        Consensus.stateTransition config checks engine state signed validateResult) state =
          .ok after →
      (state.builders gloas).data.size ≤ (after.builders gloas).data.size
  | [], _, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact Nat.le_refl _
  | _ :: _, _, _, computed => by
    rw [List.foldlM_cons] at computed
    obtain ⟨_, stepOk, restOk⟩ := bind_ok_iff.mp computed
    obtain ⟨run, rfl⟩ := stateTransition_steps stepOk
    have builders := processSlots_builders gloas run.advancedOk
    exact Nat.le_trans
      (by rw [← builders]; exact processBlock_buildersGrow gloas run.block.processedOk)
      (stateTransitions_buildersGrow gloas restOk)

/-- From Gloas, a chain of valid blocks keeps each builder's debt covered.

The preset needs a positive payment quorum and at least two slots in an epoch.

Each registry must hold at most 2^40 entries at the end of the chain. -/
theorem BuilderDebtCovered.stateTransitions (positive : preset.PaymentQuorumPositive)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {gloas : .glamsterdam ≤ fork}
    {validateResult : Bool} :
    ∀ {blocks : List (SignedBeaconBlock preset fork)} {state after : BeaconState preset fork},
      BuilderDebtCovered state gloas →
      after.validators.data.size ≤ 2 ^ 40 → (after.builders gloas).data.size ≤ 2 ^ 40 →
      blocks.foldlM (fun state signed =>
        Consensus.stateTransition config checks engine state signed validateResult) state =
          .ok after →
      BuilderDebtCovered after gloas
  | [], _, _, holds, _, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ holds
  | _ :: _, _, _, holds, validatorsFit, buildersFit, computed => by
    rw [List.foldlM_cons] at computed
    obtain ⟨_, stepOk, restOk⟩ := bind_ok_iff.mp computed
    -- The registries after the step bound those of the end of the chain.
    have stepped := holds.stateTransition positive twoSlots
      (Nat.le_trans (stateTransitions_registryGrows restOk) validatorsFit)
      (Nat.le_trans (stateTransitions_buildersGrow gloas restOk) buildersFit) stepOk
    exact BuilderDebtCovered.stateTransitions positive twoSlots stepped validatorsFit buildersFit
      restOk

/-! ## Across the fork upgrades -/

/-- From Gloas, the balance of each builder covers its debt; before Gloas there is nothing to cover.
-/
def ForkedBuilderDebtCovered (forked : ForkedBeaconState preset) : Prop :=
  ∀ gloas : .glamsterdam ≤ forked.fork, BuilderDebtCovered forked.state gloas

/-- An upgrade keeps a property of the states from Gloas that the upgrade to Heze keeps.

The upgrade to Gloas must establish it. -/
private theorem upgradeNext_fromGloas
    {property : (fork : Base.Fork) → BeaconState preset fork → .glamsterdam ≤ fork → Prop}
    (toGloas : ∀ {pre : BeaconState preset .fusaka} {post : BeaconState preset .glamsterdam},
      upgradeToGloas config checks pre = .ok post → property _ post (by decide))
    (toHeze : ∀ {pre : BeaconState preset .glamsterdam} {post : BeaconState preset .hegota},
      property _ pre (by decide) → upgradeToHeze config pre = .ok post →
        property _ post (by decide))
    {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : ∀ gloas : .glamsterdam ≤ pre.fork, property _ pre.state gloas)
    (computed : Consensus.upgradeNext config checks pre = .ok post) :
    ∀ gloas : .glamsterdam ≤ post.val.fork, property _ post.val.state gloas := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  -- Only the upgrades to Gloas and to Heze reach a fork that has builders.
  all_goals first
    | (subst computed; intro gloas; dsimp only at gloas; exact absurd gloas (by decide))
    | (obtain ⟨_, upgraded, rfl⟩ := computed
       first
        | (intro gloas; dsimp only at gloas; exact absurd gloas (by decide))
        | exact fun _ => toGloas upgraded
        | exact fun _ => toHeze (holds (Nat.le_refl _)) upgraded)

/-- The upgrades due at a slot keep a property of the states from Gloas.

The upgrade to Gloas must establish it, and the upgrade to Heze keep it. -/
theorem processUpgrades_fromGloas
    {property : (fork : Base.Fork) → BeaconState preset fork → .glamsterdam ≤ fork → Prop}
    (toGloas : ∀ {pre : BeaconState preset .fusaka} {post : BeaconState preset .glamsterdam},
      upgradeToGloas config checks pre = .ok post → property _ post (by decide))
    (toHeze : ∀ {pre : BeaconState preset .glamsterdam} {post : BeaconState preset .hegota},
      property _ pre (by decide) → upgradeToHeze config pre = .ok post →
        property _ post (by decide))
    {forked after : ForkedBeaconState preset}
    (holds : ∀ gloas : .glamsterdam ≤ forked.fork, property _ forked.state gloas)
    (computed : Consensus.processUpgrades config checks forked = .ok after) :
    ∀ gloas : .glamsterdam ≤ after.fork, property _ after.state gloas :=
  processUpgrades_induction
    (property := fun upgraded => ∀ gloas : .glamsterdam ≤ upgraded.fork,
      property _ upgraded.state gloas)
    (fun held stepOk => upgradeNext_fromGloas toGloas toHeze held stepOk) holds computed

/-- The upgrades due at a slot keep each builder's debt covered. -/
theorem ForkedBuilderDebtCovered.processUpgrades {forked after : ForkedBeaconState preset}
    (holds : ForkedBuilderDebtCovered forked)
    (computed : Consensus.processUpgrades config checks forked = .ok after) :
    ForkedBuilderDebtCovered after :=
  processUpgrades_fromGloas (property := fun _ state gloas => BuilderDebtCovered state gloas)
    builderDebtCovered_upgradeToGloas (fun held upgraded => held.upgradeToHeze upgraded) holds
    computed

/-- With a positive quorum, one slot keeps each builder's debt covered, with its upgrades. -/
theorem ForkedBuilderDebtCovered.advanceSlotAcross
    (positive : preset.PaymentQuorumPositive) {forked after : ForkedBeaconState preset}
    (holds : ForkedBuilderDebtCovered forked)
    (computed : Consensus.advanceSlotAcross config checks forked = .ok after) :
    ForkedBuilderDebtCovered after := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  exact ForkedBuilderDebtCovered.processUpgrades (forked := ⟨forked.fork, advanced⟩)
    (fun gloas => (holds gloas).advanceSlot positive advancedOk) upgraded

/-- With a positive quorum, slots keep each builder's debt covered, with the upgrades on the way.
-/
theorem ForkedBuilderDebtCovered.advanceSlotsAcross
    (positive : preset.PaymentQuorumPositive) :
    ∀ {count : Nat} {forked after : ForkedBeaconState preset}, ForkedBuilderDebtCovered forked →
      Consensus.advanceSlotsAcross config checks count forked = .ok after →
      ForkedBuilderDebtCovered after
  | 0, _, _, holds, computed => by
    simp only [Consensus.advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ holds
  | _ + 1, _, _, holds, computed => by
    simp only [Consensus.advanceSlotsAcross, bind_ok_iff] at computed
    obtain ⟨_, nextOk, rest⟩ := computed
    exact ForkedBuilderDebtCovered.advanceSlotsAcross positive
      (holds.advanceSlotAcross positive nextOk) rest

/-- With a positive quorum, a run of slots keeps each builder's debt covered, across forks.

The upgrades on the way keep it too.

So the state before any block of a chain across forks is covered. -/
theorem ForkedBuilderDebtCovered.processSlotsAcross (positive : preset.PaymentQuorumPositive)
    {forked after : ForkedBeaconState preset} {slot : Slot}
    (holds : ForkedBuilderDebtCovered forked)
    (computed : Consensus.processSlotsAcross config checks forked slot = .ok after) :
    ForkedBuilderDebtCovered after := by
  simp only [Consensus.processSlotsAcross, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  exact ForkedBuilderDebtCovered.advanceSlotsAcross positive holds computed

/-- From Gloas, each valid block keeps each builder's debt covered, from a state of any fork.

The upgrades on the way to the slot of the block keep it too.

The preset needs a positive payment quorum and at least two slots in an epoch.

From Gloas, each registry must hold at most 2^40 entries after the block. -/
theorem ForkedBuilderDebtCovered.stateTransitionAcross (positive : preset.PaymentQuorumPositive)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {fork : Base.Fork}
    {engine : ExecutionEngine preset fork} {forked : ForkedBeaconState preset}
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    {after : BeaconState preset fork} (holds : ForkedBuilderDebtCovered forked)
    (validatorsFit : .glamsterdam ≤ fork → after.validators.data.size ≤ 2 ^ 40)
    (buildersFit : ∀ gloas : .glamsterdam ≤ fork, (after.builders gloas).data.size ≤ 2 ^ 40)
    (computed :
      Consensus.stateTransitionAcross config checks engine forked signed validateResult =
        .ok after) :
    ForkedBuilderDebtCovered ⟨fork, after⟩ := by
  obtain ⟨advanced, slotsOk, applied⟩ := stateTransitionAcross_ok computed
  have advancedHolds := holds.processSlotsAcross positive slotsOk
  obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
  have blockOk := run.processedOk
  exact fun gloas => (advancedHolds gloas).processBlock positive twoSlots (validatorsFit gloas)
    (buildersFit gloas) blockOk

/-! ## The builder payment account -/

variable {gloas : .glamsterdam ≤ fork}

private abbrev epochSize (preset : Preset) := preset.SLOTS_PER_EPOCH.toNat

private abbrev parentPosition (state : BeaconState preset fork) :=
  (parentPaymentPosition state).map UInt64.toNat

private abbrev paymentQueue (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) :=
  (state.builderPendingWithdrawals gloas).data.toList

private abbrev withdrawalValue (index : BuilderIndex) (withdrawal : BuilderPendingWithdrawal) :=
  if withdrawal.builderIndex = index then withdrawal.amount.toNat else 0

private abbrev paymentValue (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (index : BuilderIndex) (position : Nat) :=
  withdrawalValue index (paymentAt state gloas position).withdrawal

private abbrev sumPositions (count : Nat) (value : Nat → Nat) :=
  ((List.range count).map value).sum

private abbrev pendingAccount (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (index : BuilderIndex) (position : Nat) :=
  if parentPosition state = some position then 0 else paymentValue state gloas index position

/-- A builder's share of a bid is its value if the builder made it, and zero otherwise. -/
def builderPaymentBidValue (index : BuilderIndex) (bid : ExecutionPayloadBid preset fork) : Nat :=
  if bid.builderIndex = index then bid.value.toNat else 0

/-- A builder's account sums its queued withdrawals, earlier pending payments and latest bid. -/
def builderPaymentAccount (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (index : BuilderIndex) : Nat :=
  owedBy index (state.builderPendingWithdrawals gloas).data.toList +
    ((List.range (2 * preset.SLOTS_PER_EPOCH.toNat)).map fun position =>
      if (parentPaymentPosition state).map UInt64.toNat = some position then 0
      else
        let withdrawal := (paymentAt state gloas position).withdrawal
        if withdrawal.builderIndex = index then withdrawal.amount.toNat else 0).sum +
    builderPaymentBidValue index (state.latestExecutionPayloadBid gloas)

/-- The latest bid matches the header and its pending payment is fresh.

Later entries have zero weight and amount. -/
structure BuilderPaymentAccountInvariant (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) : Prop where
  bidSlot : (state.latestExecutionPayloadBid gloas).slot = state.latestBlockHeader.slot
  -- The latest payment has no weight and can owe only the latest bid to its builder.
  parent : ∀ position, (parentPaymentPosition state).map UInt64.toNat = some position →
    (paymentAt state gloas position).weight = 0 ∧
      ((paymentAt state gloas position).withdrawal.amount = 0 ∨
        ((paymentAt state gloas position).withdrawal.amount =
            (state.latestExecutionPayloadBid gloas).value ∧
          (paymentAt state gloas position).withdrawal.builderIndex =
            (state.latestExecutionPayloadBid gloas).builderIndex))
  -- The late positions are in the current epoch, after the latest block.
  later : ∀ offset < preset.SLOTS_PER_EPOCH.toNat,
    (state.latestBlockHeader.slot.toNat / preset.SLOTS_PER_EPOCH.toNat =
      state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat →
      state.latestBlockHeader.slot.toNat % preset.SLOTS_PER_EPOCH.toNat < offset) →
    (paymentAt state gloas (preset.SLOTS_PER_EPOCH.toNat + offset)).weight = 0 ∧
      (paymentAt state gloas (preset.SLOTS_PER_EPOCH.toNat + offset)).withdrawal.amount = 0

private theorem builderPaymentAccount_eq (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (index : BuilderIndex) :
    builderPaymentAccount state gloas index =
      owedBy index (paymentQueue state gloas) +
        sumPositions (2 * epochSize preset) (pendingAccount state gloas index) +
          builderPaymentBidValue index (state.latestExecutionPayloadBid gloas) := rfl

private theorem sumPositions_le {count : Nat} {f g : Nat → Nat}
    (each : ∀ i < count, f i ≤ g i) : sumPositions count f ≤ sumPositions count g :=
  sum_map_le_sum_map fun i member => each i (List.mem_range.mp member)

private theorem sumPositions_congr {count : Nat} {f g : Nat → Nat}
    (each : ∀ i < count, f i = g i) : sumPositions count f = sumPositions count g :=
  Nat.le_antisymm (sumPositions_le fun i hi => Nat.le_of_eq (each i hi))
    (sumPositions_le fun i hi => Nat.le_of_eq (each i hi).symm)

private theorem sumPositions_halves (count : Nat) (f : Nat → Nat) :
    sumPositions (2 * count) f = sumPositions count f +
      sumPositions count (fun i => f (count + i)) := by
  simp only [sumPositions, Nat.two_mul, List.range_add, List.map_append, List.sum_append,
    List.map_map, Function.comp_def]

private theorem owedBy_filter_positions (index : BuilderIndex)
    (withdrawal : Nat → BuilderPendingWithdrawal) (keep : Nat → Prop) [DecidablePred keep]
    (positions : List Nat) :
    owedBy index ((positions.filter fun i => decide (keep i)).map withdrawal) =
      (positions.map fun i => if keep i then withdrawalValue index (withdrawal i) else 0).sum := by
  induction positions with
  | nil => rfl
  | cons i rest ih =>
    by_cases kept : keep i <;> simp [owedBy, kept] at ih ⊢ <;> rw [ih]

private theorem withdrawalValue_empty (index : BuilderIndex) :
    withdrawalValue index BuilderPendingPayment.empty.withdrawal = 0 := by
  simp [BuilderPendingPayment.empty]

private theorem parentPosition_eq (positive : preset.PaymentQuorumPositive)
    (state : BeaconState preset fork) :
    parentPosition state =
      if state.latestBlockHeader.slot.toNat / epochSize preset =
          state.slot.toNat / epochSize preset then
        some (epochSize preset + state.latestBlockHeader.slot.toNat % epochSize preset)
      else if state.latestBlockHeader.slot.toNat / epochSize preset =
          state.slot.toNat / epochSize preset - 1 then
        some (state.latestBlockHeader.slot.toNat % epochSize preset)
      else none :=
  slotPaymentPosition_map_toNat positive.slotsPerEpoch_bounds state state.latestBlockHeader.slot

private theorem account_same_epoch (positive : preset.PaymentQuorumPositive)
    (header : after.latestBlockHeader.slot = state.latestBlockHeader.slot)
    (bid : after.latestExecutionPayloadBid gloas = state.latestExecutionPayloadBid gloas)
    (queue : paymentQueue after gloas = paymentQueue state gloas)
    (payments : ∀ i, paymentAt after gloas i = paymentAt state gloas i)
    (epoch : after.slot.toNat / epochSize preset = state.slot.toNat / epochSize preset)
    (holds : BuilderPaymentAccountInvariant state gloas) :
    BuilderPaymentAccountInvariant after gloas ∧
      ∀ index, builderPaymentAccount after gloas index =
        builderPaymentAccount state gloas index := by
  have position : parentPosition after = parentPosition state := by
    rw [parentPosition_eq positive after, parentPosition_eq positive state, header, epoch]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [bid, header]
    exact holds.bidSlot
  · intro i found
    change parentPosition after = some i at found
    rw [payments, bid]
    exact holds.parent i (position.symm.trans found)
  · intro i inside later
    rw [payments]
    apply holds.later i inside
    simpa only [header, epoch] using later
  · intro index
    have sums : sumPositions (2 * epochSize preset) (pendingAccount after gloas index) =
        sumPositions (2 * epochSize preset) (pendingAccount state gloas index) :=
      sumPositions_congr fun i _ => by simp only [pendingAccount, paymentValue, position, payments]
    simp only [builderPaymentAccount_eq, queue, bid, sums]

private theorem account_next_epoch (positive : preset.PaymentQuorumPositive)
    (header : after.latestBlockHeader.slot = state.latestBlockHeader.slot)
    (bid : after.latestExecutionPayloadBid gloas = state.latestExecutionPayloadBid gloas)
    {quorum : Gwei} (quorumPos : 0 < quorum)
    (queue : paymentQueue after gloas = paymentQueue state gloas ++
      releasedPayments (state.builderPendingPayments gloas).elements.toList
        (epochSize preset) quorum)
    (payments : after.builderPendingPayments gloas =
      shiftPayments (state.builderPendingPayments gloas))
    (epoch : after.slot.toNat / epochSize preset = state.slot.toNat / epochSize preset + 1)
    (holds : BuilderPaymentAccountInvariant state gloas) :
    BuilderPaymentAccountInvariant after gloas ∧
      ∀ index, builderPaymentAccount after gloas index ≤
        builderPaymentAccount state gloas index := by
  let size := epochSize preset
  let offset := state.latestBlockHeader.slot.toNat % size
  let oldEpoch := state.slot.toNat / size
  let headerEpoch := state.latestBlockHeader.slot.toNat / size
  have offsetLt : offset < size := Nat.mod_lt _ positive.slotsPerEpoch_bounds.1
  have oldPosition : parentPosition state =
      if headerEpoch = oldEpoch then some (size + offset)
      else if headerEpoch = oldEpoch - 1 then some offset else none :=
    parentPosition_eq positive state
  have nextPosition : parentPosition after =
      if headerEpoch = oldEpoch + 1 then some (size + offset)
      else if headerEpoch = oldEpoch then some offset else none := by
    rw [parentPosition_eq positive after, header, epoch, Nat.add_sub_cancel]
  have newFirst : headerEpoch = oldEpoch → parentPosition after = some offset := by
    intro same
    simp [nextPosition, same]
  have late : ∀ i, size ≤ i → paymentAt after gloas i = .empty :=
    fun _ beyond => paymentAt_shiftPayments_late payments beyond
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [header, bid]
    exact holds.bidSlot
  · intro i found
    change parentPosition after = some i at found
    rw [nextPosition] at found
    split at found
    · have eq := Option.some.inj found
      rw [← eq, late (size + offset) (Nat.le_add_right _ _)]
      exact ⟨rfl, .inl rfl⟩
    · split at found
      · rename_i same
        have eq := Option.some.inj found
        rw [← eq, paymentAt_shiftPayments_early payments offsetLt, Nat.add_comm offset size, bid]
        exact holds.parent (size + offset) (by simp [oldPosition, same])
      · nomatch found
  · intro i _ _
    rw [late _ (by omega : size ≤ size + i)]
    exact ⟨rfl, rfl⟩
  · intro index
    let release := fun i =>
      if quorum ≤ (paymentAt state gloas i).weight then paymentValue state gloas index i else 0
    have released : owedBy index
        (releasedPayments (state.builderPendingPayments gloas).elements.toList size quorum) =
        sumPositions size release := by
      rw [releasedPayments_eq_map]
      exact owedBy_filter_positions index _ _ _
    have emptySecond : sumPositions size (fun i => pendingAccount after gloas index (size + i)) =
        0 := by
      rw [List.sum_eq_zero_iff_forall_eq_nat]
      intro value member
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      simp only [pendingAccount, paymentValue, late _ (by omega : size ≤ size + i),
        withdrawalValue_empty, ite_self]
    have firstBound : sumPositions size release ≤
        sumPositions size (pendingAccount state gloas index) := by
      apply sumPositions_le
      intro i _
      by_cases parent : parentPosition state = some i
      · -- The latest payment has no weight, so a positive quorum cannot release it.
        have weight := (holds.parent i parent).1
        simp [release, pendingAccount, weight, parent, UInt64.not_le.mpr quorumPos]
      · simp only [pendingAccount, ite_eq_right parent, release]
        split
        · exact Nat.le_refl _
        · exact Nat.zero_le _
    have secondBound : sumPositions size (pendingAccount after gloas index) ≤
        sumPositions size (fun i => pendingAccount state gloas index (size + i)) := by
      apply sumPositions_le
      intro i inside
      have moved := paymentAt_shiftPayments_early payments inside
      rw [Nat.add_comm i size] at moved
      by_cases parent : parentPosition state = some (size + i)
      · -- The shifted entry remains the latest payment and stays outside the pending sum.
        have same : headerEpoch = oldEpoch := by
          by_cases same : headerEpoch = oldEpoch
          · exact same
          · rw [oldPosition, ite_eq_right same] at parent
            split at parent
            · have := Option.some.inj parent
              omega
            · nomatch parent
        have eq : offset = i := by
          rw [oldPosition, ite_eq_left same] at parent
          have := Option.some.inj parent
          omega
        simp [pendingAccount, parent, newFirst same, eq]
      · simp only [pendingAccount, ite_eq_right parent, paymentValue, moved]
        split
        · exact Nat.zero_le _
        · exact Nat.le_refl _
    simp only [builderPaymentAccount_eq]
    rw [queue, owedBy_append, released, bid,
      sumPositions_halves size (pendingAccount after gloas index),
      sumPositions_halves size (pendingAccount state gloas index), emptySecond]
    omega

private theorem account_advanceSlot (positive : preset.PaymentQuorumPositive)
    (holds : BuilderPaymentAccountInvariant state gloas)
    (computed : advanceSlot config checks state = .ok after) :
    BuilderPaymentAccountInvariant after gloas ∧
      ∀ index, builderPaymentAccount after gloas index ≤
        builderPaymentAccount state gloas index := by
  obtain ⟨next, cached, nextNat, -, cache, branch⟩ := advanceSlot_builderSplit (gloas := gloas)
    computed
  rcases branch with ⟨inside, rfl⟩ | ⟨boundary, pending, paid, -, before, paidOk, tail⟩
  · have epoch := nextSlot_epoch_of_inside (preset := preset) nextNat inside
    have result := account_same_epoch (after := { cached with slot := next }) positive
      cache.headerSlot (congrFun cache.bid gloas)
      (congrArg (fun f => (f gloas).data.toList) cache.withdrawals)
      (cache.paymentAt gloas) epoch holds
    exact ⟨result.1, fun index => Nat.le_of_eq (result.2 index)⟩
  · have frame := cache.trans before
    obtain ⟨quorum, found, queued, shifted⟩ := processBuilderPendingPayments_spec paidOk
    have fields := processBuilderPendingPayments_eq paidOk
    apply account_next_epoch positive (quorum := quorum)
    · exact tail.headerSlot.trans ((congrArg (·.latestBlockHeader.slot) fields).trans
        frame.headerSlot)
    · exact (congrFun tail.bid gloas).trans
        ((congrArg (·.latestExecutionPayloadBid gloas) fields).trans (congrFun frame.bid gloas))
    · exact getBuilderPaymentQuorumThreshold_pos positive found
    · change (after.builderPendingWithdrawals gloas).data.toList = _
      rw [tail.withdrawals, queued, frame.withdrawals, frame.payments]
    · rw [tail.payments, shifted, frame.payments]
    · rw [tail.slot]
      exact nextSlot_epoch_of_boundary (preset := preset) nextNat boundary
    · exact holds

private theorem account_processSlots (positive : preset.PaymentQuorumPositive)
    {slot : Slot} (holds : BuilderPaymentAccountInvariant state gloas)
    (computed : processSlots config checks state slot = .ok after) :
    BuilderPaymentAccountInvariant after gloas ∧
      ∀ index, builderPaymentAccount after gloas index ≤
        builderPaymentAccount state gloas index := by
  simp only [Consensus.processSlots, bind_ok_iff] at computed
  obtain ⟨-, -, advanced⟩ := computed
  generalize slot.toNat - state.slot.toNat = count at advanced
  induction count generalizing state with
  | zero =>
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at advanced
    subst advanced
    exact ⟨holds, fun _ => Nat.le_refl _⟩
  | succ count step =>
    simp only [advanceSlots, bind_ok_iff] at advanced
    obtain ⟨next, nextOk, rest⟩ := advanced
    obtain ⟨nextHolds, nextBound⟩ := account_advanceSlot positive holds nextOk
    obtain ⟨endHolds, endBound⟩ := step nextHolds rest
    exact ⟨endHolds, fun index => Nat.le_trans (endBound index) (nextBound index)⟩

/-- From Gloas, processing slots keeps the builder payment account invariant. -/
theorem BuilderPaymentAccountInvariant.processSlots (positive : preset.PaymentQuorumPositive)
    {slot : Slot} (holds : BuilderPaymentAccountInvariant state gloas)
    (computed : Consensus.processSlots config checks state slot = .ok after) :
    BuilderPaymentAccountInvariant after gloas :=
  (account_processSlots positive holds computed).1

/-- From Gloas, processing slots never raises a builder's payment account. -/
theorem builderPaymentAccount_processSlots_le (positive : preset.PaymentQuorumPositive)
    {slot : Slot} (holds : BuilderPaymentAccountInvariant state gloas)
    (computed : processSlots config checks state slot = .ok after) (index : BuilderIndex) :
    builderPaymentAccount after gloas index ≤ builderPaymentAccount state gloas index :=
  (account_processSlots positive holds computed).2 index

private theorem owedBy_drop_le (index : BuilderIndex) (queue : List BuilderPendingWithdrawal)
    (count : Nat) : owedBy index (queue.drop count) ≤ owedBy index queue := by
  have parts := owedBy_append (index := index) (queue.take count) (queue.drop count)
  rw [List.take_append_drop] at parts
  omega

private theorem parentPayment_value_le (holds : BuilderPaymentAccountInvariant state gloas)
    {position : Nat} (found : parentPosition state = some position) (index : BuilderIndex) :
    paymentValue state gloas index position ≤
      builderPaymentBidValue index (state.latestExecutionPayloadBid gloas) := by
  rcases (holds.parent position found).2 with zero | ⟨amount, builder⟩
  · simp [paymentValue, withdrawalValue, zero]
  · simp only [paymentValue, withdrawalValue, builderPaymentBidValue, builder, amount, Nat.le_refl]

private theorem owedBy_optionalWithdrawal_le (index : BuilderIndex)
    (withdrawal : BuilderPendingWithdrawal) :
    owedBy index (if 0 < withdrawal.amount then [withdrawal] else []) ≤
      withdrawalValue index withdrawal := by
  split
  · simp [owedBy, withdrawalValue]
  · exact Nat.zero_le _

private theorem account_settleParentPayment
    (holds : BuilderPaymentAccountInvariant state gloas)
    (computed : settleParentPayment state gloas = .ok after) (index : BuilderIndex) :
    owedBy index (paymentQueue after gloas) +
      sumPositions (2 * epochSize preset) (paymentValue after gloas index) ≤
      builderPaymentAccount state gloas index := by
  cases located : parentPaymentPosition state with
  | none =>
    have absent : parentPosition state = none := by simp [parentPosition, located]
    have unchanged : after.builderPendingPayments = state.builderPendingPayments := by
      unfold settleParentPayment at computed
      rw [located] at computed
      dsimp only at computed
      split at computed <;> cases computed <;> rfl
    have computesQueue : paymentQueue after gloas = paymentQueue state gloas ++
        (if 0 < (state.latestExecutionPayloadBid gloas).value then
          [latestBidWithdrawal state gloas] else []) := by
      unfold settleParentPayment at computed
      rw [located] at computed
      dsimp only at computed
      split at computed <;> rename_i paid
      · cases computed
        simp [paymentQueue, paid, latestBidWithdrawal, bidPayment]
      · cases computed
        simp [paid]
    have pending : sumPositions (2 * epochSize preset) (paymentValue after gloas index) =
        sumPositions (2 * epochSize preset) (pendingAccount state gloas index) :=
      sumPositions_congr fun i _ => by
        simp [pendingAccount, absent, paymentValue, paymentAt, unchanged]
    have appended := owedBy_optionalWithdrawal_le index (latestBidWithdrawal state gloas)
    change owedBy index (if 0 < (state.latestExecutionPayloadBid gloas).value then
      [latestBidWithdrawal state gloas] else []) ≤
        builderPaymentBidValue index (state.latestExecutionPayloadBid gloas) at appended
    simp only [builderPaymentAccount_eq]
    rw [computesQueue, owedBy_append, pending]
    omega
  | some position =>
    have found : parentPosition state = some position.toNat := by simp [parentPosition, located]
    have settled : settleBuilderPayment state gloas position = .ok after := by
      simpa only [settleParentPayment, located, liftAccessor_ok] using computed
    obtain ⟨inside, filled, queued⟩ := settleBuilderPayment_spec settled
    have entry := paymentAt_of_lt (state := state) (gloas := gloas) inside
    have appended := Nat.le_trans
      (owedBy_optionalWithdrawal_le index (paymentAt state gloas position.toNat).withdrawal)
      (parentPayment_value_le holds found index)
    rw [entry] at appended
    have here : paymentAt after gloas position.toNat = .empty := by
      rw [paymentAt_set filled, ite_eq_left rfl]
    have ledger := add_sum_map_range_le (count := 2 * epochSize preset)
      (f := paymentValue after gloas index) (g := pendingAccount state gloas index)
      (a := owedBy index (paymentQueue after gloas))
      (c := owedBy index (paymentQueue state gloas) +
        builderPaymentBidValue index (state.latestExecutionPayloadBid gloas))
      inside (by
        dsimp only [paymentQueue]
        rw [queued, owedBy_append]
        dsimp only
        simp only [paymentValue, here, withdrawalValue_empty, pendingAccount, found, Nat.add_zero]
        omega) (fun i _ apart => by
        simp only [paymentValue, paymentAt_set filled, ite_eq_right apart, pendingAccount, found,
          Option.some.injEq, ite_eq_right (Ne.symm apart), Nat.le_refl])
    simp only [builderPaymentAccount_eq, sumPositions] at ledger ⊢
    omega

private theorem account_parentPayload (positive : preset.PaymentQuorumPositive)
    {body : BeaconBlockBody preset fork} (holds : BuilderPaymentAccountInvariant state gloas)
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    (∀ i, paymentAt after gloas i = paymentAt state gloas i ∨
      paymentAt after gloas i = .empty) ∧
      ∀ index, owedBy index (paymentQueue after gloas) +
        sumPositions (2 * epochSize preset) (paymentValue after gloas index) ≤
          builderPaymentAccount state gloas index := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, same⟩ |
    ⟨-, settled, _, _, _, _, exited, _, settledOk, depositsOk, withdrawalsOk,
      consolidationsOk, buildersOk, exitsOk, -, rfl⟩
  · subst after
    refine ⟨fun _ => .inl rfl, fun index => ?_⟩
    cases located : parentPosition state with
    | none =>
      have kept : sumPositions (2 * epochSize preset) (pendingAccount state gloas index) =
          sumPositions (2 * epochSize preset) (paymentValue state gloas index) :=
        sumPositions_congr fun i _ => by simp [pendingAccount, located]
      rw [builderPaymentAccount_eq, kept]
      exact Nat.le_add_right _ _
    | some position =>
      have inside : position < 2 * epochSize preset := by
        rw [parentPosition_eq positive state] at located
        dsimp only [epochSize] at located ⊢
        have offset := Nat.mod_lt state.latestBlockHeader.slot.toNat
          positive.slotsPerEpoch_bounds.1
        split at located
        · have := Option.some.inj located
          omega
        · split at located
          · have := Option.some.inj located
            omega
          · nomatch located
      have ledger := add_sum_map_range_le (count := 2 * epochSize preset)
        (f := paymentValue state gloas index) (g := pendingAccount state gloas index)
        (a := owedBy index (paymentQueue state gloas))
        (c := owedBy index (paymentQueue state gloas) +
          builderPaymentBidValue index (state.latestExecutionPayloadBid gloas))
        inside (by
          simp only [pendingAccount, located, ↓reduceIte, Nat.add_zero]
          exact Nat.add_le_add_left (parentPayment_value_le holds located index) _)
        (fun i _ apart => by simp [pendingAccount, located, Ne.symm apart])
      simp only [builderPaymentAccount_eq, sumPositions] at ledger ⊢
      omega
  · have validators := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
    obtain ⟨-, payments, withdrawals, -⟩ := builderRequests_paymentFields buildersOk exitsOk
    have read : ∀ i, paymentAt exited gloas i = paymentAt settled gloas i :=
      fun i => by simp only [paymentAt, payments, validators.payments]
    refine ⟨fun i => ?_, fun index => ?_⟩
    · change paymentAt exited gloas i = _ ∨ paymentAt exited gloas i = _
      rw [read]
      exact paymentAt_settleParentPayment settledOk i
    · change owedBy index (paymentQueue exited gloas) +
        sumPositions _ (paymentValue exited gloas index) ≤ _
      rw [show paymentQueue exited gloas = paymentQueue settled gloas by
        simp only [paymentQueue, withdrawals, validators.withdrawals]]
      have kept : sumPositions (2 * epochSize preset) (paymentValue exited gloas index) =
          sumPositions (2 * epochSize preset) (paymentValue settled gloas index) :=
        sumPositions_congr fun i _ => by simp only [paymentValue, read]
      rw [kept]
      exact account_settleParentPayment holds settledOk index

private abbrev currentPaymentPosition (preset : Preset) (slot : Slot) : Nat :=
  epochSize preset + slot.toNat % epochSize preset

private theorem mod_lt_of_div_eq {first second size : Nat} (older : first < second)
    (same : first / size = second / size) : first % size < second % size := by
  have firstEq := Nat.div_add_mod first size
  have secondEq := Nat.div_add_mod second size
  rw [same] at firstEq
  generalize size * (second / size) = start at firstEq secondEq
  omega

private structure AccountOperations (gloas : .glamsterdam ≤ fork)
    (state after : BeaconState preset fork) : Prop where
  slot : after.slot = state.slot
  queue : paymentQueue after gloas = paymentQueue state gloas
  each : ∀ i, paymentAt after gloas i = paymentAt state gloas i ∨
    paymentAt after gloas i = .empty ∨
    ((paymentAt after gloas i).withdrawal = (paymentAt state gloas i).withdrawal ∨
      (paymentAt after gloas i).withdrawal = BuilderPendingPayment.empty.withdrawal) ∧
      i < currentPaymentPosition preset state.slot

private theorem AccountOperations.of_frame (frame : BuilderFrame state after) :
    AccountOperations gloas state after :=
  ⟨frame.slot, congrArg (fun f => (f gloas).data.toList) frame.withdrawals,
    fun i => .inl (frame.paymentAt gloas i)⟩

private theorem AccountOperations.trans {mid : BeaconState preset fork}
    (first : AccountOperations gloas state mid) (second : AccountOperations gloas mid after) :
    AccountOperations gloas state after := by
  refine ⟨second.slot.trans first.slot, second.queue.trans first.queue, fun i => ?_⟩
  rcases second.each i with same | empty | ⟨kept | emptyW, earlier⟩
  · rw [same]
    exact first.each i
  · exact .inr (.inl empty)
  · rw [first.slot] at earlier
    rcases first.each i with same | empty | ⟨withdrawal | emptyW, -⟩
    · rw [same] at kept
      exact .inr (.inr ⟨.inl kept, earlier⟩)
    · rw [empty] at kept
      exact .inr (.inr ⟨.inr kept, earlier⟩)
    · exact .inr (.inr ⟨.inl (kept.trans withdrawal), earlier⟩)
    · exact .inr (.inr ⟨.inr (kept.trans emptyW), earlier⟩)
  · rw [first.slot] at earlier
    exact .inr (.inr ⟨.inr emptyW, earlier⟩)

private theorem AccountOperations.slash {slashed : ValidatorIndex}
    {whistleblower : Option ValidatorIndex}
    (computed : slashValidator config state slashed whistleblower = .ok after) :
    AccountOperations gloas state after := by
  obtain ⟨last, proposer, frame, rfl⟩ :=
    slashValidator_eq_cancelProposerPayments (gloas := gloas) computed
  refine (AccountOperations.of_frame frame).trans ⟨rfl, rfl, fun i => ?_⟩
  rw [paymentAt_cancelProposerPayments]
  split
  · exact .inr (.inl rfl)
  · exact .inl rfl

private theorem AccountOperations.attest (positive : preset.PaymentQuorumPositive)
    {parentSlot : Slot} {attestation : Attestation preset fork}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    AccountOperations gloas state after := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) gloas
  rw [processAttestation_of_altair altair] at computed
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  have flags := run.earnedOk
  unfold getAttestationParticipationFlagIndices at flags
  simp only [bind_ok_iff] at flags
  obtain ⟨_, _, _, _, _, read, -⟩ := flags
  have older := UInt64.lt_iff_toNat_lt.mp (getBlockRootAtSlot_read read).1
  have positionLt : attestationPaymentPosition preset
      (attestation.data.target.epoch == getCurrentEpoch state) attestation.data.slot <
        currentPaymentPosition preset state.slot := by
    have offset := Nat.mod_lt attestation.data.slot.toNat positive.slotsPerEpoch_bounds.1
    unfold attestationPaymentPosition currentPaymentPosition epochSize
    by_cases same : attestation.data.target.epoch = getCurrentEpoch state
    · have epoch := congrArg UInt64.toNat (run.slotEpochOk.symm.trans same)
      rw [computeEpochAtSlot, UInt64.toNat_div, getCurrentEpoch_toNat] at epoch
      have offsetLt := mod_lt_of_div_eq older epoch
      simp only [same, beq_self_eq_true, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_mod]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.add_lt_add_left offsetLt _)
    · have different : (attestation.data.target.epoch == getCurrentEpoch state) = false :=
        Bool.eq_false_iff.mpr (fun equal => same (beq_iff_eq.mp equal))
      simp only [different, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_add,
        UInt64.toNat_zero, Nat.zero_add, UInt64.toNat_mod]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  have flagsFrame : BuilderFrame state (setEpochParticipation state
      (attestation.data.target.epoch == getCurrentEpoch state) run.updated) := by
    unfold setEpochParticipation
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have frame := flagsFrame.trans (builderFrame_increaseBalance run.raisedOk)
  have weighed := run.weighedOk gloas
  have fields := recordPaymentWeight_eq weighed
  refine ⟨(congrArg (·.slot) fields).trans frame.slot, ?_, fun i => ?_⟩
  · change paymentQueue run.weighed gloas = _
    have kept : run.weighed.builderPendingWithdrawals = state.builderPendingWithdrawals :=
      (congrArg BeaconState.builderPendingWithdrawals fields).trans frame.withdrawals
    exact congrArg (fun f => (f gloas).data.toList) kept
  · rw [← frame.paymentAt gloas i]
    by_cases same : i = attestationPaymentPosition preset
        (attestation.data.target.epoch == getCurrentEpoch state) attestation.data.slot
    · exact .inr (.inr ⟨.inl (paymentAt_recordPaymentWeight_withdrawal weighed i),
        (by rwa [same])⟩)
    · exact .inl (paymentAt_recordPaymentWeight_other weighed same)

private theorem accountOperations_processOperations (positive : preset.PaymentQuorumPositive)
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    AccountOperations gloas state after := by
  obtain ⟨run, rfl⟩ := processOperations_steps_of_gloas gloas computed
  rw [run.result_eq_changed]
  have proposers := foldlM_ok_invariant (AccountOperations gloas state)
    (fun _ _ _ kept ok =>
      kept.trans (.slash (slashValidator_of_processProposerSlashing ok)))
    (AccountOperations.of_frame (gloas := gloas) (BuilderFrame.refl state)) run.proposerSlashedOk
  have attesters := foldlM_ok_invariant (AccountOperations gloas state)
    (fun _ _ _ kept ok =>
      kept.trans (foldlM_slashIfSlashable_rel (AccountOperations gloas)
        (fun s => AccountOperations.of_frame (BuilderFrame.refl s)) AccountOperations.trans
        (fun _ _ slashed => AccountOperations.slash slashed)
        (foldlM_slashIfSlashable_of_processAttesterSlashing ok)))
    proposers run.attesterSlashedOk
  have attested := foldlM_ok_invariant (AccountOperations gloas state)
    (fun _ _ _ kept ok => kept.trans (.attest positive ok)) attesters run.attestedOk
  have exited := foldlM_ok_invariant (AccountOperations gloas state)
    (fun _ _ _ kept ok => kept.trans (.of_frame
      (builderFrame_initiateValidatorExit (processVoluntaryExit_initiates ok))))
    attested run.exitedOk
  exact foldlM_ok_invariant (AccountOperations gloas state)
    (fun _ _ _ kept ok => by
      obtain ⟨changed, rfl⟩ := processBlsToExecutionChange_ok ok
      exact kept.trans (.of_frame (builderFrame_setValidator changed.nextOk)))
    exited run.changedOk

private theorem account_bid {signed : SignedExecutionPayloadBid preset fork}
    (computed : processExecutionPayloadBid config checks state gloas signed = .ok after) :
    signed.message.slot = state.slot ∧ paymentQueue after gloas = paymentQueue state gloas ∧
      ∀ i, ∃ proposer, paymentAt after gloas i =
        if i = currentPaymentPosition preset state.slot ∧ 0 < signed.message.value then
          bidPayment signed.message proposer else paymentAt state gloas i := by
  obtain ⟨checked, recorded, recordOk, rfl⟩ := processExecutionPayloadBid_ok computed
  have slot := (checkExecutionPayloadBid_ok_iff.mp checked).2.2.1
  by_cases paid : 0 < signed.message.value
  · obtain ⟨proposer, position, -, placed, rfl⟩ := recordBidPayment_of_pos paid recordOk
    rw [slot, UInt64.toNat_mod] at placed
    refine ⟨slot, rfl, fun i => ⟨proposer, ?_⟩⟩
    rw [paymentAt_set (state := state) rfl]
    simp only [placed, paid, and_true]
  · have free : signed.message.value = 0 :=
      Classical.byContradiction fun nonzero => paid (UInt64.pos_iff_ne_zero.mpr nonzero)
    rw [recordBidPayment_of_value_eq_zero free, Except.ok.injEq] at recordOk
    subst recorded
    exact ⟨slot, rfl, fun i => ⟨0, (by simp [paid, paymentAt])⟩⟩

private theorem account_processBlock (positive : preset.PaymentQuorumPositive)
    {block : BeaconBlock preset fork} (holds : BuilderPaymentAccountInvariant state gloas)
    (computed : processBlock config checks engine state block = .ok after) :
    BuilderPaymentAccountInvariant after gloas ∧
      ∀ index, builderPaymentAccount after gloas index ≤
        builderPaymentAccount state gloas index +
          builderPaymentBidValue index (block.body.signedExecutionPayloadBid gloas).message := by
  obtain ⟨parented, headed, withdrawn, bidded, voted, operated, _, parentOk, headedOk,
    withdrawnOk, bidOk, votedFrame, operatedOk, syncedFrame, -, -⟩ :=
    processBlock_gloas_steps gloas computed
  have older := UInt64.lt_iff_toNat_lt.mp
    (latestBlockHeader_slot_lt_of_processBlockHeader parentOk headedOk)
  obtain ⟨parentPayments, parentBound⟩ := account_parentPayload positive holds parentOk
  have parentInputs := payloadInputs_processParentExecutionPayload parentOk
  have headerSlot := (processBlockHeader_checks headedOk).1.trans parentInputs.slot
  obtain ⟨_, -, rfl⟩ := processBlockHeader_eq headedOk
  have withdrawInputs := payloadInputs_processWithdrawals withdrawnOk
  have withdrawPayments := processWithdrawals_payments gloas withdrawnOk
  obtain ⟨dropped, dropEq⟩ := processWithdrawals_of
    (fun s t => ∃ n, paymentQueue t gloas = (paymentQueue s gloas).drop n)
    ⟨0, rfl⟩
    (fun _ applied => ⟨_, (applyExpectedWithdrawals_builderQueues gloas applied).2⟩)
    withdrawnOk
  obtain ⟨slot, bidQueue, bidPayments⟩ := account_bid bidOk
  have bidInputs := payloadInputs_processExecutionPayloadBid bidOk
  have bidSlot : bidded.slot = withdrawn.slot := bidInputs.slot
  have bidHeader : bidded.latestBlockHeader = withdrawn.latestBlockHeader :=
    bidInputs.latestBlockHeader
  have operations := accountOperations_processOperations (gloas := gloas) positive operatedOk
  have opsInputs := payloadInputs_processOperations operatedOk
  let bid := (block.body.signedExecutionPayloadBid gloas).message
  let position := currentPaymentPosition preset state.slot
  have withdrawSlot : withdrawn.slot = state.slot := withdrawInputs.slot.trans parentInputs.slot
  have finalSlot : after.slot = state.slot :=
    syncedFrame.slot.trans (operations.slot.trans
      (votedFrame.slot.trans (bidSlot.trans withdrawSlot)))
  have finalHeader : after.latestBlockHeader.slot = state.slot := by
    refine syncedFrame.headerSlot.trans ?_
    rw [opsInputs.latestBlockHeader, votedFrame.headerSlot]
    exact (congrArg (·.slot) bidHeader).trans
      ((congrArg (·.slot) withdrawInputs.latestBlockHeader).trans headerSlot)
  have finalBid : after.latestExecutionPayloadBid gloas = bid := by
    rw [syncedFrame.bid, opsInputs.latestExecutionPayloadBid, votedFrame.bid]
    exact latestExecutionPayloadBid_processExecutionPayloadBid bidOk
  have finalQueue : paymentQueue after gloas = (paymentQueue parented gloas).drop dropped := by
    rw [show paymentQueue after gloas = paymentQueue operated gloas by
      simp only [paymentQueue, syncedFrame.withdrawals], operations.queue,
      show paymentQueue voted gloas = paymentQueue bidded gloas by
        simp only [paymentQueue, votedFrame.withdrawals], bidQueue]
    exact dropEq
  have finalPosition : parentPosition after = some position := by
    rw [parentPosition_eq positive after, finalHeader, finalSlot, ite_eq_left rfl]
  have atVoted : ∀ i, ∃ proposer, paymentAt voted gloas i =
      if i = position ∧ 0 < bid.value then bidPayment bid proposer
      else paymentAt parented gloas i :=
    fun i => by
      obtain ⟨proposer, written⟩ := bidPayments i
      rw [withdrawSlot] at written
      refine ⟨proposer, ?_⟩
      rw [votedFrame.paymentAt, written]
      have kept : paymentAt withdrawn gloas i = paymentAt parented gloas i := by
        unfold paymentAt
        rw [withdrawPayments]
      rw [kept]
  have each : ∀ i, paymentAt after gloas i = paymentAt voted gloas i ∨
      paymentAt after gloas i = .empty ∨
      ((paymentAt after gloas i).withdrawal = (paymentAt voted gloas i).withdrawal ∨
        (paymentAt after gloas i).withdrawal = BuilderPendingPayment.empty.withdrawal) ∧
        i < position :=
    fun i => by
      have step := operations.each i
      rw [votedFrame.slot, bidSlot, withdrawSlot] at step
      simpa only [syncedFrame.paymentAt] using step
  have parentLater : ∀ offset < epochSize preset,
      state.slot.toNat % epochSize preset ≤ offset →
      (paymentAt parented gloas (epochSize preset + offset)).weight = 0 ∧
        (paymentAt parented gloas (epochSize preset + offset)).withdrawal.amount = 0 := by
    intro offset inside past
    rcases parentPayments (epochSize preset + offset) with same | empty
    · rw [same]
      exact holds.later offset inside (fun epoch =>
        Nat.lt_of_lt_of_le (mod_lt_of_div_eq older epoch) past)
    · rw [empty]
      exact ⟨rfl, rfl⟩
  have votedOther : ∀ i, i ≠ position →
      paymentAt voted gloas i = paymentAt parented gloas i := by
    intro i apart
    obtain ⟨_, written⟩ := atVoted i
    simpa [apart] using written
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [finalBid, finalHeader, slot, withdrawSlot]
  · intro i found
    change parentPosition after = some i at found
    rw [finalPosition] at found
    have same := Option.some.inj found
    subst i
    rcases each position with kept | empty | ⟨-, earlier⟩
    · obtain ⟨proposer, written⟩ := atVoted position
      rw [kept, written, finalBid]
      by_cases paid : 0 < bid.value
      · simp only [paid, true_and, ↓reduceIte]
        exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
      · simp only [paid, and_false, ↓reduceIte]
        obtain ⟨weight, amount⟩ := parentLater (state.slot.toNat % epochSize preset)
          (Nat.mod_lt _ positive.slotsPerEpoch_bounds.1) (Nat.le_refl _)
        exact ⟨weight, .inl amount⟩
    · rw [empty]
      exact ⟨rfl, .inl rfl⟩
    · exact (Nat.lt_irrefl _ earlier).elim
  · intro offset inside later
    rw [finalHeader, finalSlot] at later
    have beyond := later rfl
    have apart : epochSize preset + offset ≠ position := by
      dsimp only [position, currentPaymentPosition, epochSize]
      omega
    rcases each (epochSize preset + offset) with kept | empty | ⟨-, earlier⟩
    · rw [kept, votedOther _ apart]
      exact parentLater offset inside (Nat.le_of_lt beyond)
    · rw [empty]
      exact ⟨rfl, rfl⟩
    · dsimp only [position, currentPaymentPosition, epochSize] at earlier ⊢
      omega
  · intro index
    -- The new entry is already counted by the latest bid.
    have pending : sumPositions (2 * epochSize preset) (pendingAccount after gloas index) ≤
        sumPositions (2 * epochSize preset) (paymentValue parented gloas index) := by
      apply sumPositions_le
      intro i _
      by_cases same : i = position
      · subst i
        simp [pendingAccount, finalPosition]
      · simp only [pendingAccount, finalPosition, Option.some.injEq, ite_eq_right (Ne.symm same)]
        rcases each i with kept | empty | ⟨withdrawal | emptyW, -⟩
        · simp only [paymentValue, kept, votedOther i same, Nat.le_refl]
        · simp only [paymentValue, empty, withdrawalValue_empty, Nat.zero_le]
        · simp only [paymentValue, withdrawal, votedOther i same, Nat.le_refl]
        · simp only [paymentValue, emptyW, withdrawalValue_empty, Nat.zero_le]
    have queue := owedBy_drop_le index (paymentQueue parented gloas) dropped
    have parent := parentBound index
    simp only [builderPaymentAccount_eq] at parent ⊢
    rw [finalQueue, finalBid]
    dsimp only [bid]
    omega

/-- From Gloas, processing a block keeps the builder payment account invariant. -/
theorem BuilderPaymentAccountInvariant.processBlock (positive : preset.PaymentQuorumPositive)
    {block : BeaconBlock preset fork} (holds : BuilderPaymentAccountInvariant state gloas)
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    BuilderPaymentAccountInvariant after gloas :=
  (account_processBlock positive holds computed).1

/-- From Gloas, a block raises a builder's payment account by at most its share of the bid. -/
theorem builderPaymentAccount_processBlock_le (positive : preset.PaymentQuorumPositive)
    {block : BeaconBlock preset fork} (holds : BuilderPaymentAccountInvariant state gloas)
    (computed : processBlock config checks engine state block = .ok after) (index : BuilderIndex) :
    builderPaymentAccount after gloas index ≤ builderPaymentAccount state gloas index +
      builderPaymentBidValue index (block.body.signedExecutionPayloadBid gloas).message :=
  (account_processBlock positive holds computed).2 index

end EthLib.Consensus
