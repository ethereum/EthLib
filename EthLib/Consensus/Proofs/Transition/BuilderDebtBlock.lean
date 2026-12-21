module

public import EthLib.Consensus.Proofs.Transition.BuilderDebtOperations
public import EthLib.Consensus.Proofs.Transition.BuilderDebtWithdrawals
public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.TargetSlots

/-!
# Proofs: blocks and slots keep each builder's debt covered

The balance of each builder covers its debt, from the upgrade to Gloas on.

A block keeps it as a whole.

The slots and the fork upgrades keep it too.

[EIP-7732] adds the builders, their bids, their payments and their withdrawals.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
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
  · exact .of_zero (by rw [total, late])
      (Nat.le_trans (pendingPaymentsOwed_le_total state gloas index) (Nat.le_add_right _ _))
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
    -- Both forks are before PQ.
    have clear := holds.exitedClear index builder found exited
    exact ⟨fun _ => clear.1 (by decide), clear.2⟩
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
    ⟨-, _, _, _, _, _, _, _, _, _, _,
      settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk,
      exitsOk, -, requestedOk, -, rfl⟩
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
  -- From PQ the voluntary exits of validators keep the builder fields too.
  have voluntary := processParentVoluntaryExits_rel BuilderFrame BuilderFrame.refl
    (fun one two => one.trans two) builderFrame_processVoluntaryExitRequest requestedOk
  have same := congrArg (fun b => (b gloas).data.size) voluntary.builders.symm
  -- A payload holds at most its limit of builder deposit requests.
  have few := ((body.parentExecutionRequests gloas).builderDeposits gloas).bound
  simp only [List.map_const', List.sum_replicate_nat, Nat.mul_one, Nat.mul_zero, Nat.add_zero,
    Array.length_toList] at deposited exited
  rw [frame.builders, paid] at deposited
  exact ⟨Nat.le_trans kept (Nat.le_of_eq same),
    Nat.le_trans (Nat.le_of_eq same.symm) (Nat.le_trans exited (by omega))⟩

/-- The sync aggregate keeps the builder fields, the slot and the slot of the latest block. -/
theorem builderFrame_processSyncAggregate {altair : .altair ≤ fork ∧ fork < .pq}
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
theorem processBlock_gloas_steps
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    -- Some states between the steps, and a payload for the withdrawals, describe the block.
    ∃ parented headed withdrawn bidded voted operated, ∃ payload,
      -- The parent payload takes `state` to `parented`.
      Consensus.processParentExecutionPayload config checks state gloas block.body =
        .ok parented ∧
      -- The header takes `parented` to `headed`.
      processBlockHeader parented block = .ok headed ∧
      -- The withdrawals take `headed` to `withdrawn`.
      processWithdrawals headed (Nat.le_trans (by decide) gloas) payload = .ok withdrawn ∧
      -- The bid of the block takes `withdrawn` to `bidded`.
      processExecutionPayloadBid config checks withdrawn gloas
        (block.body.signedExecutionPayloadBid gloas) = .ok bidded ∧
      -- The steps between the bid and the operations keep the builder fields and the two slots.
      BuilderFrame bidded voted ∧
      -- The operations take `voted` to `operated`, with the slot of the parent block.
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
  -- The sync aggregate before PQ keeps the builder fields and lets the registry only grow.
  have syncedFrame : BuilderFrame run.operated run.result ∧
      run.operated.validators.data.size ≤ run.result.validators.data.size :=
    run.syncedStep_of
      (fun s t => BuilderFrame s t ∧ s.validators.data.size ≤ t.validators.data.size)
      (fun _ => ⟨BuilderFrame.refl _, Nat.le_refl _⟩) fun _ synced =>
        ⟨builderFrame_processSyncAggregate synced,
          (frame_processSyncAggregate synced).registryGrows⟩
  have grows := Nat.le_trans (frame_processWithdrawals withdrawnOk).registryGrows <|
    Nat.le_trans (frame_processExecutionPayloadBid biddedOk).registryGrows <|
    Nat.le_trans (frame_processRandao revealedOk).registryGrows <|
    Nat.le_trans votedFrame.2.registryGrows <|
    Nat.le_trans (frame_processOperations run.operatedOk).registryGrows syncedFrame.2
  refine ⟨run.input.parented, run.input.headed, execution.withdrawn, execution.result,
    run.input.voted, run.operated, _, run.input.parentedOk gloas, run.input.headedOk,
    withdrawnOk, biddedOk, revealedFrame.trans votedFrame.1, run.operatedOk, syncedFrame.1,
    grows, ?_⟩
  rw [← processWithdrawals_builders_size (gloas := gloas) withdrawnOk, syncedFrame.1.builders,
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

/-- From Gloas, after the parent payload and the header, the builder debt is settled. -/
theorem BuilderDebtCovered.headed
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The block, the state `parented` after its parent payload and `headed` after its header.
    {block : BeaconBlock preset fork} {parented headed : BeaconState preset fork}
    -- The invariant holds at `state`.
    (holds : BuilderDebtCovered state gloas)
    -- The parent payload of the block takes `state` to `parented`.
    (parentOk : Consensus.processParentExecutionPayload config checks state gloas block.body =
      .ok parented)
    -- The header of the block takes `parented` to `headed`.
    (headedOk : processBlockHeader parented block = .ok headed) :
    -- The form inside a block holds at `headed`.
    BuilderDebtSettled headed gloas ∧
      -- The latest block header of `headed` is at its slot.
      headed.latestBlockHeader.slot = headed.slot ∧
      -- That slot is not the first slot.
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

/-- From Gloas, a block as a whole keeps each builder's debt covered. -/
theorem BuilderDebtCovered.processBlock
    -- The payment quorum of the preset is positive.
    (positive : preset.PaymentQuorumPositive)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The block is `block`, and each builder's debt is covered at `state`.
    {block : BeaconBlock preset fork} (holds : BuilderDebtCovered state gloas)
    -- The registry of validators of `after` holds at most 2^40 entries.
    (validatorsFit : after.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders of `after` holds at most 2^40 entries.
    (buildersFit : (after.builders gloas).data.size ≤ 2 ^ 40)
    -- The block takes `state` to `after`.
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    -- Each builder's debt is covered at `after`.
    BuilderDebtCovered after gloas := by
  -- The transition does not bound the registries, so both bounds of 2^40 entries are assumed.
  obtain ⟨parented, headed, withdrawn, bidded, voted, operated, _, parentOk, headedOk,
    withdrawnOk, biddedOk, votedFrame, operatedOk, syncedFrame, grows, size⟩ :=
    processBlock_gloas_steps gloas computed
  -- The parent payload settles the parent payment and weakens the invariant.
  obtain ⟨settled, placed, started⟩ := holds.headed parentOk headedOk
  -- The withdrawals keep the form inside a block, and the bid restores the invariant.
  have withdrawnInputs := payloadInputs_processWithdrawals withdrawnOk
  -- No step shrinks a registry, and 2^40 entries make a withdrawal index name one builder.
  --
  -- The flag `2^40`: Gloas beacon chain specification, §Constants, Index flags.
  have paid := settled.processWithdrawals (Nat.le_trans grows validatorsFit)
    -- With two slots in an epoch, the current epoch is never the far future one.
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

/-- From Gloas, after a full parent, a block's withdrawals lower each builder's balance. -/
theorem BuilderDebtCovered.processBlock_builderBalance
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {block : BeaconBlock preset fork}
    -- The invariant holds at `state`.
    (holds : BuilderDebtCovered state gloas)
    -- The registry of validators holds at most 2^40 entries after the block.
    (validatorsFit : after.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders holds at most 2^40 entries after the block.
    (buildersFit : (after.builders gloas).data.size ≤ 2 ^ 40)
    -- The block takes `state` to `after`.
    (computed : Consensus.processBlock config checks engine state block = .ok after) :
    -- The withdrawals run on the state after the parent payload and the header of the block.
    ∃ paid headed,
      -- The parent payload takes `state` to `paid`.
      Consensus.processParentExecutionPayload config checks state gloas block.body = .ok paid ∧
      -- The header takes `paid` to `headed`.
      processBlockHeader paid block = .ok headed ∧
      -- From Capella, it holds for each payload, state `withdrawn` and expected withdrawals.
      ∀ (capella : .shapella ≤ fork)
        (payload : Until .glamsterdam fork (ExecutionPayload preset fork))
        (withdrawn : BeaconState preset fork) (expected : ExpectedWithdrawals),
        -- The parent block of `headed` has its payload.
        isParentBlockFull headed gloas = true →
        -- The withdrawals that `headed` expects are `expected`.
        getExpectedWithdrawals headed capella = .ok expected →
        -- The withdrawals take `headed` to `withdrawn`.
        Consensus.processWithdrawals headed capella payload = .ok withdrawn →
        -- It holds for each builder of the registry of `headed`.
        ∀ index : BuilderIndex, index.toNat < (headed.builders gloas).data.size →
          -- The withdrawals lower its balance by what they take, so none falls short.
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
  obtain ⟨-, advanced⟩ := processSlots_ok_iff.mp computed
  exact advanceSlots_registryGrows advanced

/-- From Gloas, each valid block keeps each builder's debt covered, with the slots before it. -/
theorem BuilderDebtCovered.stateTransition
    -- The preset has a positive payment quorum.
    (positive : preset.PaymentQuorumPositive)
    -- The preset has at least two slots in an epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    -- The invariant holds at `state`.
    (holds : BuilderDebtCovered state gloas)
    -- The registry of validators holds at most 2^40 entries after the block.
    (validatorsFit : after.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders holds at most 2^40 entries after the block.
    (buildersFit : (after.builders gloas).data.size ≤ 2 ^ 40)
    -- The slots and the block take `state` to `after`.
    (computed : Consensus.stateTransition config checks engine state signed validateResult =
      .ok after) :
    -- The invariant holds at `after`.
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

/-- From Gloas, a chain of valid blocks keeps each builder's debt covered. -/
theorem BuilderDebtCovered.stateTransitions
    -- The preset has a positive payment quorum.
    (positive : preset.PaymentQuorumPositive)
    -- The preset has at least two slots in an epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {validateResult : Bool} :
    -- The statement holds for each list of blocks and the states before and after the chain.
    ∀ {blocks : List (SignedBeaconBlock preset fork)} {state after : BeaconState preset fork},
      -- The invariant holds at `state`.
      BuilderDebtCovered state gloas →
      -- The registry of validators holds at most 2^40 entries at the end of the chain.
      after.validators.data.size ≤ 2 ^ 40 →
      -- The registry of builders holds at most 2^40 entries at the end of the chain.
      (after.builders gloas).data.size ≤ 2 ^ 40 →
      -- The blocks, each with the slots before it, take `state` to `after`.
      blocks.foldlM (fun state signed =>
        Consensus.stateTransition config checks engine state signed validateResult) state =
          .ok after →
      -- The invariant holds at `after`.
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

/-- An upgrade keeps a property of the states from Gloas that the upgrade to Heze keeps. -/
private theorem upgradeNext_fromGloas
    -- A property of the states from Gloas.
    {property : (fork : Base.Fork) → BeaconState preset fork → .glamsterdam ≤ fork → Prop}
    -- The upgrade to Gloas establishes it.
    (toGloas : ∀
    -- The state `pre` is of any fork.
    {pre : BeaconState preset .fusaka}
    -- The state `post` is of a later fork than `pre`.
    {post : BeaconState preset .glamsterdam},
      upgradeToGloas config checks pre = .ok post → property _ post (by decide))
    -- The upgrade to Heze keeps it.
    (toHeze : ∀ {pre : BeaconState preset .glamsterdam} {post : BeaconState preset .hegota},
      property _ pre (by decide) → upgradeToHeze config pre = .ok post →
        property _ post (by decide))
    {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    -- The property holds at `pre` if its fork is Gloas or later.
    (holds : ∀ gloas : .glamsterdam ≤ pre.fork, property _ pre.state gloas)
    -- The next upgrade takes `pre` to `post`.
    (computed : Consensus.upgradeNext config checks pre = .ok post) (early : post.val.fork < .pq) :
    -- The property holds at `post` if its fork is Gloas or later.
    ∀ gloas : .glamsterdam ≤ post.val.fork, property _ post.val.state gloas := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  -- Only the upgrades to Gloas and to Heze reach a fork before PQ that has builders.
  all_goals first
    | (subst computed; intro gloas; dsimp only at gloas; exact absurd gloas (by decide))
    | (obtain ⟨_, upgraded, rfl⟩ := computed
       first
        | (intro gloas; dsimp only at gloas; exact absurd gloas (by decide))
        | exact fun _ => toGloas upgraded
        | exact fun _ => toHeze (holds (Nat.le_refl _)) upgraded
        | exact absurd early (Nat.lt_irrefl _))

/-- The upgrades due at a slot keep a property of the states from Gloas. -/
theorem processUpgrades_fromGloas
    -- A property of the states from Gloas.
    {property : (fork : Base.Fork) → BeaconState preset fork → .glamsterdam ≤ fork → Prop}
    -- The upgrade to Gloas establishes it.
    (toGloas : ∀ {pre : BeaconState preset .fusaka} {post : BeaconState preset .glamsterdam},
      upgradeToGloas config checks pre = .ok post → property _ post (by decide))
    -- The upgrade to Heze keeps it.
    (toHeze : ∀ {pre : BeaconState preset .glamsterdam} {post : BeaconState preset .hegota},
      property _ pre (by decide) → upgradeToHeze config pre = .ok post →
        property _ post (by decide))
    {forked after : ForkedBeaconState preset}
    -- The property holds at `forked` if its fork is Gloas or later.
    (holds : ∀ gloas : .glamsterdam ≤ forked.fork, property _ forked.state gloas)
    -- The upgrades due at the slot of `forked` take it to `after`.
    (computed : Consensus.processUpgrades config checks forked = .ok after)
    (within : PqUncrossed forked.fork after.fork) :
    -- The property holds at `after` if its fork is Gloas or later.
    ∀ gloas : .glamsterdam ≤ after.fork, property _ after.state gloas :=
  processUpgrades_induction_within
    (property := fun upgraded => ∀ gloas : .glamsterdam ≤ upgraded.fork,
      property _ upgraded.state gloas)
    (fun held stepOk early => upgradeNext_fromGloas toGloas toHeze held stepOk early) holds
    computed within

/-- The upgrades due at a slot keep each builder's debt covered, when they do not cross into PQ.
-/
theorem ForkedBuilderDebtCovered.processUpgrades {forked after : ForkedBeaconState preset}
    (holds : ForkedBuilderDebtCovered forked)
    (computed : Consensus.processUpgrades config checks forked = .ok after)
    (within : PqUncrossed forked.fork after.fork) :
    ForkedBuilderDebtCovered after :=
  processUpgrades_fromGloas (property := fun _ state gloas => BuilderDebtCovered state gloas)
    builderDebtCovered_upgradeToGloas (fun held upgraded => held.upgradeToHeze upgraded) holds
    computed within

/-- With a positive quorum, one slot keeps each builder's debt covered, with its upgrades.

The slot must not cross into PQ. -/
theorem ForkedBuilderDebtCovered.advanceSlotAcross
    (positive : preset.PaymentQuorumPositive) {forked after : ForkedBeaconState preset}
    (holds : ForkedBuilderDebtCovered forked)
    (computed : Consensus.advanceSlotAcross config checks forked = .ok after)
    (within : PqUncrossed forked.fork after.fork) :
    ForkedBuilderDebtCovered after := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  exact ForkedBuilderDebtCovered.processUpgrades (forked := ⟨forked.fork, advanced⟩)
    (fun gloas => (holds gloas).advanceSlot positive advancedOk) upgraded within

/-- With a positive quorum, slots keep each builder's debt covered, with the upgrades on the way.

The slots must not cross into PQ: they end before PQ, or start at PQ. -/
theorem ForkedBuilderDebtCovered.advanceSlotsAcross
    (positive : preset.PaymentQuorumPositive) :
    ∀ {count : Nat} {forked after : ForkedBeaconState preset}, ForkedBuilderDebtCovered forked →
      Consensus.advanceSlotsAcross config checks count forked = .ok after →
      (PqUncrossed forked.fork after.fork) → ForkedBuilderDebtCovered after
  | 0, _, _, holds, computed, _ => by
    simp only [Consensus.advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ holds
  | _ + 1, _, _, holds, computed, within => by
    simp only [Consensus.advanceSlotsAcross, bind_ok_iff] at computed
    obtain ⟨_, nextOk, rest⟩ := computed
    -- The fork never goes back, so the first slot and the rest each stay on one side of PQ.
    obtain ⟨first, later⟩ := within_pq_split (ChainStep.slot nextOk).fork_le
      (fork_le_of_chainSteps (advanceSlotsAcross_chainSteps rest)) within
    exact ForkedBuilderDebtCovered.advanceSlotsAcross positive
      (holds.advanceSlotAcross positive nextOk first) rest later

/-- With a positive quorum, a run of slots keeps each builder's debt covered, across forks.

The upgrades on the way keep it too.

So the state before any block of a chain across forks is covered.

The slots must not cross into PQ: they end before PQ, or start at PQ. -/
theorem ForkedBuilderDebtCovered.processSlotsAcross (positive : preset.PaymentQuorumPositive)
    {forked after : ForkedBeaconState preset} {slot : Slot}
    (holds : ForkedBuilderDebtCovered forked)
    (computed : Consensus.processSlotsAcross config checks forked slot = .ok after)
    (within : PqUncrossed forked.fork after.fork) :
    ForkedBuilderDebtCovered after := by
  simp only [Consensus.processSlotsAcross, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  exact ForkedBuilderDebtCovered.advanceSlotsAcross positive holds computed within

/-- From Gloas, each valid block keeps each builder's debt covered, from a state of any fork. -/
theorem ForkedBuilderDebtCovered.stateTransitionAcross
    -- The preset has a positive payment quorum.
    (positive : preset.PaymentQuorumPositive)
    -- The preset has at least two slots in an epoch.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {fork : Base.Fork}
    {engine : ExecutionEngine preset fork} {forked : ForkedBeaconState preset}
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    {after : BeaconState preset fork}
    -- The invariant holds at `forked` if its fork is Gloas or later.
    (holds : ForkedBuilderDebtCovered forked)
    (within : PqUncrossed forked.fork fork)
    -- From Gloas, the registry of validators holds at most 2^40 entries after the block.
    (validatorsFit : .glamsterdam ≤ fork → after.validators.data.size ≤ 2 ^ 40)
    -- From Gloas, the registry of builders holds at most 2^40 entries after the block.
    (buildersFit : ∀ gloas : .glamsterdam ≤ fork, (after.builders gloas).data.size ≤ 2 ^ 40)
    -- The slots, with the upgrades on the way, and the block take `forked` to `after`.
    (computed :
      Consensus.stateTransitionAcross config checks engine forked signed validateResult =
        .ok after) :
    -- The invariant holds at `after` if its fork is Gloas or later.
    ForkedBuilderDebtCovered ⟨fork, after⟩ := by
  obtain ⟨advanced, slotsOk, applied⟩ := stateTransitionAcross_ok computed
  have advancedHolds := holds.processSlotsAcross positive slotsOk within
  obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
  have blockOk := run.processedOk
  exact fun gloas => (advancedHolds gloas).processBlock positive twoSlots (validatorsFit gloas)
    (buildersFit gloas) blockOk

end EthLib.Consensus
