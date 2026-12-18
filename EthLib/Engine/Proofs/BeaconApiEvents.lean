module

public import EthLib.Engine.BeaconApiEvents
public import EthLib.Engine.Proofs.PreparePayload
public import EthLib.Consensus.Proofs.Transition.ForkBoundary

/-!
# Proofs: the event of the payload attributes

The Engine API and the Beacon API write the same fields of payload attributes, from one list.

The event names the slot, the proposer and the parent that the update of a proposer names.

On a head at the last slot of an epoch, the withdrawals of the event are read after the epoch.

From Gloas, they depend on whether the proposer builds on the full or the empty parent.
-/

@[expose] public section

namespace EthLib.Engine

open Lean (Json)
open EthLib.Base
open EthLib.Consensus
open Serialization.Ssz.SszType

variable {preset : Preset} {fork : Fork}

/-- The two APIs write the fields of payload attributes from one list, each in its own spelling.

The Engine API keeps the names and writes integers in hexadecimal.

The Beacon API writes the names in snake case and integers as decimal text.

The second half holds by definition, and the first is the content. -/
theorem payloadAttributesEvent_fields (a : PayloadAttributes fork) :
    payloadAttributesJson a =
        Json.mkObj ((attributeFields a).map fun (name, value) => (name, value.engineJson)) ∧
      apiPayloadAttributesJson a =
        Json.mkObj ((attributeFields a).map fun (name, value) =>
          (snakeName name, value.apiJson)) := by
  refine ⟨?_, rfl⟩
  unfold payloadAttributesJson attributeFields
  congr 1
  simp only [List.map_append]
  split <;> split <;> split <;>
    simp [AttributeValue.engineJson, AttributeScalar.engineJson, Execution.Rpc.withdrawalJson,
      engineObject, withdrawalFields, Serialization.JsonRpc.listJson]

/-- The fields of the event of the payload attributes, read from the state and the update. -/
theorem payloadAttributesEvent_spec
    -- The beacon state that the event reads.
    {state : BeaconState preset fork}
    -- The fork is Bellatrix or later, and before Heze.
    {forks : .bellatrix ≤ fork ∧ fork < .hegota}
    -- The forkchoice update, its attributes, and the number of the terminal block.
    {update : ForkchoiceState} {attributes : PayloadAttributes fork} {terminalNumber : UInt64}
    -- `event` is an event of the payload attributes.
    {event : PayloadAttributesEvent fork}
    -- The event is made from the state, the update and the attributes.
    (made : payloadAttributesEvent state forks update attributes terminalNumber = .ok event) :
    -- The proposer of the event is the one that the state gives for its slot.
    getBeaconProposerIndex state = .ok event.proposerIndex ∧
      -- Its parent root is the root of the latest block header of the state.
      hashTreeRoot state.latestBlockHeader = .ok event.parentBlockRoot ∧
      -- Its slot is that of the state.
      event.proposalSlot = state.slot ∧
      -- Its parent block hash is the head of the update.
      event.parentBlockHash = update.headBlockHash ∧
      -- From Gloas, its safe block hash is that of the update.
      (∀ h, event.safeBlockHash h = update.safeBlockHash) ∧
      -- From Gloas, its finalized block hash is that of the update.
      (∀ h, event.finalizedBlockHash h = update.finalizedBlockHash) ∧
      -- Its attributes are those given.
      event.attributes = attributes ∧
      -- Before Gloas, its parent block number is the one that the state gives.
      ∀ h, event.parentBlockNumber h = parentBlockNumber state ⟨forks.1, h⟩ terminalNumber := by
  unfold payloadAttributesEvent at made
  rcases h1 : getBeaconProposerIndex state with _ | proposer <;>
    rcases h2 : hashTreeRoot state.latestBlockHeader with _ | root <;>
    simp only [h1, h2, Except.mapError, bind, Except.bind, pure, Except.pure, reduceCtorEq,
      Except.ok.injEq] at made
  subst made
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl⟩

/-- Before Gloas, the event of the update of a proposer and its attributes name one parent. -/
theorem payloadAttributesEvent_prepareExecutionPayload {config : Config}
    -- The state, and a fork from Bellatrix and before Gloas.
    {state : BeaconState preset fork} {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    -- The safe and finalized block hashes, and the fee recipient.
    {safeBlockHash finalizedBlockHash : Hash32} {suggestedFeeRecipient : ExecutionAddress}
    -- The proof-of-work chain, and the update and attributes of the proposer.
    {powChain : List PowBlock} {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    -- The fork is also before Heze; the number of the terminal block.
    {forks : .bellatrix ≤ fork ∧ fork < .hegota} {terminalNumber : UInt64}
    -- `event` is an event of the payload attributes.
    {event : PayloadAttributesEvent fork}
    -- The proposer prepares the update and its attributes.
    (prepared : prepareExecutionPayload config state bellatrix safeBlockHash finalizedBlockHash
      suggestedFeeRecipient powChain = .ok (some (update, attributes)))
    -- The event is made from the same state, update and attributes.
    (made : payloadAttributesEvent state forks update attributes terminalNumber =
      .ok event) :
    -- The parent block hash of the event is the head that the proposer chose.
    payloadHeadBlockHash config state bellatrix powChain = .ok (some event.parentBlockHash) ∧
      -- From Deneb, its parent root is the parent beacon block root of the attributes.
      (∀ h, attributes.parentBeaconBlockRoot h = event.parentBlockRoot) ∧
      -- Its slot gives the timestamp of the attributes.
      computeTimeAtSlot config state.genesisTime event.proposalSlot =
        .ok attributes.timestamp := by
  obtain ⟨-, hroot, hslot, hhash, -⟩ := payloadAttributesEvent_spec made
  unfold prepareExecutionPayload at prepared
  rcases hh : payloadHeadBlockHash config state bellatrix powChain with _ | _ | head <;>
    simp only [hh, bind, Except.bind, pure, Except.pure, reduceCtorEq,
      Except.ok.injEq] at prepared
  rcases ht : computeTimeAtSlot config state.genesisTime state.slot with _ | time <;>
    simp only [ht, Except.mapError, reduceCtorEq] at prepared
  rcases hr : getRandaoMix state (getCurrentEpoch state) with _ | mix <;>
    simp only [hr, reduceCtorEq] at prepared
  rcases hw : payloadAttributesWithdrawals state with _ | wd <;>
    simp only [hw, reduceCtorEq] at prepared
  rcases hp : payloadAttributesParentRoot state with _ | pr <;>
    simp only [hp, reduceCtorEq, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at prepared
  obtain ⟨rfl, rfl⟩ := prepared
  refine ⟨?_, ?_, ?_⟩
  · simp [hhash]
  · intro h
    unfold payloadAttributesParentRoot at hp
    rcases hr' : hashTreeRoot state.latestBlockHeader with _ | r <;>
      simp only [h, ↓reduceDIte, Except.mapError, bind, Except.bind, pure, Except.pure, hr',
        reduceCtorEq] at hp
    obtain rfl := Except.ok.inj hp
    simp only [hr', Except.ok.injEq] at hroot
    exact hroot
  · rw [hslot]
    simpa using ht

/-- From Gloas, the event of the update of a proposer and its attributes name one parent. -/
theorem payloadAttributesEvent_prepareExecutionPayloadGloas {config : Config}
    -- The signature checks, the store, and the head node.
    {checks : SignatureChecks} {store : Store preset} {head : ForkChoiceNode}
    -- The state of the head, the state `base` that the attributes read, and a fork from Gloas on.
    {state base : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    -- The inputs of the proposer: the safe and finalized hashes, fee recipient and gas target.
    {safe finalized : Hash32} {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    -- The update and its attributes.
    {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    -- The withdrawals of the payload, and the hash of the execution block that is built on.
    {withdrawals : Array Consensus.Withdrawal} {parentHash : Hash32}
    -- The fork is also before Heze; the number of the terminal block.
    {forks : .bellatrix ≤ fork ∧ fork < .hegota} {terminalNumber : UInt64}
    -- `event` is an event of the payload attributes.
    {event : PayloadAttributesEvent fork}
    -- The proposer prepares the update and its attributes.
    (prepared : prepareExecutionPayloadGloas config checks store head state gloas safe finalized
      feeRecipient targetGasLimit = .ok (update, attributes))
    -- The parent on which the proposer builds gives `base`, the withdrawals and `parentHash`.
    (parented : payloadParentGloas config checks store head state gloas =
      .ok { state := base, withdrawals, headBlockHash := parentHash })
    -- The event is made from `base`, the update and the attributes.
    (made : payloadAttributesEvent base forks update attributes terminalNumber = .ok event) :
    -- The parent block hash of the event is the hash of the execution block built on.
    event.parentBlockHash = parentHash ∧
      -- Its safe block hash is the one given.
      event.safeBlockHash gloas = safe ∧
      -- Its finalized block hash is the one given.
      event.finalizedBlockHash gloas = finalized ∧
      -- Its parent root is the parent beacon block root of the attributes.
      (∀ deneb, attributes.parentBeaconBlockRoot deneb = event.parentBlockRoot) ∧
      -- Its slot is the slot number of the attributes.
      attributes.slotNumber gloas = event.proposalSlot ∧
      -- Its slot gives the timestamp of the attributes.
      computeTimeAtSlot config base.genesisTime event.proposalSlot = .ok attributes.timestamp := by
  obtain ⟨base', withdrawals', parented', hsafe, hfinalized, timed, -, -, -, rooted, slotted, -⟩ :=
    prepareExecutionPayloadGloas_eq_ok prepared
  rw [parented] at parented'
  simp only [Except.ok.injEq, PayloadParent.mk.injEq] at parented'
  obtain ⟨rfl, -, hparent⟩ := parented'
  obtain ⟨-, hroot, hslot, hhash, hsafe', hfinalized', -⟩ := payloadAttributesEvent_spec made
  refine ⟨hhash.trans hparent.symm, (hsafe' gloas).trans hsafe,
    (hfinalized' gloas).trans hfinalized, fun deneb => ?_, slotted.trans hslot.symm,
    hslot ▸ timed⟩
  have same := (rooted deneb).symm.trans hroot
  simpa using same

/-! ## The event on a head -/

/-- Before the next fork epoch, the state of a proposal is the state of the head after its slots.

The fork of the head is a consensus fork. -/
theorem proposalState_of_before {config : Config} {checks : SignatureChecks}
    {head : BeaconState preset fork} {slot : Slot} (consensus : fork.consensus = fork)
    (before : ∀ next ∈ config.nextConsensusFork fork,
      slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    proposalState config checks ⟨fork, head⟩ slot =
      (processSlots config checks head slot).mapError .transition := by
  unfold proposalState
  rw [processSlotsAcross_of_before before]
  cases processSlots config checks head slot <;>
    simp [bind, Except.bind, Except.map, Except.mapError, pure, Except.pure, consensus]

/-- From Capella to Fulu, on a head at the last slot of an epoch, the event of the next slot. -/
theorem payloadAttributesEventOfHead_withdrawals_of_last {config : Config}
    -- The signature checks, the head, its two later states, and the next slot.
    {checks : SignatureChecks} {head cached after : BeaconState preset fork} {slot : Slot}
    -- The fork is Bellatrix or later and before Gloas; the hashes of the proposer.
    {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam} {safe finalized : Hash32}
    -- The fee recipient, the proof-of-work chain, and the number of the terminal block.
    {feeRecipient : ExecutionAddress} {powChain : List PowBlock} {terminalNumber : UInt64}
    -- `event` is an event of the payload attributes.
    {event : PayloadAttributesEvent fork}
    -- The fork is Capella or later.
    (capella : .shapella ≤ fork)
    -- The fork is a consensus fork.
    (consensus : fork.consensus = fork)
    -- The slot is the one after the slot of the head.
    (following : slot.toNat = head.slot.toNat + 1)
    -- The slot is the first of an epoch.
    (first : slot % preset.SLOTS_PER_EPOCH = 0)
    -- The slot is before the first slot of the next consensus fork, if any.
    (before : ∀ next ∈ config.nextConsensusFork fork,
      slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The slot processing of the head gives `cached`.
    (cachedOk : processSlot head = .ok cached)
    -- The epoch transition of `cached` gives `after`.
    (processed : processEpoch config checks cached = .ok after)
    -- The event of the next slot, on the head, is `event`.
    (made : payloadAttributesEventOfHead config checks ⟨fork, head⟩ slot bellatrix safe finalized
      feeRecipient powChain terminalNumber = .ok (some event)) :
    -- The state `after`, at the next slot, expects some withdrawals.
    ∃ expected, getExpectedWithdrawals { after with slot } capella = .ok expected ∧
      -- The withdrawals of the event are those, as the execution layer reads them.
      event.attributes.withdrawals capella =
        expected.withdrawals.toList.map executionWithdrawal := by
  unfold payloadAttributesEventOfHead at made
  obtain ⟨state, advanced, made⟩ := bind_ok_iff.mp made
  rw [proposalState_of_before consensus before, mapError_ok_iff] at advanced
  -- The state of the proposal is the state after the epoch transition, at the next slot.
  have later : head.slot < slot := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have sum : Uint64.addChecked head.slot 1 = .ok slot :=
    Uint64.addChecked_ok_iff.mpr ⟨by have := slot.toNat_lt; simp; omega, by simp; omega⟩
  have count : slot.toNat - head.slot.toNat = 1 := by omega
  simp only [processSlots, ensure, later, ↓reduceIte, count, advanceSlots, advanceSlot,
    liftAccessor, liftArith, sum, cachedOk, processEpochIfLastSlot, first, processed, bind,
      Except.bind,
    pure, Except.pure, Except.mapError, Except.ok.injEq] at advanced
  subst advanced
  -- The event names the attributes of the update, which read the withdrawals of that state.
  unfold proposerPayloadAttributesEvent at made
  obtain ⟨prepared, preparedOk, made⟩ := bind_ok_iff.mp made
  rcases prepared with _ | ⟨update, attributes⟩
  · simp [pure, Except.pure] at made
  simp only [Functor.map, Except.map] at made
  split at made
  · cases made
  rename_i built
  simp only [Except.ok.injEq, Option.some.injEq] at made
  subst made
  obtain ⟨-, -, -, -, -, -, withdrawn, -⟩ := prepareExecutionPayload_eq_ok_some preparedOk
  obtain ⟨-, -, -, -, -, -, named, -⟩ := payloadAttributesEvent_spec built
  rw [named]
  exact withdrawn capella

/-- From Gloas, before Heze: the withdrawals of the event of a slot, on a head. -/
theorem payloadAttributesEventOfHeadGloas_withdrawals {config : Config}
    -- The signature checks, the store, and the head node.
    {checks : SignatureChecks} {store : Store preset} {node : ForkChoiceNode}
    -- The head state, the slot, and a fork from Gloas and before Heze.
    {head : ForkedBeaconState preset} {slot : Slot} {forks : .glamsterdam ≤ fork ∧ fork < .hegota}
    -- The inputs of the proposer: the safe and finalized hashes, fee recipient and gas target.
    {safe finalized : Hash32} {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    -- The state of the proposal, and the event.
    {state : BeaconState preset fork} {event : PayloadAttributesEvent fork}
    -- The state of the head, advanced to the slot, is `state`.
    (advanced : proposalState config checks head slot = .ok state)
    -- The event of the slot, on the head, is `event`.
    (made : payloadAttributesEventOfHeadGloas config checks store node head slot forks safe
      finalized feeRecipient targetGasLimit = .ok event) :
    -- Either the proposer builds on the full parent.
    (store.shouldBuildOnFull node state.slot = .ok true ∧
        ∃ (envelope : ForkedExecutionPayloadEnvelope preset) (base : BeaconState preset fork),
          -- The store holds the payload envelope of the head block.
          store.payloads[node.root]? = some envelope ∧
          -- The payload of the parent, with its requests, applies to `state` and gives `base`.
          applyParentExecutionPayload config checks state forks.1
              (envelope.executionRequestsAt fork forks.1) = .ok base ∧
          -- The state `base` expects some withdrawals.
          ∃ expected,
            getExpectedWithdrawals base (Nat.le_trans (by decide) forks.1) = .ok expected ∧
            -- The withdrawals of the event are those, as the execution layer reads them.
            event.attributes.withdrawals (Nat.le_trans (by decide) forks.1) =
              expected.withdrawals.toList.map executionWithdrawal) ∨
      -- Or the proposer builds on the empty parent.
      (store.shouldBuildOnFull node state.slot = .ok false ∧
        -- The withdrawals of the event are those that `state` records as expected.
        event.attributes.withdrawals (Nat.le_trans (by decide) forks.1) =
          (state.payloadExpectedWithdrawals forks.1).data.toList.map executionWithdrawal) := by
  unfold payloadAttributesEventOfHeadGloas at made
  obtain ⟨state', advanced', made⟩ := bind_ok_iff.mp made
  rw [advanced] at advanced'
  obtain rfl := Except.ok.inj advanced'
  unfold proposerPayloadAttributesEventGloas at made
  obtain ⟨⟨update, attributes⟩, prepared, made⟩ := bind_ok_iff.mp made
  obtain ⟨⟨base, withdrawals, parentHash⟩, -, built⟩ := bind_ok_iff.mp made
  obtain ⟨-, -, -, -, -, -, named, -⟩ := payloadAttributesEvent_spec built
  obtain ⟨base', withdrawals', parented, -, -, -, -, -, withdrawn, -⟩ :=
    prepareExecutionPayloadGloas_eq_ok prepared
  rw [named, withdrawn]
  rcases payloadParentGloas_eq_ok parented with
    ⟨full, -, envelope, found, applied, expected, expectedOk, rfl⟩ |
    ⟨empty, -, -, rfl⟩
  · exact .inl ⟨full, envelope, base', found, applied, expected, expectedOk, rfl⟩
  · exact .inr ⟨empty, rfl⟩

end EthLib.Engine
