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

/-- The proposer of the event is the one that the state gives for its slot.

Its parent root is the root of the latest block header of the state.

Its slot is that of the state, its parent block hash the head of the update.

From Gloas its safe and finalized block hashes are those of the update.

Its attributes are those given, and until Gloas its parent number is read from the state. -/
theorem payloadAttributesEvent_spec {state : BeaconState preset fork}
    {forks : .bellatrix ≤ fork ∧ fork < .hegota} {update : ForkchoiceState}
    {attributes : PayloadAttributes fork} {terminalNumber : UInt64}
    {event : PayloadAttributesEvent fork}
    (made : payloadAttributesEvent state forks update attributes terminalNumber = .ok event) :
    getBeaconProposerIndex state = .ok event.proposerIndex ∧
      hashTreeRoot state.latestBlockHeader = .ok event.parentBlockRoot ∧
      event.proposalSlot = state.slot ∧ event.parentBlockHash = update.headBlockHash ∧
      (∀ h, event.safeBlockHash h = update.safeBlockHash) ∧
      (∀ h, event.finalizedBlockHash h = update.finalizedBlockHash) ∧
      event.attributes = attributes ∧
      ∀ h, event.parentBlockNumber h = parentBlockNumber state ⟨forks.1, h⟩ terminalNumber := by
  unfold payloadAttributesEvent at made
  rcases h1 : getBeaconProposerIndex state with _ | proposer <;>
    rcases h2 : hashTreeRoot state.latestBlockHeader with _ | root <;>
    simp only [h1, h2, Except.mapError, bind, Except.bind, pure, Except.pure, reduceCtorEq,
      Except.ok.injEq] at made
  subst made
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl⟩

/-- Before Gloas, the event of the update of a proposer and its attributes name one parent.

Its parent block hash is the head that the proposer chose.

From Deneb, its parent root is the parent beacon block root of the attributes.

Its slot gives the timestamp of the attributes. -/
theorem payloadAttributesEvent_prepareExecutionPayload {config : Config}
    {state : BeaconState preset fork} {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    {safeBlockHash finalizedBlockHash : Hash32} {suggestedFeeRecipient : ExecutionAddress}
    {powChain : List PowBlock} {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    {forks : .bellatrix ≤ fork ∧ fork < .hegota} {terminalNumber : UInt64}
    {event : PayloadAttributesEvent fork}
    (prepared : prepareExecutionPayload config state bellatrix safeBlockHash finalizedBlockHash
      suggestedFeeRecipient powChain = .ok (some (update, attributes)))
    (made : payloadAttributesEvent state forks update attributes terminalNumber =
      .ok event) :
    payloadHeadBlockHash config state bellatrix powChain = .ok (some event.parentBlockHash) ∧
      (∀ h, attributes.parentBeaconBlockRoot h = event.parentBlockRoot) ∧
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

/-- From Gloas, the event of the update of a proposer and its attributes name one parent.

It takes the event made from the state that the attributes read, on which the proposer builds.

Its parent block hash is the hash of the execution block on which the proposer builds.

Its safe and finalized block hashes are those given.

Its parent root is the parent beacon block root of the attributes.

Its slot is the slot number of the attributes, and gives their timestamp. -/
theorem payloadAttributesEvent_prepareExecutionPayloadGloas {config : Config}
    {checks : SignatureChecks} {store : Store preset fork} {head : ForkChoiceNode}
    {state base : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {safe finalized : Hash32} {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {update : ForkchoiceState} {attributes : PayloadAttributes fork}
    {withdrawals : Array Consensus.Withdrawal} {parentHash : Hash32}
    {forks : .bellatrix ≤ fork ∧ fork < .hegota} {terminalNumber : UInt64}
    {event : PayloadAttributesEvent fork}
    (prepared : prepareExecutionPayloadGloas config checks store head state gloas safe finalized
      feeRecipient targetGasLimit = .ok (update, attributes))
    (parented : payloadParentGloas config checks store head state gloas =
      .ok (base, withdrawals, parentHash))
    (made : payloadAttributesEvent base forks update attributes terminalNumber = .ok event) :
    event.parentBlockHash = parentHash ∧ event.safeBlockHash gloas = safe ∧
      event.finalizedBlockHash gloas = finalized ∧
      (∀ deneb, attributes.parentBeaconBlockRoot deneb = event.parentBlockRoot) ∧
      attributes.slotNumber gloas = event.proposalSlot ∧
      computeTimeAtSlot config base.genesisTime event.proposalSlot = .ok attributes.timestamp := by
  obtain ⟨base', withdrawals', parented', hsafe, hfinalized, timed, -, -, -, rooted, slotted, -⟩ :=
    prepareExecutionPayloadGloas_eq_ok prepared
  rw [parented] at parented'
  simp only [Except.ok.injEq, Prod.mk.injEq] at parented'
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
    (before : ∀ next ∈ config.nextFork fork,
      slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    proposalState config checks ⟨fork, head⟩ slot =
      (processSlots config checks head slot).mapError .transition := by
  unfold proposalState
  rw [processSlotsAcross_of_before before]
  cases processSlots config checks head slot <;>
    simp [bind, Except.bind, Except.map, Except.mapError, pure, Except.pure, consensus]

/-- From Capella to Fulu, on a head at the last slot of an epoch, the event of the next slot.

Its withdrawals are those that the state expects after the epoch transition, at the next slot.

The theorem covers a consensus fork, and a next slot at which no fork starts. -/
theorem payloadAttributesEventOfHead_withdrawals_of_last {config : Config}
    {checks : SignatureChecks} {head cached after : BeaconState preset fork} {slot : Slot}
    {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam} {safe finalized : Hash32}
    {feeRecipient : ExecutionAddress} {powChain : List PowBlock} {terminalNumber : UInt64}
    {event : PayloadAttributesEvent fork} (capella : .shapella ≤ fork)
    (consensus : fork.consensus = fork) (following : slot.toNat = head.slot.toNat + 1)
    (first : slot % preset.SLOTS_PER_EPOCH = 0)
    (before : ∀ next ∈ config.nextFork fork,
      slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    (cachedOk : processSlot head = .ok cached)
    (processed : processEpoch config checks cached = .ok after)
    (made : payloadAttributesEventOfHead config checks ⟨fork, head⟩ slot bellatrix safe finalized
      feeRecipient powChain terminalNumber = .ok (some event)) :
    ∃ expected, getExpectedWithdrawals { after with slot } capella = .ok expected ∧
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
    liftAccessor, liftArith, sum, cachedOk, epochIfLast, first, processed, bind, Except.bind,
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

/-- From Gloas, before Heze: the withdrawals of the event of a slot, on a head.

They are read on the state of the head, advanced to the slot.

On the full parent, they are those expected after the payload of the parent applies to that state.

On the empty parent, they are the withdrawals that the state records. -/
theorem payloadAttributesEventOfHeadGloas_withdrawals {config : Config}
    {checks : SignatureChecks} {store : Store preset fork} {node : ForkChoiceNode}
    {head : ForkedBeaconState preset} {slot : Slot} {forks : .glamsterdam ≤ fork ∧ fork < .hegota}
    {safe finalized : Hash32} {feeRecipient : ExecutionAddress} {targetGasLimit : UInt64}
    {state : BeaconState preset fork} {event : PayloadAttributesEvent fork}
    (advanced : proposalState config checks head slot = .ok state)
    (made : payloadAttributesEventOfHeadGloas config checks store node head slot forks safe
      finalized feeRecipient targetGasLimit = .ok event) :
    (store.shouldBuildOnFull forks.1 node state.slot = .ok true ∧
        ∃ (envelope : ForkedExecutionPayloadEnvelope preset) (base : BeaconState preset fork),
          (store.payloads forks.1)[node.root]? = some envelope ∧
          applyParentExecutionPayload config checks state forks.1
              (envelope.executionRequestsAt fork forks.1) = .ok base ∧
          ∃ expected,
            getExpectedWithdrawals base (Nat.le_trans (by decide) forks.1) = .ok expected ∧
            event.attributes.withdrawals (Nat.le_trans (by decide) forks.1) =
              expected.withdrawals.toList.map executionWithdrawal) ∨
      (store.shouldBuildOnFull forks.1 node state.slot = .ok false ∧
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
