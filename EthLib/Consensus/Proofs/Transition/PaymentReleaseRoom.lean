module

public import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.BlockRoots
import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
import EthLib.Consensus.Proofs.Transition.BuilderDebtSlots
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.Slot
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.Totality.EpochBounds
import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadBlock

/-!
# Proofs: room in the registries along a chain from Gloas

From Gloas the registries of validators and of builders have no limit in their types.

Along a chain inside one fork, each grows by a bounded amount.

The validators grow only at the end of an epoch, by at most one epoch's pending deposits.

The builders grow only in a block, by at most one payload's builder deposit requests.

With room at the first state, both registries hold at most `2^40` entries at the last state.

The payment theorems of a chain take exactly those two bounds.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- From Gloas, one step of a chain inside one fork bounds the growth of the validators.

It adds at most one epoch's pending deposits for each epoch it crosses.

A slot adds validators only at an epoch end, and a block adds none. -/
theorem ChainStep.validators_size_le_of_gloas (gloas : .glamsterdam ≤ fork)
    {state after : BeaconState preset fork}
    (step : ChainStep config checks ⟨fork, state⟩ ⟨fork, after⟩) :
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch after).toNat ∧
      after.validators.data.size ≤ state.validators.data.size +
        ((getCurrentEpoch after).toNat - (getCurrentEpoch state).toNat) *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by
  rcases step.slot_or_block with computed | ⟨_, block, computed⟩
  · refine ⟨?_, advanceSlot_validators_size_le computed⟩
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, advanceSlot_slot computed]
    exact Nat.div_le_div_right (Nat.le_succ _)
  · have epochs : getCurrentEpoch after = getCurrentEpoch state :=
      congrArg (computeEpochAtSlot preset) (processBlock_slot computed)
    have grown := processBlock_validators_size_le_of_gloas gloas computed
    rw [epochs]
    exact ⟨Nat.le_refl _, by omega⟩

/-- From Gloas, one step of a chain inside one fork grows the registries by bounded amounts.

A slot keeps the builders and the latest block header, and adds validators only at an epoch end.

A block adds no validator, and puts the latest block header at the slot of the state.

It adds at most one payload's builder deposit requests of builders. -/
private theorem ChainStep.registries_le {gloas : .glamsterdam ≤ fork}
    {state after : BeaconState preset fork}
    (step : ChainStep config checks ⟨fork, state⟩ ⟨fork, after⟩) :
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch after).toNat ∧
      after.validators.data.size + (getCurrentEpoch state).toNat *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤
        state.validators.data.size + (getCurrentEpoch after).toNat *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
      state.slot.toNat ≤ after.slot.toNat ∧
      ((after.latestBlockHeader.slot = state.latestBlockHeader.slot ∧
          (after.builders gloas).data.size = (state.builders gloas).data.size) ∨
        (state.latestBlockHeader.slot.toNat < state.slot.toNat ∧
          after.latestBlockHeader.slot = after.slot ∧ after.slot = state.slot ∧
          (after.builders gloas).data.size ≤ (state.builders gloas).data.size +
            preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat)) := by
  obtain ⟨epochs, grown⟩ := ChainStep.validators_size_le_of_gloas gloas step
  have product : ((getCurrentEpoch after).toNat - (getCurrentEpoch state).toNat) *
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat + (getCurrentEpoch state).toNat *
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat =
      (getCurrentEpoch after).toNat * preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by
    rw [← Nat.add_mul, Nat.sub_add_cancel epochs]
  refine ⟨epochs, by omega, ?_⟩
  rcases step.slot_or_block with computed | ⟨_, block, computed⟩
  · have moved := advanceSlot_slot computed
    obtain ⟨_, -, header⟩ := advanceSlot_latestBlockHeader computed
    have headerSlot : after.latestBlockHeader.slot = state.latestBlockHeader.slot := by
      rw [header]
      split <;> rfl
    refine ⟨by omega, .inl ⟨headerSlot, ?_⟩⟩
    rw [advanceSlot_builders gloas computed]
  · have same := processBlock_slot computed
    obtain ⟨atSlot, newer, -⟩ := processBlock_parentRoot computed
    obtain ⟨_, -, header⟩ := latestBlockHeader_processBlock computed
    have headerSlot : after.latestBlockHeader.slot = after.slot := by
      rw [header, same, atSlot]
    refine ⟨by rw [same], .inr ⟨?_, headerSlot, same, processBlock_builders_le gloas computed⟩⟩
    rw [← atSlot]
    exact UInt64.lt_iff_toNat_lt.mp newer

/-- From Gloas, along a chain inside one fork, the registries grow by bounded amounts.

The validators grow by at most one epoch's pending deposits for each epoch of the chain.

The builders grow by at most one payload's builder deposit requests for each slot.

Those slots come after the latest block of the first state.

Each block is at a later slot than the one before, so a slot holds at most one block. -/
theorem registries_le_of_chainSteps {gloas : .glamsterdam ≤ fork}
    {first last : BeaconState preset fork}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, first⟩ ⟨fork, last⟩) :
    last.validators.data.size ≤ first.validators.data.size +
        ((getCurrentEpoch last).toNat - (getCurrentEpoch first).toNat) *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
      (last.builders gloas).data.size ≤ (first.builders gloas).data.size +
        (last.slot.toNat - first.latestBlockHeader.slot.toNat) *
          preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat := by
  -- Along the chain, the latest block header stays that of the first state, or is at the slot.
  --
  -- Each block raises the slot of the header by at least one.
  have holds : ∀ {forked : ForkedBeaconState preset},
      Relation.ReflTransGen (ChainStep config checks) ⟨fork, first⟩ forked →
      ∀ {y : BeaconState preset fork}, forked = ⟨fork, y⟩ →
        (getCurrentEpoch first).toNat ≤ (getCurrentEpoch y).toNat ∧
        y.validators.data.size + (getCurrentEpoch first).toNat *
            preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤
          first.validators.data.size + (getCurrentEpoch y).toNat *
            preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
        first.latestBlockHeader.slot.toNat ≤ y.latestBlockHeader.slot.toNat ∧
        (y.latestBlockHeader.slot = first.latestBlockHeader.slot ∨
          y.latestBlockHeader.slot.toNat ≤ y.slot.toNat) ∧
        (y.builders gloas).data.size + first.latestBlockHeader.slot.toNat *
            preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤
          (first.builders gloas).data.size + y.latestBlockHeader.slot.toNat *
            preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat := by
    intro forked reach
    induction reach with
    | refl =>
      intro y same
      cases same
      exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, .inl rfl, Nat.le_refl _⟩
    | tail reach step more =>
      intro y same
      subst same
      obtain ⟨middle, rfl⟩ := fork_eq_of_chainSteps reach step
      obtain ⟨epochs, validators, headerUp, kept, builders⟩ := more rfl
      obtain ⟨epochsStep, validatorsStep, slotUp, slotCase | blockCase⟩ :=
        ChainStep.registries_le (gloas := gloas) step
      · obtain ⟨header, size⟩ := slotCase
        refine ⟨Nat.le_trans epochs epochsStep, by omega, by rw [header]; exact headerUp,
          ?_, by rw [header, size]; exact builders⟩
        rcases kept with first | below
        · exact .inl (header.trans first)
        · exact .inr (by rw [header]; omega)
      · obtain ⟨newer, header, slot, size⟩ := blockCase
        rw [header, slot]
        have more : (middle.latestBlockHeader.slot.toNat + 1) *
            preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤
            middle.slot.toNat * preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat :=
          Nat.mul_le_mul_right _ newer
        rw [Nat.add_mul, Nat.one_mul] at more
        exact ⟨Nat.le_trans epochs epochsStep, by omega, by omega, .inr (Nat.le_refl _),
          by omega⟩
  obtain ⟨epochs, validators, headerUp, kept, builders⟩ := holds steps rfl
  refine ⟨?_, ?_⟩
  · rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat epochs
    omega
  · rcases kept with same | below
    · rw [same] at builders
      omega
    · have later := Nat.mul_le_mul_right preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat below
      have before := Nat.mul_le_mul_right preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat
        headerUp
      rw [Nat.sub_mul]
      omega

/-- From Gloas, room at the first state of a chain inside one fork keeps both registries small.

The chain ends by a horizon slot.

The room counts one epoch's pending deposits for each epoch up to the horizon.

It counts one payload's builder deposit requests for each slot after the first state's latest block.

Both registries then hold at most `2^40` entries at the last state.

The payment theorems of a chain take exactly those two bounds. -/
theorem registriesFit_of_chainSteps {gloas : .glamsterdam ≤ fork}
    {first last : BeaconState preset fork}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, first⟩ ⟨fork, last⟩)
    {horizon : ℕ} (inHorizon : last.slot.toNat ≤ horizon)
    -- The validators fit with the pending deposits of each epoch up to that of the horizon.
    (validatorRoom : first.validators.data.size +
        (horizon / preset.SLOTS_PER_EPOCH.toNat - (getCurrentEpoch first).toNat) *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤ 2 ^ 40)
    -- The builders fit with the builder deposit requests of a block at each slot up to it.
    (builderRoom : (first.builders gloas).data.size +
        (horizon - first.latestBlockHeader.slot.toNat) *
          preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤ 2 ^ 40) :
    last.validators.data.size ≤ 2 ^ 40 ∧ (last.builders gloas).data.size ≤ 2 ^ 40 := by
  obtain ⟨validators, builders⟩ := registries_le_of_chainSteps (gloas := gloas) steps
  -- The epoch of the last state is at most that of the horizon.
  have epoch : (getCurrentEpoch last).toNat ≤ horizon / preset.SLOTS_PER_EPOCH.toNat := by
    rw [getCurrentEpoch_toNat]
    exact Nat.div_le_div_right inHorizon
  have fewer := Nat.mul_le_mul_right preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
    (Nat.sub_le_sub_right epoch (getCurrentEpoch first).toNat)
  have fewerBuilders := Nat.mul_le_mul_right preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat
    (Nat.sub_le_sub_right inHorizon first.latestBlockHeader.slot.toNat)
  exact ⟨by omega, by omega⟩

end EthLib.Consensus
