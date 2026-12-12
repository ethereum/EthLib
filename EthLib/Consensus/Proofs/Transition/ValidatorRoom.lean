module

public import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.BlockRoots
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.Slot
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.Totality.EpochBounds
import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadBlock

/-!
# Proofs: the growth of the registry along a chain, at every fork

A slot adds at most one epoch's pending deposits of validators for each epoch it starts.

A block adds at most `MAX_DEPOSITS` validators, and from Gloas none.

The upgrades keep the registry, and a slot holds at most one block.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The upgrades due at a slot keep the number of validators. -/
theorem processUpgrades_validators_size {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) :
    after.state.validators.data.size = forked.state.validators.data.size :=
  processUpgrades_induction
    (property := fun upgraded =>
      upgraded.state.validators.data.size = forked.state.validators.data.size)
    (fun same stepOk => (upgradeNext_validators_size_eq stepOk).trans same) rfl computed

/-- One step of a chain grows the registry by bounded amounts, at every fork.

A slot keeps the header's slot, and adds validators only at an epoch end.

A block puts the latest block header at the slot of the state, and adds at most `MAX_DEPOSITS`. -/
private theorem ChainStep.validators_le {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) :
    (getCurrentEpoch forked.state).toNat ≤ (getCurrentEpoch after.state).toNat ∧
      forked.state.slot.toNat ≤ after.state.slot.toNat ∧
      ((after.state.latestBlockHeader.slot = forked.state.latestBlockHeader.slot ∧
          after.state.validators.data.size + (getCurrentEpoch forked.state).toNat *
              preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤
            forked.state.validators.data.size + (getCurrentEpoch after.state).toNat *
              preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat) ∨
        (forked.state.latestBlockHeader.slot.toNat < forked.state.slot.toNat ∧
          after.state.latestBlockHeader.slot = after.state.slot ∧
          after.state.slot = forked.state.slot ∧
          after.state.validators.data.size + (getCurrentEpoch forked.state).toNat *
              preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤
            forked.state.validators.data.size + (getCurrentEpoch after.state).toNat *
              preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat + preset.MAX_DEPOSITS.toNat)) := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    -- The upgrades keep the slot, the registry and the latest block header.
    have slot := processUpgrades_slot upgraded
    have validators := processUpgrades_validators_size upgraded
    have header := latestBlockHeader_processUpgrades upgraded
    dsimp only at slot validators header
    have grown := advanceSlot_validators_size_le advancedOk
    have moved := advanceSlot_slot advancedOk
    obtain ⟨_, -, advancedHeader⟩ := advanceSlot_latestBlockHeader advancedOk
    have headerSlot : advanced.latestBlockHeader.slot = forked.state.latestBlockHeader.slot := by
      rw [advancedHeader]
      split <;> rfl
    have sameEpoch : getCurrentEpoch after.state = getCurrentEpoch advanced :=
      congrArg (computeEpochAtSlot preset) slot
    have epochs : (getCurrentEpoch forked.state).toNat ≤ (getCurrentEpoch advanced).toNat :=
      sameEpoch ▸ UInt64.le_iff_toNat_le.mp (ChainStep.currentEpoch_le (.slot computed))
    have fewer := Nat.mul_le_mul_right preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat epochs
    rw [Nat.sub_mul] at grown
    rw [sameEpoch, validators, slot, header]
    exact ⟨epochs, by omega, .inl ⟨headerSlot, by omega⟩⟩
  | @block _ state _ engine signed validateResult applied =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
    have computed := run.processedOk
    have same := processBlock_slot computed
    have grown : run.result.validators.data.size ≤
        state.validators.data.size + blockDepositCount signed.message.body :=
      processBlock_validators_size_le computed
    have deposits := blockDepositCount_le signed.message.body
    obtain ⟨atSlot, newer, -⟩ := processBlock_parentRoot computed
    obtain ⟨_, -, header⟩ := latestBlockHeader_processBlock computed
    have headerSlot : run.result.latestBlockHeader.slot = run.result.slot := by
      rw [header, same, atSlot]
    have sameEpoch : getCurrentEpoch run.result = getCurrentEpoch state :=
      congrArg (computeEpochAtSlot preset) same
    dsimp only
    rw [sameEpoch]
    refine ⟨Nat.le_refl _, by rw [same], .inr ⟨?_, headerSlot, same, by omega⟩⟩
    rw [← atSlot]
    exact UInt64.lt_iff_toNat_lt.mp newer

/-- Along a chain, the registry grows by bounded amounts, at every fork and across upgrades.

The validators grow by at most one epoch's pending deposits for each epoch of the chain.

They also grow by at most `MAX_DEPOSITS` for each slot after the latest block of the first state.

Each block is at a later slot than the one before, so a slot holds at most one block. -/
theorem validators_le_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last) :
    last.state.validators.data.size ≤ first.state.validators.data.size +
      ((getCurrentEpoch last.state).toNat - (getCurrentEpoch first.state).toNat) *
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat +
      (last.state.slot.toNat - first.state.latestBlockHeader.slot.toNat) *
        preset.MAX_DEPOSITS.toNat := by
  -- Along the chain, the header's slot stays that of the first state, or is at most the state's.
  --
  -- Each block raises the slot of the header by at least one.
  have holds : ∀ {forked : ForkedBeaconState preset},
      Relation.ReflTransGen (ChainStep config checks) first forked →
        (getCurrentEpoch first.state).toNat ≤ (getCurrentEpoch forked.state).toNat ∧
        first.state.latestBlockHeader.slot.toNat ≤ forked.state.latestBlockHeader.slot.toNat ∧
        (forked.state.latestBlockHeader.slot = first.state.latestBlockHeader.slot ∨
          forked.state.latestBlockHeader.slot.toNat ≤ forked.state.slot.toNat) ∧
        forked.state.validators.data.size + (getCurrentEpoch first.state).toNat *
            preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat +
          first.state.latestBlockHeader.slot.toNat * preset.MAX_DEPOSITS.toNat ≤
        first.state.validators.data.size + (getCurrentEpoch forked.state).toNat *
            preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat +
          forked.state.latestBlockHeader.slot.toNat * preset.MAX_DEPOSITS.toNat := by
    intro forked reach
    induction reach with
    | refl => exact ⟨Nat.le_refl _, Nat.le_refl _, .inl rfl, Nat.le_refl _⟩
    | @tail middle after reach step more =>
      obtain ⟨epochs, headerUp, kept, validators⟩ := more
      obtain ⟨epochsStep, slotUp, slotCase | blockCase⟩ := ChainStep.validators_le step
      · obtain ⟨header, grown⟩ := slotCase
        refine ⟨Nat.le_trans epochs epochsStep, by rw [header]; exact headerUp, ?_,
          by rw [header]; omega⟩
        rcases kept with first | below
        · exact .inl (header.trans first)
        · exact .inr (by rw [header]; omega)
      · obtain ⟨newer, header, slot, grown⟩ := blockCase
        rw [header, slot]
        have more : (middle.state.latestBlockHeader.slot.toNat + 1) *
            preset.MAX_DEPOSITS.toNat ≤ middle.state.slot.toNat * preset.MAX_DEPOSITS.toNat :=
          Nat.mul_le_mul_right _ newer
        rw [Nat.add_mul, Nat.one_mul] at more
        exact ⟨Nat.le_trans epochs epochsStep, by omega, .inr (Nat.le_refl _), by omega⟩
  obtain ⟨epochs, headerUp, kept, validators⟩ := holds steps
  have fewer := Nat.mul_le_mul_right preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat epochs
  rw [Nat.sub_mul]
  rcases kept with same | below
  · rw [same] at validators
    omega
  · have later := Nat.mul_le_mul_right preset.MAX_DEPOSITS.toNat below
    have before := Nat.mul_le_mul_right preset.MAX_DEPOSITS.toNat headerUp
    rw [Nat.sub_mul]
    omega

end EthLib.Consensus
