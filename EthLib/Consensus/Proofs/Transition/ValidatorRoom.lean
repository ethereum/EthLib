module

public import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.Totality.EpochBounds
import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadBlock

/-!
# Proofs: the growth of the number of validators along a chain, at every fork

A slot that starts an epoch adds at most one epoch's pending deposits of validators.

A block adds at most `MAX_DEPOSITS` validators, and from Gloas none.

The upgrades keep the number of validators, and a slot holds at most one block.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- One step of a chain grows the number of validators by bounded amounts, at every fork. -/
private theorem ChainStep.validators_le
    -- The states before and after the step.
    {forked after : ForkedBeaconState preset}
    -- One step of a chain takes `forked` to `after`.
    (step : ChainStep config checks forked after) :
    -- The size after, plus the epoch before times `MAX_PENDING_DEPOSITS_PER_EPOCH`, is bounded.
    after.state.validators.data.size + (getCurrentEpoch forked.state).toNat *
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤
      -- The bound is the size before, plus the epoch after times that same amount.
      forked.state.validators.data.size + (getCurrentEpoch after.state).toNat *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat +
        -- It adds `MAX_DEPOSITS` for each slot that the header of the latest block moves.
        (after.state.latestBlockHeader.slot.toNat -
          forked.state.latestBlockHeader.slot.toNat) * preset.MAX_DEPOSITS.toNat := by
  -- A slot adds validators only at an epoch end, and keeps the header's slot.
  --
  -- A block adds at most `MAX_DEPOSITS`, and raises the header's slot by at least one.
  have epochs := UInt64.le_iff_toNat_le.mp step.currentEpoch_le
  have fewer := Nat.mul_le_mul_right preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat epochs
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    -- The upgrades keep the slot and the number of validators.
    have slot := processUpgrades_slot upgraded
    have validators := processUpgrades_validators_size upgraded
    dsimp only at slot validators epochs fewer ⊢
    have grown := advanceSlot_validators_size_le advancedOk
    have sameEpoch : getCurrentEpoch after.state = getCurrentEpoch advanced :=
      congrArg (computeEpochAtSlot preset) slot
    rw [Nat.sub_mul] at grown
    rw [sameEpoch] at fewer ⊢
    omega
  | @block _ state _ engine signed validateResult applied =>
    obtain ⟨newer, header⟩ := applySignedBlock_latestBlockHeader_slot applied
    obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
    have grown : run.result.validators.data.size ≤
        state.validators.data.size + blockDepositCount signed.message.body :=
      processBlock_validators_size_le run.processedOk
    have deposits := blockDepositCount_le signed.message.body
    -- The header's slot rises by at least one, so the step may charge one block.
    have rises := UInt64.lt_iff_toNat_lt.mp newer
    have charge := Nat.mul_le_mul_right preset.MAX_DEPOSITS.toNat
      (show 1 ≤ run.result.latestBlockHeader.slot.toNat - state.latestBlockHeader.slot.toNat by
        rw [header]
        omega)
    dsimp only at epochs fewer ⊢
    omega

/-- Along a chain, the number of validators grows by bounded amounts, at every fork.

It grows by at most one epoch's pending deposits for each epoch boundary that the chain crosses.

It also grows by at most `MAX_DEPOSITS` for each slot after the latest block of the first state. -/
theorem validators_le_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last) :
    last.state.validators.data.size ≤ first.state.validators.data.size +
      ((getCurrentEpoch last.state).toNat - (getCurrentEpoch first.state).toNat) *
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat +
      (last.state.slot.toNat - first.state.latestBlockHeader.slot.toNat) *
        preset.MAX_DEPOSITS.toNat := by
  have grown := le_of_chainSteps_of_headerCharge steps (·.state.validators.data.size)
    (fun x => (getCurrentEpoch x.state).toNat * preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    preset.MAX_DEPOSITS.toNat fun _ step => step.validators_le
  have epochs := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps steps)
  have fewer := Nat.mul_le_mul_right preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat epochs
  rw [Nat.sub_mul]
  omega

end EthLib.Consensus
