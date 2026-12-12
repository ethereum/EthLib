module

public import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.BlockRoots
import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
import EthLib.Consensus.Proofs.Transition.BuilderDebtSlots
import EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.PaymentFactsRun
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.Slot
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.Totality.EpochBounds
import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadBlock
import EthLib.Consensus.Proofs.Transition.Upgrade

/-!
# Proofs: room in the registries along a chain from Gloas

From Gloas the registries of validators and of builders have no limit in their types.

Along a chain from Gloas, also one across the upgrade to Heze, each grows by a bounded amount.

The validators grow only at the end of an epoch, by at most one epoch's pending deposits.

The builders grow only in a block, by at most one payload's builder deposit requests.

Given room at the first state up to a horizon slot, both registries end with at most `2^40` entries.

The payment theorems of a chain take those two bounds.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- From Gloas, one step of a chain grows the registries by bounded amounts, across forks.

A slot keeps the header's slot and the number of builders, and adds validators only at epoch ends.

A block adds no validator, and puts the latest block header at the slot of the state.

It adds at most one payload's builder deposit requests of builders. -/
private theorem ChainStep.registries_le {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) (early : .glamsterdam ≤ forked.fork)
    (late : .glamsterdam ≤ after.fork) :
    (getCurrentEpoch forked.state).toNat ≤ (getCurrentEpoch after.state).toNat ∧
      after.state.validators.data.size + (getCurrentEpoch forked.state).toNat *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤
        forked.state.validators.data.size + (getCurrentEpoch after.state).toNat *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
      forked.state.slot.toNat ≤ after.state.slot.toNat ∧
      ((after.state.latestBlockHeader.slot = forked.state.latestBlockHeader.slot ∧
          (after.state.builders late).data.size = (forked.state.builders early).data.size) ∨
        (forked.state.latestBlockHeader.slot.toNat < forked.state.slot.toNat ∧
          after.state.latestBlockHeader.slot = after.state.slot ∧
          after.state.slot = forked.state.slot ∧
          (after.state.builders late).data.size ≤ (forked.state.builders early).data.size +
            preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat)) := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    -- The upgrades keep the slot, the validators, the number of builders and the latest header.
    have slot := processUpgrades_slot upgraded
    have validators :=
      DirectSafety.processUpgrades_validators_of_electra (s := ⟨forked.fork, advanced⟩)
        (Nat.le_trans (by decide) early) upgraded
    have header := latestBlockHeader_processUpgrades upgraded
    have builders := processUpgrades_builders_size upgraded early late
    dsimp only at slot validators header builders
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
    rw [sameEpoch, validators, slot, header, builders, advanceSlot_builders early advancedOk]
    exact ⟨epochs, by omega, by omega, .inl ⟨headerSlot, rfl⟩⟩
  | @block _ state _ engine signed validateResult applied =>
    obtain ⟨epochs, grown⟩ :=
      ChainStep.validators_size_le_of_gloas early (.block engine signed validateResult applied)
    obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
    have computed := run.processedOk
    have same := processBlock_slot computed
    obtain ⟨atSlot, newer, -⟩ := processBlock_parentRoot computed
    obtain ⟨_, -, header⟩ := latestBlockHeader_processBlock computed
    have headerSlot : run.result.latestBlockHeader.slot = run.result.slot := by
      rw [header, same, atSlot]
    have fewer := Nat.mul_le_mul_right preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat epochs
    rw [Nat.sub_mul] at grown
    dsimp only
    refine ⟨epochs, by omega, by rw [same], .inr ⟨?_, headerSlot, same,
      processBlock_builders_le early computed⟩⟩
    rw [← atSlot]
    exact UInt64.lt_iff_toNat_lt.mp newer

/-- From Gloas, along a chain across forks, the registries grow by bounded amounts.

The validators grow by at most one epoch's pending deposits for each epoch of the chain.

The builders grow by at most one payload's builder deposit requests for each slot.

Those slots run from just after the latest block of the first state to the slot of the last state.

Each block is at a later slot than the one before, so a slot holds at most one block. -/
theorem registries_le_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (early : .glamsterdam ≤ first.fork) :
    last.state.validators.data.size ≤ first.state.validators.data.size +
        ((getCurrentEpoch last.state).toNat - (getCurrentEpoch first.state).toNat) *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
      ∀ late : .glamsterdam ≤ last.fork,
        (last.state.builders late).data.size ≤ (first.state.builders early).data.size +
          (last.state.slot.toNat - first.state.latestBlockHeader.slot.toNat) *
            preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat := by
  -- Along the chain, the header's slot stays that of the first state, or is at most the state's.
  --
  -- Each block raises the slot of the header by at least one.
  have holds : ∀ {forked : ForkedBeaconState preset},
      Relation.ReflTransGen (ChainStep config checks) first forked →
        (getCurrentEpoch first.state).toNat ≤ (getCurrentEpoch forked.state).toNat ∧
        forked.state.validators.data.size + (getCurrentEpoch first.state).toNat *
            preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤
          first.state.validators.data.size + (getCurrentEpoch forked.state).toNat *
            preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
        first.state.latestBlockHeader.slot.toNat ≤ forked.state.latestBlockHeader.slot.toNat ∧
        (forked.state.latestBlockHeader.slot = first.state.latestBlockHeader.slot ∨
          forked.state.latestBlockHeader.slot.toNat ≤ forked.state.slot.toNat) ∧
        ∀ since : .glamsterdam ≤ forked.fork,
          (forked.state.builders since).data.size + first.state.latestBlockHeader.slot.toNat *
              preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤
            (first.state.builders early).data.size +
              forked.state.latestBlockHeader.slot.toNat *
                preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat := by
    intro forked reach
    induction reach with
    | refl =>
      exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, .inl rfl, fun _ => Nat.le_refl _⟩
    | @tail middle after reach step more =>
      have since : .glamsterdam ≤ middle.fork := Nat.le_trans early (fork_le_of_chainSteps reach)
      obtain ⟨epochs, validators, headerUp, kept, builders⟩ := more
      have builders := builders since
      have late : .glamsterdam ≤ after.fork := Nat.le_trans since step.fork_le
      obtain ⟨epochsStep, validatorsStep, slotUp, slotCase | blockCase⟩ :=
        ChainStep.registries_le step since late
      · obtain ⟨header, size⟩ := slotCase
        refine ⟨Nat.le_trans epochs epochsStep, by omega, by rw [header]; exact headerUp,
          ?_, fun _ => by rw [header, size]; exact builders⟩
        rcases kept with first | below
        · exact .inl (header.trans first)
        · exact .inr (by rw [header]; omega)
      · obtain ⟨newer, header, slot, size⟩ := blockCase
        rw [header, slot]
        have more : (middle.state.latestBlockHeader.slot.toNat + 1) *
            preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤
            middle.state.slot.toNat * preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat :=
          Nat.mul_le_mul_right _ newer
        rw [Nat.add_mul, Nat.one_mul] at more
        exact ⟨Nat.le_trans epochs epochsStep, by omega, by omega, .inr (Nat.le_refl _),
          fun _ => by omega⟩
  obtain ⟨epochs, validators, headerUp, kept, builders⟩ := holds steps
  refine ⟨?_, fun late => ?_⟩
  · rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat epochs
    omega
  · have builders := builders late
    rcases kept with same | below
    · rw [same] at builders
      omega
    · have later := Nat.mul_le_mul_right preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat below
      have before := Nat.mul_le_mul_right preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat
        headerUp
      rw [Nat.sub_mul]
      omega

/-- From Gloas, room at the first state of a chain keeps both registries small, across forks.

The chain ends by a horizon slot.

The room counts one epoch's pending deposits for each epoch up to the horizon.

It counts one payload's builder deposit requests for each slot after the first state's latest block.

Both registries then hold at most `2^40` entries at the last state.

The payment theorems of a chain take those two bounds. -/
theorem registriesFit_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (early : .glamsterdam ≤ first.fork) {horizon : ℕ}
    (inHorizon : last.state.slot.toNat ≤ horizon)
    -- The validators fit with the pending deposits of each epoch up to that of the horizon.
    (validatorRoom : first.state.validators.data.size +
        (horizon / preset.SLOTS_PER_EPOCH.toNat - (getCurrentEpoch first.state).toNat) *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤ 2 ^ 40)
    -- The builders fit with the builder deposit requests of a block at each slot up to it.
    (builderRoom : (first.state.builders early).data.size +
        (horizon - first.state.latestBlockHeader.slot.toNat) *
          preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤ 2 ^ 40) :
    last.state.validators.data.size ≤ 2 ^ 40 ∧
      ∀ late : .glamsterdam ≤ last.fork, (last.state.builders late).data.size ≤ 2 ^ 40 := by
  obtain ⟨validators, builders⟩ := registries_le_of_chainSteps steps early
  -- The epoch of the last state is at most that of the horizon.
  have epoch : (getCurrentEpoch last.state).toNat ≤ horizon / preset.SLOTS_PER_EPOCH.toNat := by
    rw [getCurrentEpoch_toNat]
    exact Nat.div_le_div_right inHorizon
  have fewer := Nat.mul_le_mul_right preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
    (Nat.sub_le_sub_right epoch (getCurrentEpoch first.state).toNat)
  have fewerBuilders := Nat.mul_le_mul_right preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat
    (Nat.sub_le_sub_right inHorizon first.state.latestBlockHeader.slot.toNat)
  exact ⟨by omega, fun late => by have := builders late; omega⟩

/-- A chain from the upgrade to Gloas needs no bound on the builders of its first state.

Its builder room reads the preset, the horizon and the slot of its latest block header.

The upgrade copies that header from the Fulu state.

The room of the validators stays a premise: the Fulu registry may already be near its limit. -/
theorem registriesFit_of_upgradeToGloas {pre : BeaconState preset .fusaka}
    {upgraded : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok upgraded) {last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨.glamsterdam, upgraded⟩ last)
    {horizon : ℕ} (inHorizon : last.state.slot.toNat ≤ horizon)
    -- The validators fit with the pending deposits of each epoch up to that of the horizon.
    (validatorRoom : upgraded.validators.data.size +
        (horizon / preset.SLOTS_PER_EPOCH.toNat - (getCurrentEpoch upgraded).toNat) *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤ 2 ^ 40)
    -- The upgrade makes builders only from the Fulu queue of pending deposits.
    --
    -- A full queue fits with the builder deposit requests up to the horizon.
    (builderRoom : preset.PENDING_DEPOSITS_LIMIT.toNat +
        (horizon - upgraded.latestBlockHeader.slot.toNat) *
          preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤ 2 ^ 40) :
    last.state.validators.data.size ≤ 2 ^ 40 ∧
      ∀ late : .glamsterdam ≤ last.fork, (last.state.builders late).data.size ≤ 2 ^ 40 := by
  refine registriesFit_of_chainSteps steps (Nat.le_refl _) inHorizon validatorRoom ?_
  -- The upgrade makes at most as many builders as the Fulu queue holds deposits.
  have made := Nat.le_trans (Nat.le_add_right _ _) (upgradeToGloas_builders_le computed)
  have queued := Nat.le_trans made ((pre.pendingDeposits (by decide)).size_le (by decide))
  exact Nat.le_trans (Nat.add_le_add_right queued _) builderRoom

end EthLib.Consensus
