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

/-- From Gloas, one step of a chain grows the registries by bounded amounts, across forks. -/
private theorem ChainStep.registries_le {forked after : ForkedBeaconState preset}
    -- One step of a chain goes from `forked` to `after`.
    (step : ChainStep config checks forked after)
    -- The fork of `forked` is Gloas or later.
    (early : .glamsterdam ≤ forked.fork)
    -- The fork of `after` is Gloas or later.
    (late : .glamsterdam ≤ after.fork) :
    -- The current epoch does not fall.
    (getCurrentEpoch forked.state).toNat ≤ (getCurrentEpoch after.state).toNat ∧
      -- The registry grows by at most the pending deposits of one epoch for each epoch passed.
      after.state.validators.data.size + (getCurrentEpoch forked.state).toNat *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤
        forked.state.validators.data.size + (getCurrentEpoch after.state).toNat *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
      -- The slot does not fall.
      forked.state.slot.toNat ≤ after.state.slot.toNat ∧
      -- The step keeps the slot of the latest block header.
      ((after.state.latestBlockHeader.slot = forked.state.latestBlockHeader.slot ∧
          -- The step also keeps the number of builders.
          (after.state.builders late).data.size = (forked.state.builders early).data.size) ∨
        -- Or the latest block header of `forked` is at an earlier slot than its state.
        (forked.state.latestBlockHeader.slot.toNat < forked.state.slot.toNat ∧
          -- The latest block header of `after` is at its slot.
          after.state.latestBlockHeader.slot = after.state.slot ∧
          -- The slot stays.
          after.state.slot = forked.state.slot ∧
          -- The builders grow by at most the builder deposit requests of one payload.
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

/-- From Gloas, along a chain across forks, the registries grow by bounded amounts. -/
theorem registries_le_of_chainSteps {first last : ForkedBeaconState preset}
    -- Steps of a chain lead from `first` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    -- The fork of `first` is Gloas or later.
    (early : .glamsterdam ≤ first.fork) :
    -- The validators grow by at most the pending deposits of one epoch per epoch.
    last.state.validators.data.size ≤ first.state.validators.data.size +
        ((getCurrentEpoch last.state).toNat - (getCurrentEpoch first.state).toNat) *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
      -- From Gloas, the builders grow by at most the requests of one payload per slot.
      ∀ late : .glamsterdam ≤ last.fork,
        (last.state.builders late).data.size ≤ (first.state.builders early).data.size +
          -- The slots run from just after the latest block of `first` to the slot of `last`.
          (last.state.slot.toNat - first.state.latestBlockHeader.slot.toNat) *
            preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat := by
  -- Each state of the chain is from Gloas on.
  have since : ∀ {x : ForkedBeaconState preset},
      Relation.ReflTransGen (ChainStep config checks) first x → .glamsterdam ≤ x.fork :=
    fun reach => Nat.le_trans early (fork_le_of_chainSteps reach)
  -- The validators grow only at epoch ends, with no charge per block.
  have validators := le_of_chainSteps_of_headerCharge steps (·.state.validators.data.size)
    (fun x => (getCurrentEpoch x.state).toNat * preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat) 0
    fun reach step => Nat.le_add_right_of_le
      (ChainStep.registries_le step (since reach) (since (.tail reach step))).2.1
  -- The builders grow by at most one payload's builder deposit requests for each block.
  have builders := le_of_chainSteps_of_headerCharge steps
    (fun x => if gloas : .glamsterdam ≤ x.fork then (x.state.builders gloas).data.size else 0)
    (fun _ => 0) preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat fun {x y} reach step => by
      have before := since reach
      have after := since (.tail reach step)
      obtain ⟨-, -, -, ⟨header, size⟩ | ⟨newer, header, slot, size⟩⟩ :=
        ChainStep.registries_le step before after
      · simp only [before, after, ↓reduceDIte, header, Nat.sub_self, Nat.zero_mul, size]
        omega
      · have charge := Nat.mul_le_mul_right preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat
          (show 1 ≤ y.state.latestBlockHeader.slot.toNat - x.state.latestBlockHeader.slot.toNat by
            rw [header, slot]
            omega)
        simp only [before, after, ↓reduceDIte, Nat.one_mul] at charge ⊢
        omega
  have epochs := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps steps)
  have fewer := Nat.mul_le_mul_right preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat epochs
  refine ⟨by rw [Nat.sub_mul]; omega, fun late => ?_⟩
  simp only [early, late, ↓reduceDIte] at builders
  omega

/-- From Gloas, room at the first state of a chain keeps both registries small, across forks. -/
theorem registriesFit_of_chainSteps {first last : ForkedBeaconState preset}
    -- Steps of a chain lead from the first state to the last one.
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    -- The fork of the first state is Gloas or later.
    (early : .glamsterdam ≤ first.fork)
    -- The chain ends by a horizon slot: the slot of the last state is at most `horizon`.
    {horizon : ℕ} (inHorizon : last.state.slot.toNat ≤ horizon)
    -- The validators fit with one epoch's pending deposits per epoch up to that of the horizon.
    (validatorRoom : first.state.validators.data.size +
        (horizon / preset.SLOTS_PER_EPOCH.toNat - (getCurrentEpoch first.state).toNat) *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤ 2 ^ 40)
    -- The builders fit with one payload's builder deposit requests for each slot up to the horizon.
    (builderRoom : (first.state.builders early).data.size +
        -- Those slots are the ones after the latest block of the first state.
        (horizon - first.state.latestBlockHeader.slot.toNat) *
          preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤ 2 ^ 40) :
    -- The registry of validators holds at most `2^40` entries at the last state.
    last.state.validators.data.size ≤ 2 ^ 40 ∧
      -- From Gloas, so does the registry of builders; the payment theorems of a chain take both.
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

/-- A chain from the upgrade to Gloas needs no bound on the builders of its first state. -/
theorem registriesFit_of_upgradeToGloas {pre : BeaconState preset .fusaka}
    {upgraded : BeaconState preset .glamsterdam}
    -- The upgrade from Fulu to Gloas succeeds with the state `upgraded`.
    (computed : upgradeToGloas config checks pre = .ok upgraded)
    {last : ForkedBeaconState preset}
    -- Steps of a chain lead from the upgraded state to the last one.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨.glamsterdam, upgraded⟩ last)
    -- The chain ends by a horizon slot: the slot of the last state is at most `horizon`.
    {horizon : ℕ} (inHorizon : last.state.slot.toNat ≤ horizon)
    -- The room of the validators stays a premise, since the Fulu registry may be near its limit.
    (validatorRoom : upgraded.validators.data.size +
        -- The validators fit with one epoch's pending deposits per epoch up to that of the horizon.
        (horizon / preset.SLOTS_PER_EPOCH.toNat - (getCurrentEpoch upgraded).toNat) *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤ 2 ^ 40)
    -- The upgrade makes builders only from the Fulu queue of pending deposits, at most its limit.
    (builderRoom : preset.PENDING_DEPOSITS_LIMIT.toNat +
        -- The upgrade copies the Fulu latest block header, after whose slot the count starts.
        (horizon - upgraded.latestBlockHeader.slot.toNat) *
          -- A full queue fits with one payload's builder deposit requests per slot to the horizon.
          preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat ≤ 2 ^ 40) :
    -- The registry of validators holds at most `2^40` entries at the last state.
    last.state.validators.data.size ≤ 2 ^ 40 ∧
      -- From Gloas, so does the registry of builders.
      ∀ late : .glamsterdam ≤ last.fork, (last.state.builders late).data.size ≤ 2 ^ 40 := by
  refine registriesFit_of_chainSteps steps (Nat.le_refl _) inHorizon validatorRoom ?_
  -- The upgrade makes at most as many builders as the Fulu queue holds deposits.
  have made := Nat.le_trans (Nat.le_add_right _ _) (upgradeToGloas_builders_le computed)
  have queued := Nat.le_trans made ((pre.pendingDeposits (by decide)).size_le (by decide))
  exact Nat.le_trans (Nat.add_le_add_right queued _) builderRoom

end EthLib.Consensus
