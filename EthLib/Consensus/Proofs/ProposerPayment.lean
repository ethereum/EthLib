module

public import EthLib.Consensus.Proofs.PaymentWeight
public import EthLib.Consensus.Proofs.Transition.PaymentReleaseRun
import EthLib.Consensus.Proofs.Preset
import EthLib.Consensus.Proofs.Transition.EffectiveKept

/-!
# Proofs: the payment of a proposer whose block gets the quorum of same-slot votes

From Gloas, the builder of a block owes the proposer the value of its bid.

When the payload is not delivered, the epoch transition releases the payment on a quorum of votes.

[EIP-7732] states this property as proposer unconditional payment.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- At the end of an epoch, a slot of the previous epoch releases its payment iff it has the quorum.

The quorum is the one that the state before the slot step reads. -/
theorem advanceSlot_paymentRelease_iff {fork : Fork} {state after : BeaconState preset fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The preset has a payment quorum of at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- The parent payment is fresh, as the builder debt invariant gives.
    (fresh : ParentPaymentFresh state gloas)
    -- A payment with a positive weight has a positive amount, as on a chain from Gloas.
    (paid : WeightedPaymentsFunded state gloas)
    -- The window's first half is empty in the genesis epoch, as on a chain from Gloas.
    (genesis : GenesisFirstHalfEmpty state gloas)
    -- The slot step takes `state` to `after`.
    (computed : advanceSlot config checks state = .ok after)
    -- That step ends an epoch.
    (ends : after.slot % preset.SLOTS_PER_EPOCH = 0)
    -- The epoch that it ends is the one after the epoch of the slot.
    {slot : Slot} (following : (computeEpochAtSlot preset slot).toNat + 1 =
      (getCurrentEpoch state).toNat) :
    -- The state before the step reads a quorum, and the step releases the payments of a list.
    ∃ quorum released, getBuilderPaymentQuorumThreshold state = .ok quorum ∧
      PaymentRelease state after gloas released ∧
      -- The list holds the slot iff the weight of its payment before the step reaches the quorum.
      (slot ∈ released ↔
        quorum.toNat ≤ (⟨fork, state⟩ : ForkedBeaconState preset).slotPaymentWeight slot) := by
  obtain ⟨released, release, -, -, pays⟩ := advanceSlot_release positive fresh paid genesis computed
  -- The slot step reads the quorum on the states before the payments step.
  obtain ⟨_, cached, -, cachedOk, -, ⟨inside, rfl⟩ | ⟨-, pending, _, pendingOk, -, paidOk, -⟩⟩ :=
    advanceSlot_builderSplit (gloas := gloas) computed
  · exact absurd ends inside
  obtain ⟨quorum, quorumOk, -⟩ := processBuilderPendingPayments_spec paidOk
  -- Neither the slot step nor a stage before the payments changes the quorum, so `state` reads it.
  have same := getBuilderPaymentQuorumThreshold_processSlot_epochBeforePayments cachedOk pendingOk
  -- The slot is of the previous epoch, so its payment is in the first half of the window.
  have previous : computeEpochAtSlot preset slot = getPreviousEpoch state := by
    apply UInt64.toNat_inj.mp
    rw [getPreviousEpoch_toNat]
    omega
  have distinct : getPreviousEpoch state ≠ getCurrentEpoch state := fun same => by
    have := congrArg UInt64.toNat same
    rw [getPreviousEpoch_toNat] at this
    omega
  have located : slotPaymentPosition state slot = some (slot % preset.SLOTS_PER_EPOCH) := by
    unfold slotPaymentPosition
    simp [previous, distinct]
  have below : (slot % preset.SLOTS_PER_EPOCH).toNat < preset.SLOTS_PER_EPOCH.toNat := by
    rw [UInt64.toNat_mod]
    exact Nat.mod_lt _ preset.slotsPerEpoch_toNat_pos
  have weight : (⟨fork, state⟩ : ForkedBeaconState preset).slotPaymentWeight slot =
      (paymentAt state gloas (slot % preset.SLOTS_PER_EPOCH).toNat).weight.toNat := by
    simp only [ForkedBeaconState.slotPaymentWeight, gloas, ↓reduceDIte, located]
  refine ⟨quorum, released, same.symm.trans quorumOk, release, (pays ends slot).trans ?_⟩
  rw [weight, ← UInt64.le_iff_toNat_le]
  -- The successful steps fix the states and the quorum that the release test reads.
  constructor
  · rintro ⟨_, _, _, _, cached', pending', quorum', located', -, enough⟩
    cases cached'.symm.trans cachedOk
    cases pending'.symm.trans pendingOk
    cases quorum'.symm.trans quorumOk
    cases located'.symm.trans located
    exact enough
  · exact fun enough => ⟨cached, pending, quorum, _, cachedOk, pendingOk, quorumOk, located, below,
      enough⟩

/-- From Gloas, a payment that its new same-slot voters bring to the quorum is released.

The release comes at the end of the epoch after the slot, and queues a withdrawal to the proposer.

A slashing of the proposer cancels the payment, so the amount premise excludes it.

The run starts after the slot, and the payment keeps a positive amount until that end. -/
theorem Run.slotPaymentReleased_of_quorum
    -- The preset has a payment quorum of at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {x : ForkedBeaconState preset} {fork : Fork} {middle next : BeaconState preset fork}
    -- A run goes from `x` to `middle`, and `slot` is the slot of the payment.
    (run : Run config checks x ⟨fork, middle⟩) (slot : Slot)
    -- The fork of `x` is Gloas or later.
    (gloasStart : .glamsterdam ≤ x.fork)
    -- The fork of `middle` is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The run starts after the slot, so no block of the run writes the bid of the slot.
    (started : slot < x.state.slot)
    -- The payment still has an amount at `middle`: no payload paid it and no slashing cancelled it.
    (funded : 0 < (⟨fork, middle⟩ : ForkedBeaconState preset).slotPaymentAmount slot)
    -- Take some voters, and a balance for each of them.
    (voters : Finset ValidatorIndex) (balance : ValidatorIndex → Nat)
    -- At `x`, each voter is in the registry with no flag in the epoch of the slot.
    (unflagged : ∀ i ∈ voters, x.slotEpochFlags slot i = some 0)
    -- At `middle`, each voter has a flag in the epoch of the slot.
    (flagged : ∀ i ∈ voters, ∃ flags,
      (⟨fork, middle⟩ : ForkedBeaconState preset).slotEpochFlags slot i = some flags ∧ flags ≠ 0)
    -- Each vote of a voter in a block of the run, for a slot of that epoch, is for that slot.
    (sameSlot : ∀ i ∈ voters, ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      ∀ data, (i, data) ∈ step.votes →
        computeEpochAtSlot preset data.slot = computeEpochAtSlot preset slot →
        -- It is at the slot, and for the block of the slot, read before the block.
        data.slot = slot ∧ isAttestationSameSlot u.state data = .ok true)
    -- Before each step of the run, each voter has an effective balance at least its balance.
    (balanceLe : ∀ i ∈ voters, ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      ∀ validator, u.state.validators.data[i.toNat]? = some validator →
        balance i ≤ validator.effectiveBalance.toNat)
    -- The facts on the payments hold at `middle`, as on every chain from Gloas.
    (holds : PaymentFacts middle gloas)
    -- The slot step takes `middle` to `next`.
    (computed : advanceSlot config checks middle = .ok next)
    -- That step ends an epoch.
    (ends : next.slot % preset.SLOTS_PER_EPOCH = 0)
    -- The epoch that it ends is the one after the epoch of the slot.
    (following : (computeEpochAtSlot preset slot).toNat + 1 = (getCurrentEpoch middle).toNat)
    -- The quorum read on `middle` is at most the weight at `x` plus the stake of the voters.
    (reaches : ∀ quorum, getBuilderPaymentQuorumThreshold middle = .ok quorum →
      quorum.toNat ≤ x.slotPaymentWeight slot + Models.stake balance voters) :
    -- The slot step releases the payments of a list that holds the slot.
    ∃ released, PaymentRelease middle next gloas released ∧ slot ∈ released := by
  obtain ⟨quorum, released, quorumOk, release, pays⟩ := advanceSlot_paymentRelease_iff gloas
    positive holds.covered.parentFresh holds.funded holds.genesis computed ends following
  -- The new voters bring the weight of the payment up to the quorum.
  have bound := run.slotPaymentWeight_ge slot apart gloasStart started funded voters balance
    unflagged flagged sameSlot balanceLe
  have enough := reaches quorum quorumOk
  exact ⟨released, release, pays.mpr (by omega)⟩

end EthLib.Consensus
