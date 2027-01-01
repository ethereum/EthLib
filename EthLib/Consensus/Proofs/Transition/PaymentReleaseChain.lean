module

public import EthLib.Consensus.Proofs.Transition.BuilderDebtSlots
public import EthLib.Consensus.Proofs.Transition.PaymentRelease

/-!
# Proofs: the slots that pay the bid of a block

From Gloas the builder of a block pays its proposer through a pending payment.

The step lemmas of the payments give the shape of each step that may pay a bid.

Here the steps of a slot are put together.

[EIP-7732] adds the builders, their bids and their payments.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- The payment of the bid at a slot reaches the quorum that the epoch transition computes.

That transition runs after one slot, and only a slot that ends an epoch runs it.

The quorum is read on the state that the epoch transition reaches before its payments step.

The payment must be one of the previous epoch, in the first half of the window. -/
def ReachesQuorum (config : Config) (checks : SignatureChecks) (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (slot : Slot) : Prop :=
  ∃ cached pending quorum position, processSlot state = .ok cached ∧
    epochBeforePayments config checks cached = .ok pending ∧
    getBuilderPaymentQuorumThreshold pending = .ok quorum ∧
    slotPaymentPosition state slot = some position ∧
    position.toNat < preset.SLOTS_PER_EPOCH.toNat ∧
    quorum ≤ (paymentAt state gloas position.toNat).weight

/-- A slot step queues the withdrawals of open payments in increasing order of slot. -/
theorem advanceSlot_release_ordered
    -- Assume the preset has a payment quorum of at least one gwei, as both presets do.
    (positive : preset.PaymentQuorumPositive)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- Assume the parent payment is fresh, as the builder debt invariant gives.
    (fresh : ParentPaymentFresh state gloas)
    -- Assume a payment with a positive weight has a positive amount, as on a chain from Gloas.
    (paid : WeightedPaymentsFunded state gloas)
    -- Assume the window's first half is empty in the genesis epoch, as on a chain from Gloas.
    (genesis : GenesisFirstHalfEmpty state gloas)
    -- The slot step succeeds with the state `after`.
    (computed : advanceSlot config checks state = .ok after) :
    -- The slot releases the payments of some list `released`, in increasing order of slot.
    ∃ released : List Slot, released.Pairwise (· < ·) ∧
      -- Their withdrawals join the queue in that order.
      PaymentRelease state after gloas released ∧
      -- Each payment it pays is closed after the slot.
      (∀ slot ∈ released, ¬ PaymentOpen after gloas slot) ∧
      -- A slot inside an epoch releases no payment.
      (after.slot % preset.SLOTS_PER_EPOCH ≠ 0 → released = []) ∧
      -- At the last slot of an epoch, the epoch transition runs on the state with the slot cached.
      (after.slot % preset.SLOTS_PER_EPOCH = 0 →
        -- It pays exactly the previous epoch's payments that reach the quorum read before payments.
        ∀ slot, slot ∈ released ↔ ReachesQuorum config checks state gloas slot) := by
  obtain ⟨next, cached, sum, cachedOk, cachedFrame, ⟨inside, rfl⟩ |
    ⟨boundary, pending, settled, pendingOk, before, settledOk, frame⟩⟩ :=
    advanceSlot_builderSplit (gloas := gloas) computed
  · have sameEpoch : next.toNat / preset.SLOTS_PER_EPOCH.toNat =
        state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat :=
      nextSlot_epoch_of_inside sum inside
    have forward : state.slot ≤ next := UInt64.le_iff_toNat_le.mpr (by omega)
    refine ⟨[], .nil, PaymentRelease.of_fields forward (slotPaymentPosition_congr_epoch sameEpoch)
      cachedFrame.headerSlot (congrFun cachedFrame.bid gloas)
      (fun position => congrArg _ (cachedFrame.paymentAt gloas position))
      (congrFun cachedFrame.withdrawals gloas), nofun, fun _ => rfl,
      fun boundary => absurd boundary inside⟩
  -- The last slot of an epoch runs the epoch step of the payments, between steps that keep them.
  · have pendingFrame := cachedFrame.trans before
    obtain ⟨quorum, released, quorumOk, ordered, release, closes, reaches, reached⟩ :=
      processBuilderPendingPayments_release_ordered positive (fresh.of_frame pendingFrame)
        (paid.of_frame pendingFrame) (genesis.of_frame pendingFrame)
        settledOk (by rw [pendingFrame.slot]; exact sum) boundary
    refine ⟨released, ordered, release.of_frames pendingFrame frame, ?_,
      fun outside => absurd (frame.slot ▸ boundary) outside, fun _ slot => ⟨?_, ?_⟩⟩
    · intro slot member opened
      exact closes slot member ((paymentOpen_congr (slotPaymentPosition_congr frame.slot)
        frame.headerSlot (congrFun frame.bid gloas)
        (fun position => congrArg _ (frame.paymentAt gloas position)) slot).mp opened)
    · intro member
      obtain ⟨position, located, below, enough⟩ := reached slot member
      rw [slotPaymentPosition_congr pendingFrame.slot] at located
      rw [pendingFrame.paymentAt gloas] at enough
      exact ⟨cached, pending, quorum, position, cachedOk, pendingOk, quorumOk, located, below,
        enough⟩
    · rintro ⟨cached', pending', quorum', position, cachedOk', pendingOk', quorumOk', located,
        below, enough⟩
      cases cachedOk'.symm.trans cachedOk
      cases pendingOk'.symm.trans pendingOk
      cases quorumOk'.symm.trans quorumOk
      rw [← slotPaymentPosition_congr pendingFrame.slot] at located
      rw [← pendingFrame.paymentAt gloas] at enough
      exact reaches slot position located below enough

/-- With a positive quorum, a slot queues the withdrawals of open payments, each closed after it. -/
theorem advanceSlot_release
    -- Assume the preset has a payment quorum of at least one gwei, as both presets do.
    (positive : preset.PaymentQuorumPositive)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- Assume the parent payment is fresh, as the builder debt invariant gives.
    (fresh : ParentPaymentFresh state gloas)
    -- Assume a payment with a positive weight has a positive amount, as on a chain from Gloas.
    (paid : WeightedPaymentsFunded state gloas)
    -- Assume the window's first half is empty in the genesis epoch, as on a chain from Gloas.
    (genesis : GenesisFirstHalfEmpty state gloas)
    -- The slot step succeeds with the state `after`.
    (computed : advanceSlot config checks state = .ok after) :
    -- The slot releases the payments of some list `released`, with no slot twice.
    ∃ released : List Slot, PaymentRelease state after gloas released ∧
      -- Each payment it pays is closed after the slot.
      (∀ slot ∈ released, ¬ PaymentOpen after gloas slot) ∧
      -- A slot inside an epoch releases no payment.
      (after.slot % preset.SLOTS_PER_EPOCH ≠ 0 → released = []) ∧
      -- At the last slot of an epoch, the epoch transition runs on the state with the slot cached.
      (after.slot % preset.SLOTS_PER_EPOCH = 0 →
        -- It pays exactly the previous epoch's payments that reach the quorum read before payments.
        ∀ slot, slot ∈ released ↔ ReachesQuorum config checks state gloas slot) := by
  obtain ⟨released, _, rest⟩ := advanceSlot_release_ordered positive fresh paid genesis computed
  exact ⟨released, rest⟩

end EthLib.Consensus
