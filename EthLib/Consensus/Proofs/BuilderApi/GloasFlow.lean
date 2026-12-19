module

public import EthLib.Consensus.Proofs.BuilderApi.GloasBid
public import EthLib.Consensus.Proofs.Transition.Payload

/-!
# Proofs: an accepted Gloas bid records its payment to the expected fee recipient

From Gloas a proposer validates a builder's bid against the fee recipient of its preferences.

When a block carries that bid, the bid records a pending payment of its value to that fee recipient.

A bid of no value records no payment.
-/

@[expose] public section

namespace EthLib.Consensus.BuilderApi

open Base

variable {preset : Preset} {fork : Base.Fork} {config config' : Config}
  {checks checks' : SignatureChecks} {store : Store preset}
  {state state' post : BeaconState preset fork} {gloas : .glamsterdam ≤ fork} {parentHash : Hash32}
  {preferences : Slot × Root → Option ProposerPreferences} {parentGasLimit : UInt64}
  {parentRequests : ExecutionRequests preset fork} {signed : SignedExecutionPayloadBid preset fork}
  {dependentRoot : Root} {known : ProposerPreferences}

/-- A validated bid of positive value, once processed in a block, records its pending payment. -/
theorem pendingPayment_of_validateBid
    -- The proposer accepts the bid.
    (valid : validateBid config checks store state gloas parentHash preferences parentGasLimit
      parentRequests signed = .ok ())
    -- On the chain of the parent root of the bid, its epoch has the dependent root `dependentRoot`.
    (dependent : store.getShufflingDependentRoot fork signed.message.parentBlockRoot
      (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot)
    -- The proposer's preferences for the slot of the bid and that root are `known`.
    (stored : preferences (signed.message.slot, dependentRoot) = some known)
    -- A block processes the bid from `state'`, which no hypothesis relates to `state`.
    (processed : processExecutionPayloadBid config' checks' state' gloas signed = .ok post)
    -- The bid has a positive value.
    (positive : 0 < signed.message.value) :
    -- The bid's slot has a position in the pending payments, in their second epoch.
    ∃ position proposer, bidPaymentPosition preset signed.message.slot = .ok position ∧
      -- The block has a proposer.
      getBeaconProposerIndex state' = .ok proposer ∧
      -- The block records a payment at that position.
      (post.builderPendingPayments gloas)[position] =
        -- No attester weight supports it yet.
        { weight := 0
          -- It pays the bid's value from the bid's builder to the fee recipient of the preferences.
          withdrawal :=
            { feeRecipient := known.feeRecipient
              amount := signed.message.value
              builderIndex := signed.message.builderIndex }
          -- It names that proposer.
          proposerIndex := proposer } := by
  obtain ⟨-, recorded, record, rfl⟩ := processExecutionPayloadBid_ok processed
  -- The proposer's check gives only that the bid names the fee recipient of the preferences.
  --
  -- The fee recipient comes from the bid, which both steps read.
  have recipient : signed.message.feeRecipient = known.feeRecipient := by
    obtain ⟨-, -, -, -, -, -, root, known', found, read, recipient, -⟩ :=
      validateBid_ok_iff.mp valid
    rw [dependent] at found
    cases found
    rw [stored] at read
    cases read
    exact recipient
  unfold recordBidPayment at record
  simp only [positive, ↓reduceIte] at record
  -- The payment names the proposer of the slot of the block.
  obtain ⟨proposer, hp, rest⟩ := bind_ok_iff.mp record
  -- The payment sits at the position of the bid's slot in the second half of the list.
  --
  -- That half holds the payments of the current epoch.
  obtain ⟨position, hpos, kept⟩ := bind_ok_iff.mp rest
  have hp' : getBeaconProposerIndex state' = .ok proposer := by
    unfold liftAccessor at hp
    cases h : getBeaconProposerIndex state' <;> simp_all [Except.mapError]
  refine ⟨position, proposer, hpos, hp', ?_⟩
  rw [← Except.ok.inj kept]
  -- The payment has no weight yet.
  simp [bidPayment, recipient]

/-- A bid of no value, once processed in a block, leaves the pending payments as they were. -/
theorem builderPendingPayments_processExecutionPayloadBid_of_value_eq_zero
    (processed : processExecutionPayloadBid config' checks' state' gloas signed = .ok post)
    (free : signed.message.value = 0) :
    post.builderPendingPayments gloas = state'.builderPendingPayments gloas := by
  obtain ⟨-, recorded, record, rfl⟩ := processExecutionPayloadBid_ok processed
  rw [recordBidPayment_of_value_eq_zero free] at record
  rw [← Except.ok.inj record]

end EthLib.Consensus.BuilderApi
