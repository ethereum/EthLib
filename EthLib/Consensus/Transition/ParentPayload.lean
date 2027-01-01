module

public import EthLib.Consensus.Transition.Operations
public import EthLib.Consensus.Transition.PqRegistrations

/-!
# `Consensus.Transition.ParentPayload`

From Gloas: the payload of the parent block, which the next block applies.

A block of Gloas carries no payload.

Its builder reveals the payload later, in an envelope, and the next block takes its effects.

That next block names the hash of the parent payload that it builds on, in its own bid.

If that hash is the hash of the parent bid, the parent payload was revealed, and the parent is full.

Otherwise the parent is empty, and its payload has no effect.

A full parent applies its payload, in this order:

* the payment of its builder is settled;
* the requests of its payload run, at the slot of the new block;
* its slot is marked as having a payload, and its hash becomes the latest block hash.

The block carries the requests of the parent payload, which must match the root in the parent bid.

[EIP-7732] moves the payload out of the block.

[EIP-8282] adds the requests of builders.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
[EIP-8282]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8282.md#consensus-layer-processing
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz.SszType

variable {preset : Preset} {fork : Base.Fork}

/-- At Heze: the number of PQ registration requests of a payload, of validators and builders.

Before Heze it is zero. -/
def ExecutionRequests.pqCount (requests : ExecutionRequests preset fork) : Nat :=
  if heze : .heze ≤ fork then
    (requests.validatorPqRegistrations heze).data.size +
      (requests.builderPqRegistrations heze).data.size
  else 0

/-- From Gloas: the total number of requests of a payload, over all the types of the fork. -/
def ExecutionRequests.count (requests : ExecutionRequests preset fork)
    (gloas : .glamsterdam ≤ fork) : Nat :=
  -- The sum of the lengths of the five lists of Gloas, then of the two lists of Heze.
  requests.deposits.data.size + requests.withdrawals.data.size +
    requests.consolidations.data.size + (requests.builderDeposits gloas).data.size +
    (requests.builderExits gloas).data.size + requests.pqCount

/-- From Gloas: whether the requests of a payload hold no request of any type. -/
def ExecutionRequests.isEmpty (requests : ExecutionRequests preset fork)
    (gloas : .glamsterdam ≤ fork) : Bool :=
  -- Each of the five lists of Gloas is empty, and so are the two lists of Heze.
  requests.deposits.data.isEmpty && requests.withdrawals.data.isEmpty &&
    requests.consolidations.data.isEmpty && (requests.builderDeposits gloas).data.isEmpty &&
    (requests.builderExits gloas).data.isEmpty && requests.pqCount == 0

/-- From Gloas: the position of the pending payment of the block at a slot, if it has one.

The position is read against the epoch of the state.

An older block's payment has left the pending payments.

A block of a later epoch has no position yet. -/
def slotPaymentPosition (state : BeaconState preset fork) (slot : Slot) : Option UInt64 :=
  -- The epoch of the slot `s`, and `s mod P` for `P = SLOTS_PER_EPOCH`.
  let epoch := computeEpochAtSlot preset slot
  let position := slot % preset.SLOTS_PER_EPOCH
  -- A block of the current epoch has its payment at `P + s mod P`, in the second half.
  if epoch = getCurrentEpoch state then some (preset.SLOTS_PER_EPOCH + position)
  -- A block of the previous epoch has it at `s mod P`, in the first half.
  else if epoch = getPreviousEpoch state then some position
  else none

/-- From Gloas: the position of the pending payment of the parent's builder, if it has one. -/
def parentPaymentPosition (state : BeaconState preset fork) : Option UInt64 :=
  -- The parent is the block of the latest block header.
  slotPaymentPosition state state.latestBlockHeader.slot

/-- From Gloas: the state after the payment of the builder of the parent payload. -/
def settleParentPayment (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) :
    Except TransitionError (BeaconState preset fork) :=
  match parentPaymentPosition state with
  -- A parent of the current or the previous epoch settles its pending payment.
  | some position => liftAccessor (settleBuilderPayment state gloas position)
  -- An older parent has no pending payment left.
  | none =>
    let parentBid := state.latestExecutionPayloadBid gloas
    -- If its bid has a value, that value joins the builder withdrawals directly.
    if 0 < parentBid.value then
      let withdrawal : BuilderPendingWithdrawal :=
        { feeRecipient := parentBid.feeRecipient
          amount := parentBid.value
          builderIndex := parentBid.builderIndex }
      let withdrawals := (state.builderPendingWithdrawals gloas).data.push withdrawal
      .ok { state with builderPendingWithdrawals := fun _ => ⟨withdrawals⟩ }
    else .ok state

/-- From Heze: the state after the PQ registration requests of a payload.

Validators run first, then builders (Heze beacon chain specification, §Parent execution payload).

Before Heze nothing changes. -/
def processParentPqRegistrations (state : BeaconState preset fork)
    (requests : ExecutionRequests preset fork) :
    Except TransitionError (BeaconState preset fork) :=
  if heze : .heze ≤ fork then do
    let state ← (requests.validatorPqRegistrations heze).data.foldlM
      (processValidatorPqRegistrationRequest · heze ·) state
    (requests.builderPqRegistrations heze).data.foldlM
      (processBuilderPqRegistrationRequest · heze ·) state
  else return state

/-- From Gloas: the state after the requests of the parent payload. -/
def processParentRequests (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (requests : ExecutionRequests preset fork) :
    Except TransitionError (BeaconState preset fork) := do
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  -- The deposit requests run first, then the withdrawal and consolidation requests.
  --
  -- They run at the slot of the new block, not that of the parent.
  let state ← requests.deposits.data.foldlM (processDepositRequest · electra ·) state
  let state ← requests.withdrawals.data.foldlM (processWithdrawalRequest config · electra ·) state
  let state ←
    requests.consolidations.data.foldlM (processConsolidationRequest config · electra ·) state
  -- The builder deposit requests follow, then the builder exit requests, as EIP-8282 specifies.
  let state ← (requests.builderDeposits gloas).data.foldlM
    (processBuilderDepositRequest config checks · gloas ·) state
  let state ←
    (requests.builderExits gloas).data.foldlM (processBuilderExitRequest config · gloas ·) state
  -- From Heze the PQ registrations run last, as the Heze beacon chain specification orders them.
  processParentPqRegistrations state requests

/-- From Gloas: the state after the payload of a full parent, given its requests.

A builder whose payment is still pending cannot exit by a request of the same payload. -/
def applyParentExecutionPayload (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (requests : ExecutionRequests preset fork) :
    Except TransitionError (BeaconState preset fork) := do
  let parentBid := state.latestExecutionPayloadBid gloas
  let parentSlot := state.latestBlockHeader.slot
  -- The payment of the builder is settled before the requests run.
  let state ← settleParentPayment state gloas
  -- Then the requests of the payload run.
  let state ← processParentRequests config checks state gloas requests
  -- The slot of the parent is marked as having a payload.
  let bits ← liftAccessor
    (writeCircular (state.executionPayloadAvailability gloas).bits parentSlot true)
  -- The block hash of the parent bid becomes the latest block hash.
  return { state with
    executionPayloadAvailability := fun _ => ⟨bits⟩
    latestBlockHash := fun _ => parentBid.blockHash }

/-- From Gloas: the root of the requests that a block carries for its full parent.

At Heze, a parent of a slot before the fork has a bid that commits to requests of Gloas.

Such requests carry no PQ registration, and their root is that of the Gloas form.

That form has two fields fewer, so its root differs even for the same requests. -/
def parentRequestsRoot (config : Config) (parentBid : ExecutionPayloadBid preset fork)
    (requests : ExecutionRequests preset fork) : Except TransitionError Root :=
  -- At Heze, a parent before the fork epoch takes the form of Gloas, with no PQ registration.
  if heze : .heze ≤ fork ∧ computeEpochAtSlot preset parentBid.slot < config.HEZE_FORK_EPOCH
  then do
    ensure (requests.pqCount = 0) (.preForkParentPqRegistrations requests.pqCount)
    liftSsz (hashTreeRoot (requests.toGloas (Nat.le_trans (by decide) heze.1)))
  -- Every other parent takes the form of the fork of the state.
  else liftSsz (hashTreeRoot requests)

/-- From Gloas: the state after the parent payload, as a block finds it.

[EIP-7732] specifies this step.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#state-transition
-/
def processParentExecutionPayload (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (body : BeaconBlockBody preset fork) : Except TransitionError (BeaconState preset fork) := do
  let bid := (body.signedExecutionPayloadBid gloas).message
  let parentBid := state.latestExecutionPayloadBid gloas
  let requests := body.parentExecutionRequests gloas
  -- The parent is full when the bid of the block builds on the block hash of the parent bid.
  --
  -- An empty parent leaves the state as it is, and the block carries no request.
  if bid.parentBlockHash ≠ parentBid.blockHash then
    ensure (requests.isEmpty gloas) (.parentRequestsNotEmpty (requests.count gloas))
    return state
  -- For a full parent, the root of the requests of the block is the root in the parent bid.
  let root ← parentRequestsRoot config parentBid requests
  ensure (root = parentBid.executionRequestsRoot)
    (.wrongParentRequestsRoot root parentBid.executionRequestsRoot)
  -- The payload of the parent then applies with these requests.
  applyParentExecutionPayload config checks state gloas requests

end EthLib.Consensus
