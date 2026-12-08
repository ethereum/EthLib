module

public import EthLib.Consensus.Transition.Operations
public import EthLib.Consensus.Transition.PqRegistrations
public import EthLib.Consensus.Transition.Preregistrations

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
* from PQ the preregistrations run after the requests of builders, and the voluntary exits last;
* its slot is marked as having a payload, and its hash becomes the latest block hash.

The block carries the requests of the parent payload, which must match the root in the parent bid.

[EIP-7732] moves the payload out of the block.

[EIP-8282] adds the requests of builders, and [EIP-8483] the PQ registrations at Heze.

From PQ the PQ registrations no longer run, as [EIP-8530] removes them.

They only take effect at the fork.

The first block of Heze may build on a full parent of Gloas, whose bid commits to Gloas requests.

Likewise the first block of PQ may build on a full parent of Heze.

[EIP-8205] adds the preregistrations from PQ, which run after the deposit requests.

So a deposit never meets a preregistration of its key from its own payload.

[EIP-7732]: https://eips.ethereum.org/EIPS/eip-7732#beacon-chain-changes
[EIP-8282]: https://eips.ethereum.org/EIPS/eip-8282#consensus-layer-processing
[EIP-8483]: https://github.com/ethereum/EIPs/blob/430e1563bfa9825a9b0d724d15a557196815e255/EIPS/eip-8483.md#consensus-layer
[EIP-8205]: https://github.com/ethereum/EIPs/blob/26eb9245919439fad389fc6802a34f9589aa1929/EIPS/eip-8205.md#consensus-layer
[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#removed-features
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz.SszType

variable {preset : Preset} {fork : Base.Fork}

/-- From Heze: the number of PQ registration requests of a payload, of validators and builders.

Before Heze it is zero. -/
def ExecutionRequests.pqCount (requests : ExecutionRequests preset fork) : Nat :=
  -- The sum of the lengths of the two lists.
  if heze : .hegota ≤ fork then
    (requests.validatorPqRegistrations heze).data.size +
      (requests.builderPqRegistrations heze).data.size
  else 0

/-- From PQ: the number of preregistration and voluntary exit requests of a payload.

Before PQ it is zero. -/
def ExecutionRequests.pqOnlyCount (requests : ExecutionRequests preset fork) : Nat :=
  -- The sum of the lengths of the three lists.
  if pq : .pq ≤ fork then
    (requests.validatorPreregistrations pq).data.size +
      (requests.builderPreregistrations pq).data.size + (requests.voluntaryExits pq).data.size
  else 0

/-- From Gloas: whether the requests of a payload hold no request of any type. -/
def ExecutionRequests.isEmpty (requests : ExecutionRequests preset fork)
    (gloas : .glamsterdam ≤ fork) : Bool :=
  -- Each of the five lists is empty, and from Heze the two lists of PQ registrations too.
  --
  -- From PQ the two lists of preregistrations and the list of voluntary exits are empty too.
  requests.deposits.data.isEmpty && requests.withdrawals.data.isEmpty &&
    requests.consolidations.data.isEmpty && (requests.builderDeposits gloas).data.isEmpty &&
    (requests.builderExits gloas).data.isEmpty && requests.pqCount == 0 &&
    requests.pqOnlyCount == 0

/-- From Gloas: the total number of requests of a payload, over all its types. -/
def ExecutionRequests.count (requests : ExecutionRequests preset fork)
    (gloas : .glamsterdam ≤ fork) : Nat :=
  -- The sum of the lengths of the five lists, and from Heze of the two lists of PQ registrations.
  --
  -- From PQ the lengths of the three lists that PQ adds join the sum.
  requests.deposits.data.size + requests.withdrawals.data.size +
    requests.consolidations.data.size + (requests.builderDeposits gloas).data.size +
    (requests.builderExits gloas).data.size + requests.pqCount + requests.pqOnlyCount

/-- From Gloas: the requests in the form of a fork from Gloas on.

A list that the fork lacks is dropped, and a list that the requests lack is empty. -/
def ExecutionRequests.toFork (requests : ExecutionRequests preset fork) (target : Base.Fork)
    (gloas : .glamsterdam ≤ target) : ExecutionRequests preset target where
  -- The lists of every fork keep their requests; the fork bounds none of them from Gloas.
  deposits := ⟨requests.deposits.data, fun before => absurd gloas (Nat.not_le_of_lt before)⟩
  withdrawals := ⟨requests.withdrawals.data, fun before => absurd gloas (Nat.not_le_of_lt before)⟩
  consolidations :=
    ⟨requests.consolidations.data, fun before => absurd gloas (Nat.not_le_of_lt before)⟩
  -- Each list from a later fork keeps its requests where the requests have it, else it is empty.
  builderDeposits := fun _ =>
    if since : .glamsterdam ≤ fork then requests.builderDeposits since else ⟨#[]⟩
  builderExits := fun _ =>
    if since : .glamsterdam ≤ fork then requests.builderExits since else ⟨#[]⟩
  validatorPqRegistrations := fun _ =>
    if since : .hegota ≤ fork then requests.validatorPqRegistrations since else ⟨#[]⟩
  builderPqRegistrations := fun _ =>
    if since : .hegota ≤ fork then requests.builderPqRegistrations since else ⟨#[]⟩
  validatorPreregistrations := fun _ =>
    if since : .pq ≤ fork then requests.validatorPreregistrations since else ⟨#[]⟩
  builderPreregistrations := fun _ =>
    if since : .pq ≤ fork then requests.builderPreregistrations since else ⟨#[]⟩
  voluntaryExits := fun _ =>
    if since : .pq ≤ fork then requests.voluntaryExits since else ⟨#[]⟩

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
        ⟨parentBid.feeRecipient, parentBid.value, parentBid.builderIndex⟩
      let withdrawals := (state.builderPendingWithdrawals gloas).data.push withdrawal
      .ok { state with builderPendingWithdrawals := fun _ => ⟨withdrawals⟩ }
    else .ok state

/-- At Heze: the state after the PQ registration requests of a payload.

The registrations of validators run first, then those of builders.

At other forks nothing changes. -/
def processParentPqRegistrations (state : BeaconState preset fork)
    (requests : ExecutionRequests preset fork) :
    Except TransitionError (BeaconState preset fork) :=
  if heze : .hegota ≤ fork ∧ fork < .pq then do
    let state ← (requests.validatorPqRegistrations heze.1).data.foldlM
      (processValidatorPqRegistrationRequest · heze ·) state
    (requests.builderPqRegistrations heze.1).data.foldlM
      (processBuilderPqRegistrationRequest · heze ·) state
  else return state

/-- From PQ: the state after the preregistration requests of a payload.

The preregistrations of validators run first, then those of builders.

Before PQ nothing changes. -/
def processParentPreregistrations (state : BeaconState preset fork)
    (requests : ExecutionRequests preset fork) :
    Except TransitionError (BeaconState preset fork) :=
  if pq : .pq ≤ fork then do
    let state ← (requests.validatorPreregistrations pq).data.foldlM
      (processValidatorPreregistrationRequest · pq ·) state
    (requests.builderPreregistrations pq).data.foldlM
      (processBuilderPreregistrationRequest · pq ·) state
  else return state

/-- From PQ: the state after the voluntary exit requests of a payload.

Before PQ nothing changes. -/
def processParentVoluntaryExits (config : Config) (state : BeaconState preset fork)
    (requests : ExecutionRequests preset fork) :
    Except TransitionError (BeaconState preset fork) :=
  if pq : .pq ≤ fork then
    (requests.voluntaryExits pq).data.foldlM
      (processVoluntaryExitRequest config · pq ·) state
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
  -- At Heze the PQ registrations follow.
  let state ← processParentPqRegistrations state requests
  -- From PQ the preregistrations follow, after the deposits, as EIP-8205 specifies.
  let state ← processParentPreregistrations state requests
  -- From PQ the voluntary exit requests run last.
  processParentVoluntaryExits config state requests

/-- From Heze: the checks of the counts of the PQ registration requests, each against its limit.

Before Heze there is nothing to check. -/
def ExecutionRequests.checkPqCounts (requests : ExecutionRequests preset fork) :
    Except TransitionError Unit :=
  if heze : .hegota ≤ fork then do
    checkCount (requests.validatorPqRegistrations heze).data.size
      preset.MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD
    checkCount (requests.builderPqRegistrations heze).data.size
      preset.MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD
  else pure ()

/-- From PQ: the checks of the counts of the preregistration and voluntary exit requests.

Before PQ there is nothing to check. -/
def ExecutionRequests.checkPqOnlyCounts (requests : ExecutionRequests preset fork) :
    Except TransitionError Unit :=
  if pq : .pq ≤ fork then do
    checkCount (requests.validatorPreregistrations pq).data.size
      preset.MAX_VALIDATOR_PREREGISTRATION_REQUESTS_PER_PAYLOAD
    checkCount (requests.builderPreregistrations pq).data.size
      preset.MAX_BUILDER_PREREGISTRATION_REQUESTS_PER_PAYLOAD
    checkCount (requests.voluntaryExits pq).data.size preset.MAX_VOLUNTARY_EXIT_REQUESTS_PER_PAYLOAD
  else pure ()

/-- From Gloas: the state after the payload of a full parent, given its requests.

A builder whose payment is still pending cannot exit by a request of the same payload. -/
def applyParentExecutionPayload (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (requests : ExecutionRequests preset fork) :
    Except TransitionError (BeaconState preset fork) := do
  let parentBid := state.latestExecutionPayloadBid gloas
  let parentSlot := state.latestBlockHeader.slot
  -- Each list of requests other than deposits holds at most its limit per payload.
  checkCount requests.withdrawals.data.size preset.MAX_WITHDRAWAL_REQUESTS_PER_PAYLOAD
  checkCount requests.consolidations.data.size preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD
  checkCount (requests.builderDeposits gloas).data.size
    preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD
  checkCount (requests.builderExits gloas).data.size preset.MAX_BUILDER_EXIT_REQUESTS_PER_PAYLOAD
  requests.checkPqCounts
  requests.checkPqOnlyCounts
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

From PQ, a parent of a slot before the fork has a bid that commits to requests of Heze.

Such requests carry no preregistration and no voluntary exit, and their root is that of Heze. -/
def parentRequestsRoot (config : Config) (parentBid : ExecutionPayloadBid preset fork)
    (requests : ExecutionRequests preset fork) : Except TransitionError Root :=
  if .pq ≤ fork then
    -- From PQ the form of Heze applies to a parent before the fork of PQ.
    if computeEpochAtSlot preset parentBid.slot < config.PQ_FORK_EPOCH then do
      ensure (requests.pqOnlyCount = 0) (.preForkParentPqRequests requests.pqOnlyCount)
      liftSsz (hashTreeRoot (requests.toFork .hegota (by decide)))
    else liftSsz (hashTreeRoot requests)
  -- At Heze the form of Gloas applies to a parent before the fork of Heze.
  else if .hegota ≤ fork ∧ computeEpochAtSlot preset parentBid.slot < config.HEZE_FORK_EPOCH
  then do
    ensure (requests.pqCount = 0) (.preForkParentPqRegistrations requests.pqCount)
    liftSsz (hashTreeRoot (requests.toFork .glamsterdam (by decide)))
  else liftSsz (hashTreeRoot requests)

/-- From Gloas: the state after the parent payload, as a block finds it.

[EIP-7732] specifies this step.

[EIP-7732]: https://eips.ethereum.org/EIPS/eip-7732#state-transition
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
