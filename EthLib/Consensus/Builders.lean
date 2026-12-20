module

public import EthLib.Consensus.Mutators

/-!
# `Consensus.Builders`

From Gloas: builder indices, and the rules that read or change the builders of a beacon state.

A withdrawal names a validator or a builder through one index field.

An index with the builder flag set names the builder at the index without the flag.

A builder is active once its deposit is finalized, until it starts to exit.

A builder can cover a bid when its balance pays the bid, its pending payments and a minimum deposit.

A settled payment of a bid joins the queue of builder withdrawals.

A read past the end of a list, or a 64-bit overflow, is an error.

The state has builders only from Gloas, so each rule that reads them takes a proof of the fork.

[EIP-7732] adds the builders, their index flag and their payments.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

/-- Whether an index names a builder: the builder flag is set. -/
def isBuilderIndex (index : ValidatorIndex) : Bool :=
  -- The bitwise AND of the index with `BUILDER_INDEX_FLAG` is not 0.
  index &&& BUILDER_INDEX_FLAG != 0

/-- The index that names a builder in a withdrawal: the builder index with the flag set. -/
def convertBuilderIndexToValidatorIndex (index : BuilderIndex) : ValidatorIndex :=
  -- The bitwise OR of the index with `BUILDER_INDEX_FLAG`.
  index ||| BUILDER_INDEX_FLAG

/-- The builder index of an index that names a builder: the index with the flag cleared. -/
def convertValidatorIndexToBuilderIndex (index : ValidatorIndex) : BuilderIndex :=
  -- The bitwise AND of the index with the complement of `BUILDER_INDEX_FLAG`.
  index &&& ~~~BUILDER_INDEX_FLAG

/-- Whether withdrawal credentials are those of a builder: their first byte is the builder prefix.
-/
def isBuilderWithdrawalCredential (credentials : Bytes32) : Bool :=
  credentials[0] == BUILDER_WITHDRAWAL_PREFIX[0]

/-- The sum of the amounts that some withdrawals owe a builder, on natural numbers. -/
def owedBy (index : BuilderIndex) (withdrawals : List BuilderPendingWithdrawal) : Nat :=
  -- The sum of the amounts of the withdrawals to the builder, in natural numbers.
  (withdrawals.map fun withdrawal =>
    if withdrawal.builderIndex = index then withdrawal.amount.toNat else 0).sum

variable {preset : Preset} {fork : Base.Fork}

/-- The state with the builder at an index of the registry replaced. -/
def BeaconState.putBuilder (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (index : Nat) (inside : index < (state.builders gloas).data.size) (builder : Builder) :
    BeaconState preset fork :=
  let builders : Builders fork := ⟨(state.builders gloas).data.set index builder inside⟩
  { state with builders := fun _ => builders }

/-- From Gloas: the state with a builder of the registry replaced.

An index past the registry is an error. -/
def BeaconState.setBuilder (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (index : BuilderIndex) (builder : Builder) : Except AccessorError (BeaconState preset fork) :=
  if inside : index.toNat < (state.builders gloas).data.size then
    .ok (state.putBuilder gloas index.toNat inside builder)
  else .error (.builderIndexOutOfRange index)

/-- A builder of the registry. -/
def getBuilder (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (index : BuilderIndex) : Except AccessorError Builder :=
  match (state.builders gloas).data[index.toNat]? with
  | some builder => .ok builder
  | none => .error (.builderIndexOutOfRange index)

/-- Whether a builder is active. -/
def isActiveBuilder (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (index : BuilderIndex) : Except AccessorError Bool := do
  let builder ← getBuilder state gloas index
  -- Its deposit epoch is finalized, and it has not initiated an exit, as EIP-7732 specifies.
  --
  -- Finalized means below the epoch of the finalized checkpoint.
  --
  -- Not exiting means a withdrawable epoch of `FAR_FUTURE_EPOCH`.
  return builder.depositEpoch < state.finalizedCheckpoint.epoch &&
    builder.withdrawableEpoch == FAR_FUTURE_EPOCH

/-- The sum, on natural numbers, of what a builder owes: its queued withdrawals and its payments.
-/
def pendingBuilderTotal (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (index : BuilderIndex) : Nat :=
  -- Its queued withdrawals plus the withdrawals of its pending payments.
  owedBy index (state.builderPendingWithdrawals gloas).data.toList +
    owedBy index ((state.builderPendingPayments gloas).elements.toList.map (·.withdrawal))

/-- The balance that a builder still owes: its queued withdrawals and the payments of its bids.

A sum of 2^64 or more is an error, as in 64-bit arithmetic. -/
def getPendingBalanceToWithdrawForBuilder (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (index : BuilderIndex) : Except AccessorError Gwei := do
  -- The sum is taken in natural numbers, then must be below `2^64`.
  let total := pendingBuilderTotal state gloas index
  let some amount := Uint64.ofNat? total | throw (.balanceOverflow total)
  return amount

/-- Whether a builder can pay a bid of an amount. -/
def canBuilderCoverBid (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (index : BuilderIndex) (bidAmount : Gwei) : Except AccessorError Bool := do
  let builder ← getBuilder state gloas index
  -- Let `p` be what the builder owes.
  --
  -- The balance exceeds `MIN_DEPOSIT_AMOUNT + p` by at least the value of the bid.
  --
  -- EIP-7732 specifies it.
  let pending ← getPendingBalanceToWithdrawForBuilder state gloas index
  let minBalance ← liftArith (addChecked preset.MIN_DEPOSIT_AMOUNT pending)
  -- A balance below `MIN_DEPOSIT_AMOUNT + p` covers no bid.
  if builder.balance < minBalance then return false
  return bidAmount ≤ builder.balance - minBalance

/-- The attesting balance that releases the payment of a bid. -/
def getBuilderPaymentQuorumThreshold (state : BeaconState preset fork) :
    Except AccessorError Gwei := do
  -- `N / D` is `BUILDER_PAYMENT_THRESHOLD_NUMERATOR / BUILDER_PAYMENT_THRESHOLD_DENOMINATOR`, 6/10.
  --
  -- The quorum is `floor(floor(T / SLOTS_PER_EPOCH) * N / D)`, for the total active balance `T`.
  --
  -- EIP-7732 states it as `N / D` of the active balance of one slot.
  let perSlot := (← getTotalActiveBalance state) / preset.SLOTS_PER_EPOCH
  let quorum ← liftArith (mulChecked perSlot BUILDER_PAYMENT_THRESHOLD_NUMERATOR)
  return quorum / BUILDER_PAYMENT_THRESHOLD_DENOMINATOR

/-- From Heze: the state without the PQ registration of a builder key, if it has one.

The last registration takes its place.

Before Heze the state has no registrations, and nothing changes. -/
abbrev removeBuilderPqRegistration (state : BeaconState preset fork)
    (builderPubkey : Cryptography.Bls.BLSPubkey) :
    BeaconState preset fork :=
  { state with
    builderPqRegistrations := fun heze =>
      ⟨swapRemoveFirst (state.builderPqRegistrations heze).data
        (·.builderPubkey == builderPubkey)⟩ }

/-- The state in which a builder starts to exit.

The rule sets its withdrawable epoch even if the builder has already started to exit. -/
def initiateBuilderExit (config : Config) (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (index : BuilderIndex) :
    Except AccessorError (BeaconState preset fork) := do
  let builder ← getBuilder state gloas index
  -- From Heze the PQ registration of its key goes.
  --
  -- The rule removes it last, but the write of the builder does not touch the registrations.
  let state := removeBuilderPqRegistration state builder.pubkey
  -- Its withdrawable epoch becomes `e + MIN_BUILDER_WITHDRAWABILITY_DELAY`, for the current `e`.
  let withdrawableEpoch ←
    liftArith (addChecked (getCurrentEpoch state) config.MIN_BUILDER_WITHDRAWABILITY_DELAY)
  state.setBuilder gloas index { builder with withdrawableEpoch }

/-- The state after the payment at a position of the pending payments is settled. -/
def settleBuilderPayment (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (paymentIndex : UInt64) : Except AccessorError (BeaconState preset fork) :=
  let payments := state.builderPendingPayments gloas
  -- The position is below `2 * SLOTS_PER_EPOCH`.
  if inRange : paymentIndex.toNat < 2 * preset.SLOTS_PER_EPOCH.toNat then
    -- A payment of a positive amount joins the queue of builder withdrawals.
    let payment := payments[paymentIndex.toNat]
    let withdrawals := (state.builderPendingWithdrawals gloas).data
    let withdrawals :=
      if 0 < payment.withdrawal.amount then withdrawals.push payment.withdrawal else withdrawals
    -- The position then holds the payment of no bid.
    let payments := payments.set paymentIndex.toNat .empty
    .ok { state with
      builderPendingWithdrawals := fun _ => ⟨withdrawals⟩
      builderPendingPayments := fun _ => payments }
  else .error (.paymentIndexOutOfRange paymentIndex)

end EthLib.Consensus
