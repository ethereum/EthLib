module

public import EthLib.Consensus.Transition.Operations

/-!
# `Consensus.Transition.EpochPending`

From Electra: the pending deposits that an epoch applies, as [EIP-7251] specifies.

Deposits from blocks and from requests wait in one queue, in order.

At the end of an epoch the queue is read from its front, and stops at the first deposit that:

* comes as a request while deposits of the old mechanism remain, in Electra only;
* entered the queue after the start of the finalized epoch;
* would pass the most deposits per epoch; or
* would pass the churn of deposits, which then carries over to the next epoch.

Before Gloas the churn of deposits is the churn that activations and exits share.

From Gloas it is the churn of activations alone, as [EIP-8061] specifies.

A deposit to a withdrawn validator is credited outside the churn.

A deposit to a validator that exits waits at the end of the queue.

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
[EIP-8061]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8061.md#deposit-processing
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork}

/-- From Electra: where a pass over the pending deposits stopped. -/
structure PendingDepositsPass (preset : Preset) (fork : Base.Fork) where
  /-- The state with the deposits credited so far. -/
  state : BeaconState preset fork
  /-- The deposits that the pass did not reach, in order. -/
  rest : List PendingDeposit
  /-- The deposits to validators that exit, in order, which wait at the end of the queue. -/
  postponed : Array PendingDeposit
  /-- The amount that the deposits credited in the churn took. -/
  processed : Gwei
  /-- Whether the pass stopped at a deposit beyond the churn. -/
  churnReached : Bool

/-- From Electra: whether a validator with a key exits, and whether it is withdrawn.

The validator is the first with the key.

A key that no validator has is neither.

A known key at a position of `2^64` or more has no validator index, an overflow.

The read at that index then always finds the validator. -/
def depositTargetStatus (state : BeaconState preset fork) (nextEpoch : Epoch)
    (pubkey : BLSPubkey) : Except AccessorError (Bool × Bool) :=
  -- The first validator of the registry with the key, in the form of the registry, if any.
  match state.validators.data.findIdx? (·.pubkey == depositRegistryKey fork pubkey) with
  | some position => do
    let index ← liftArith (ofNatChecked position)
    let validator ← getValidator state index
    -- It exits when its exit epoch is below `FAR_FUTURE_EPOCH`.
    --
    -- It is withdrawn when its withdrawable epoch is below the next epoch.
    return (validator.exitEpoch < FAR_FUTURE_EPOCH, validator.withdrawableEpoch < nextEpoch)
  | none => return (false, false)

/-- From Electra: one pass over the pending deposits, from the front.

The pass stops at a deposit that the stop condition holds for, and after the most per epoch.

It also stops at a deposit beyond the churn that is available.

A deposit it reads to a known key at a position of `2^64` or more is an error.

The deposits not reached and those postponed never outnumber the deposits read. -/
def passPendingDeposits (config : Config) (checks : SignatureChecks)
    (stop : PendingDeposit → Bool) (nextEpoch : Epoch) (available : Gwei)
    (state : BeaconState preset fork) (processed : Gwei) (count : Nat)
    (postponed : Array PendingDeposit) :
    (deposits : List PendingDeposit) →
      Except TransitionError { pass : PendingDepositsPass preset fork //
        pass.rest.length + pass.postponed.size ≤ deposits.length + postponed.size }
  | [] => return ⟨{ state, rest := [], postponed, processed, churnReached := false }, by simp⟩
  | deposit :: rest => do
    -- The pass stops at a deposit that waits, or once `MAX_PENDING_DEPOSITS_PER_EPOCH` are read.
    if stop deposit || preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤ count then
      return ⟨{ state, rest := deposit :: rest, postponed, processed, churnReached := false },
        Nat.le_refl _⟩
    let (exited, withdrawn) ← liftAccessor (depositTargetStatus state nextEpoch deposit.pubkey)
    -- A deposit to a withdrawn validator never becomes active: it is credited outside the churn.
    if withdrawn then
      let state ← applyPendingDeposit config checks state deposit
      let pass ← passPendingDeposits config checks stop nextEpoch available state processed
        (count + 1) postponed rest
      return ⟨pass.1, by have := pass.2; simp only [List.length_cons]; omega⟩
    -- A deposit to a validator that exits is postponed to the end of the queue.
    else if exited then
      let pass ← passPendingDeposits config checks stop nextEpoch available state processed
        (count + 1) (postponed.push deposit) rest
      return ⟨pass.1, by have := pass.2; simp only [Array.size_push] at this; simp; omega⟩
    else
      -- Any other deposit that does not fit in the churn left stops the pass: the churn is reached.
      let total ← liftAccessor (liftArith (addChecked processed deposit.amount))
      if available < total then
        return ⟨{ state, rest := deposit :: rest, postponed, processed, churnReached := true },
          Nat.le_refl _⟩
      -- Else it takes its amount of churn and is credited.
      let state ← applyPendingDeposit config checks state deposit
      let pass ← passPendingDeposits config checks stop nextEpoch available state total
        (count + 1) postponed rest
      return ⟨pass.1, by have := pass.2; simp only [List.length_cons]; omega⟩

/-- In Electra: whether deposits of the old mechanism remain before the first request.

From Fulu there are none. -/
def bridgeDepositsPending (state : BeaconState preset fork) : Bool :=
  -- In Electra, the deposit index of the old mechanism is below the first index of a request.
  if electra : .pectra ≤ fork ∧ fork < .fusaka then
    have before : fork < .hegota := Nat.lt_trans electra.2 (by decide)
    state.eth1DepositIndex before < state.depositRequestsStartIndex ⟨electra.1, before⟩
  else false

/-- From Electra: whether a pending deposit waits for a later epoch.

The slot given is the first slot of the finalized epoch. -/
def depositWaits (state : BeaconState preset fork) (finalizedSlot : Slot)
    (deposit : PendingDeposit) : Bool :=
  -- In Electra a request waits while deposits of the old mechanism remain.
  --
  -- A request is a deposit with a slot after `GENESIS_SLOT`.
  --
  -- Any deposit waits if it entered the queue after the first slot of the finalized epoch.
  (bridgeDepositsPending state && GENESIS_SLOT < deposit.slot) || finalizedSlot < deposit.slot

/-- From Electra: the state after the pending deposits of an epoch.

A 64-bit overflow is an error.

A deposit it reads to a known key at a position of `2^64` or more overflows a validator index. -/
def processPendingDeposits (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (electra : .pectra ≤ fork) :
    Except TransitionError (BeaconState preset fork) := do
  let nextEpoch ← liftAccessor (liftArith (addChecked (getCurrentEpoch state) 1))
  -- The churn available is the churn left from the last epoch plus the churn of deposits.
  --
  -- From Gloas the churn of deposits is the churn of activations, as EIP-8061 specifies.
  let churn ← liftAccessor (depositChurnLimitAtFork config state)
  let available ←
    liftAccessor (liftArith (addChecked (state.depositBalanceToConsume electra) churn))
  -- The first slot of the finalized epoch.
  let finalizedSlot ← liftAccessor
    (liftArith (computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch))
  let queue := state.pendingDeposits electra
  -- One pass from the front of the queue, with no churn taken yet.
  let pass ← passPendingDeposits config checks (depositWaits state finalizedSlot) nextEpoch
    available state 0 0 #[] queue.data.toList
  -- The queue keeps the deposits not reached, then the postponed ones.
  let pending : PendingDeposits preset fork :=
    ⟨pass.1.rest.toArray ++ pass.1.postponed, Serialization.Ssz.withinBound_of_le (by
      have fits : pass.1.rest.length + pass.1.postponed.size ≤ queue.data.size := by
        simpa using pass.2
      rw [Array.size_append, List.size_toArray]
      omega) queue.bound⟩
  -- If the pass stopped at the churn, the churn not used carries over, and else none does.
  let carried ← if pass.1.churnReached then
      liftAccessor (liftArith (subChecked available pass.1.processed))
    else pure 0
  return { pass.1.state with
    pendingDeposits := fun _ => pending
    depositBalanceToConsume := fun _ => carried }

end EthLib.Consensus
