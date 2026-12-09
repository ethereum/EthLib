module

public import EthLib.Execution.Evm.FrameContext
public import EthLib.Execution.Evm.Gas.StateGas
public import EthLib.Execution.FrameTransactions.KeyedNonces

/-!
# `Evm.FrameApproval`

The effect of `APPROVE`: it approves execution, payment, or both.

[EIP-8141][eip-8141] gives the checks.

[EIP-8250][eip-8250] gives the nonce consumption and its state gas.

A refused approval reverts the call; a failed state gas charge or a nonce overflow halts it.

Either way none of its effects remain.

[eip-8141]: https://github.com/ethereum/EIPs/blob/8f98797088b5383c6ed99727c44322bf453a813d/EIPS/eip-8141.md#approve-instruction-0xaa
[eip-8250]: https://github.com/ethereum/EIPs/blob/247fb3ff622b0f7b652bdfcb8d58d20170b51e89/EIPS/eip-8250.md#nonce-consumption
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

/-- What an approval does to the call that asks for it. -/
inductive ApprovalOutcome where
  /-- The approval is refused, so the call reverts. -/
  | refused
  /-- The state gas pool cannot pay, or the account nonce would pass `2^64 - 1`: the call halts. -/
  | halted
  /-- A state write failed, a case that no valid chain reaches. -/
  | aborted (error : StateError)
  /-- The approval holds, with the new state, the new pool and the new approval context. -/
  | approved (state : TransactionState) (pool : Nat) (st : FrameTxState)

/-- The state gas that consuming the nonce domain costs, charged before the consumption. -/
def nonceStateGas (state : TransactionState) (tx : FrameTransaction) : Nat :=
  -- EIP-8250, Nonce consumption, step 1: with no keys, a new account when the sender is not alive.
  if tx.nonceKeys.isEmpty then
    if state.isAccountAlive tx.sender then 0 else GasCosts.NEW_ACCOUNT_STATE_GAS
  -- Else one new slot per key used for the first time.
  else GasCosts.STORAGE_SET_STATE_GAS * countFirstUses state tx

/-- Try an approval of `scope` for the frame that runs.

The caller checks first that the running address is the resolved target of the frame. -/
def attemptApproval (fork : Fork) (state : TransactionState) (view : FrameView) (pool : Nat)
    (st : FrameTxState) (scope : Nat) : ApprovalOutcome := Id.run do
  let env := view.env
  let tx := env.tx
  -- The loop runs only the frames of the transaction, so the frame always exists.
  let some frame := view.frame? | return .refused
  let target := tx.resolveTarget frame
  let payment := scope.testBit 0
  let execution := scope.testBit 1
  -- EIP-8141, Behavior: a nonzero scope inside the approval scope of the flags of the frame.
  if scope = 0 ∨ 4 ≤ scope ∨ (payment ∧ !frame.flags.approvePayment) ∨
      (execution ∧ !frame.flags.approveExecution) then return .refused
  -- Execution: not approved yet, and only the sender approves its own execution.
  if execution ∧ (st.senderApproved ∨ target ≠ tx.sender) then return .refused
  let balance := (state.getAccount target).balance.toNat
  -- Payment: no payer yet, execution approved, and a balance that covers the escrow.
  if payment ∧ (st.payer.isSome ∨ ¬(st.senderApproved ∨ execution) ∨ balance < env.maxCost) then
    return .refused
  let st := if execution then { st with senderApproved := true } else st
  unless payment do return .approved state pool st
  -- EIP-8250: an account nonce of `MAX_NONCE_SEQ` or more would overflow.
  if tx.nonceKeys.isEmpty ∧ MAX_NONCE_SEQ ≤ (state.getAccount tx.sender).nonce then return .halted
  -- The state gas of the consumption comes from the pool of the frame, before it.
  let charge := nonceStateGas state tx
  if pool < charge then return .halted
  let pool := pool - charge
  -- Consume the nonce domain, then collect the escrow from the payer.
  match consumeNonceSet fork state tx with
  | .error e => return .aborted e
  | .ok state =>
    match state.setAccountBalance fork target (BitVec.ofNat 256 (balance - env.maxCost)) with
    | .error e => return .aborted e
    | .ok state => return .approved state pool { st with payer := some target }

end EthLib.Execution.Evm
