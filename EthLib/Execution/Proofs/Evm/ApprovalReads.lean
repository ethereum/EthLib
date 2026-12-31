module

public import EthLib.Execution.Evm.FrameApproval
public import EthLib.Execution.Proofs.State.ReadMap

/-!
# Recorded reads and approval

Changing the record of reads preserves [APPROVE][approve] and its payment.

[approve]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#approve-instruction-0xaa
-/

@[expose] public section

namespace EthLib.Execution.State.ReadMap

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.FrameTransactions

/-- Change only the recorded reads of a successful approval. -/
def mapApproval (r : ReadMap) : ApprovalOutcome → ApprovalOutcome
  | .approved s pool st => .approved (r.state s) pool st
  | .refused => .refused
  | .halted => .halted
  | .aborted err => .aborted err

/-- Approval checks balances and the nonce independently of the recorded reads. -/
theorem attemptApproval_state (r : ReadMap) (fork : Fork) (s : TransactionState) (w : FrameView)
    (pool : Nat) (st : FrameTxState) (scope : Nat) :
    attemptApproval fork (r.state s) w pool st scope =
      r.mapApproval (attemptApproval fork s w pool st scope) := by
  have account (a : Address) : (r.state s).getAccount a = s.getAccount a := rfl
  have gas : nonceStateGas (r.state s) w.env.tx = nonceStateGas s w.env.tx := rfl
  -- All checks before the nonce increment take the same branches.
  simp only [attemptApproval, Id.run, account, gas, ReadMap.incrementNonce_state]
  cases w.frame? with
  | none => rfl
  | some f =>
    dsimp only
    iterate 6 (split <;> try rfl)
    cases s.incrementNonce fork w.env.tx.sender with
    | error => rfl
    | ok next =>
      simp only [Functor.map, Except.map, ReadMap.setAccountBalance_state]
      generalize next.setAccountBalance fork _ _ = paid
      cases paid <;> rfl

end EthLib.Execution.State.ReadMap
