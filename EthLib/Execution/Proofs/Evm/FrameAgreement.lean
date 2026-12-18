module

public import EthLib.Execution.Proofs.Evm.Instructions.FrameData
public import EthLib.Execution.Proofs.State.Agreement

/-!
# Proofs: what a frame transaction reads on agreeing states

APPROVE reads the balance of the payer and the nonce of the sender.

So it reads the same values from two states that agree on sets which hold those reads.

[EIP-8141][eip-8141] defines APPROVE.

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#approve-instruction-0xaa
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 U256)
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.State.TransactionState (AgreesOn)

variable {fork : Base.Fork}

/-! ## The sets that a frame transaction needs -/

/-- In a frame transaction, the account set holds the sender, whose nonce APPROVE reads. -/
def FrameReadsIn (account : Address → Prop) (txEnv : TransactionEnvironment fork) : Prop :=
  ∀ view, txEnv.frame = some view → account view.env.tx.sender

/-- Outside a frame transaction, the sets hold what APPROVE reads. -/
theorem FrameReadsIn.of_none {account : Address → Prop} {txEnv : TransactionEnvironment fork}
    (h : txEnv.frame = none) : FrameReadsIn account txEnv := fun _ hv => by
  rw [h] at hv
  cases hv


/-! ## An approval -/

section Approval

variable {account : Address → Prop} {slot : Address → Bytes32 → Prop}
  {code : Base.Hash32 → Prop} {s1 s2 : TransactionState}

/-- Two agreeing states charge the same state gas for the nonce, when the sets hold the sender. -/
theorem nonceStateGas_congr (h : AgreesOn account slot code s1 s2) {tx : FrameTransaction}
    (hsender : account tx.sender) :
    nonceStateGas s2 tx = nonceStateGas s1 tx := by
  unfold nonceStateGas
  rw [h.isAccountAlive_eq (.inr hsender)]

/-- Two outcomes of an approval that agree.

A refusal or a halt in the first is the same in the second.

An approval in the first is one in the second with agreeing states.

An abort in the first says nothing of the second. -/
def ApprovalAgrees (account : Address → Prop) (slot : Address → Bytes32 → Prop)
    (code : Base.Hash32 → Prop) : ApprovalOutcome → ApprovalOutcome → Prop
  | .refused, o2 => o2 = .refused
  | .halted, o2 => o2 = .halted
  | .aborted _, _ => True
  | .approved state pool st, o2 =>
    ∃ state', o2 = .approved state' pool st ∧ AgreesOn account slot code state state'

/-- Two agreeing states give agreeing approvals.

The sets must hold the payer and the sender. -/
theorem attemptApproval_agrees (h : AgreesOn account slot code s1 s2) {view : FrameView}
    {frame : Frame} (hframe : view.frame? = some frame)
    (htarget : account (view.env.tx.resolveTarget frame)) (hsender : account view.env.tx.sender)
    (pool : Nat) (st : FrameTxState)
    (scope : Nat) :
    ApprovalAgrees account slot code (attemptApproval fork s1 view pool st scope)
      (attemptApproval fork s2 view pool st scope) := by
  have hb := h.getAccount_eq (.inr htarget)
  have hs := h.getAccount_eq (.inr hsender)
  have hg := nonceStateGas_congr h hsender
  unfold attemptApproval
  simp only [Id.run, hframe, hb, hs, hg]
  -- The two approvals take the same branches, up to the increment of the nonce.
  by_cases c1 : scope = 0 ∨ 4 ≤ scope ∨
      scope.testBit 0 = true ∧ (!frame.flags.approvePayment) = true ∨
      scope.testBit 1 = true ∧ (!frame.flags.approveExecution) = true
  · simp only [c1, ↓reduceIte]
    rfl
  simp only [c1, ↓reduceIte]
  split
  · rfl
  split
  · rfl
  split
  · split
    · rfl
    split
    · rfl
    cases hm1 : s1.incrementNonce fork view.env.tx.sender with
    | error e => trivial
    | ok m1 =>
      dsimp only
      cases hb1 : m1.setAccountBalance fork (view.env.tx.resolveTarget frame) (BitVec.ofNat 256
          ((s1.getAccount (view.env.tx.resolveTarget frame)).balance.toNat - view.env.maxCost)) with
      | error e => trivial
      | ok n1 =>
        -- Both increment the nonce alike, then debit the payer alike.
        have rel := h.incrementNonce fork (.inr hsender)
        rw [hm1] at rel
        cases hm2 : s2.incrementNonce fork view.env.tx.sender with
        | error e =>
          rw [hm2] at rel
          exact rel.elim
        | ok m2 =>
          rw [hm2] at rel
          have relb := rel.setAccountBalance fork (.inr htarget) (BitVec.ofNat 256
            ((s1.getAccount (view.env.tx.resolveTarget frame)).balance.toNat - view.env.maxCost))
          rw [hb1] at relb
          cases hb2 : m2.setAccountBalance fork (view.env.tx.resolveTarget frame) (BitVec.ofNat 256
              ((s1.getAccount (view.env.tx.resolveTarget frame)).balance.toNat -
                view.env.maxCost)) with
          | error e =>
            rw [hb2] at relb
            exact relb.elim
          | ok n2 =>
            rw [hb2] at relb
            refine ⟨n2, ?_, relb⟩
            simp only [hb2]
            rfl
  · exact ⟨s2, rfl, h⟩

end Approval

end EthLib.Execution.Evm
