module

public import EthLib.Execution.Proofs.Evm.Call.Escrow
public import EthLib.Execution.Proofs.Evm.FrameApproval

/-!
# Proofs: approvals in a message of a frame transaction

The [approval rules][approve] apply at every call depth, with [rollback][rollback] on failure.

[approve]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#approve-instruction-0xaa
[rollback]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#cross-frame-interactions
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork)
open EthLib.Execution.FrameTransactions (Frame FrameTransaction)
open EthLib.Execution.State (TransactionState)

/-- Any change to either approval must have the permission of the current frame. -/
structure FrameApprovals (tx : FrameTransaction) (f : Frame) (a b : FrameTxState) : Prop where
  /-- Only the sender can approve execution. -/
  execution : b.senderApproved ≠ a.senderApproved →
    b.senderApproved = true ∧ f.flags.approveExecution = true ∧ tx.resolveTarget f = tx.sender
  /-- The target can become payer only once, with execution approved by then. -/
  payment : b.payer ≠ a.payer → a.payer = none ∧ b.payer = some (tx.resolveTarget f) ∧
    f.flags.approvePayment = true ∧ b.senderApproved = true

namespace FrameApprovals

variable {fork : Fork} {tx : FrameTransaction} {f : Frame} {a b c : FrameTxState}

/-- The same approvals need no new permission. -/
theorem refl (a : FrameTxState) : FrameApprovals tx f a a :=
  ⟨fun ne => absurd rfl ne, fun ne => absurd rfl ne⟩

private theorem trans (ab : FrameApprovals tx f a b) (bc : FrameApprovals tx f b c) :
    FrameApprovals tx f a c := by
  constructor
  · intro changed
    by_cases same : c.senderApproved = b.senderApproved
    · rw [same] at changed ⊢
      exact ab.execution changed
    exact bc.execution same
  · intro changed
    by_cases same : c.payer = b.payer
    · rw [same] at changed ⊢
      obtain ⟨none, payer, flag, yes⟩ := ab.payment changed
      refine ⟨none, payer, flag, ?_⟩
      by_cases kept : c.senderApproved = b.senderApproved
      · exact kept.trans yes
      exact (bc.execution kept).1
    obtain ⟨none, payer, flag, yes⟩ := bc.payment same
    refine ⟨?_, payer, flag, yes⟩
    by_cases first : b.payer = a.payer
    · exact first.symm.trans none
    exact (ab.payment first).1

/-- A successful approval enforces the permissions of the frame in the view. -/
theorem of_approved {state state' : TransactionState} {view : FrameView} {pool pool' scope : Nat}
    (h : attemptApproval fork state view pool a scope = .approved state' pool' b)
    (hf : view.frame? = some f) :
    FrameApprovals view.env.tx f a b := by
  obtain ⟨yes, requested⟩ := attemptApproval_approved_sender h hf
  constructor
  · intro changed
    have old := Bool.eq_false_iff.mpr (fun eq => changed (yes.trans eq.symm))
    obtain ⟨flag, -, target, -⟩ := attemptApproval_approved_execution h hf (requested old)
    exact ⟨yes, flag, target⟩
  · intro changed
    cases pay : scope.testBit 0 with
    | false =>
      obtain ⟨-, -, rfl⟩ := attemptApproval_approved_noPayment h pay
      exact absurd rfl changed
    | true =>
      obtain ⟨flag, none, -, -, payer, -⟩ := attemptApproval_approved_payment h hf pay
      exact ⟨none, payer, flag, yes⟩

variable {Meter : Type} [GasMeter Meter] {view : FrameView}

/-- The message keeps the same frame view while its approvals accumulate. -/
private def Within (view : FrameView) (f : Frame) (a b : Evm fork Meter) : Prop :=
  a.message.txEnv.frame = some view →
    b.message.txEnv.frame = some view ∧
    FrameApprovals view.env.tx f a.substate.frame b.substate.frame

omit [GasMeter Meter] in
private theorem rules (hf : view.frame? = some f) :
    FrameStepRules fork (Within (Meter := Meter) view f) where
  trans h₁ h₂ hv := by
    obtain ⟨hv', first⟩ := h₁ hv
    exact ⟨(h₂ hv').1, first.trans (h₂ hv').2⟩
  static h hv := by
    refine ⟨by rw [h.message]; exact hv, fun changed => ?_, fun ne => absurd h.payer ne⟩
    -- A static verification can approve execution alone.
    obtain ⟨_, _, hv', hf', auth⟩ := h.execution.resolve_left changed
    obtain rfl := Option.some.inj (hv.symm.trans hv')
    obtain rfl := Option.some.inj (hf.symm.trans hf')
    exact auth
  sstore _ _ _ _ _ _ hv := ⟨hv, .refl _⟩
  tstore _ _ _ hv := ⟨hv, .refl _⟩
  vouch _ _ _ hv := ⟨hv, .refl _⟩
  log _ _ hs hm _ hv := by rw [hs, hm]; exact ⟨hv, .refl _⟩
  incrementNonce _ _ _ _ hv := ⟨hv, .refl _⟩
  selfDelegate _ _ _ _ _ _ _ hv := ⟨hv, .refl _⟩

private theorem approve {evm after : Evm fork Meter} (hf : view.frame? = some f)
    (h : approveStep evm = .ok after) : Within view f evm after := by
  intro hv
  refine ⟨by rw [(approveStep_eq_ok h).2.1]; exact hv, ?_⟩
  rcases (approveStep_writes_view h).2 with ⟨-, same⟩ | ⟨_, _, _, _, _, hv', -, -, approved⟩
  · rw [same]
    exact .refl _
  obtain rfl := Option.some.inj (hv.symm.trans hv')
  exact of_approved approved hf

/-- Each successful message keeps earlier approvals and adds only those its frame permits. -/
theorem of_processMessage [LawfulGasMeter Meter]
    -- The message, state, substate and gas meter at entry.
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The initial gas fits the message and the call returns a final frame.
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- The call runs to completion.
    (h : processMessage fork message state substate meter held = .ok ended)
    -- The transaction supplies this view.
    (hv : message.txEnv.frame = some view)
    -- The view selects the frame.
    (hf : view.frame? = some f)
    -- The call succeeds.
    (ok : ended.val.error = none) :
    -- The changes to the two approvals respect the permissions of that frame.
    FrameApprovals view.env.tx f substate.frame ended.val.substate.frame := by
  -- Carry the same frame view into every call and creation.
  let r := rules (fork := fork) (Meter := Meter) hf
  let M := fun (msg : Message fork) (_ : TransactionState) (sub : Substate) (_ : Meter)
      (e : Evm fork Meter) => msg.txEnv.frame = some view → e.error = none →
        FrameApprovals view.env.tx f sub.frame e.substate.frame
  refine (processMessage_rel (R := Within view f) (M := M)
    (Inv := fun e => e.message.txEnv.frame = some view)
    r.refl r.trans (fun eq rel => (rel eq).1)
    (fun _ _ _ => r.static (staticStep_exceptionalHalt _ _)) ?_
    (fun _ _ => r.sameContext ⟨rfl, rfl, rfl, rfl⟩)
    (fun pre _ => r.static (staticStep_runPrecompile pre)) ?_ ?_
    message.gas).1 message state substate meter held rfl ended h hv ok
  · intro evm result frame stepOk
    cases result with
    | next after =>
      rcases r.step_of_approve (C := fun _ _ _ => False) (fun h => h.elim)
        (fun _ ha => approve hf ha) stepOk with ⟨-, _, eq, sd⟩ | ⟨-, keeps⟩
      · cases eq
        apply r.selfdestructStep _ sd
        intro a b _ _ finish
        obtain ⟨_, rfl⟩ := finishSelfdestruct_steps finish
        exact fun h => ⟨h, .refl _⟩
      · exact keeps
    | child caller msg resume =>
      have childView : msg.txEnv.frame = some view := by
        rw [(env_of_step_eq_child stepOk).2]
        exact frame
      -- A failed child passes neither approval to its caller.
      obtain ⟨before, after⟩ := r.step_child
        (C := fun a _ b => b.error = none →
          FrameApprovals view.env.tx f a.substate.frame b.substate.frame)
        (fun hc hv => by
          rw [message_incorporateChild, frame_incorporateChild]
          refine ⟨hv, ?_⟩
          split
          · exact hc (Option.isNone_iff_eq_none.mp (by assumption))
          · exact .refl _) stepOk
      exact ⟨before, fun child next res hc => after child next res (hc childView)⟩
  · intro msg s entry sub sub' gas evm enter run frame _
    have approvals := (run frame frame).2
    change FrameApprovals _ _ sub'.frame _ at approvals
    rw [frame_entered enter] at approvals
    unfold rollbackOnError
    split <;> exact approvals
  · intro msg s prepared sub gas evm after _ call deposit frame success
    rcases depositCode_cases_error deposit with ⟨-, failed⟩ | ⟨ran, -, same, -⟩
    · exact absurd success failed
    rw [same]
    exact call frame ran

end FrameApprovals

end EthLib.Execution.Evm
