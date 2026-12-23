module

public import EthLib.Execution.Proofs.Blocks.SystemCall.PqEncoding
public import EthLib.Execution.Proofs.Evm.Call.StaticMessage
import EthLib.Execution.Proofs.Evm.Call.StepRules
import EthLib.Execution.Proofs.Evm.Logic.Call

/-!
# Proofs: the static call to the leanXMSS verifier

Both [registration contracts][eip] check the response even when the verifier has no code.

The [static call][static] and its descendants emit no contract or [transfer logs][logs].

[static]: https://eips.ethereum.org/EIPS/eip-214#specification
[logs]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7708.md#eth-transfer-logs

[eip]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#add-pq-registration-request
-/

@[expose] public section

namespace EthLib.Execution.Blocks.PqRegistrations

open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)

/-- Run the callee with the single gas counter and its own logs, keeping its error and output. -/
def VerifierRun (caller : Evm .hegota Nat) (msg : Message .hegota) (child : Evm .hegota Nat) :
    Prop :=
  (processMessage .hegota msg caller.state caller.substate.child (Meter := Nat)).map Subtype.val =
    .ok child

variable {caller child : Evm .hegota Nat} {msg : Message .hegota}

/-- The verifier runs in static mode at the account that supplied its code. -/
private theorem verifier_message
    (hcode : caller.state.getCode (caller.state.getAccount msg.currentTarget).codeHash =
      .ok msg.code)
    (htarget : msg.target = some LEANXMSS_VERIFIER_ADDRESS) (hstatic : msg.isStatic = true)
    (hvalue : msg.value = 0) : StaticMessage caller.state msg := by
  refine ⟨hstatic, by simp [htarget], ?_, fun _ ne => absurd hvalue ne⟩
  intro nonempty heq
  rw [heq, TransactionState.getCode, ite_eq_left rfl, Except.ok.injEq] at hcode
  exact nonempty (by rw [← hcode]; rfl)

/-- The static verifier can record reads but keeps every account and both kinds of storage. -/
theorem verifier_static
    -- The interpreter returned a frame for the verifier call.
    (h : VerifierRun caller msg child)
    -- The contract calls the code of the verifier account directly.
    (hcode : caller.state.getCode (caller.state.getAccount msg.currentTarget).codeHash =
      .ok msg.code)
    -- The target is the leanXMSS verifier.
    (htarget : msg.target = some LEANXMSS_VERIFIER_ADDRESS)
    -- STATICCALL sets the static flag and sends no ether.
    (hstatic : msg.isStatic = true) (hvalue : msg.value = 0)
    -- The transaction frame cannot approve a payment.
    (hp : NoPayment msg.txEnv) :
    -- Account and storage reads agree with the state before the call.
    TransactionState.SameOutside [] caller.state child.state := by
  obtain ⟨ended, hr, rfl⟩ := EthLib.Base.map_ok_iff.mp h
  exact processMessage_sameOutside_static (by decide)
    (verifier_message hcode htarget hstatic hvalue) (.inr hp) hr

/-- An empty verifier account returns no bytes even though the call succeeds. -/
theorem verifier_no_code
    -- The interpreter returned a frame for the verifier call.
    (h : VerifierRun caller msg child)
    -- The code address is the leanXMSS verifier.
    (haddr : msg.codeAddress = some LEANXMSS_VERIFIER_ADDRESS)
    -- No simulation remaps this address to a precompile.
    (hroute : msg.txEnv.precompiles = some)
    -- The verifier account has no code.
    (hempty : msg.code = .empty) :
    -- The success flag alone cannot establish that the proof passed.
    child.error = none ∧ child.output = .empty := by
  obtain ⟨ended, hr, rfl⟩ := EthLib.Base.map_ok_iff.mp h
  refine processMessage_of_empty hempty ?_ ?_ hr
  · rw [precompileAddress, haddr, hroute]
    decide +kernel
  · rw [haddr]
    decide +kernel

/-- A static frame keeps both its state and its logs, including across nested calls. -/
private def Preserves (a b : Evm .hegota Nat) : Prop :=
  StaticTouchStep [] a b ∧ b.substate.logs = a.substate.logs

/-- Ordinary steps of a static frame preserve its state and its logs. -/
private theorem preserves_of_static {a b : Evm .hegota Nat} (h : StaticStep a b) :
    Preserves a b :=
  ⟨.of_staticStep h, h.logs⟩

/-- A static message that cannot approve payment leaves its initial logs and accounts intact. -/
private def PreservesCall (m : Message .hegota) (s : TransactionState) (ss : Substate) (_ : Nat)
    (b : Evm .hegota Nat) : Prop :=
  StaticMessage s m → NoPayment m.txEnv →
    TransactionState.SameOutside [] s b.state ∧ b.state.blockState = s.blockState ∧
      b.substate.logs = ss.logs

/-- On return from a static call the parent has no child logs to append. -/
private theorem preserves_run
    -- The frame and the runner for messages below the gas bound.
    {bound : Nat} {runChild : MessageRunner .hegota Nat bound} {a b : Evm .hegota Nat}
    -- The frame starts within this gas bound.
    {within : GasMeter.gasHeld a.gas ≤ bound}
    -- Each static child keeps its initial logs and state.
    (hc : RunnerEnsures (ChildRelByKind PreservesCall (fun _ _ _ _ _ => True)) runChild)
    -- The run ends in the given frame.
    (hr : runFrame (step .hegota) (step_decreases .hegota) bound runChild a within = .ok b)
    -- The frame is static and cannot approve payment.
    (hf : StaticFrame a) (hp : NoPayment a.message.txEnv) :
    -- The frame keeps its logs and state.
    Preserves a b := by
  refine rel_runFrame_of_reaches (R := Preserves)
    (Inv := fun e => StaticFrame e ∧ NoPayment e.message.txEnv)
    (fun _ => ⟨.refl _, rfl⟩)
    (fun h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩)
    (fun hi h => ⟨StaticFrame.of_touchStep h.1 hi.1, by rw [h.1.message]; exact hi.2⟩)
    (fun _ _ _ => preserves_of_static (staticStep_exceptionalHalt _ _)) ?_ hc ⟨hf, hp⟩ hr
  intro e result hi _ hs
  have hstep := staticTouchResult_step hi.1.1 hi.1.2.1 hi.1.2.2 (.inr hi.2) hs
  cases result with
  | next after => exact preserves_of_static hstep
  | child c m resume =>
    obtain ⟨hs0, hm, henv, hres⟩ := hstep
    intro ended after resumed hcall
    -- A static message is a call, so its induction hypothesis applies.
    unfold ChildRelByKind at hcall
    split at hcall
    · obtain ⟨same, block, logs⟩ := hcall hm (hi.2.of_frame_eq henv)
      refine ⟨hres [] ended after resumed (.of_sameOutside same) block (by simp), ?_⟩
      have hempty : ended.substate.logs = #[] := logs
      rw [(sameContext_of_step_eq_child hs resumed).substate, ← hs0.logs]
      cases he : ended.error with
      | none => rw [(incorporateChild_of_success he).1, hempty, Array.append_empty]
      | some _ => exact (incorporateChild_of_error (by simp [he])).1
    · have := hm.2.1
      simp_all

/-- A static call keeps the logs across entry, execution and rollback. -/
private theorem preserves_call
    -- The initial and entry states and the frame at the end of the call.
    {m : Message .hegota} {s entry : TransactionState} {ss entrySS : Substate} {g : Nat}
    {ended : Evm .hegota Nat}
    -- The message started with the given entry state.
    (entered : Entered .hegota m s ss entry entrySS)
    -- Running the code from there preserves the logs and state in a static frame.
    (run : StaticFrame (startFrame m entry entrySS g) → NoPayment m.txEnv →
      Preserves (startFrame m entry entrySS g) ended) :
    -- The whole message preserves them, whether or not it reverts.
    PreservesCall m s ss g (rollbackOnError s ended) := by
  intro hm hp
  have hentry : TransactionState.SameOutside [] s entry ∧ entry.blockState = s.blockState ∧
      entrySS.logs = ss.logs := by
    rcases entered with ⟨-, rfl, rfl⟩ | ⟨transfer, moved, rfl⟩
    · exact ⟨.refl _ _, rfl, rfl⟩
    -- In a static frame a nonzero transfer can only be to oneself, which emits no log.
    obtain ⟨self, hcode⟩ := hm.2.2.2 transfer.1 transfer.2
    rw [self] at moved
    refine ⟨TransactionState.sameOutside_moveEther_self hcode moved,
      TransactionState.blockState_moveEther moved, ?_⟩
    simp [pushTransferLog, self]
  obtain ⟨same, block, logs⟩ := hentry
  obtain ⟨kept, hlogs⟩ := run (StaticFrame.start (.of_sameOutside same hm) _ _) hp
  have hb := kept.blockState.trans block
  rcases rollbackOnError_cases s ended with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr]
  · exact ⟨TransactionState.sameOutside_restoreTxState hb, hb, hlogs.trans logs⟩
  · exact ⟨same.trans kept.state.1, hb, hlogs.trans logs⟩

/-- The verifier, including all nested calls, emits no logs. -/
theorem verifier_logs
    -- The interpreter returned a frame for the verifier call.
    (h : VerifierRun caller msg child)
    -- The message executes the code of its target directly.
    (hcode : caller.state.getCode (caller.state.getAccount msg.currentTarget).codeHash =
      .ok msg.code)
    -- The target is the leanXMSS verifier.
    (htarget : msg.target = some LEANXMSS_VERIFIER_ADDRESS)
    -- STATICCALL sets the static flag and sends no ether.
    (hstatic : msg.isStatic = true) (hvalue : msg.value = 0)
    -- The transaction frame cannot approve a payment.
    (hp : NoPayment msg.txEnv) :
    -- The child contributes no logs to the caller.
    child.substate.logs = #[] := by
  obtain ⟨ended, hr, rfl⟩ := EthLib.Base.map_ok_iff.mp h
  -- Induct on message gas, including precompiles and protocol verifiers as possible children.
  have all := processMessage_frame_byKind (fork := .hegota) (Meter := Nat)
    (F := fun a b => StaticFrame a → NoPayment a.message.txEnv → Preserves a b)
    (Mcall := PreservesCall) (Mcreate := fun _ _ _ _ _ => True)
    (fun hc _ _ run => preserves_run hc run)
    (fun _ _ _ _ _ _ => ⟨.of_sameContext ⟨rfl, rfl, rfl, rfl⟩, rfl⟩)
    (fun _ _ _ run _ _ => preserves_of_static (staticStep_runPrecompile run))
    (fun _ _ _ _ _ => ⟨.of_sameContext ⟨rfl, rfl, rfl, rfl⟩, rfl⟩)
    (fun _ _ _ _ _ => preserves_of_static (staticStep_exceptionalHalt _ _))
    (fun entered run => preserves_call entered run)
    (fun _ _ _ => trivial) msg.gas
  exact (all.1 msg caller.state caller.substate.child _ _ rfl ended hr
    (verifier_message hcode htarget hstatic hvalue) hp).2.2

end EthLib.Execution.Blocks.PqRegistrations
