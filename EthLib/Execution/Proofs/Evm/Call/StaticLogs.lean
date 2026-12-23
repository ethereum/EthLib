module

public import EthLib.Execution.Proofs.Evm.Call.StaticMessage
import EthLib.Execution.Proofs.Evm.Call.StepRules

/-!
# Proofs: a static message emits no logs

A [static call][static] and its descendants emit no contract or [transfer logs][logs].

From Paris, the frame that returns from it holds the logs it started with.

From Hegotá, this needs a frame that may not approve payment.

[static]: https://eips.ethereum.org/EIPS/eip-214#specification
[logs]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7708.md#eth-transfer-logs
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- A static frame keeps both its state and its logs, including across nested calls. -/
private def Preserves (a b : Evm fork Meter) : Prop :=
  StaticTouchStep [] a b ∧ b.substate.logs = a.substate.logs

omit [GasMeter Meter] in
/-- Ordinary steps of a static frame preserve its state and its logs. -/
private theorem preserves_of_static {a b : Evm fork Meter} (h : StaticStep a b) :
    Preserves a b :=
  ⟨.of_staticStep h, h.logs⟩

/-- A static message that cannot approve payment leaves its initial logs and accounts intact. -/
private def PreservesCall (m : Message fork) (s : TransactionState) (ss : Substate) (_ : Meter)
    (b : Evm fork Meter) : Prop :=
  StaticMessage s m → (fork < .hegota ∨ NoPayment m.txEnv) →
    TransactionState.SameOutside [] s b.state ∧ b.state.blockState = s.blockState ∧
      b.substate.logs = ss.logs

/-- On return from a static call the parent has no child logs to append. -/
private theorem preserves_run [LawfulGasMeter Meter]
    -- The frame and the runner for messages below the gas bound.
    {bound : Nat} {runChild : MessageRunner fork Meter bound} {a b : Evm fork Meter}
    -- The frame starts within this gas bound.
    {within : GasMeter.gasHeld a.gas ≤ bound}
    -- Each static child keeps its initial logs and state.
    (hc : RunnerEnsures (ChildRelByKind PreservesCall (fun _ _ _ _ _ => True)) runChild)
    -- The run ends in the given frame.
    (hr : runFrame (step fork) (step_decreases fork) bound runChild a within = .ok b)
    -- The frame is static and, from Hegotá, cannot approve payment.
    (hf : StaticFrame a) (hp : fork < .hegota ∨ NoPayment a.message.txEnv) :
    -- The frame keeps its logs and state.
    Preserves a b := by
  refine rel_runFrame_of_reaches (R := Preserves)
    (Inv := fun e => StaticFrame e ∧ (fork < .hegota ∨ NoPayment e.message.txEnv))
    (fun _ => ⟨.refl _, rfl⟩)
    (fun h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩)
    (fun hi h => ⟨StaticFrame.of_touchStep h.1 hi.1, by rw [h.1.message]; exact hi.2⟩)
    (fun _ _ _ => preserves_of_static (staticStep_exceptionalHalt _ _)) ?_ hc ⟨hf, hp⟩ hr
  intro e result hi _ hs
  have hstep := staticTouchResult_step hi.1.1 hi.1.2.1 hi.1.2.2 hi.2 hs
  cases result with
  | next after => exact preserves_of_static hstep
  | child c m resume =>
    obtain ⟨hs0, hm, henv, hres⟩ := hstep
    intro ended after resumed hcall
    -- A static message is a call, so its induction hypothesis applies.
    unfold ChildRelByKind at hcall
    split at hcall
    · obtain ⟨same, block, logs⟩ := hcall hm (hi.2.imp_right fun p => p.of_frame_eq henv)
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
    -- From Paris, a call does not touch its target on entry.
    (hfork : .paris ≤ fork)
    -- The initial and entry states and the frame at the end of the call.
    {m : Message fork} {s entry : TransactionState} {ss entrySS : Substate} {g : Meter}
    {ended : Evm fork Meter}
    -- The message started with the given entry state.
    (entered : Entered fork m s ss entry entrySS)
    -- Running the code from there preserves the logs and state in a static frame.
    (run : StaticFrame (startFrame m entry entrySS g) → (fork < .hegota ∨ NoPayment m.txEnv) →
      Preserves (startFrame m entry entrySS g) ended) :
    -- The whole message preserves them, whether or not it reverts.
    PreservesCall m s ss g (rollbackOnError s ended) := by
  intro hm hp
  have start : startState fork m s = s := by
    rcases startState_cases m s with ⟨hlt, -⟩ | ⟨-, hs⟩
    · exact absurd hfork (Nat.not_le.mpr hlt)
    · exact hs
  have hentry : TransactionState.SameOutside [] s entry ∧ entry.blockState = s.blockState ∧
      entrySS.logs = ss.logs := by
    unfold Entered at entered
    rw [start] at entered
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

/-- A static message, including all nested calls, returns the logs it started with. -/
theorem processMessage_logs_static [LawfulGasMeter Meter]
    -- The proof carries the state invariant of a static message, which holds from Paris.
    (hfork : .paris ≤ fork)
    -- The message starts from `state` and `substate`, with the meter `meter`.
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas}
    -- The message is a static message of the state.
    (hmsg : StaticMessage state message)
    -- From Hegotá, that invariant also needs a frame that may not approve payment.
    (hp : fork < .hegota ∨ NoPayment message.txEnv) {ended}
    -- The message runs to the frame `ended`.
    (h : processMessage fork message state substate meter held = .ok ended) :
    -- The frame holds the logs of the substate it started with.
    ended.val.substate.logs = substate.logs := by
  -- Induct on message gas, including precompiles and protocol verifiers as possible children.
  have all := processMessage_frame_byKind (fork := fork) (Meter := Meter)
    (F := fun a b => StaticFrame a → (fork < .hegota ∨ NoPayment a.message.txEnv) →
      Preserves a b)
    (Mcall := PreservesCall) (Mcreate := fun _ _ _ _ _ => True)
    (fun hc _ _ run => preserves_run hc run)
    (fun _ _ _ _ _ _ => ⟨.of_sameContext ⟨rfl, rfl, rfl, rfl⟩, rfl⟩)
    (fun _ _ _ run _ _ => preserves_of_static (staticStep_runPrecompile run))
    (fun _ _ _ _ _ => ⟨.of_sameContext ⟨rfl, rfl, rfl, rfl⟩, rfl⟩)
    (fun _ _ _ _ _ => preserves_of_static (staticStep_exceptionalHalt _ _))
    (fun entered run => preserves_call hfork entered run)
    (fun _ _ _ => trivial) message.gas
  exact (all.1 message state substate meter held rfl ended h hmsg hp).2.2

end EthLib.Execution.Evm
