module

public import EthLib.Execution.Proofs.Blocks.SystemCall.PqEncoding
public import EthLib.Execution.Proofs.Evm.Call.StaticMessage
import EthLib.Execution.Proofs.Evm.Call.StepRules
import EthLib.Execution.Proofs.Evm.Logic.Call
import EthLib.Execution.Proofs.Evm.Call.OutputSize
import EthLib.Execution.Proofs.Evm.Call.StaticLogs

/-!
# Proofs: the static call to the leanXMSS verifier

Both [registration contracts][eip] check the response even when the verifier has no code.

The static call and its descendants emit no logs.

Its output length fits the word that RETURNDATASIZE pushes.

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
theorem verifier_message {state : TransactionState}
    (hcode : state.getCode (state.getAccount msg.currentTarget).codeHash = .ok msg.code)
    (htarget : msg.target = some LEANXMSS_VERIFIER_ADDRESS) (hstatic : msg.isStatic = true)
    (hvalue : msg.value = 0) : StaticMessage state msg := by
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
  exact processMessage_logs_static (by decide) (verifier_message hcode htarget hstatic hvalue)
    (.inr hp) hr

/-- The output of the verifier fits RETURNDATASIZE under every lawful meter. -/
theorem verifier_output_size_of_processMessage {Meter : Type} [GasMeter Meter]
    -- The message runs under a lawful gas meter.
    [LawfulGasMeter Meter] {state : TransactionState} {substate : Substate}
    -- The verifier runs to a frame, possibly with an error.
    {ended : { evm : Evm .hegota Meter // GasMeter.gasHeld evm.gas ≤ msg.gas }}
    -- The child starts with the gas and reservoir of its own message.
    (hr : processMessage .hegota msg state substate = .ok ended)
    -- The verifier address runs ordinary bytecode.
    (haddr : msg.codeAddress = some LEANXMSS_VERIFIER_ADDRESS)
    -- The precompile table does not redirect it.
    (hroute : msg.txEnv.precompiles = some) :
    -- The full output length fits a word.
    ended.val.output.size < 2 ^ 256 := by
  have hp : precompileAddress .hegota msg = none := by
    rw [precompileAddress, haddr, hroute]
    decide +kernel
  have plain : msg.codeAddress.filter (isProtocolVerifier .hegota) = none := by
    rw [haddr]
    decide +kernel
  rw [processMessage_unfold] at hr
  obtain ⟨last, run, rfl⟩ := EthLib.Base.map_ok_iff.mp hr
  -- The rollback changes no output bytes.
  change (rollbackOnError state last.val).output.size < _
  suffices last.val.output.size < 2 ^ 256 by unfold rollbackOnError; split <;> exact this
  dsimp only at run
  split at run
  all_goals
    obtain ⟨_, -, run⟩ := EthLib.Base.bind_ok_iff.mp run
    simp only [plain, hp] at run
    split at run
    · cases run
    · rename_i after hrun
      cases run
      exact output_size_lt_of_runFrame hrun (show 0 < 2 ^ 256 by decide)

/-- Without a precompile override the verifier returns a length that fits RETURNDATASIZE. -/
theorem verifier_output_size {caller child : Evm .hegota Nat} {msg : Message .hegota}
    (h : VerifierRun caller msg child) (haddr : msg.codeAddress = some LEANXMSS_VERIFIER_ADDRESS)
    (hroute : msg.txEnv.precompiles = some) : child.output.size < 2 ^ 256 := by
  obtain ⟨ended, hr, rfl⟩ := EthLib.Base.map_ok_iff.mp h
  exact verifier_output_size_of_processMessage hr haddr hroute

end EthLib.Execution.Blocks.PqRegistrations
