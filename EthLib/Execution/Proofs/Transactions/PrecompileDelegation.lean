module

public import EthLib.Execution.Proofs.Evm.Call.MessageCall
public import EthLib.Execution.Proofs.State.Tracker
public import EthLib.Execution.Proofs.Transactions.FirstFrame
public import EthLib.Execution.Proofs.Transactions.Unfold

/-!
# Proofs: a delegation to a precompile address or a protocol verifier runs no code

A call to an account whose code delegates to a precompile address runs empty code.

It ends with no error and no output, whatever code the state holds at that address.

From Hegotá, a delegation to a protocol verifier is followed the same way, and runs no code either.

Sources: [EIP-7702, Delegation indicator][eip7702] and [EIP-8141, Protocol verifiers][eip8141].

[eip7702]: https://eips.ethereum.org/EIPS/eip-7702#delegation-indicator
[eip8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#protocol-verifiers
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {chainId : Nat}
  {message : Message fork} {state : State.TransactionState} {substate : Substate}
  {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}

/-- A call whose recipient delegates to a precompile address ends with no error and no output. -/
theorem processMessageCall_of_delegatedPrecompile {target delegate precompile : Address}
    {code : ByteArray} {output : CallOutput}
    -- The fork is Pectra or later.
    (hfork : .pectra ≤ fork)
    -- The message is a call to the recipient `target`, not a creation.
    (htarget : message.target = some target)
    -- The recipient is no protocol verifier, whose code no delegation redirects.
    (plain : isProtocolVerifier fork target = false)
    -- The first frame of the message is prepared without error as `first`.
    (hfirst : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first)
    -- The recipient holds the code `code` when its frame starts.
    (hcode : first.state.getCode (first.state.getAccount target).codeHash = .ok code)
    -- The code after native frame dispatch must delegate to `delegate`.
    (hdel : delegatedAddress fork (firstFrameCode fork message.txEnv.frame.isSome target code) =
      some delegate)
    -- The transaction maps `delegate` to the address `precompile`.
    (hmap : message.txEnv.precompiles delegate = some precompile)
    -- The address `precompile` is a precompile of the fork.
    (hpre : Precompiles.isPrecompile fork precompile.toU256.toNat = true)
    -- The message call returns the output `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    -- The output holds no data.
    output.error = none ∧ output.output = .empty := by
  have hpectra : fork ≥ .pectra := hfork
  obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htarget hfirst
  -- Name the read of the code of the recipient, as the rest of the proof rewrites it.
  have hcode0 := run.codeOk
  -- Split on the frame, whose code read is the code of the recipient in the frame.
  revert hcode hfirst
  refine run.result_of (fun hnone _ hcode => ?_) fun delegate' _ hsome hfirst hcode => ?_
  · -- Without a delegate, the code of the recipient names none, against the hypothesis.
    simp only [FirstFrame.ofMeter, State.TransactionState.getAccount_recordAccountRead,
      State.TransactionState.getCode_recordAccountRead] at hcode hcode0
    rw [Except.ok.inj (hcode0.symm.trans hcode)] at hnone
    simp [hpectra, hdel, plain] at hnone
  · -- With a delegate, the code of the recipient names it, so it is `delegate`.
    simp only [FirstFrame.ofMeter, State.TransactionState.getAccount_recordAccountRead,
      State.TransactionState.getCode_recordAccountRead] at hcode hcode0
    rw [Except.ok.inj (hcode0.symm.trans hcode)] at hsome
    obtain rfl : delegate' = delegate := by simpa [hpectra, hdel, plain] using hsome.symm
    rw [processMessageCall_unfold, hfirst] at h
    simp only [htarget] at h
    obtain ⟨⟨evm, within⟩, hrun, h⟩ := bind_ok_iff.mp h
    obtain ⟨herror, houtput, -⟩ := Evm.processMessage_of_disablePrecompiles
      (by exact precompileAddress_of_precompiles rfl hmap hpre) (by rfl) hrun
    have herror : evm.error = none := herror
    have houtput : evm.output = .empty := houtput
    cases h
    simp [CallOutput.ofFrame, herror, houtput]

/-- A call whose recipient delegates to a protocol verifier follows the delegation and runs no code.

Its frame runs at the address of the verifier, and it ends with no error and no output. -/
theorem processMessageCall_of_delegatedVerifier {target delegate : Address}
    {code : ByteArray} {output : CallOutput} (hfork : .pectra ≤ fork)
    (htarget : message.target = some target)
    -- The recipient is no protocol verifier, whose code no delegation redirects.
    (plain : isProtocolVerifier fork target = false)
    (hfirst : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first)
    -- The recipient holds code that delegates to `delegate` when its frame starts.
    (hcode : first.state.getCode (first.state.getAccount target).codeHash = .ok code)
    (hdel : delegatedAddress fork code = some delegate)
    -- The delegate is a protocol verifier.
    (hverifier : isProtocolVerifier fork delegate = true)
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    first.message.codeAddress = some delegate ∧ first.message.disablePrecompiles = true ∧
      output.error = none ∧ output.output = .empty := by
  have hpectra : fork ≥ .pectra := hfork
  -- The default account is distinct from both protocol verifiers.
  have plainCode : firstFrameCode fork message.txEnv.frame.isSome target code = code := by
    apply firstFrameCode_eq_of_ne_default
    rw [hdel]
    intro h
    rw [Option.some.inj h] at hverifier
    have hne : protocolVerifierAddresses.contains FrameTransactions.DEFAULT_ACCOUNT = false :=
      by decide
    unfold isProtocolVerifier at hverifier
    rw [hne, Bool.and_false] at hverifier
    cases hverifier
  obtain ⟨done, -, read, meter, code0, -, -, hcode0, hframe⟩ :=
    prepareFirstFrame_call_eq_ok htarget hfirst
  rcases hframe with ⟨hnone, rfl⟩ | ⟨delegate', meter', code', hsome, -, -, rfl⟩
  · simp only [FirstFrame.ofMeter, State.TransactionState.getAccount_recordAccountRead,
      State.TransactionState.getCode_recordAccountRead] at hcode hcode0
    obtain rfl : code0 = code := Except.ok.inj (hcode0.symm.trans hcode)
    simp [hpectra, plainCode, hdel, plain] at hnone
  · simp only [FirstFrame.ofMeter, State.TransactionState.getAccount_recordAccountRead,
      State.TransactionState.getCode_recordAccountRead] at hcode hcode0
    obtain rfl : code0 = code := Except.ok.inj (hcode0.symm.trans hcode)
    obtain rfl : delegate' = delegate := by simpa [hpectra, plainCode, hdel, plain] using hsome.symm
    rw [processMessageCall_unfold, hfirst] at h
    simp only [htarget] at h
    obtain ⟨⟨evm, within⟩, hrun, h⟩ := bind_ok_iff.mp h
    obtain ⟨herror, houtput, -⟩ := Evm.processMessage_of_verifierDelegate (by rfl) hverifier
      (by rfl) hrun
    have herror : evm.error = none := herror
    have houtput : evm.output = .empty := houtput
    cases h
    simp [FirstFrame.ofMeter, CallOutput.ofFrame, herror, houtput]

end EthLib.Execution.Transactions
