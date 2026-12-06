module

public import EthLib.Execution.Proofs.Evm.Call.MessageCall
public import EthLib.Execution.Proofs.State.Tracker
public import EthLib.Execution.Proofs.Transactions.FirstFrame
public import EthLib.Execution.Proofs.Transactions.Unfold

/-!
# Proofs: a delegation to a precompile address runs no code

A call to an account whose code delegates to a precompile address runs empty code.

It ends with no error and no output, whatever code the state holds at that address.

Source: [EIP-7702, Delegation indicator][eip7702].

[eip7702]: https://eips.ethereum.org/EIPS/eip-7702#delegation-indicator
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
    {code : ByteArray} {output : CallOutput} (hfork : .pectra ≤ fork)
    (htarget : message.target = some target)
    -- The recipient is no protocol verifier, whose code no delegation redirects.
    (plain : isProtocolVerifier fork target = false)
    (hfirst : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first)
    -- The recipient holds code that delegates to `delegate` when its frame starts.
    (hcode : first.state.getCode (first.state.getAccount target).codeHash = .ok code)
    (hdel : delegatedAddress code = some delegate)
    -- The transaction maps `delegate` to a precompile of the fork.
    (hmap : message.txEnv.precompiles delegate = some precompile)
    (hpre : Precompiles.isPrecompile fork precompile.toU256.toNat = true)
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    output.error = none ∧ output.output = .empty := by
  have hpectra : fork ≥ .pectra := hfork
  obtain ⟨done, -, read, meter, code0, -, -, hcode0, hframe⟩ :=
    prepareFirstFrame_call_eq_ok htarget hfirst
  -- The code that the preparation read is the code of the recipient in the frame.
  rcases hframe with ⟨hnone, rfl⟩ | ⟨delegate', meter', code', hsome, -, -, rfl⟩
  · simp only [FirstFrame.ofMeter, State.TransactionState.getAccount_recordAccountRead,
      State.TransactionState.getCode_recordAccountRead] at hcode hcode0
    obtain rfl : code0 = code := Except.ok.inj (hcode0.symm.trans hcode)
    simp [hpectra, hdel, plain] at hnone
  · simp only [FirstFrame.ofMeter, State.TransactionState.getAccount_recordAccountRead,
      State.TransactionState.getCode_recordAccountRead] at hcode hcode0
    obtain rfl : code0 = code := Except.ok.inj (hcode0.symm.trans hcode)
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

end EthLib.Execution.Transactions
