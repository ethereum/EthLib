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
    {code : ByteArray} {output : CallOutput}
    -- The fork is Pectra or later.
    (hfork : .pectra ≤ fork)
    -- The message is a call to the recipient `target`, not a creation.
    (htarget : message.target = some target)
    -- The first frame of the message is prepared without error as `first`.
    (hfirst : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first)
    -- The recipient holds the code `code` when its frame starts.
    (hcode : first.state.getCode (first.state.getAccount target).codeHash = .ok code)
    -- That code is a delegation indicator that delegates to `delegate`.
    (hdel : delegatedAddress code = some delegate)
    -- No precompile runs over the delegation at the recipient, as in every block.
    (hfollow : precompileOverDelegation message.txEnv target = false)
    -- The transaction maps `delegate` to the address `precompile`.
    (hmap : message.txEnv.precompiles delegate = some precompile)
    -- The address `precompile` is a precompile of the fork.
    (hpre : Precompiles.isPrecompile fork precompile.toU256.toNat = true)
    -- The message call returns the output `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    -- The output holds no error.
    output.error = none ∧
      -- The output holds no data.
      output.output = .empty := by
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
    simp [delegateOf, hpectra, hdel, hfollow] at hnone
  · -- With a delegate, the code of the recipient names it, so it is `delegate`.
    simp only [FirstFrame.ofMeter, State.TransactionState.getAccount_recordAccountRead,
      State.TransactionState.getCode_recordAccountRead] at hcode hcode0
    rw [Except.ok.inj (hcode0.symm.trans hcode)] at hsome
    obtain rfl : delegate' = delegate := by
      simpa [delegateOf, hpectra, hdel, hfollow] using hsome.symm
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
