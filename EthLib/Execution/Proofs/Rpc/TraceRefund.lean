module

public import EthLib.Execution.Proofs.Rpc.Trace
public import EthLib.Execution.Proofs.Transactions.FailedSetCodeRefund

/-!
# Proofs: the authorization refund in the opcode trace

Up to BPO5, the opcode logger holds the refund of the authorizations of a call.

It is the refund that the first frame of the call starts with.

For a failed set-code transaction, it is the refund that the final writes give.
-/

namespace EthLib.Execution.Rpc

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Transactions
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.State.TransactionState (ofBlock)

variable {fork : Fork}

/-- The traced call keeps the refund of the authorizations that its first frame starts with. -/
private theorem authorizationRefund_processMessageCallWith (config : TraceConfig) {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {paid : Std.ExtTreeSet Address} {auths : List Authorization} {first : FirstFrame fork Nat}
    {to : Address} {tracer : Tracer} {r : CallOutput × Tracer}
    -- The message calls an address.
    (hto : message.target = some to)
    -- Preparation gives the first frame.
    (hfirst : prepareFirstFrame chainId message state substate auths paid = .ok first)
    -- The traced call succeeds.
    (h : processMessageCallWith (Meter := Nat) (M := StateT Tracer (Except EvmError))
      (fun event => modify (Tracer.observe config event)) chainId message state substate auths
      paid (fun refund => modify (Tracer.authorize refund)) tracer = .ok r) :
    -- The tracer at the end holds the refund of the first frame.
    r.2.authorizationRefund = first.refund := by
  rw [processMessageCallWith, hfirst] at h
  dsimp only at h
  obtain ⟨⟨_, s⟩, hs, h⟩ := stateT_bind_eq_ok h
  cases hs
  simp only [hto] at h
  obtain ⟨⟨evm, t⟩, run, rest⟩ := stateT_bind_eq_ok h
  cases rest
  exact processMessageWith_inv_of (fun _ => True)
    (fun t : Tracer => t.authorizationRefund = first.refund) (Tracer.observe config)
    (fun e r s _ _ h => (record_authorizationRefund config e r s).trans h)
    (fun _ _ h => h) (fun _ _ _ _ _ _ _ _ => trivial) trivial _ _ _ _ rfl run

/-- Up to BPO5, the opcode trace of a call records the refund that its first frame starts with. -/
theorem authorizationRefund_traceRun
    -- Before Glamsterdam, the trace runs with one counter of gas.
    (hf : fork < .glamsterdam) (config : TraceConfig)
    -- The environment, the block state, the inclusion record and the transaction.
    {env : BlockEnvironment fork} {block : BlockState} {included : Included} {tx : Transaction}
    -- The target, the state after the purchase, the message, the first frame and the recipient.
    {target : Address} {bought : TransactionState} {message : Message fork}
    {first : FirstFrame fork Nat} {to : Address}
    -- The output and the tracer at the end.
    {out : TransactionOutput} {tracer : Tracer}
    -- The message goes to `target`.
    (htarget : messageTarget included.sender
      ((ofBlock block).getAccount included.sender).nonce.toNat tx = .ok target)
    -- The sender buys the gas, which gives the state `bought`.
    (hbought : buyGas env (ofBlock block) included.sender tx = .ok bought)
    -- The message gets the execution gas of the allocation.
    (hmessage : transactionMessage env
      { origin := included.sender, gasPrice := included.gasPrice,
        blobVersionedHashes := fun _ => tx.blobHashes } included.sender target
      (allocateGas fork tx included.intrinsicGas).execution tx = .ok message)
    -- The transaction calls an address.
    (hto : tx.to = some to)
    -- Preparation gives the first frame.
    (hfirst : transactionFirstFrame Nat tx env included bought target message = .ok first)
    -- The trace returns `out` and `tracer`.
    (htrace : traceRun config env block included tx = .ok (out, tracer)) :
    -- The tracer holds the refund of the first frame.
    tracer.authorizationRefund = first.refund := by
  have hnot : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt hf
  simp only [traceRun, StateT.run, processTransactionWith, withForkMeter, hnot, ↓reduceIte,
    runTransactionWith] at htrace
  obtain ⟨_, ha, htrace⟩ := liftExcept_bind_eq_ok htrace
  cases ha.symm.trans htarget
  obtain ⟨_, hb, htrace⟩ := liftExcept_bind_eq_ok htrace
  cases hb.symm.trans (mapError_ok_iff.mpr hbought)
  obtain ⟨_, hm, htrace⟩ := liftExcept_bind_eq_ok htrace
  cases hm.symm.trans hmessage
  obtain ⟨⟨output, post⟩, hcall, htrace⟩ := stateT_bind_eq_ok htrace
  have saved := authorizationRefund_processMessageCallWith config
    (message := { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir })
    ((target_transactionMessage hmessage).1.trans hto) hfirst hcall
  -- The settlement and the deletions are lifted, so they keep the tracer.
  obtain ⟨⟨_, settled⟩, hs, htrace⟩ := stateT_bind_eq_ok htrace
  obtain ⟨⟨_, final⟩, hd, htrace⟩ := stateT_bind_eq_ok htrace
  have last : tracer = final := (congrArg Prod.snd (Except.ok.inj htrace)).symm
  rw [last, stateT_liftExcept_state hd, stateT_liftExcept_state hs]
  exact saved

/-- Up to BPO5, the trace of a failed set-code transaction records the refund of its writes. -/
theorem authorizationRefund_traceRun_of_failed_setCode
    -- Before Glamsterdam, authorizations earn a refund for existing accounts.
    (hf : fork < .glamsterdam) (config : TraceConfig)
    -- The environment, the block state, the gas used so far and the set-code transaction.
    {env : BlockEnvironment fork} {block : BlockState} {used : BlockGas}
    {tx : SetCodeTransaction} {included : Included} {out : TransactionOutput} {tracer : Tracer}
    -- The transaction passes inclusion with its recovered sender.
    (hi : checkInclusion env.chainId env used (.ofBlock block) (.setCode tx) = .ok included)
    -- The trace returns `out` and `tracer`.
    (htrace : traceRun config env block included (.setCode tx) = .ok (out, tracer))
    -- The output reports a failed call.
    (he : out.error.isSome = true) :
    -- The tracer holds the refund read from the nonce rises in the writes of the output.
    tracer.authorizationRefund = failedSetCodeRefund block included.sender out := by
  -- The trace gives the output of the plain run.
  have hr := traceRun_output config env block included (.setCode tx) some {}
  rw [htrace] at hr
  obtain ⟨target, bought, message, first, htarget, hbought, hmessage, hfirst, hrefund⟩ :=
    refund_transactionFirstFrame_of_failed_setCode hf hi hr.symm he
  exact (authorizationRefund_traceRun hf config htarget hbought hmessage rfl hfirst htrace).trans
    hrefund

end EthLib.Execution.Rpc
