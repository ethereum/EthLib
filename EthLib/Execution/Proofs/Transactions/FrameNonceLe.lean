module

public import EthLib.Execution.Proofs.Transactions.FramePaid
public import EthLib.Execution.Proofs.Transactions.NoAccount
public import EthLib.Execution.Proofs.Transactions.ProofFrame
import EthLib.Execution.Proofs.Evm.Call.Escrow

/-!
# Proofs: a frame transaction raises its sender's nonce

No nonce falls, and a payment that survives rollback consumes the sender's nonce.

See [EIP-8141, APPROVE][approve] and [Behavior][behavior], with [SENDALL][sendall] from Hegotá.

[approve]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#approve-instruction-0xaa
[behavior]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#behavior
[sendall]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-4758.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork}

/-- Every nonce of `start` is at most that of the state, and the state sits on the same block. -/
def FrameNonceLe (start state : TransactionState) : Prop :=
  NonceLe start state ∧ state.blockState = start.blockState

/-- A change that keeps the accounts and the block keeps the order of nonces. -/
private theorem FrameNonceLe.of_getAccountOptional {start state state' : TransactionState}
    (h : ∀ address, state'.getAccountOptional address = state.getAccountOptional address)
    (hp : state'.blockState = state.blockState) (valid : FrameNonceLe start state) :
    FrameNonceLe start state' :=
  ⟨valid.1.trans (NonceLe.of_getAccountOptional h), hp.trans valid.2⟩

/-- Each step of a frame transaction keeps or raises every nonce of `start`, on the same block. -/
theorem frameSteps_nonceLe (start : TransactionState) {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} :
    FrameSteps fork blockEnv env gasPrice precompiles (FrameNonceLe start) where
  read _ valid := FrameNonceLe.of_getAccountOptional (fun _ => rfl) rfl valid
  storageRead _ _ valid := FrameNonceLe.of_getAccountOptional (fun _ => rfl) rfl valid
  vouch _ _ _ valid := FrameNonceLe.of_getAccountOptional (fun _ => rfl) rfl valid
  clearTransient valid := FrameNonceLe.of_getAccountOptional (fun _ => rfl) rfl valid
  withReads valid _ := FrameNonceLe.of_getAccountOptional (fun _ => rfl) rfl valid
  claim valid h :=
    have hc := proveClaim_sameWrites h
    FrameNonceLe.of_getAccountOptional (hc.1.getAccountOptional hc.2.1) hc.2.1 valid
  approve _ valid h := by
    -- An approval raises a nonce and sets a balance.
    have keeps : FrameNonceLe _ _ := rel_of_approved_guarded (P := FrameNonceLe)
      (fun _ => ⟨NonceLe.refl _, rfl⟩) (fun hab hbc => ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩)
      (fun guard h =>
        ⟨nonceLe_incrementNonce guard h, TransactionState.blockState_incrementNonce h⟩)
      (fun h => ⟨nonceLe_setAccountBalance h, TransactionState.blockState_setAccountBalance h⟩) h
    exact ⟨valid.1.trans keeps.1, keeps.2.trans valid.2⟩
  call valid hprep hrun := by
    -- The first frame only records reads.
    have keeps : FrameNonceLe _ _ := framePrepare_rel (R := FrameNonceLe)
      (fun _ => ⟨NonceLe.refl _, rfl⟩) (fun hab hbc => ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩)
      (fun _ _ => ⟨NonceLe.of_getAccountOptional fun _ => rfl, rfl⟩) hprep
    exact ⟨(valid.1.trans keeps.1).trans fun address => nonce_le_processMessage hrun address,
      (blockState_processMessage hrun).trans (keeps.2.trans valid.2)⟩
  writePending _ _ _ _ valid :=
    -- The write of pending code only adopts code hashes.
    ⟨(TransactionState.writePendingCode_induction (P := NonceLe start) fork valid.1
      (fun t a c _ ht => ht.trans (nonceLe_adoptCode t a c)) (fun t ht => ht)),
      (TransactionState.blockState_writePendingCode fork _).trans valid.2⟩
  setKeyWord _ _ _ valid h :=
    ⟨valid.1.trans (nonceLe_setStorage h), (TransactionState.blockState_setStorage h).trans valid.2⟩
  setDelegate _ _ valid h :=
    ⟨valid.1.trans (nonceLe_setCode h), (TransactionState.blockState_setCode h).trans valid.2⟩
  restore vrun vpoint _ :=
    -- The rollback reads every account of the earlier state.
    ⟨vpoint.1.trans (nonceLe_restoreTxState (vrun.2.trans vpoint.2.symm)),
      vrun.2⟩

/-- A frame transaction that passes its checks lowers no nonce of the block it runs on. -/
theorem processFrameTransaction_nonceLe {blockEnv : BlockEnvironment fork}
    {validation : FrameValidation} {env : FrameTxEnv} {fees : FrameFees}
    {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    {chainId : UInt64} {used : BlockGas} {block : BlockState} {tx : FrameTransaction}
    {included : FrameIncluded fork} {out : FrameTxOutput}
    (hcheck : checkFrameInclusion chainId blockEnv used (.ofBlock block) tx = .ok included)
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee
      included.state precompiles = .ok out) :
    NonceLe (.ofBlock block) out.state := by
  obtain ⟨hw, hp⟩ := checkFrameInclusion_sameWrites hcheck
  -- The checks only read.
  have hblock : NonceLe (.ofBlock block) included.state :=
    NonceLe.of_getAccountOptional fun address => hw.getAccountOptional hp address
  obtain ⟨run, hrun, -, hpaid⟩ := processFrameTransaction_eq_ok h
  obtain ⟨-, keeps, -⟩ := hpaid.facts
  have vrun := (frameSteps_nonceLe included.state).runFrames _ _ _ run hrun
    (FrameSteps.loopHas_start ⟨NonceLe.refl _, rfl⟩)
  -- The two credits of the fees keep every nonce, and no account is deleted.
  intro address
  rw [(keeps address).1]
  exact Nat.le_trans (hblock address) (vrun.1 address)

/-! ## Payment in a message -/

/-- A change of payer raises the sender's nonce, even when another account pays. -/
private def PaymentNonce (sender : Address) (a b : TransactionState)
    (p q : Option Address) : Prop :=
  q ≠ p → (a.getAccount sender).nonce.toNat < (b.getAccount sender).nonce.toNat

private theorem paymentNonce_approved {state state' : TransactionState} {view : FrameView}
    {pool pool' scope : Nat} {st st' : FrameTxState}
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st') :
    PaymentNonce view.env.tx.sender state state' st.payer st'.payer := by
  intro changed
  rcases attemptApproval_pool h with ⟨-, -, same⟩ | ⟨mid, _, _, -, -, inc, debit, -, -, guard⟩
  · exact absurd same changed
  -- The debit of the escrow cannot undo the increment, even if the sender pays.
  apply Nat.lt_of_lt_of_le _ (UInt64.le_iff_toNat_le.mp (nonceLe_setAccountBalance debit _))
  rw [TransactionState.nonce_incrementNonce (UInt64.ne_of_lt guard) inc]
  exact Nat.lt_succ_self _

variable {Meter : Type} [GasMeter Meter] {sender : Address}

/-- Steps lower no nonce, keep the block and account for any change of payer. -/
private def PaymentStep (sender : Address) (a b : Evm fork Meter) : Prop :=
  FrameNonceLe a.state b.state ∧
    PaymentNonce sender a.state b.state a.substate.frame.payer b.substate.frame.payer

private theorem paymentStep_rules (sender : Address) :
    FrameStepRules fork (PaymentStep (Meter := Meter) sender) where
  trans {a b c} ab bc := by
    refine ⟨⟨ab.1.1.trans bc.1.1, bc.1.2.trans ab.1.2⟩, fun changed => ?_⟩
    by_cases same : b.substate.frame.payer = a.substate.frame.payer
    · exact Nat.lt_of_le_of_lt (ab.1.1 sender) (bc.2 (fun h => changed (h.trans same)))
    · exact Nat.lt_of_lt_of_le (ab.2 same) (bc.1.1 sender)
  static h := ⟨⟨h.nonceLe, h.blockState⟩, fun ne => absurd h.payer ne⟩
  sstore _ _ _ _ h _ :=
    ⟨⟨nonceLe_setStorage h, TransactionState.blockState_setStorage h⟩, fun ne => absurd rfl ne⟩
  tstore a _ _ := ⟨⟨NonceLe.refl a.state, rfl⟩, fun ne => absurd rfl ne⟩
  vouch a _ _ := ⟨⟨NonceLe.refl a.state, rfl⟩, fun ne => absurd rfl ne⟩
  log _ hs hsub _ _ := by
    unfold PaymentStep
    rw [hs, hsub]
    exact ⟨⟨NonceLe.refl _, rfl⟩, fun ne => absurd rfl ne⟩
  incrementNonce _ _ guard h :=
    ⟨⟨nonceLe_incrementNonce guard h, TransactionState.blockState_incrementNonce h⟩,
      fun ne => absurd rfl ne⟩
  selfDelegate hf a d code hc ok ne :=
    ⟨(stepRules_nonceLe.and stepRules_blockState).selfDelegate hf a d code hc ok ne,
      fun ne => absurd rfl ne⟩

private theorem paymentStep_approve {a b : Evm fork Meter} {view : FrameView}
    (hv : a.message.txEnv.frame = some view) (h : approveStep a = .ok b) :
    PaymentStep view.env.tx.sender a b := by
  refine ⟨⟨nonceLe_approveStep h, blockState_approveStep h⟩, ?_⟩
  rcases (approveStep_writes_view h).2 with ⟨-, same⟩ | ⟨_, _, _, _, _, hv', -, -, approved⟩
  · exact fun ne => absurd (by rw [same]) ne
  obtain rfl := Option.some.inj (hv.symm.trans hv')
  exact paymentNonce_approved approved

/-- A caller takes the child's payer only on success. -/
private def PaymentResult (sender : Address) (state : TransactionState) (substate : Substate)
    (ended : Evm fork Meter) : Prop :=
  FrameNonceLe state ended.state ∧ (ended.error = none →
    PaymentNonce sender state ended.state substate.frame.payer ended.substate.frame.payer)

private theorem paymentResult_call {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate} {meter : Meter} {ended : Evm fork Meter}
    (enter : Entered fork message state substate entry entrySubstate)
    (run : PaymentStep sender (startFrame message entry entrySubstate meter) ended) :
    PaymentResult sender state substate (rollbackOnError state ended) := by
  refine ⟨nonceLe_rollbackOnError enter run.1, ?_⟩
  -- Rollback keeps the error, so only a call that committed can pass on a new payer.
  unfold rollbackOnError
  split
  · rename_i failed
    exact fun ok => absurd ok (Option.isSome_iff_ne_none.mp failed)
  intro _ changed
  have le : NonceLe state entry := by
    rcases enter with ⟨-, rfl, -⟩ | ⟨-, move, -⟩
    · exact nonceLe_startState message state
    · exact (nonceLe_startState message state).trans (nonceLe_moveEther move)
  apply Nat.lt_of_le_of_lt (le sender)
  exact run.2 (by rw [← frame_entered enter] at changed; exact changed)

private theorem paymentResult_create {state prepared : TransactionState} {address : Address}
    {substate : Substate} {evm after : Evm fork Meter}
    (guard : (state.getAccount address).nonce ≠ MAX_NONCE)
    (prep : prepareCreation fork state address = .ok prepared)
    (call : PaymentResult sender prepared substate evm)
    (deposit : depositCode fork state evm = .ok after) :
    PaymentResult sender state substate after := by
  refine ⟨nonceLe_prepareCreation_depositCode guard prep call.1 deposit, fun ok => ?_⟩
  -- A deposit that succeeds keeps the payer and the nonce reached by the init code.
  rcases depositCode_cases_error deposit with ⟨-, fail⟩ | ⟨success, -, sub, writes⟩
  · exact absurd ok fail
  rw [sub]
  intro changed
  have le : NonceLe evm.state after.state := by
    rcases writes with same | code | ⟨hash, -, adopt⟩
    · rw [same]; exact NonceLe.refl _
    · exact nonceLe_setCode code
    · rw [adopt]; exact nonceLe_adoptCode _ _ hash
  exact Nat.lt_of_le_of_lt (nonceLe_prepareCreation guard prep sender)
    (Nat.lt_of_lt_of_le (call.2 success changed) (le sender))

private theorem paymentStep_child {caller child : Evm fork Meter}
    (h : PaymentResult sender caller.state caller.substate.child child) :
    PaymentStep sender caller (incorporateChild fork caller child) := by
  unfold PaymentStep
  rw [state_incorporateChild, frame_incorporateChild]
  refine ⟨h.1, ?_⟩
  split
  · exact h.2 (Option.isNone_iff_eq_none.mp (by assumption))
  · exact fun ne => absurd rfl ne

/-- A successful message that changes the payer raises the nonce of its frame sender. -/
private theorem paymentResult_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter} {view : FrameView}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (hv : message.txEnv.frame = some view) :
    PaymentResult view.env.tx.sender state substate ended.val := by
  let rules := paymentStep_rules (fork := fork) (Meter := Meter) view.env.tx.sender
  let M := fun (msg : Message fork) s sub (_ : Meter) (e : Evm fork Meter) =>
    msg.txEnv.frame = some view → PaymentResult view.env.tx.sender s sub e
  -- The guarded induction supplies the nonce bound at each creation, including nested ones.
  refine (processMessage_rel_guarded_byKind
    (R := fun a b => PaymentStep view.env.tx.sender a b ∧ b.message.txEnv = a.message.txEnv)
    (Inv := fun e => e.message.txEnv.frame = some view) (Mcall := M) (Mcreate := M)
    (fun e => ⟨rules.refl e, rfl⟩) (fun ab bc => ⟨rules.trans ab.1 bc.1, bc.2.trans ab.2⟩)
    (fun ha hr => hr.2 ▸ ha)
    (fun _ _ _ => ⟨rules.static (staticStep_exceptionalHalt _ _), rfl⟩) ?_
    (fun _ _ => ⟨rules.sameContext ⟨rfl, rfl, rfl, rfl⟩, rfl⟩)
    (fun pre _ => ⟨rules.static (staticStep_runPrecompile pre),
      by rw [(staticStep_runPrecompile pre).message]⟩)
    (fun enter run frame => paymentResult_call enter (run frame).1)
    (fun guard prep call dep frame => paymentResult_create guard prep (call frame) dep)
    message.gas).1 message state substate meter held rfl ended h hv
  intro evm result frame stepOk
  rw [childRelByKind_self M]
  apply StepRules.keeps_txEnv _ (StepRules.step_keepsMessage stepOk)
  -- The child inherits the view, and its caller ignores the child's payer on failure.
  cases result with
  | child caller msg resume =>
    have childView : msg.txEnv.frame = some view := by
      rw [(env_of_step_eq_child stepOk).2]
      exact frame
    obtain ⟨before, after⟩ := rules.step_child
      (C := fun a _ b => PaymentResult view.env.tx.sender a.state a.substate.child b)
      (fun hc => paymentStep_child hc) stepOk
    exact ⟨before, fun child next res hc => after child next res (hc childView)⟩
  | next after =>
    rcases rules.step_of_approve (C := fun _ _ _ => False) (fun h => h.elim)
      (fun _ ha => paymentStep_approve frame ha) stepOk with ⟨-, _, eq, sd⟩ | ⟨-, keeps⟩
    · cases eq
      apply rules.selfdestructStep _ sd
      intro a b _ _ finish
      obtain ⟨_, rfl⟩ := finishSelfdestruct_steps finish
      exact ⟨⟨nonceLe_finishSelfdestruct finish, blockState_finishSelfdestruct finish⟩,
        fun ne => absurd rfl ne⟩
    · exact keeps

/-! ## Payment across frames -/

variable {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
  {precompiles : Address → Option Address}

/-- Only a native approval or a successful message can change the payer. -/
private theorem paymentNonce_executeFrame {index : Nat} {frame : Frame} {run : FrameRun}
    {outcome : FrameOutcome}
    (h : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome) :
    PaymentNonce env.tx.sender run.state outcome.run.state run.st.payer outcome.run.st.payer := by
  intro changed
  unfold executeFrame at h
  dsimp only at h
  generalize env.tx.resolveTarget frame = target at h
  generalize frameOrigin env frame = origin at h
  generalize hs : (if frame.value ≠ 0 then (run.state.recordAccountRead target).recordAccountRead
    origin else run.state.recordAccountRead target) = state at h
  -- Proofs and failures before entry keep the payer.
  by_cases proof : frame.mode = .proof
  · rw [ite_eq_left proof] at h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_iff.mp h
    cases h
    exact absurd rfl changed
  rw [ite_eq_right proof] at h
  by_cases short : frame.limits.execution.toNat <
      accountAccessCost fork (AccessKind.of target (frameWarm fork blockEnv run))
  · rw [ite_eq_left short] at h
    cases h
    exact absurd rfl changed
  rw [ite_eq_right short] at h
  rcases frameResult_cases h with ⟨-, h⟩ | ⟨-, h⟩
  · -- Both forms of native verification use the same payment rule.
    split at h
    · rename_i approved
      cases h
      obtain ⟨_, approval⟩ := verifyApproval_approved approved
      exact paymentNonce_approved approval changed
    all_goals cases h <;> exact absurd rfl changed
  split at h
  · cases h
    exact absurd rfl changed
  -- A vouch, a keyed delegation and a key replacement cannot set the payer.
  split at h
  · unfold executeVouch at h
    dsimp only at h
    repeat' split at h
    all_goals (cases h; exact absurd rfl changed)
  split at h
  · split at h <;> cases h <;> exact absurd rfl changed
  split at h
  · cases h
    exact absurd (executeSetKey_payer ..) changed
  split at h
  · split at h
    · cases h
    · cases h
      exact absurd rfl changed
  rename_i first prep
  obtain ⟨⟨evm, _⟩, call, h⟩ := bind_ok_iff.mp h
  split at h
  case isFalse => cases h; exact absurd rfl changed
  rename_i success
  -- Entry only adds reads. The call uses the current transaction and payer.
  obtain ⟨context, view⟩ := framePrepare_frame prep
  have before : NonceLe run.state first.state := by
    have reads := framePrepare_rel NonceLe.refl NonceLe.trans
      (fun s _ => NonceLe.of_getAccountOptional fun _ => rfl) prep
    subst state
    split at reads <;> exact fun a => reads a
  have paid := (paymentResult_processMessage call view).2 (Option.isNone_iff_eq_none.mp success)
  dsimp only at paid
  rw [context] at paid
  -- Pending indicators and a successful delegation preserve the raised nonce.
  have pending : NonceLe evm.state (evm.state.writePendingCode fork) :=
    TransactionState.writePendingCode_induction (P := NonceLe evm.state) fork (NonceLe.refl _)
      (fun t a c _ ht => ht.trans (nonceLe_adoptCode t a c)) (fun t ht => ht)
  have rise : evm.substate.frame.payer ≠ run.st.payer →
      (run.state.getAccount env.tx.sender).nonce.toNat <
        ((evm.state.writePendingCode fork).getAccount env.tx.sender).nonce.toNat :=
    fun ne => Nat.lt_of_le_of_lt (before _) (Nat.lt_of_lt_of_le (paid ne) (pending _))
  split at h
  · split at h
    · cases h
      exact absurd rfl changed
    · cases h
      exact absurd rfl changed
    · cases h
    · rename_i written
      cases h
      obtain ⟨_, -, -, -, -, -, -, -, code⟩ := setDelegateOperation_eq_written written
      exact Nat.lt_of_lt_of_le (rise changed) (nonceLe_setCode code _)
  · cases h
    exact rise changed

/-- A run with a payer has raised the sender's nonce since the start of the transaction. -/
private def RunNonce (sender : Address) (start : TransactionState) (run : FrameRun) : Prop :=
  FrameNonceLe start run.state ∧ PaymentNonce sender start run.state none run.st.payer

/-- The live run and the checkpoint each satisfy the nonce bound for their own payer. -/
private def LoopNonce (sender : Address) (start : TransactionState) (loop : FrameLoop) : Prop :=
  RunNonce sender start loop.run ∧
    ∀ point, loop.batch = some point → RunNonce sender start point.run

private theorem runNonce_executeFrame {start : TransactionState} {index : Nat} {frame : Frame}
    {run : FrameRun} {outcome : FrameOutcome}
    (h : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome)
    (valid : RunNonce env.tx.sender start run) : RunNonce env.tx.sender start outcome.run := by
  have le := (frameSteps_nonceLe run.state).executeFrame h ⟨NonceLe.refl _, rfl⟩
  refine ⟨⟨valid.1.1.trans le.1, le.2.trans valid.1.2⟩, fun paid => ?_⟩
  -- Either this frame paid or it kept the earlier payment.
  by_cases same : outcome.run.st.payer = run.st.payer
  · exact Nat.lt_of_lt_of_le (valid.2 (same ▸ paid)) (le.1 _)
  · exact Nat.lt_of_le_of_lt (valid.1.1 _) (paymentNonce_executeFrame h same)

private theorem runNonce_runFrames {start : TransactionState} :
    ∀ (frames : List Frame) (index : Nat) (loop : FrameLoop) (run : FrameRun),
      runFrames fork blockEnv env gasPrice precompiles frames index loop = .ok run →
      LoopNonce env.tx.sender start loop → RunNonce env.tx.sender start run
  | [], _, _, _, h, valid => by cases h; exact valid.1
  | frame :: rest, index, loop, run, h, valid => by
    rw [runFrames] at h
    -- Opening a batch saves the state together with its payer.
    have opened : LoopNonce env.tx.sender start
        (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
          { loop with batch := some ⟨index, loop.run⟩ } else loop) := by
      split
      · exact ⟨valid.1, fun point hp => by cases hp; exact valid.1⟩
      · exact valid
    generalize (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
      { loop with batch := some ⟨index, loop.run⟩ } else loop) = loop at h opened
    by_cases skip : loop.skip = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true skip)] at h
      refine runNonce_runFrames rest (index + 1) _ run h ?_
      split
      · exact ⟨opened.1, opened.2⟩
      · exact ⟨opened.1, fun _ hp => nomatch hp⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false skip)] at h
    extract_lets r0 src run0 ends jp at h
    split at h
    · cases h
    obtain ⟨outcome, exec, h⟩ := bind_ok_iff.mp h
    -- Clearing transient storage and settling the receipt keep both the payer and the nonce.
    have next := runNonce_executeFrame (start := start) (mapError_ok_iff.mp exec)
      ⟨⟨fun a => opened.1.1.1 a, opened.1.1.2⟩, opened.1.2⟩
    extract_lets receipt r1 st1 journal1 r2 l1 l2 jp2 jp3 at h
    split at h
    · cases h
    change (if _ then _ else _) = _ at h
    split at h
    · cases h
    refine runNonce_runFrames rest (index + 1) l2 run h ?_
    have current : RunNonce env.tx.sender start r2 := ⟨next.1, next.2⟩
    unfold l2
    split
    · rename_i point hp
      -- A failed batch restores the payer of the checkpoint and the nonce that went with it.
      have saved := opened.2 point hp
      have back := nonceLe_restoreTxState (current.1.2.trans saved.1.2.symm)
      have restored : RunNonce env.tx.sender start (r2.rollback point) :=
        ⟨⟨saved.1.1.trans back, current.1.2⟩,
          fun paid => Nat.lt_of_lt_of_le (saved.2 paid) (back _)⟩
      split
      · split
        · exact ⟨restored, fun _ h => nomatch h⟩
        · exact ⟨restored, opened.2⟩
      · split
        · exact ⟨current, fun _ h => nomatch h⟩
        · exact ⟨current, opened.2⟩
    · exact ⟨current, opened.2⟩

/-- An included frame transaction that runs leaves the sender above its transaction nonce. -/
theorem processFrameTransaction_nonce_lt
    -- The chain ID, the block gas used and the state before inclusion.
    {chainId : UInt64} {used : BlockGas} {state : TransactionState}
    -- The frame transaction and the results of its checks and execution.
    {tx : FrameTransaction} {included : FrameIncluded fork} {out : FrameTxOutput}
    -- The two base fees for settlement.
    {baseFee blobBaseFee : Nat}
    -- Inclusion checks the sender's nonce.
    (check : checkFrameInclusion chainId blockEnv used state tx = .ok included)
    -- Execution uses that transaction and the state with the sender read.
    (exec : processFrameTransaction fork blockEnv included.validation (included.env tx)
      included.fees baseFee blobBaseFee included.state precompiles = .ok out) :
    -- The final nonce exceeds the transaction nonce even if another account pays.
    tx.nonce.toNat < (out.state.getAccount tx.sender).nonce.toNat := by
  obtain ⟨run, frames, payer, fees⟩ := processFrameTransaction_eq_ok exec
  -- A successful run starts without a payer and must end with one.
  have paid := runNonce_runFrames (start := included.state) _ _ _ _ frames
    ⟨⟨⟨NonceLe.refl _, rfl⟩, fun ne => absurd rfl ne⟩, fun _ hp => nomatch hp⟩
  have rise := paid.2 (by rw [payer]; nofun)
  -- Both fee credits preserve the final nonce.
  rw [(fees.facts.2.1 tx.sender).1, ← (checkFrameNonce_eq_ok_iff state tx).mp
    (checkFrameInclusion_checkFrameNonce check)]
  rw [checkFrameInclusion_state check] at rise
  exact rise

end EthLib.Execution.Transactions
