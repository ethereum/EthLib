module

public import EthLib.Execution.Proofs.Transactions.Codes
public import EthLib.Execution.Proofs.Transactions.FrameInclusion
public import EthLib.Execution.Proofs.Transactions.FrameSteps
public import EthLib.Execution.Proofs.Transactions.ProofFrame

/-!
# Proofs: a frame transaction keeps the code of each account available

A frame transaction on a block that holds every code keeps every code, now and before it.

Its checks only read, and each step of its frames keeps every code.

So it never aborts for a missing code, and its checks never fail for one.

Source: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork}

/-- Whether the state is on the block `parent` and its pending code hashes are valid. -/
private def PendingOn (parent : BlockState) (state : TransactionState) : Prop :=
  state.parent = parent ∧ PendingCodesValid state

/-- A change that keeps the pending code hashes, the code writes and the block keeps them valid. -/
private theorem PendingOn.of_same {parent : BlockState} {state state' : TransactionState}
    (pending : state'.pendingCode = state.pendingCode)
    (codes : state'.codeWrites = state.codeWrites)
    (hp : state'.parent = state.parent) (valid : PendingOn parent state) :
    PendingOn parent state' :=
  ⟨hp.trans valid.1, pendingCodesValid_of_codes pending
    (fun _ _ read => by simp only [TransactionState.getCode, codes, hp]; exact read) valid.2⟩

/-- A relation of states that keeps the block and valid pending code hashes. -/
private def KeepsPending (a b : TransactionState) : Prop :=
  b.parent = a.parent ∧ (PendingCodesValid a → PendingCodesValid b)

/-- The first frame of the call of a frame keeps the block and valid pending code hashes. -/
private theorem keepsPending_framePrepare {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun} {state : TransactionState} {first : FirstFrame fork FrameGasMeter}
    (h : framePrepare fork blockEnv env gasPrice precompiles index frame run state = .ok first) :
    KeepsPending state first.state :=
  framePrepare_rel (R := KeepsPending) (fun _ => ⟨rfl, id⟩)
    (fun hab hbc => ⟨hbc.1.trans hab.1, fun v => hbc.2 (hab.2 v)⟩)
    (fun _ _ => ⟨rfl, pendingCodesValid_of_codes rfl fun _ _ read => read⟩) h

/-- Each step of a frame transaction keeps the block and valid pending code hashes. -/
private theorem frameSteps_pendingOn (parent : BlockState) {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} :
    FrameSteps fork blockEnv env gasPrice precompiles (PendingOn parent) where
  read _ valid := valid.of_same rfl rfl rfl
  clearTransient valid := valid.of_same rfl rfl rfl
  withReads valid _ := valid.of_same rfl rfl rfl
  claim valid h :=
    have hc := proveClaim_sameWrites h
    valid.of_same (proveClaim_pendingCode h) hc.1.codeWrites hc.2.1
  approve _ valid h := by
    -- An approval raises a nonce, sets a balance and writes slots of the nonce manager.
    have keeps : KeepsPending _ _ := rel_of_approved (P := KeepsPending)
      (fun _ => ⟨rfl, id⟩)
      (fun hab hbc => ⟨hbc.1.trans hab.1, fun v => hbc.2 (hab.2 v)⟩)
      (fun h => ⟨TransactionState.parent_incrementNonce h, pendingCodesValid_modifyState h⟩)
      (fun h => ⟨TransactionState.parent_setAccountBalance h, pendingCodesValid_modifyState h⟩)
      (fun h => ⟨TransactionState.parent_setStorage h, pendingCodesValid_setStorage h⟩) h
    exact ⟨keeps.1.trans valid.1, keeps.2 valid.2⟩
  call valid hprep hrun := by
    have keeps := keepsPending_framePrepare hprep
    exact ⟨(parent_processMessage hrun).trans (keeps.1.trans valid.1),
      pendingCodesValid_processMessage hrun (keeps.2 valid.2)⟩
  writePending _ _ _ _ vrun :=
    ⟨(TransactionState.parent_writePendingCode _ _).trans vrun.1,
      pendingCodesValid_writePendingCode vrun.2⟩
  setDelegate _ _ valid h :=
    ⟨(TransactionState.parent_setCode h).trans valid.1, pendingCodesValid_setCode h valid.2⟩
  restore vrun vpoint _ :=
    ⟨vrun.1, pendingCodesValid_restoreTxState (vrun.1.trans vpoint.1.symm) vpoint.2⟩

/-- Each frame of a frame transaction keeps the pending code hashes valid. -/
theorem pendingCodesValid_executeFrame {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
    {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun} {outcome : FrameOutcome}
    (h : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome)
    (valid : PendingCodesValid run.state) : PendingCodesValid outcome.run.state :=
  ((frameSteps_pendingOn run.state.parent).executeFrame h ⟨rfl, valid⟩).2

/-- Whether the state holds every code, now and before the transaction, on the block `parent`.

Its pending code hashes are valid, so that their write keeps every code. -/
def FrameCodes (parent : BlockState) (state : TransactionState) : Prop :=
  AllCodes state ∧ state.parent = parent ∧ PendingCodesValid state

/-- A change that keeps the writes, the pending code hashes and the block keeps every code. -/
theorem FrameCodes.of_sameWrites {parent : BlockState} {state state' : TransactionState}
    (h : SameWrites state' state) (hp : state'.parent = state.parent)
    (pending : state'.pendingCode = state.pendingCode)
    (valid : FrameCodes parent state) : FrameCodes parent state' :=
  ⟨.of_same (h.getCode hp) (h.getAccount hp) hp valid.1,
    PendingOn.of_same pending h.codeWrites hp valid.2⟩

/-- A relation of states that keeps every code and the block. -/
private def KeepsCodes (a b : TransactionState) : Prop :=
  (AllCodes a → AllCodes b) ∧ b.parent = a.parent

/-- Each step of a frame transaction keeps every code, the block and valid pending code hashes. -/
theorem frameSteps_codes (parent : BlockState) {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} :
    FrameSteps fork blockEnv env gasPrice precompiles (FrameCodes parent) where
  read _ valid := ⟨valid.1.recordAccountRead _, PendingOn.of_same rfl rfl rfl valid.2⟩
  clearTransient valid := ⟨.of_same (fun _ => rfl) (fun _ => rfl) rfl valid.1,
    PendingOn.of_same rfl rfl rfl valid.2⟩
  withReads valid _ := ⟨.of_same (fun _ => rfl) (fun _ => rfl) rfl valid.1,
    PendingOn.of_same rfl rfl rfl valid.2⟩
  claim valid h :=
    have hc := proveClaim_sameWrites h
    FrameCodes.of_sameWrites hc.1 hc.2.1 (proveClaim_pendingCode h) valid
  approve henv valid h := by
    -- An approval raises a nonce, sets a balance and writes slots of the nonce manager.
    have keeps : KeepsCodes _ _ := rel_of_approved (P := KeepsCodes)
      (fun _ => ⟨id, rfl⟩)
      (fun hab hbc => ⟨fun v => hbc.1 (hab.1 v), hbc.2.trans hab.2⟩)
      (fun h => ⟨fun v => ⟨hasCodes_incrementNonce h v.1, hasPreCodes_modifyState h v.2⟩,
        TransactionState.parent_incrementNonce h⟩)
      (fun h => ⟨fun v => ⟨hasCodes_setAccountBalance h v.1, hasPreCodes_modifyState h v.2⟩,
        TransactionState.parent_setAccountBalance h⟩)
      (fun h => ⟨fun v => ⟨hasCodes_setStorage h v.1, hasPreCodes_setStorage h v.2⟩,
        TransactionState.parent_setStorage h⟩) h
    exact ⟨keeps.1 valid.1, (frameSteps_pendingOn parent (blockEnv := blockEnv)
      (gasPrice := gasPrice) (precompiles := precompiles)).approve henv valid.2 h⟩
  call valid hprep hrun := by
    -- The first frame only records reads.
    have keeps : KeepsCodes _ _ := framePrepare_rel (R := KeepsCodes) (fun _ => ⟨id, rfl⟩)
      (fun hab hbc => ⟨fun v => hbc.1 (hab.1 v), hbc.2.trans hab.2⟩)
      (fun _ _ => ⟨fun v => v.recordAccountRead _, rfl⟩) hprep
    have vfirst := keeps.1 valid.1
    have pending := (keepsPending_framePrepare hprep).2 valid.2.2
    exact ⟨⟨hasCodes_processMessage hrun vfirst.1 fun _ => pending,
      hasPreCodes_processMessage hrun vfirst.2⟩,
      (frameSteps_pendingOn parent).call valid.2 hprep hrun⟩
  writePending valid hprep hrun hnone vrun :=
    ⟨allCodes_writePendingCode vrun.1 fun _ => vrun.2.2,
      (frameSteps_pendingOn parent).writePending valid.2 hprep hrun hnone vrun.2⟩
  setDelegate hf hz valid h :=
    ⟨⟨hasCodes_setCode h valid.1.1, hasPreCodes_setCode h valid.1.2⟩,
      (frameSteps_pendingOn parent (blockEnv := blockEnv) (gasPrice := gasPrice)
        (precompiles := precompiles)).setDelegate hf hz valid.2 h⟩
  restore vrun vpoint _ := by
    have hp : _ := vrun.2.1.trans vpoint.2.1.symm
    exact ⟨⟨hasCodes_restoreTxState hp vpoint.1.1, hasPreCodes_restoreTxState hp vpoint.1.2⟩,
      vrun.2.1, pendingCodesValid_restoreTxState hp vpoint.2.2⟩

/-- The deletion of the marked accounts keeps the pending code hashes, the codes and the block. -/
private theorem fields_deleteMarkedAccounts {state state' : TransactionState}
    {marked : Std.ExtTreeSet Address}
    (h : deleteMarkedAccounts fork state marked = .ok state') :
    state'.pendingCode = state.pendingCode ∧ state'.codeWrites = state.codeWrites ∧
      state'.parent = state.parent :=
  deleteMarkedAccounts_rel
    (R := fun a b => b.pendingCode = a.pendingCode ∧ b.codeWrites = a.codeWrites ∧
      b.parent = a.parent)
    (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun hab hbc => ⟨hbc.1.trans hab.1, hbc.2.1.trans hab.2.1, hbc.2.2.trans hab.2.2⟩)
    (fun _ _ _ hmid => by
      refine ⟨?_, ?_, TransactionState.parent_clearAccountPreservingBalance hmid⟩ <;>
        dsimp only [TransactionState.clearAccountPreservingBalance] at hmid
      · exact (TransactionState.pendingCode_modifyState hmid).trans rfl
      · exact (codeWrites_modifyState hmid).trans rfl)
    (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩) h

/-- A frame transaction that passes its checks keeps every code, when its block holds every code.

That holds for the accounts at its end and for those before it. -/
theorem processFrameTransaction_codes {blockEnv : BlockEnvironment fork}
    {validation : FrameValidation} {env : FrameTxEnv} {fees : FrameFees}
    {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    {chainId : UInt64} {used : BlockGas} {block : BlockState} {tx : FrameTransaction}
    {included : FrameIncluded fork} {out : FrameTxOutput}
    (available : HasCodes (TransactionState.ofBlock block))
    (hcheck : checkFrameInclusion chainId blockEnv used (.ofBlock block) tx = .ok included)
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee
      included.state precompiles = .ok out) :
    HasCodes out.state ∧ HasPreCodes out.state := by
  obtain ⟨hw, hp⟩ := checkFrameInclusion_sameWrites hcheck
  have vin : FrameCodes block included.state :=
    FrameCodes.of_sameWrites hw hp (checkFrameInclusion_pendingCode hcheck)
      ⟨allCodes_ofBlock available, rfl, pendingCodesValid_ofBlock block⟩
  -- A credit changes only a balance.
  exact ((frameSteps_codes block).processFrameTransaction (fun valid h =>
    ⟨⟨hasCodes_createEther h valid.1.1, hasPreCodes_modifyState h valid.1.2⟩,
      (TransactionState.parent_createEther h).trans valid.2.1,
      pendingCodesValid_modifyState h valid.2.2⟩)
    -- The deletion of the marked accounts leaves the empty code.
    (fun valid h =>
      have f := fields_deleteMarkedAccounts h
      ⟨allCodes_deleteMarkedAccounts valid.1 h, f.2.2.trans valid.2.1,
        pendingCodesValid_of_codes f.1
          (fun _ _ read => by simp only [TransactionState.getCode, f.2.1, f.2.2]; exact read)
          valid.2.2⟩) h vin).1

/-- A frame transaction never aborts for a missing code, when its block holds every code. -/
theorem processFrameTransaction_ne_missingCode {blockEnv : BlockEnvironment fork}
    {validation : FrameValidation} {env : FrameTxEnv} {fees : FrameFees}
    {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    {chainId : UInt64} {used : BlockGas} {block : BlockState} {tx : FrameTransaction}
    {included : FrameIncluded fork}
    (available : HasCodes (TransactionState.ofBlock block))
    (hcheck : checkFrameInclusion chainId blockEnv used (.ofBlock block) tx = .ok included)
    (codeHash : Hash32) :
    processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee
      included.state precompiles ≠ .error (.aborted (.state (.missingCode codeHash))) := by
  intro h
  obtain ⟨hw, hp⟩ := checkFrameInclusion_sameWrites hcheck
  have vin : FrameCodes block included.state :=
    FrameCodes.of_sameWrites hw hp (checkFrameInclusion_pendingCode hcheck)
      ⟨allCodes_ofBlock available, rfl, pendingCodesValid_ofBlock block⟩
  rcases (frameSteps_codes block).processFrameTransaction_error h vin with
    hf | ⟨s, address, amount, e', -, he, hee⟩
  · rcases hf with hf | ⟨index, frame, run, s, vs, -, ⟨read, hprep, -⟩ | ⟨first, hprep, hrun⟩⟩ |
      ⟨index, frame, run, vs, claimed⟩
    -- An approval aborts only for a missing nonce manager.
    · cases hf.1
    -- The first frame looks up only codes that the state holds.
    · exact noMissRead_prepareFirstFrame vs.1 codeHash read hprep
    · have keeps : KeepsCodes _ _ := framePrepare_rel (R := KeepsCodes) (fun _ => ⟨id, rfl⟩)
        (fun hab hbc => ⟨fun v => hbc.1 (hab.1 v), hbc.2.trans hab.2⟩)
        (fun _ _ => ⟨fun v => v.recordAccountRead _, rfl⟩) hprep
      exact processMessage_ne_missingCode (keeps.1 vs.1).1
        (fun _ => (keepsPending_framePrepare hprep).2 vs.2.2) codeHash hrun
    -- The claim reads the code of an account, or calls its verifier, on a state with every code.
    · have vread := vs.1.recordAccountRead (env.tx.resolveTarget frame)
      rcases proveClaim_error claimed with ⟨se, hse, he⟩ | ⟨_, -, -, hrun⟩
      · obtain ⟨code, hcode⟩ := vread.1 (env.tx.resolveTarget frame)
        rw [hcode] at hse
        cases hse
      · exact processMessage_ne_missingCode vread.1
          (fun _ => pendingCodesValid_of_codes rfl (fun _ _ read => read) vs.2.2) codeHash hrun
  -- A credit fails only for an overflow of the balance.
  · cases hee
    refine modifyState_ne_missingCode (fun account c hc => ?_) codeHash he
    unfold Account.credit at hc
    split at hc <;> cases hc

/-- The checks of a frame transaction never fail for a missing code. -/
theorem checkFrameInclusion_ne_missingCode {chainId : UInt64} {env : BlockEnvironment fork}
    {used : BlockGas} {state : TransactionState} {tx : FrameTransaction} (codeHash : Hash32) :
    checkFrameInclusion chainId env used state tx ≠ .error (.missingCode codeHash) := by
  intro h
  rcases checkFrameInclusion_error h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

/-! ## Validation prefix replay and fee reservation -/

private def SameCodes (a b : TransactionState) : Prop :=
  ∀ x, (b.getAccount x).codeHash = (a.getAccount x).codeHash

private theorem codes_modify {s s' : TransactionState} {address : Address}
    {f : Account → Except StateError Account}
    (hf : ∀ acc acc', f acc = .ok acc' → acc'.codeHash = acc.codeHash)
    (h : s.modifyState fork address f = .ok s') : SameCodes s s' := by
  obtain ⟨acc, hfa, hself, hother⟩ := TransactionState.modifyState_eq_ok h
  intro x
  by_cases hx : x = address
  · subst hx
    rw [hself]
    exact hf _ _ hfa
  · rw [hother x hx]

private theorem codes_approved {state state' : TransactionState} {view : FrameView}
    {pool pool' : Nat} {st st' : FrameTxState} {scope : Nat}
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st') :
    SameCodes state state' :=
  rel_of_approved (P := SameCodes) (fun _ _ => rfl) (fun hab hbc x => (hbc x).trans (hab x))
    (fun h => codes_modify (fun _ _ e => by cases e; rfl) h)
    (fun h => codes_modify (fun _ _ e => by cases e; rfl) h)
    (fun h x => by
      unfold TransactionState.getAccount
      rw [TransactionState.getAccountOptional_setStorage h]) h

/-- Whether a frame uses a protocol verifier or the default `VERIFY` code. -/
private def Shape (fork : Fork) (env : FrameTxEnv) (s : TransactionState) (f : Frame) : Prop :=
  (f.mode = .proof ∧ isProtocolVerifier fork (env.tx.resolveTarget f) = true) ∨
    (f.mode = .verify ∧ env.tx.resolveTarget f ∉ precompileAddresses fork ∧
      isProtocolVerifier fork (env.tx.resolveTarget f) = false ∧
      (s.getAccount (env.tx.resolveTarget f)).codeHash = EMPTY_CODE_HASH)

/-- What the loop records after a frame. -/
private def after (o : FrameOutcome) : FrameRun :=
  { o.run with
    receipts := applyRefunds o.run.receipts o.run.st.refunds ++ [o.receipt]
    st := { o.run.st with refunds := ∅ }
    journal := { o.run.journal with refund := o.run.journal.refund + o.refund } }

private theorem loop_step {be : BlockEnvironment fork} {env : FrameTxEnv} {gp : Nat}
    {pc : Address → Option Address} {f : Frame} {i : Nat} {run : FrameRun}
    {pe : Option FrameCheckpoint} (ys : List Frame) (mode : f.mode = .proof ∨ f.mode = .verify)
    (nb : f.flags.atomicBatch = false) :
    (∀ o, executeFrame fork be env gp pc i f
        { run with state := { run.state with transientStorage := ∅ } } = .ok o →
      (o.receipt.status = .success →
        ∃ pe', runFrames fork be env gp pc (f :: ys) i ⟨run, none, false, pe⟩ =
          runFrames fork be env gp pc ys (i + 1) ⟨after o, none, false, pe'⟩) ∧
      (o.receipt.status = .failure → f.mode = .proof →
        runFrames fork be env gp pc (f :: ys) i ⟨run, none, false, pe⟩ =
          .error (.invalid (.claimFailed i))) ∧
      (o.receipt.status = .failure → f.mode = .verify →
        runFrames fork be env gp pc (f :: ys) i ⟨run, none, false, pe⟩ =
          .error (.invalid (.verifyFailed i)))) ∧
    ∀ e, executeFrame fork be env gp pc i f
        { run with state := { run.state with transientStorage := ∅ } } = .error e →
      runFrames fork be env gp pc (f :: ys) i ⟨run, none, false, pe⟩ = .error (.aborted e) := by
  have ns : f.mode ≠ .sender := by rcases mode with m | m <;> rw [m] <;> decide
  have na : f.mode ≠ .assert := by rcases mode with m | m <;> rw [m] <;> decide
  refine ⟨fun o hx => ⟨fun ok => ?_, fun bad m => ?_, fun bad m => ?_⟩, fun e hx => ?_⟩
  · rw [runFrames]
    simp [nb, hx, na, ns, ok, bind, Except.bind, Except.mapError]
    split <;> exact ⟨_, rfl⟩
  · exact runFrames_claimFailed rfl m hx bad
  · rw [runFrames]
    simp [nb, hx, bad, m, bind, Except.bind, Except.mapError, throw, throwThe, MonadExceptOf.throw]
  · rw [runFrames]
    simp [nb, ns, hx, bind, Except.bind, Except.mapError]

/-- Express approval with a successful balance write supplied as a function. -/
private theorem approval_eq {state : TransactionState} {view : FrameView} {pool : Nat}
    {st : FrameTxState} {scope : Nat} {f : Frame} (frame : view.frame? = some f)
    {paid : TransactionState → TransactionState}
    (hpaid : ∀ s : TransactionState, s.setAccountBalance fork (view.env.tx.resolveTarget f)
      (BitVec.ofNat 256
        ((state.getAccount (view.env.tx.resolveTarget f)).balance.toNat - view.env.maxCost)) =
      .ok (paid s)) :
    attemptApproval fork state view pool st scope =
      if scope = 0 ∨ 4 ≤ scope ∨ (scope.testBit 0 ∧ !f.flags.approvePayment) ∨
        (scope.testBit 1 ∧ !f.flags.approveExecution) then .refused
      else if scope.testBit 1 ∧ (st.senderApproved ∨
        view.env.tx.resolveTarget f ≠ view.env.tx.sender) then .refused
      else if scope.testBit 0 ∧ (st.payer.isSome ∨ ¬(st.senderApproved ∨ scope.testBit 1) ∨
        (state.getAccount (view.env.tx.resolveTarget f)).balance.toNat < view.env.maxCost) then
          .refused
      else if scope.testBit 0 = false then
        .approved state pool (if scope.testBit 1 then { st with senderApproved := true } else st)
      else if view.env.tx.nonceKeys.isEmpty ∧
        MAX_NONCE_SEQ ≤ (state.getAccount view.env.tx.sender).nonce then .halted
      else if pool < nonceStateGas state view.env.tx then .halted
      else (consumeNonceSet fork state view.env.tx).casesOn
        (fun e => .aborted e)
        (fun s => .approved (paid s) (pool - nonceStateGas state view.env.tx)
          { (if scope.testBit 1 then { st with senderApproved := true } else st) with
            payer := some (view.env.tx.resolveTarget f) }) := by
  dsimp only [attemptApproval, Id.run, bind, pure]
  rw [frame]
  dsimp only
  cases consumeNonceSet fork state view.env.tx with
  | error e =>
    cases scope.testBit 0 <;> simp
  | ok s =>
    cases scope.testBit 0 <;> simp [hpaid]

private abbrev withEscrow (env : FrameTxEnv) (c : Nat) : FrameTxEnv := { env with maxCost := c }

private def funds (s : TransactionState) (x : Address) : Nat := (s.getAccount x).balance.toNat

/-- An approval with payment can use another escrow exactly when the payer can cover it. -/
private theorem default_escrow {state state' : TransactionState} {env : FrameTxEnv} {c i : Nat}
    {rs : List FrameReceipt} {pool pool' : Nat} {st st' : FrameTxState} {f : Frame}
    (h : defaultVerifyCode fork state ⟨env, i, rs⟩ pool st f = .approved state' pool' st') :
    (st'.payer = st.payer ∧ state' = state ∧ ∀ other : TransactionState,
      defaultVerifyCode fork other ⟨withEscrow env c, i, rs⟩ pool st f =
        .approved other pool' st') ∨
    (st.payer = none ∧ ∃ t, st'.payer = some t ∧ env.maxCost ≤ funds state t ∧
      (c ≤ funds state t → ∃ s2,
        defaultVerifyCode fork state ⟨withEscrow env c, i, rs⟩ pool st f = .approved s2 pool' st') ∧
      (funds state t < c →
        defaultVerifyCode fork state ⟨withEscrow env c, i, rs⟩ pool st f = .refused)) := by
  obtain ⟨scopeNonzero, dataEmpty, claim, approval⟩ :=
    defaultVerifyCode_eq_approved_iff.mp h
  let scope := f.flags.toNat % 4
  have replay {other result : TransactionState}
      (ha : attemptApproval fork other ⟨withEscrow env c, i, rs⟩ pool st scope =
        .approved result pool' st') :
      defaultVerifyCode fork other ⟨withEscrow env c, i, rs⟩ pool st f =
        .approved result pool' st' :=
    defaultVerifyCode_eq_approved_iff.mpr ⟨scopeNonzero, dataEmpty, claim, ha⟩
  have refused
      (ha : attemptApproval fork state ⟨withEscrow env c, i, rs⟩ pool st scope = .refused) :
      defaultVerifyCode fork state ⟨withEscrow env c, i, rs⟩ pool st f = .refused :=
    defaultVerifyCode_eq_refused_iff.mpr (.inr (.inr (.inr ha)))
  change attemptApproval fork state ⟨env, i, rs⟩ pool st scope = _ at approval
  clear h
  cases frame : (⟨env, i, rs⟩ : FrameView).frame? with
  | none =>
    unfold attemptApproval at approval
    rw [frame] at approval
    cases approval
  | some g =>
    have frame2 : (⟨withEscrow env c, i, rs⟩ : FrameView).frame? = some g := frame
    have write (balance : Nat) (s : TransactionState) : ∃ s',
        s.setAccountBalance fork (env.tx.resolveTarget g) (BitVec.ofNat 256 balance) = .ok s' :=
      TransactionState.modifyState_isOk rfl
    let paid (balance : Nat) (s : TransactionState) := Classical.choose (write balance s)
    have hpaid (balance : Nat) (s : TransactionState) :
        s.setAccountBalance fork (env.tx.resolveTarget g) (BitVec.ofNat 256 balance) =
          .ok (paid balance s) :=
      Classical.choose_spec (write balance s)
    have e1 := approval_eq (fork := fork) (pool := pool) (st := st) (scope := scope) frame
      (hpaid (funds state (env.tx.resolveTarget g) - env.maxCost))
    have e2 := fun other : TransactionState => approval_eq (fork := fork) (pool := pool) (st := st)
      (scope := scope) (state := other) frame2 (hpaid (funds other (env.tx.resolveTarget g) - c))
    dsimp only at e1 e2
    rw [e1] at approval
    by_cases t1 : scope = 0 ∨ 4 ≤ scope ∨ (scope.testBit 0 ∧ !g.flags.approvePayment) ∨
        (scope.testBit 1 ∧ !g.flags.approveExecution)
    · rw [ite_eq_left t1] at approval
      cases approval
    by_cases t2 : scope.testBit 1 ∧ (st.senderApproved ∨ env.tx.resolveTarget g ≠ env.tx.sender)
    · rw [ite_eq_right t1, ite_eq_left t2] at approval
      cases approval
    by_cases t3 : scope.testBit 0 ∧ (st.payer.isSome ∨ ¬(st.senderApproved ∨ scope.testBit 1) ∨
        (state.getAccount (env.tx.resolveTarget g)).balance.toNat < env.maxCost)
    · rw [ite_eq_right t1, ite_eq_right t2, ite_eq_left t3] at approval
      cases approval
    rw [ite_eq_right t1, ite_eq_right t2, ite_eq_right t3] at approval
    by_cases pay : scope.testBit 0 = false
    · -- No payment: the balance is never read.
      rw [ite_eq_left pay] at approval
      cases approval
      refine .inl ⟨?_, rfl, fun other => ?_⟩
      · split <;> rfl
      · apply replay
        rw [e2 other, ite_eq_right t1, ite_eq_right t2,
          ite_eq_right (fun blocked => by rw [pay] at blocked; cases blocked.1),
          ite_eq_left pay]
    · -- Payment: the third test compares the balance with the escrow.
      have pays : scope.testBit 0 = true := by
        cases hb : scope.testBit 0
        · exact (pay hb).elim
        · rfl
      have sides : st.payer = none ∧ (st.senderApproved ∨ scope.testBit 1) ∧
          env.maxCost ≤ funds state (env.tx.resolveTarget g) := by
        refine ⟨?_, ?_, ?_⟩
        · cases hp : st.payer with
          | none => rfl
          | some _ => exact (t3 ⟨pays, .inl (by rw [hp]; rfl)⟩).elim
        · exact Decidable.byContradiction fun blocked => t3 ⟨pays, .inr (.inl blocked)⟩
        · exact Nat.not_lt.mp fun less => t3 ⟨pays, .inr (.inr less)⟩
      rw [ite_eq_right pay] at approval
      by_cases t4 : env.tx.nonceKeys.isEmpty ∧
          MAX_NONCE_SEQ ≤ (state.getAccount env.tx.sender).nonce
      · rw [ite_eq_left t4] at approval
        cases approval
      by_cases t5 : pool < nonceStateGas state env.tx
      · rw [ite_eq_right t4, ite_eq_left t5] at approval
        cases approval
      rw [ite_eq_right t4, ite_eq_right t5] at approval
      cases used : consumeNonceSet fork state env.tx with
      | error e =>
        rw [used] at approval
        cases approval
      | ok next =>
        rw [used] at approval
        cases approval
        refine .inr ⟨sides.1, _, rfl, sides.2.2, fun enough => ?_, fun short => ?_⟩
        · refine ⟨paid (funds state (env.tx.resolveTarget g) - c) next, ?_⟩
          apply replay
          rw [e2 state, ite_eq_right t1, ite_eq_right t2, ite_eq_right ?_, ite_eq_right pay,
            ite_eq_right t4, ite_eq_right t5, used]
          rintro ⟨-, recorded | blocked | short⟩
          · rw [sides.1] at recorded
            cases recorded
          · exact blocked sides.2.1
          · exact (Nat.not_lt.mpr enough) short
        · apply refused
          rw [e2 state, ite_eq_right t1, ite_eq_right t2,
            ite_eq_left ⟨pays, .inr (.inr short)⟩]

/-- What the loop holds after a `VERIFY` frame whose default code approved. -/
private def granted (be : BlockEnvironment fork) (env : FrameTxEnv) (f : Frame) (run : FrameRun)
    (state : TransactionState) (pool : Nat) (st : FrameTxState) : FrameRun :=
  let base : FrameRun := { run with state := { run.state with transientStorage := ∅ } }
  let t := env.tx.resolveTarget f
  after ⟨⟨.success, ⟨accountAccessCost fork (t ∉ frameWarm fork be base),
      f.limits.state.toNat - pool⟩, []⟩, 0,
    { state := state, st := st, receipts := run.receipts,
      journal := { run.journal with warmAddresses := (frameWarm fork be base).insert t } }⟩

/-- Relate default `VERIFY` outcomes to one step of the frame loop. -/
private theorem verify_step {be : BlockEnvironment fork} {env : FrameTxEnv} {gp i : Nat}
    {pc : Address → Option Address} {f : Frame} {run : FrameRun} {pe : Option FrameCheckpoint}
    (rest : List Frame) (mode : f.mode = .verify) (nb : f.flags.atomicBatch = false)
    (hpre : env.tx.resolveTarget f ∉ precompileAddresses fork)
    (hnp : isProtocolVerifier fork (env.tx.resolveTarget f) = false)
    (hcode : (run.state.getAccount (env.tx.resolveTarget f)).codeHash = EMPTY_CODE_HASH) :
    let base : FrameRun := { run with state := { run.state with transientStorage := ∅ } }
    let t := env.tx.resolveTarget f
    let code := defaultVerifyCode fork (base.state.recordAccountRead t) ⟨env, i, run.receipts⟩
      f.limits.state.toNat run.st f
    (∀ r, runFrames fork be env gp pc (f :: rest) i ⟨run, none, false, pe⟩ = .ok r →
      accountAccessCost fork (t ∉ frameWarm fork be base) ≤ f.limits.execution.toNat ∧
        ∃ state pool st, code = .approved state pool st) ∧
    (accountAccessCost fork (t ∉ frameWarm fork be base) ≤ f.limits.execution.toNat →
      (∀ state pool st, code = .approved state pool st →
        ∃ pe', runFrames fork be env gp pc (f :: rest) i ⟨run, none, false, pe⟩ =
          runFrames fork be env gp pc rest (i + 1)
            ⟨granted be env f run state pool st, none, false, pe'⟩) ∧
      (code = .refused → runFrames fork be env gp pc (f :: rest) i ⟨run, none, false, pe⟩ =
        .error (.invalid (.verifyFailed i)))) := by
  intro base t code
  have loop := loop_step (be := be) (env := env) (gp := gp) (pc := pc) (i := i) (run := run)
    (pe := pe) rest (.inr mode) nb
  have notProof : ¬ f.mode = .proof := by rw [mode]; decide
  have short : f.limits.execution.toNat < accountAccessCost fork (t ∉ frameWarm fork be base) →
      ∃ o, executeFrame fork be env gp pc i f base = .ok o ∧ o.receipt.status = .failure := by
    intro less
    exact ⟨_, executeFrame_of_lt_access notProof less, rfl⟩
  have enough : accountAccessCost fork (t ∉ frameWarm fork be base) ≤ f.limits.execution.toNat →
      (∀ state pool st, code = .approved state pool st → ∃ o,
        executeFrame fork be env gp pc i f base = .ok o ∧ o.receipt.status = .success ∧
          after o = granted be env f run state pool st) ∧
      (code = .refused → ∃ o,
        executeFrame fork be env gp pc i f base = .ok o ∧ o.receipt.status = .failure) ∧
      (code = .halted → ∃ o,
        executeFrame fork be env gp pc i f base = .ok o ∧ o.receipt.status = .failure) ∧
      ∀ e, code = .aborted e → executeFrame fork be env gp pc i f base = .error (.state e) := by
    intro cost
    have exec := executeFrame_eq_of_defaultVerify (blockEnv := be) (env := env)
      (gasPrice := gp) (precompiles := pc) (index := i) (run := base) mode hpre hnp hcode cost
    refine ⟨fun state pool st h => ?_, fun h => ?_, fun h => ?_, fun e h => ?_⟩
    all_goals
      rw [exec, (show defaultVerifyCode fork (base.state.recordAccountRead t)
        ⟨env, i, run.receipts⟩ f.limits.state.toNat run.st f = _ from h)] <;>
        first
        | exact ⟨_, rfl, rfl, rfl⟩
        | exact ⟨_, rfl, rfl⟩
        | rfl
  refine ⟨fun r ok => ?_, fun cost => ⟨fun state pool st h => ?_, fun h => ?_⟩⟩
  · have fails : ∀ o, executeFrame fork be env gp pc i f base = .ok o →
        o.receipt.status ≠ .failure := fun o ran bad =>
      nomatch (((loop.1 o ran).2.2 bad mode).symm.trans ok)
    have cost : accountAccessCost fork (t ∉ frameWarm fork be base) ≤
        f.limits.execution.toNat := by
      apply Nat.not_lt.mp
      intro less
      obtain ⟨o, ran, bad⟩ := short less
      exact fails o ran bad
    refine ⟨cost, ?_⟩
    cases h : code with
    | approved state pool st => exact ⟨_, _, _, rfl⟩
    | refused =>
      obtain ⟨o, ran, bad⟩ := (enough cost).2.1 h
      exact (fails o ran bad).elim
    | halted =>
      obtain ⟨o, ran, bad⟩ := (enough cost).2.2.1 h
      exact (fails o ran bad).elim
    | aborted e =>
      exact nomatch ((loop.2 _ ((enough cost).2.2.2 e h)).symm.trans ok)
  · obtain ⟨o, ran, good, eq⟩ := (enough cost).1 state pool st h
    rw [← eq]
    exact (loop.1 o ran).1 good
  · obtain ⟨o, ran, bad⟩ := (enough cost).2.1 h
    exact (loop.1 o ran).2.2 bad mode

/-- A proof frame at a protocol verifier, inside the loop, in two blocks and at two escrows. -/
private theorem proof_step {be1 be2 : BlockEnvironment fork} (hver : be1.verifiers = be2.verifiers)
    {env : FrameTxEnv} (c : Nat) {gp1 gp2 i : Nat} {pc1 pc2 : Address → Option Address} {f : Frame}
    {run1 : FrameRun} {pe1 : Option FrameCheckpoint} (rest : List Frame)
    (mode : f.mode = .proof) (nb : f.flags.atomicBatch = false)
    (hp : isProtocolVerifier fork (env.tx.resolveTarget f) = true) {r1 : FrameRun}
    (ok : runFrames fork be1 env gp1 pc1 (f :: rest) i ⟨run1, none, false, pe1⟩ = .ok r1) :
    ∃ receipt : FrameReceipt, ∀ (run : FrameRun) pe,
      (∃ pe', runFrames fork be1 env gp1 pc1 (f :: rest) i ⟨run, none, false, pe⟩ =
        runFrames fork be1 env gp1 pc1 rest (i + 1) ⟨after ⟨receipt, 0,
          { run with state := { run.state with transientStorage := ∅ } }⟩, none, false, pe'⟩) ∧
      ∃ pe', runFrames fork be2 (withEscrow env c) gp2 pc2 (f :: rest) i ⟨run, none, false, pe⟩ =
        runFrames fork be2 (withEscrow env c) gp2 pc2 rest (i + 1) ⟨after ⟨receipt, 0,
          { run with state := { run.state with transientStorage := ∅ } }⟩, none, false, pe'⟩ := by
  obtain ⟨holds, e1, e2⟩ : ∃ holds : Bool,
      (∀ run, executeFrame fork be1 env gp1 pc1 i f run =
        .ok ⟨⟨if holds then .success else .failure, ⟨f.limits.execution.toNat, 0⟩, []⟩, 0, run⟩) ∧
      ∀ run, executeFrame fork be2 (withEscrow env c) gp2 pc2 i f run =
        .ok ⟨⟨if holds then .success else .failure, ⟨f.limits.execution.toNat, 0⟩, []⟩, 0,
          run⟩ := by
    refine ⟨decide (accountAccessCost fork false ≤ f.limits.execution.toNat) &&
      proveWithProtocolVerifier be2.verifiers (env.tx.resolveTarget f)
        (f.resolveClaim (U256.fromBeBytes env.signatureHash)).1.toBeBytes
        (f.resolveClaim (U256.fromBeBytes env.signatureHash)).2.1.toBeBytes
        (f.resolveClaim (U256.fromBeBytes env.signatureHash)).2.2
        (f.limits.execution.toNat - accountAccessCost fork false),
      fun run => ?_, fun run => ?_⟩
    · rw [executeFrame_of_proof mode, proveClaim_of_isProtocolVerifier hp, hver]; try rfl
    · rw [executeFrame_of_proof mode,
        proveClaim_of_isProtocolVerifier (env := withEscrow env c) hp]; try rfl
  have l1 := fun run pe => (loop_step (be := be1) (env := env) (gp := gp1) (pc := pc1) (i := i)
    (run := run) (pe := pe) rest (.inl mode) nb).1 _ (e1 _)
  have l2 := fun run pe => (loop_step (be := be2) (env := withEscrow env c) (gp := gp2) (pc := pc2)
    (i := i) (run := run) (pe := pe) rest (.inl mode) nb).1 _ (e2 _)
  cases holds with
  | false =>
    nomatch (((l1 run1 pe1).2.1 rfl mode).symm.trans ok)
  | true => exact ⟨_, fun run pe => ⟨(l1 run pe).1 rfl, (l2 run pe).1 rfl⟩⟩

/-- Codes after a granted approval. -/
private theorem codes_granted {s0 : TransactionState} {run : FrameRun} {env env' : FrameTxEnv}
    {be : BlockEnvironment fork} {f : Frame} {rs : List FrameReceipt} {t : Address}
    {i pool pool' : Nat} {st st' : FrameTxState} {state : TransactionState}
    (codes : SameCodes s0 run.state)
    (h : defaultVerifyCode fork
      (({ run.state with transientStorage := ∅ } : TransactionState).recordAccountRead t)
      ⟨env, i, rs⟩ pool st f = .approved state pool' st') :
    SameCodes s0 (granted be env' f run state pool' st').state := by
  intro x
  obtain ⟨scope, grant⟩ := defaultVerifyCode_approved h
  show (state.getAccount x).codeHash = _
  rw [codes_approved grant x, TransactionState.getAccount_recordAccountRead]
  exact codes x

/-- After payment, replay preserves the payer, approvals, receipts and journal. -/
private theorem after_payment {be1 be2 : BlockEnvironment fork}
    (hver : be1.verifiers = be2.verifiers) (hcb : be1.coinbase = be2.coinbase) {env : FrameTxEnv}
    (c : Nat) {gp1 gp2 : Nat} {pc1 pc2 : Address → Option Address} (s0 : TransactionState) :
    ∀ (frames : List Frame) (i : Nat) (run1 run2 : FrameRun) (pe1 pe2 : Option FrameCheckpoint)
      (r1 : FrameRun),
      (∀ f ∈ frames, f.flags.atomicBatch = false) → (∀ f ∈ frames, Shape fork env s0 f) →
      run2.st = run1.st → run2.receipts = run1.receipts → run2.journal = run1.journal →
      run1.st.payer.isSome = true → SameCodes s0 run1.state → SameCodes s0 run2.state →
      runFrames fork be1 env gp1 pc1 frames i ⟨run1, none, false, pe1⟩ = .ok r1 →
      r1.st.payer = run1.st.payer ∧ ∃ r2,
        runFrames fork be2 (withEscrow env c) gp2 pc2 frames i ⟨run2, none, false, pe2⟩ = .ok r2 ∧
          r2.st = r1.st ∧ r2.receipts = r1.receipts ∧ r2.journal = r1.journal
  | [], i, run1, run2, pe1, pe2, r1, _, _, h1, h2, h3, _, _, _, ok => by
    rw [runFrames] at ok
    cases ok
    exact ⟨rfl, run2, (by rw [runFrames]), h1, h2, h3⟩
  | f :: rest, i, run1, run2, pe1, pe2, r1, hnb, hsh, h1, h2, h3, paid, k1, k2, ok => by
    have nb := hnb f List.mem_cons_self
    have hnb' := fun g hg => hnb g (List.mem_cons_of_mem f hg)
    have hsh' := fun g hg => hsh g (List.mem_cons_of_mem f hg)
    obtain ⟨state2, st2, rs2, j2⟩ := run2
    dsimp only at h1 h2 h3 k2
    subst h1 h2 h3
    rcases hsh f List.mem_cons_self with ⟨mode, hp⟩ | ⟨mode, hpre, hnp, hcode⟩
    · obtain ⟨receipt, steps⟩ := proof_step (be2 := be2) (gp2 := gp2) (pc2 := pc2) hver c rest mode
        nb hp ok
      obtain ⟨⟨q1, e1⟩, -⟩ := steps run1 pe1
      obtain ⟨-, q2, e2⟩ := steps ⟨state2, run1.st, run1.receipts, run1.journal⟩ pe2
      rw [e1] at ok
      rw [e2]
      refine after_payment hver hcb c s0 rest (i + 1) (after ⟨receipt, 0,
        { run1 with state := { run1.state with transientStorage := ∅ } }⟩)
        _ q1 q2 r1 hnb' hsh' ?_ ?_ ?_ ?_ ?_ ?_ ok
      · rfl
      · rfl
      · rfl
      · exact paid
      · exact k1
      · exact k2
    · have v1 := verify_step (be := be1) (env := env) (gp := gp1) (pc := pc1) (i := i)
        (run := run1) (pe := pe1) rest mode nb hpre hnp ((k1 _).trans hcode)
      have v2 := verify_step (be := be2) (env := withEscrow env c) (gp := gp2) (pc := pc2) (i := i)
        (run := ⟨state2, run1.st, run1.receipts, run1.journal⟩) (pe := pe2) rest mode nb hpre hnp
        ((k2 _).trans hcode)
      obtain ⟨cost, state, pool, st, code⟩ := v1.1 r1 ok
      obtain ⟨q1, e1⟩ := (v1.2 cost).1 state pool st code
      have warm : ∀ a b : TransactionState,
          frameWarm fork be2 ⟨a, run1.st, run1.receipts, run1.journal⟩ =
            frameWarm fork be1 ⟨b, run1.st, run1.receipts, run1.journal⟩ := fun _ _ => by
        unfold frameWarm
        rw [hcb]
      rcases default_escrow (c := c) code with ⟨same, -, again⟩ | ⟨unpaid, -⟩
      · have cost2 := v2.2 (by
          rw [warm _ { run1.state with transientStorage := ∅ }]
          exact cost)
        obtain ⟨q2, e2⟩ := cost2.1 _ _ _ (again _)
        rw [e1] at ok
        rw [e2, ← same]
        refine after_payment hver hcb c s0 rest (i + 1)
          (granted be1 env f run1 state pool st) _ q1 q2 r1 hnb' hsh' ?_ ?_ ?_ ?_ ?_ ?_ ok
        · rfl
        · unfold granted after
          dsimp only
          rw [warm _ { run1.state with transientStorage := ∅ }]
        · unfold granted after
          dsimp only
          rw [warm _ { run1.state with transientStorage := ∅ }]
        · show st.payer.isSome = true
          rw [same]
          exact paid
        · exact codes_granted k1 code
        · exact codes_granted (run := ⟨state2, run1.st, run1.receipts, run1.journal⟩) k2 (again _)
      · rw [unpaid] at paid
        cases paid

/-- Both runs agree up to payment, where the payer's initial balance determines the outcome. -/
private theorem two_escrows {be1 be2 : BlockEnvironment fork}
    (hver : be1.verifiers = be2.verifiers) (hcb : be1.coinbase = be2.coinbase) {env : FrameTxEnv}
    (c : Nat) {gp1 gp2 : Nat} {pc1 pc2 : Address → Option Address} (s0 : TransactionState) :
    ∀ (frames : List Frame) (i : Nat) (run : FrameRun) (pe1 pe2 : Option FrameCheckpoint)
      (r1 : FrameRun),
      (∀ f ∈ frames, f.flags.atomicBatch = false) → (∀ f ∈ frames, Shape fork env s0 f) →
      run.st.payer = none → (∀ x, run.state.getAccount x = s0.getAccount x) →
      runFrames fork be1 env gp1 pc1 frames i ⟨run, none, false, pe1⟩ = .ok r1 →
      ∀ P, r1.st.payer = some P →
        (c ≤ funds s0 P → ∃ r2,
          runFrames fork be2 (withEscrow env c) gp2 pc2 frames i ⟨run, none, false, pe2⟩ = .ok r2 ∧
            r2.st = r1.st ∧ r2.receipts = r1.receipts ∧ r2.journal = r1.journal) ∧
        (funds s0 P < c → ∃ j,
          runFrames fork be2 (withEscrow env c) gp2 pc2 frames i ⟨run, none, false, pe2⟩ =
            .error (.invalid (.verifyFailed j)))
  | [], i, run, pe1, pe2, r1, _, _, unpaid, _, ok, P, payer => by
    rw [runFrames] at ok
    cases ok
    rw [unpaid] at payer
    cases payer
  | f :: rest, i, run, pe1, pe2, r1, hnb, hsh, unpaid, same, ok, P, payer => by
    have nb := hnb f List.mem_cons_self
    have hnb' := fun g hg => hnb g (List.mem_cons_of_mem f hg)
    have hsh' := fun g hg => hsh g (List.mem_cons_of_mem f hg)
    have codes : SameCodes s0 run.state := fun x => congrArg Account.codeHash (same x)
    rcases hsh f List.mem_cons_self with ⟨mode, hp⟩ | ⟨mode, hpre, hnp, hcode⟩
    · obtain ⟨receipt, steps⟩ := proof_step (be2 := be2) (gp2 := gp2) (pc2 := pc2) hver c rest mode
        nb hp ok
      obtain ⟨⟨q1, e1⟩, -⟩ := steps run pe1
      obtain ⟨-, q2, e2⟩ := steps run pe2
      rw [e1] at ok
      rw [e2]
      refine two_escrows hver hcb c s0 rest (i + 1) _ q1 q2 r1 hnb' hsh' ?_ ?_ ok P payer
      · exact unpaid
      · exact same
    · have v1 := verify_step (be := be1) (env := env) (gp := gp1) (pc := pc1) (i := i)
        (run := run) (pe := pe1) rest mode nb hpre hnp ((codes _).trans hcode)
      have v2 := verify_step (be := be2) (env := withEscrow env c) (gp := gp2) (pc := pc2) (i := i)
        (run := run) (pe := pe2) rest mode nb hpre hnp ((codes _).trans hcode)
      have warm : ∀ a : FrameRun, frameWarm fork be2 a = frameWarm fork be1 a := fun _ => by
        unfold frameWarm
        rw [hcb]
      have next : ∀ state pool st, granted be2 (withEscrow env c) f run state pool st =
          granted be1 env f run state pool st := fun _ _ _ => by
        unfold granted
        dsimp only
        rw [warm]
      obtain ⟨cost, state, pool, st, code⟩ := v1.1 r1 ok
      obtain ⟨q1, e1⟩ := (v1.2 cost).1 state pool st code
      have cost2 := v2.2 (by rw [warm]; exact cost)
      rw [e1] at ok
      rcases default_escrow (c := c) code with ⟨keep, eq, again⟩ | ⟨-, t, pays, -, more, less⟩
      · -- An execution-only approval keeps the accounts.
        obtain ⟨q2, e2⟩ := cost2.1 _ _ _ (again _)
        rw [e2, next, ← eq]
        refine two_escrows hver hcb c s0 rest (i + 1) _ q1 q2 r1 hnb' hsh' ?_ ?_ ok P payer
        · exact keep.trans unpaid
        · intro x
          show state.getAccount x = _
          rw [eq, TransactionState.getAccount_recordAccountRead]
          exact same x
      · -- The payer approved.
        have later : ∀ s2, defaultVerifyCode fork
            (({ run.state with transientStorage := ∅ } : TransactionState).recordAccountRead
              (env.tx.resolveTarget f)) ⟨withEscrow env c, i, run.receipts⟩
              f.limits.state.toNat run.st f = .approved s2 pool st →
            ∀ q2, r1.st.payer = st.payer ∧ ∃ r2,
              runFrames fork be2 (withEscrow env c) gp2 pc2 rest (i + 1)
                ⟨granted be1 env f run s2 pool st, none, false, q2⟩ = .ok r2 ∧
                r2.st = r1.st ∧ r2.receipts = r1.receipts ∧ r2.journal = r1.journal := by
          intro s2 code2 q2
          refine after_payment hver hcb c s0 rest (i + 1)
            (granted be1 env f run state pool st) _ q1 q2 r1 hnb' hsh' ?_ ?_ ?_ ?_ ?_ ?_ ok
          · rfl
          · rfl
          · rfl
          · show st.payer.isSome = true
            rw [pays]
            rfl
          · exact codes_granted codes code
          · exact codes_granted codes code2
        have who : r1.st.payer = st.payer := (after_payment (be2 := be2) (gp2 := gp2) (pc2 := pc2)
          hver hcb env.maxCost s0 rest (i + 1)
          (granted be1 env f run state pool st) (granted be1 env f run state pool st)
          q1 none r1 hnb' hsh' rfl rfl rfl (by
            show st.payer.isSome = true
            rw [pays]
            rfl) (codes_granted codes code) (codes_granted codes code) ok).1
        have eq : t = P := by
          rw [payer, pays] at who
          exact (Option.some.inj who).symm
        subst P
        have bal : funds (({ run.state with transientStorage := ∅ } :
            TransactionState).recordAccountRead (env.tx.resolveTarget f)) t = funds s0 t := by
          unfold funds
          rw [TransactionState.getAccount_recordAccountRead]
          exact congrArg (fun a : Account => a.balance.toNat) (same t)
        rw [bal] at more less
        refine ⟨fun enough => ?_, fun short => ⟨i, cost2.2 (less short)⟩⟩
        obtain ⟨s2, code2⟩ := more enough
        obtain ⟨q2, e2⟩ := cost2.1 _ _ _ code2
        rw [e2, next]
        exact (later s2 code2 q2).2

/-- At a fixed blob base fee, the largest escrow over the base fees that the budget admits. -/
private theorem worst_escrow {tx : FrameTransaction} {maxGas blobBaseFee : Nat} (gas : 0 < maxGas)
    (blob : frameBlobGas tx * blobBaseFee ≤ tx.fees.maxFee) :
    (∀ baseFee fees, frameFees tx maxGas baseFee blobBaseFee = .ok fees →
      fees.maxCost ≤ tx.fees.maxFee - (if tx.fees.maxPriorityFeePerGas = 0 then
        (tx.fees.maxFee - frameBlobGas tx * blobBaseFee) % maxGas else 0)) ∧
    ∃ baseFee fees, frameFees tx maxGas baseFee blobBaseFee = .ok fees ∧
      fees.maxCost = tx.fees.maxFee - (if tx.fees.maxPriorityFeePerGas = 0 then
        (tx.fees.maxFee - frameBlobGas tx * blobBaseFee) % maxGas else 0) := by
  unfold frameFees requiredMaxFee
  dsimp only
  generalize frameBlobGas tx * blobBaseFee = blob' at blob ⊢
  generalize tx.fees.maxFee = F at blob ⊢
  generalize tx.fees.maxPriorityFeePerGas = tip
  have split := Nat.div_add_mod (F - blob') maxGas
  have small := Nat.mod_lt (F - blob') gas
  constructor
  · intro baseFee fees h
    by_cases over : F < maxGas * baseFee + blob'
    · rw [ite_eq_left over] at h
      cases h
    · rw [ite_eq_right over] at h
      cases h
      dsimp only
      by_cases zero : tip = 0
      · rw [ite_eq_left zero, zero, Nat.zero_mul, Nat.zero_min, Nat.add_zero]
        have le : baseFee ≤ (F - blob') / maxGas := by
          rw [Nat.le_div_iff_mul_le gas, Nat.mul_comm]
          omega
        have := Nat.mul_le_mul_left maxGas le
        omega
      · rw [ite_eq_right zero]
        have capped := Nat.min_le_right (tip * maxGas) (F - (maxGas * baseFee + blob'))
        omega
  · refine ⟨(F - blob') / maxGas, _, (ite_eq_right (by omega)), ?_⟩
    dsimp only
    by_cases zero : tip = 0
    · rw [ite_eq_left zero, zero, Nat.zero_mul, Nat.zero_min, Nat.add_zero]
      omega
    · rw [ite_eq_right zero]
      have tipBudget : maxGas ≤ tip * maxGas :=
        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero zero)
      have fits : F - (maxGas * ((F - blob') / maxGas) + blob') ≤ tip * maxGas := by
        omega
      rw [Nat.min_eq_right fits]
      omega

/-- A successful validation prefix replays exactly when its payer can cover the escrow.

At a fixed blob base fee, a zero priority fee can lower the largest escrow by a remainder. -/
theorem reservation_exact {env : FrameTxEnv} {pre : List Frame}
    (hnb : ∀ f ∈ pre, f.flags.atomicBatch = false) {be1 be2 : BlockEnvironment fork}
    (hver : be1.verifiers = be2.verifiers) (hcb : be1.coinbase = be2.coinbase)
    (gp1 gp2 : Nat) (pc1 pc2 : Address → Option Address) {s : TransactionState}
    (hshape : ∀ f ∈ pre,
      (f.mode = .proof ∧ isProtocolVerifier fork (env.tx.resolveTarget f) = true) ∨
      (f.mode = .verify ∧ env.tx.resolveTarget f ∉ precompileAddresses fork ∧
        isProtocolVerifier fork (env.tx.resolveTarget f) = false ∧
        (s.getAccount (env.tx.resolveTarget f)).codeHash = EMPTY_CODE_HASH))
    {r1 : FrameRun} (hrun : runFrames fork be1 env gp1 pc1 pre 0 (.start env.tx s) = .ok r1)
    {P : Address} (hpayer : r1.st.payer = some P) :
    (∀ c,
      (c ≤ (s.getAccount P).balance.toNat → ∃ r2,
        runFrames fork be2 { env with maxCost := c } gp2 pc2 pre 0 (.start env.tx s) = .ok r2 ∧
          r2.st = r1.st ∧ r2.receipts = r1.receipts ∧ r2.journal = r1.journal) ∧
      ((s.getAccount P).balance.toNat < c → ∃ i,
        runFrames fork be2 { env with maxCost := c } gp2 pc2 pre 0 (.start env.tx s) =
          .error (.invalid (.verifyFailed i)))) ∧
    ∀ maxGas blobBaseFee, 0 < maxGas → frameBlobGas env.tx * blobBaseFee ≤ env.tx.fees.maxFee →
      ((∀ baseFee fees, frameFees env.tx maxGas baseFee blobBaseFee = .ok fees → ∃ r2,
        runFrames fork be2 { env with maxCost := fees.maxCost } gp2 pc2 pre 0 (.start env.tx s) =
          .ok r2) ↔
        env.tx.fees.maxFee - (if env.tx.fees.maxPriorityFeePerGas = 0 then
          (env.tx.fees.maxFee - frameBlobGas env.tx * blobBaseFee) % maxGas else 0) ≤
            (s.getAccount P).balance.toNat) := by
  have key := fun c => two_escrows (be2 := be2) (gp2 := gp2) (pc2 := pc2) hver hcb c s pre 0
    (FrameLoop.start env.tx s).run none none r1 hnb hshape rfl (fun _ => rfl) hrun P hpayer
  refine ⟨key, fun maxGas blobBaseFee gas blob => ?_⟩
  obtain ⟨most, baseFee, fees, admitted, worst⟩ := worst_escrow gas blob
  constructor
  · intro all
    apply Nat.not_lt.mp
    rw [← worst]
    intro short
    obtain ⟨r2, ok⟩ := all baseFee fees admitted
    obtain ⟨i, bad⟩ := (key fees.maxCost).2 short
    nomatch (ok.symm.trans bad)
  · intro enough baseFee fees admitted
    obtain ⟨r2, ok, -⟩ := (key fees.maxCost).1 (Nat.le_trans (most baseFee fees admitted) enough)
    exact ⟨r2, ok⟩

end EthLib.Execution.Transactions
