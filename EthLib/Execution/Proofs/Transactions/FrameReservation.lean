module

public import EthLib.Execution.Proofs.Transactions.FrameFees
public import EthLib.Execution.Proofs.Transactions.FrameSteps
public import EthLib.Execution.Proofs.Transactions.ProofFrame

/-!
# Proofs: the escrow that the validation prefix of a frame transaction reserves

A run of proof frames and default `VERIFY` frames splits off the front of a transaction's run.

When that prefix sets a payer, the run passes it at an escrow exactly when the payer covers it.

At a fixed blob base fee, the largest escrow over the admitted base fees decides every block.

EIP-8141 defines the [validation prefix][prefix], [account key][key] and [fee budget][budget].

[key]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#account-key
[prefix]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#validation-prefix-and-execution-body
[budget]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#fee-budget
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork}

/-! ## Codes -/

/-- Both states return the same code hashes and the same code for each hash. -/
private def SameCodes (a b : TransactionState) : Prop :=
  (∀ x, (b.getAccount x).codeHash = (a.getAccount x).codeHash) ∧ b.getCode = a.getCode

/-- A change of one account that keeps its code hash keeps every code hash. -/
private theorem sameCodes_modifyState {s s' : TransactionState} {address : Address}
    {f : Account → Except StateError Account}
    (hf : ∀ acc acc', f acc = .ok acc' → acc'.codeHash = acc.codeHash)
    (h : s.modifyState fork address f = .ok s') : SameCodes s s' := by
  refine ⟨?_, TransactionState.getCode_modifyState h⟩
  obtain ⟨acc, hfa, hself, hother⟩ := TransactionState.modifyState_eq_ok h
  intro x
  by_cases hx : x = address
  · subst hx
    rw [hself]
    exact hf _ _ hfa
  · rw [hother x hx]

/-- An accepted approval keeps all code hashes and the code table. -/
private theorem sameCodes_of_approved {state state' : TransactionState} {view : FrameView}
    {pool pool' : Nat} {st st' : FrameTxState} {scope : Nat}
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st') :
    SameCodes state state' :=
  rel_of_approved (P := SameCodes) (fun _ => ⟨fun _ => rfl, rfl⟩)
    (fun hab hbc => ⟨fun x => (hbc.1 x).trans (hab.1 x), hbc.2.trans hab.2⟩)
    (fun h => sameCodes_modifyState (fun _ _ e => by cases e; rfl) h)
    (fun h => sameCodes_modifyState (fun _ _ e => by cases e; rfl) h) h

/-- A protocol proof or a native `VERIFY` frame under both precompile maps. -/
def NativeValidationFrame (fork : Fork) (env : FrameTxEnv) (pc1 pc2 : Address → Option Address)
    (s : TransactionState) (f : Frame) : Prop :=
  (f.mode = .proof ∧ isProtocolVerifier fork (env.tx.resolveTarget f) = true) ∨
    (f.mode = .verify ∧
      frameHasPrecompile fork pc1 (env.tx.resolveTarget f) = false ∧
      frameHasPrecompile fork pc2 (env.tx.resolveTarget f) = false ∧
      isProtocolVerifier fork (env.tx.resolveTarget f) = false ∧
      ((s.getAccount (env.tx.resolveTarget f)).codeHash = EMPTY_CODE_HASH ∨
        isKeyedAccount fork s (env.tx.resolveTarget f) = true))

/-- An unchanged code hash and code table preserve native dispatch. -/
private theorem SameCodes.native {a b : TransactionState} {x : Address}
    (same : SameCodes a b)
    (code : (a.getAccount x).codeHash = EMPTY_CODE_HASH ∨ isKeyedAccount fork a x = true) :
    (b.getAccount x).codeHash = EMPTY_CODE_HASH ∨ isKeyedAccount fork b x = true := by
  unfold isKeyedAccount TransactionState.getAccountCode at *
  rw [same.1 x, same.2]
  exact code

/-- What the loop records after a frame. -/
private def after (o : FrameOutcome) : FrameRun :=
  { o.run with
    receipts := applyRefunds o.run.receipts o.run.st.refunds ++ [o.receipt]
    st := { o.run.st with refunds := ∅ }
    journal := { o.run.journal with refund := o.run.journal.refund + o.refund } }

/-- One step of the loop at a proof or `VERIFY` frame outside an atomic batch. -/
private theorem runFrames_step {be : BlockEnvironment fork} {env : FrameTxEnv} {gp : Nat}
    {pc : Address → Option Address} {f : Frame} {i : Nat} {run : FrameRun} (ys : List Frame)
    (mode : f.mode = .proof ∨ f.mode = .verify) (nb : f.flags.atomicBatch = false) :
    (∀ o, executeFrame fork be env gp pc i f
        { run with state := { run.state with transientStorage := ∅ } } = .ok o →
      (o.receipt.status ≠ .failure →
        runFrames fork be env gp pc (f :: ys) i ⟨run, none, false⟩ =
          runFrames fork be env gp pc ys (i + 1) ⟨after o, none, false⟩) ∧
      (o.receipt.status = .failure → f.mode = .proof →
        runFrames fork be env gp pc (f :: ys) i ⟨run, none, false⟩ =
          .error (.invalid (.claimFailed i))) ∧
      (o.receipt.status = .failure → f.mode = .verify →
        runFrames fork be env gp pc (f :: ys) i ⟨run, none, false⟩ =
          .error (.invalid (.verifyFailed i)))) ∧
    ∀ e, executeFrame fork be env gp pc i f
        { run with state := { run.state with transientStorage := ∅ } } = .error e →
      runFrames fork be env gp pc (f :: ys) i ⟨run, none, false⟩ = .error (.aborted e) := by
  have ns : f.mode ≠ .sender := by rcases mode with m | m <;> rw [m] <;> decide
  refine ⟨fun o hx => ⟨fun ok => ?_, fun bad m => ?_, fun bad m => ?_⟩, fun e hx => ?_⟩
  · rw [runFrames]
    simp only [nb, Bool.false_eq_true, Option.isNone_none, and_true, ↓reduceIte, ns,
      Bool.not_eq_eq_eq_not, Bool.not_true, false_and, bind, Except.bind, Except.mapError, hx, ok,
      and_false]
    rfl
  · exact runFrames_claimFailed rfl m hx bad
  · rw [runFrames]
    simp only [nb, Bool.false_eq_true, Option.isNone_none, and_true, ↓reduceIte, m, reduceCtorEq,
      Bool.not_eq_eq_eq_not, Bool.not_true, false_and, bind, Except.bind, Except.mapError, hx, bad,
      and_self, throw, throwThe, MonadExceptOf.throw]
  · rw [runFrames]
    simp only [nb, Bool.false_eq_true, Option.isNone_none, and_true, ↓reduceIte, ns,
      Bool.not_eq_eq_eq_not, Bool.not_true, false_and, bind, Except.bind, Except.mapError, hx]

/-- The view of a frame transaction at another escrow. -/
private abbrev withEscrow (env : FrameTxEnv) (c : Nat) : FrameTxEnv := { env with maxCost := c }

/-- The balance of an account, as a number. -/
private def funds (s : TransactionState) (x : Address) : Nat := (s.getAccount x).balance.toNat

/-- A payment approval leaves execution approved, even if the sender approved it earlier. -/
private theorem senderApproved_of_payment {state state' : TransactionState} {view : FrameView}
    {pool pool' scope : Nat} {st st' : FrameTxState} {frame : Frame}
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st')
    (hf : view.frame? = some frame) (pay : scope.testBit 0 = true) :
    st'.senderApproved = true := by
  obtain ⟨-, -, order, -⟩ := attemptApproval_approved_payment h hf pay
  rcases order with earlier | now
  · simp only [attemptApproval, Id.run, hf, pay, earlier, ↓reduceIte] at h
    repeat' split at h
    all_goals cases h <;> first | rfl | exact earlier
  · exact (attemptApproval_approved_execution h hf now).2.2.2

/-- A native verification that approved reaches the same approval step at any escrow. -/
private theorem verifyApproval_withMaxCost {state state' : TransactionState} {env : FrameTxEnv}
    {i pool pool' : Nat} {rs : List FrameReceipt} {st st' : FrameTxState} {f : Frame}
    {empty : Bool} {check : KeyCheck}
    -- The first verification approved.
    (h : verifyApproval fork state { env, index := i, receipts := rs } pool st f empty check =
      .approved state' pool' st') (c : Nat) :
    -- Changing the escrow keeps the claim and the result of the key check.
    let view : FrameView := { env := withEscrow env c, index := i, receipts := rs }
    verifyApproval fork state view pool st f empty check =
      attemptApproval fork state view pool st (f.flags.toNat % 4) := by
  dsimp only
  cases empty
  · -- The stored key passed, including the charge for each read.
    simp only [verifyApproval, Bool.false_eq_true, ↓reduceIte] at h ⊢
    split at h <;> first | cases h | rfl
  · -- An account without code uses the same claim at either escrow.
    obtain ⟨scope, data, claim, -⟩ := defaultVerifyCode_eq_approved_iff.mp h
    simp only [verifyApproval, defaultVerifyCode, scope, data, ne_eq, not_true_eq_false,
      ↓reduceIte]
    exact ite_eq_left claim

/-- Only payment depends on the escrow, and the payer must cover it in full. -/
private theorem verifyApproval_escrow {state state' : TransactionState} {env : FrameTxEnv}
    -- The key check and the approval context of the verification.
    {c i : Nat} {rs : List FrameReceipt} {pool pool' : Nat} {st st' : FrameTxState} {f : Frame}
    {empty : Bool} {check : KeyCheck}
    -- Verification at the original escrow granted the requested scope.
    (h : verifyApproval fork state { env, index := i, receipts := rs } pool st f empty check =
      .approved state' pool' st') :
    -- Without payment the same approval succeeds and keeps the state.
    let view : FrameView := { env := withEscrow env c, index := i, receipts := rs }
    let code := verifyApproval fork state view pool st f empty check
    (st'.payer = st.payer ∧ state' = state ∧ code = .approved state pool' st') ∨
    -- Payment completes both approvals and selects a payer.
    (st'.senderApproved = true ∧ ∃ t, st'.payer = some t ∧
      -- A balance that covers the new escrow gives the same approvals.
      (c ≤ funds state t → ∃ s2, code = .approved s2 pool' st') ∧
      -- A lower balance causes a refusal.
      (funds state t < c → code = .refused)) := by
  dsimp only
  rw [verifyApproval_withMaxCost h c]
  have approval : attemptApproval fork state ⟨env, i, rs⟩ pool st (f.flags.toNat % 4) =
      .approved state' pool' st' := (verifyApproval_withMaxCost h env.maxCost).symm.trans h
  cases frame : (⟨env, i, rs⟩ : FrameView).frame? with
  | none =>
    unfold attemptApproval at approval
    rw [frame] at approval
    cases approval
  | some g =>
    cases pay : (f.flags.toNat % 4).testBit 0 with
    | false =>
      obtain ⟨same, -, rfl⟩ := attemptApproval_approved_noPayment approval pay
      exact .inl ⟨rfl, same, attemptApproval_withMaxCost_of_noPayment approval pay c state⟩
    | true =>
      obtain ⟨-, -, -, -, payer, -⟩ := attemptApproval_approved_payment approval frame pay
      exact .inr ⟨senderApproved_of_payment approval frame pay, _, payer,
        fun enough => attemptApproval_withMaxCost_of_le approval frame pay enough,
        fun short => attemptApproval_eq_refused_of_balance_lt pool st frame pay short⟩

/-- What the loop holds after a native verification, including any paid key reads. -/
private def granted (be : BlockEnvironment fork) (env : FrameTxEnv) (f : Frame) (run : FrameRun)
    (check : KeyCheck) (state : TransactionState) (pool : Nat) (st : FrameTxState) : FrameRun :=
  let t := env.tx.resolveTarget f
  after {
    receipt := { status := .success, logs := [], gasUsed := {
      execution := f.limits.execution.toNat - check.gasLeft
      state := f.limits.state.toNat - pool } }
    refund := 0
    run := {
      state := check.record state t, st, receipts := run.receipts
      journal := { run.journal with
        warmAddresses := (frameWarm fork be run).insert t
        warmKeys := check.warmKeys run.journal.warmKeys t } } }

/-- Each outcome of the default `VERIFY` code fixes one step of the frame loop. -/
private theorem runFrames_verify {be : BlockEnvironment fork} {env : FrameTxEnv} {gp i : Nat}
    {pc : Address → Option Address} {f : Frame} {run : FrameRun}
    (rest : List Frame)
    -- The frame requests verification.
    (mode : f.mode = .verify)
    -- No atomic batch includes it.
    (nb : f.flags.atomicBatch = false)
    -- No precompile takes the call in this run.
    (hpre : frameHasPrecompile fork pc (env.tx.resolveTarget f) = false)
    -- The target is outside the protocol verifiers.
    (hnp : isProtocolVerifier fork (env.tx.resolveTarget f) = false)
    -- The target has no code or holds the indicator for the default code.
    (hcode : (run.state.getAccount (env.tx.resolveTarget f)).codeHash = EMPTY_CODE_HASH ∨
      isKeyedAccount fork run.state (env.tx.resolveTarget f) = true) :
    -- The frame starts with empty transient storage.
    let base : FrameRun := { run with state := { run.state with transientStorage := ∅ } }
    let t := env.tx.resolveTarget f
    -- Only a keyed target needs storage reads after the target read.
    let state := base.state.recordAccountRead t
    let empty := (state.getAccount t).codeHash == EMPTY_CODE_HASH
    let access := accountAccessCost fork (AccessKind.of t (frameWarm fork be base))
    let check := verifyKeyCheck fork state env f t empty (f.limits.execution.toNat - access)
      run.journal.warmKeys
    let view : FrameView := { env, index := i, receipts := run.receipts }
    let code := verifyApproval fork state view f.limits.state.toNat run.st f empty check
    -- A successful run paid for access and obtained approval.
    (∀ r, runFrames fork be env gp pc (f :: rest) i ⟨run, none, false⟩ = .ok r →
      accountAccessCost fork (AccessKind.of t (frameWarm fork be base)) ≤ f.limits.execution.toNat ∧
        ∃ state pool st, code = .approved state pool st) ∧
    -- Once the frame can pay for access, approval advances the loop.
    (accountAccessCost fork (AccessKind.of t (frameWarm fork be base)) ≤ f.limits.execution.toNat →
      (∀ state pool st, code = .approved state pool st →
        runFrames fork be env gp pc (f :: rest) i ⟨run, none, false⟩ =
          runFrames fork be env gp pc rest (i + 1)
            { run := granted be env f run check state pool st, batch := none, skip := false }) ∧
      -- Refusal invalidates the transaction at this frame.
      (code = .refused → runFrames fork be env gp pc (f :: rest) i ⟨run, none, false⟩ =
        .error (.invalid (.verifyFailed i)))) := by
  intro base t read empty access check view code
  have loop := runFrames_step (be := be) (env := env) (gp := gp) (pc := pc) (i := i) (run := run)
    rest (.inr mode) nb
  have notProof : ¬ f.mode = .proof := by rw [mode]; decide
  have short : f.limits.execution.toNat < accountAccessCost fork
      (AccessKind.of t (frameWarm fork be base)) →
      ∃ o, executeFrame fork be env gp pc i f base = .ok o ∧ o.receipt.status = .failure := by
    intro less
    exact ⟨_, executeFrame_of_lt_access notProof less, rfl⟩
  have enough : accountAccessCost fork
      (AccessKind.of t (frameWarm fork be base)) ≤ f.limits.execution.toNat →
      (∀ state pool st, code = .approved state pool st → ∃ o,
        executeFrame fork be env gp pc i f base = .ok o ∧ o.receipt.status = .success ∧
          after o = granted be env f run check state pool st) ∧
      (code = .refused → ∃ o,
        executeFrame fork be env gp pc i f base = .ok o ∧ o.receipt.status = .failure) ∧
      (code = .halted → ∃ o,
        executeFrame fork be env gp pc i f base = .ok o ∧ o.receipt.status = .failure) ∧
      ∀ e, code = .aborted e → executeFrame fork be env gp pc i f base = .error (.state e) := by
    intro cost
    have native : (read.getAccount t).codeHash = EMPTY_CODE_HASH ∨
        isKeyedAccount fork read t = true := hcode
    have paid := Nat.not_lt.mpr cost
    dsimp only [read, t, base] at native paid ⊢
    refine ⟨fun state pool st h => ?_, fun h => ?_, fun h => ?_, fun e h => ?_⟩
    -- Dispatch and entry are fixed, so only the approval outcome remains.
    all_goals
      dsimp only [code, view, check, access, empty, read, t, base] at h
      unfold executeFrame
      simp only [mode, reduceCtorEq, ↓reduceIte, paid, hpre, hnp, Bool.not_false, native,
        and_self, h]
    · exact ⟨_, rfl, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
    · rfl
  refine ⟨fun r ok => ?_, fun cost => ⟨fun state pool st h => ?_, fun h => ?_⟩⟩
  · have fails : ∀ o, executeFrame fork be env gp pc i f base = .ok o →
        o.receipt.status ≠ .failure := fun o ran bad =>
      nomatch (((loop.1 o ran).2.2 bad mode).symm.trans ok)
    have cost : accountAccessCost fork (AccessKind.of t (frameWarm fork be base)) ≤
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
    exact (loop.1 o ran).1 (by rw [good]; decide)
  · obtain ⟨o, ran, bad⟩ := (enough cost).2.1 h
    exact (loop.1 o ran).2.2 bad mode

/-- A proof frame at a protocol verifier steps the same in two blocks with the same verifiers.

The escrow of the second run can differ. -/
private theorem runFrames_proof {be1 be2 : BlockEnvironment fork}
    (hver : be1.verifiers = be2.verifiers)
    {env : FrameTxEnv} (c : Nat) {gp1 gp2 i : Nat} {pc1 pc2 : Address → Option Address} {f : Frame}
    {run1 : FrameRun} (rest : List Frame)
    (mode : f.mode = .proof) (nb : f.flags.atomicBatch = false)
    (hp : isProtocolVerifier fork (env.tx.resolveTarget f) = true) {r1 : FrameRun}
    (ok : runFrames fork be1 env gp1 pc1 (f :: rest) i ⟨run1, none, false⟩ = .ok r1) :
    ∃ receipt : FrameReceipt, ∀ run : FrameRun,
      runFrames fork be1 env gp1 pc1 (f :: rest) i ⟨run, none, false⟩ =
        runFrames fork be1 env gp1 pc1 rest (i + 1) ⟨after ⟨receipt, 0,
          { run with state := { run.state with transientStorage := ∅ } }⟩, none, false⟩ ∧
      runFrames fork be2 (withEscrow env c) gp2 pc2 (f :: rest) i ⟨run, none, false⟩ =
        runFrames fork be2 (withEscrow env c) gp2 pc2 rest (i + 1) ⟨after ⟨receipt, 0,
          { run with state := { run.state with transientStorage := ∅ } }⟩, none, false⟩ := by
  obtain ⟨holds, e1, e2⟩ : ∃ holds : Bool,
      (∀ run, executeFrame fork be1 env gp1 pc1 i f run =
        .ok ⟨⟨if holds then .success else .failure, ⟨f.limits.execution.toNat, 0⟩, []⟩, 0, run⟩) ∧
      ∀ run, executeFrame fork be2 (withEscrow env c) gp2 pc2 i f run =
        .ok ⟨⟨if holds then .success else .failure, ⟨f.limits.execution.toNat, 0⟩, []⟩, 0,
          run⟩ := by
    refine ⟨decide (accountAccessCost fork .warm ≤ f.limits.execution.toNat) &&
      proveProtocolInput be2.verifiers (env.tx.resolveTarget f) (verifierInput env f)
        (f.limits.execution.toNat - accountAccessCost fork .warm),
      fun run => ?_, fun run => ?_⟩
    · rw [executeFrame_of_proof mode, proveClaim_of_isProtocolVerifier hp, hver]
      rfl
    · rw [executeFrame_of_proof mode,
        proveClaim_of_isProtocolVerifier (env := withEscrow env c) hp]
      rfl
  have l1 := fun run => (runFrames_step (be := be1) (env := env) (gp := gp1) (pc := pc1) (i := i)
    (run := run) rest (.inl mode) nb).1 _ (e1 _)
  have l2 := fun run => (runFrames_step (be := be2) (env := withEscrow env c) (gp := gp2)
    (pc := pc2) (i := i) (run := run) rest (.inl mode) nb).1 _ (e2 _)
  cases holds with
  | false =>
    nomatch (((l1 run1).2.1 rfl mode).symm.trans ok)
  | true => exact ⟨_, fun run => ⟨(l1 run).1 (by simp), (l2 run).1 (by simp)⟩⟩

/-- After payment, only protocol proofs can succeed in this prefix. -/
private theorem runFrames_paid {be1 be2 : BlockEnvironment fork}
    -- The two blocks use the same verifiers.
    (hver : be1.verifiers = be2.verifiers) {env : FrameTxEnv}
    (c : Nat) {gp1 gp2 : Nat} {pc1 pc2 : Address → Option Address} (s0 : TransactionState) :
    -- The remaining frames of the prefix start at index i.
    ∀ (frames : List Frame) (i : Nat) (run r1 : FrameRun),
      -- No frame belongs to an atomic batch.
      (∀ f ∈ frames, f.flags.atomicBatch = false) →
      -- Both maps leave verification to the default code or a protocol verifier.
      (∀ f ∈ frames, NativeValidationFrame fork env pc1 pc2 s0 f) →
      -- The first run has both approvals.
      run.st.senderApproved = true → run.st.payer.isSome = true →
      -- The first run still reads the initial code.
      SameCodes s0 run.state →
      -- The first run succeeds.
      runFrames fork be1 env gp1 pc1 frames i { run, batch := none, skip := false } = .ok r1 →
      -- The payer stays the same.
      r1.st.payer = run.st.payer ∧ ∀ state, ∃ r2,
        -- The replay succeeds even though the payer's balance can differ.
        runFrames fork be2 (withEscrow env c) gp2 pc2 frames i
          { run := { run with state }, batch := none, skip := false } = .ok r2 ∧
        -- It preserves the approvals, receipts and journal.
        r2.st = r1.st ∧ r2.receipts = r1.receipts ∧ r2.journal = r1.journal
  | [], i, run, r1, _, _, _, _, _, ok => by
    rw [runFrames] at ok
    cases ok
    exact ⟨rfl, fun state => ⟨{ run with state }, by rw [runFrames], rfl, rfl, rfl⟩⟩
  | f :: rest, i, run, r1, hnb, hsh, sender, paid, codes, ok => by
    have nb := hnb f List.mem_cons_self
    rcases hsh f List.mem_cons_self with ⟨mode, hp⟩ | ⟨mode, hpre, -, hnp, hcode⟩
    · obtain ⟨receipt, steps⟩ := runFrames_proof (be2 := be2) (gp2 := gp2) (pc2 := pc2) hver c rest
        mode nb hp ok
      rw [(steps run).1] at ok
      obtain ⟨payer, again⟩ := runFrames_paid (be2 := be2) (gp2 := gp2) (pc2 := pc2) hver c s0
        rest (i + 1) (after ⟨receipt, 0,
          { run with state := { run.state with transientStorage := ∅ } }⟩) r1
        (fun g hg => hnb g (List.mem_cons_of_mem f hg))
        (fun g hg => hsh g (List.mem_cons_of_mem f hg)) sender paid codes ok
      refine ⟨payer, fun state => ?_⟩
      rw [(steps { run with state }).2]
      exact again { state with transientStorage := ∅ }
    · -- A further native verification would have to repeat an approval.
      have v := runFrames_verify (be := be1) (env := env) (gp := gp1) (pc := pc1) (i := i)
        (run := run) rest mode nb hpre hnp (codes.native hcode)
      obtain ⟨-, _, _, _, code⟩ := v.1 r1 ok
      obtain ⟨scope, approval⟩ := verifyApproval_approved code
      rw [attemptApproval_eq_refused_of_complete _ _ _ scope sender paid] at approval
      cases approval

/-- Both runs agree up to payment, where the payer's initial balance determines the outcome. -/
private theorem runFrames_unpaid {be1 be2 : BlockEnvironment fork}
    -- Both blocks use the same verifiers.
    (hver : be1.verifiers = be2.verifiers)
    -- The same beneficiary starts warm.
    (hcb : be1.coinbase = be2.coinbase) {env : FrameTxEnv}
    (c : Nat) {gp1 gp2 : Nat} {pc1 pc2 : Address → Option Address} (s0 : TransactionState) :
    -- The remaining frames of the prefix start at index i.
    ∀ (frames : List Frame) (i : Nat) (run r1 : FrameRun),
      -- No frame belongs to an atomic batch.
      (∀ f ∈ frames, f.flags.atomicBatch = false) →
      -- Both maps leave verification to the same default code or protocol verifier.
      (∀ f ∈ frames, NativeValidationFrame fork env pc1 pc2 s0 f) →
      -- No payer has approved yet.
      run.st.payer = none →
      -- Every account still has its initial value.
      (∀ x, run.state.getAccount x = s0.getAccount x) →
      -- Keyed dispatch also reads the code at that hash.
      run.state.getCode = s0.getCode →
      -- The first run succeeds.
      runFrames fork be1 env gp1 pc1 frames i { run, batch := none, skip := false } = .ok r1 →
      -- The first run selects P as payer.
      ∀ P, r1.st.payer = some P →
        -- The replay agrees if P can cover the new escrow.
        (c ≤ funds s0 P → ∃ r2,
          runFrames fork be2 (withEscrow env c) gp2 pc2 frames i ⟨run, none, false⟩ = .ok r2 ∧
            r2.st = r1.st ∧ r2.receipts = r1.receipts ∧ r2.journal = r1.journal) ∧
        -- Otherwise a verification in the prefix fails.
        (funds s0 P < c → ∃ j,
          runFrames fork be2 (withEscrow env c) gp2 pc2 frames i ⟨run, none, false⟩ =
            .error (.invalid (.verifyFailed j)))
  | [], i, run, r1, _, _, unpaid, _, _, ok, P, payer => by
    rw [runFrames] at ok
    cases ok
    rw [unpaid] at payer
    cases payer
  | f :: rest, i, run, r1, hnb, hsh, unpaid, same, table, ok, P, payer => by
    have nb := hnb f List.mem_cons_self
    have hnb' := fun g hg => hnb g (List.mem_cons_of_mem f hg)
    have hsh' := fun g hg => hsh g (List.mem_cons_of_mem f hg)
    have codes : SameCodes s0 run.state := ⟨fun x => congrArg Account.codeHash (same x), table⟩
    rcases hsh f List.mem_cons_self with ⟨mode, hp⟩ | ⟨mode, hpre1, hpre2, hnp, hcode⟩
    · obtain ⟨receipt, steps⟩ := runFrames_proof (be2 := be2) (gp2 := gp2) (pc2 := pc2) hver c rest
        mode nb hp ok
      obtain ⟨e1, e2⟩ := steps run
      rw [e1] at ok
      rw [e2]
      refine runFrames_unpaid hver hcb c s0 rest (i + 1) _ r1 hnb' hsh' ?_ ?_ ?_ ok P payer
      · exact unpaid
      · exact same
      · exact table
    · have v1 := runFrames_verify (be := be1) (env := env) (gp := gp1) (pc := pc1) (i := i)
        (run := run) rest mode nb hpre1 hnp (codes.native hcode)
      have v2 := runFrames_verify (be := be2) (env := withEscrow env c) (gp := gp2) (pc := pc2)
        (i := i) (run := run) rest mode nb hpre2 hnp (codes.native hcode)
      have warm : ∀ a : FrameRun, frameWarm fork be2 a = frameWarm fork be1 a := fun _ => by
        unfold frameWarm
        rw [hcb]
      have next : ∀ check state pool st, granted be2 (withEscrow env c) f run check state pool st =
          granted be1 env f run check state pool st := fun _ _ _ _ => by
        unfold granted
        dsimp only
        rw [warm]
      obtain ⟨cost, state, pool, st, code⟩ := v1.1 r1 ok
      rw [(v1.2 cost).1 state pool st code] at ok
      -- Escrow does not enter the key check, so the same slots cost the same gas.
      have checkEq : ∀ s t empty gas keys,
          verifyKeyCheck fork s (withEscrow env c) f t empty gas keys =
          verifyKeyCheck fork s env f t empty gas keys := fun _ _ _ _ _ => rfl
      dsimp only at v2
      simp only [warm, checkEq] at v2
      have cost2 := v2.2 cost
      rcases verifyApproval_escrow (c := c) code with
        ⟨keep, eq, again⟩ | ⟨sender, t, pays, more, less⟩
      · -- Execution approval records reads and warms keys, but changes no account or code.
        subst state
        rw [cost2.1 _ _ _ again, next]
        refine runFrames_unpaid hver hcb c s0 rest (i + 1) _ r1 hnb' hsh' ?_ ?_ ?_ ok P payer
        · exact keep.trans unpaid
        · exact same
        · exact table
      · -- After payment the states can differ, but only protocol proofs can still succeed here.
        obtain ⟨_, grant⟩ := verifyApproval_approved code
        have kept := sameCodes_of_approved grant
        have initial : SameCodes s0 state :=
          ⟨fun x => (kept.1 x).trans (codes.1 x), kept.2.trans table⟩
        have paid : st.payer.isSome = true := by rw [pays]; rfl
        obtain ⟨who, later⟩ := runFrames_paid (be2 := be2) (gp2 := gp2) (pc2 := pc2)
          hver c s0 rest (i + 1) (granted be1 env f run _ state pool st) r1 hnb' hsh'
          sender paid initial ok
        change r1.st.payer = st.payer at who
        rw [payer, pays] at who
        cases Option.some.inj who
        have bal : funds (({ run.state with transientStorage := ∅ } :
            TransactionState).recordAccountRead (env.tx.resolveTarget f)) P = funds s0 P :=
          congrArg (fun a : Account => a.balance.toNat) (same P)
        rw [bal] at more less
        refine ⟨fun enough => ?_, fun short => ⟨i, cost2.2 (less short)⟩⟩
        obtain ⟨s2, code2⟩ := more enough
        rw [cost2.1 _ _ _ code2, next]
        exact later ((granted be1 env f run _ s2 pool st).state)

/-! ## Splitting a run after its prefix -/

/-- A run of proof and `VERIFY` frames outside atomic batches, followed by any frames. -/
private theorem runFrames_append {be : BlockEnvironment fork} {env : FrameTxEnv} {gp : Nat}
    {pc : Address → Option Address} (rest : List Frame) :
    ∀ (pre : List Frame) (i : Nat) (run : FrameRun),
      (∀ f ∈ pre, f.mode = .proof ∨ f.mode = .verify) →
      (∀ f ∈ pre, f.flags.atomicBatch = false) →
      (∀ r, runFrames fork be env gp pc pre i ⟨run, none, false⟩ = .ok r →
        runFrames fork be env gp pc (pre ++ rest) i ⟨run, none, false⟩ =
          runFrames fork be env gp pc rest (i + pre.length) ⟨r, none, false⟩) ∧
      (∀ e, runFrames fork be env gp pc pre i ⟨run, none, false⟩ = .error e →
        runFrames fork be env gp pc (pre ++ rest) i ⟨run, none, false⟩ = .error e)
  | [], i, run, _, _ => by
    refine ⟨fun r ok => ?_, fun e bad => ?_⟩
    · rw [runFrames] at ok
      cases ok
      rfl
    · rw [runFrames] at bad
      cases bad
  | f :: pre, i, run, hmode, hnb => by
    have mode := hmode f List.mem_cons_self
    have nb := hnb f List.mem_cons_self
    have ih := fun i run => runFrames_append (be := be) (env := env) (gp := gp) (pc := pc) rest
      pre i run (fun g hg => hmode g (List.mem_cons_of_mem f hg))
      (fun g hg => hnb g (List.mem_cons_of_mem f hg))
    have alone := runFrames_step (be := be) (env := env) (gp := gp) (pc := pc) (i := i) (run := run)
      pre mode nb
    have joined := runFrames_step (be := be) (env := env) (gp := gp) (pc := pc) (i := i)
      (run := run) (pre ++ rest) mode nb
    rw [List.cons_append]
    cases hx : executeFrame fork be env gp pc i f
        { run with state := { run.state with transientStorage := ∅ } } with
    | error e =>
      rw [alone.2 e hx, joined.2 e hx]
      exact ⟨fun _ bad => (nomatch bad), fun _ bad => bad⟩
    | ok o =>
      by_cases fails : o.receipt.status = .failure
      · rcases mode with m | m
        · rw [(alone.1 o hx).2.1 fails m, (joined.1 o hx).2.1 fails m]
          exact ⟨fun _ bad => (nomatch bad), fun _ bad => bad⟩
        · rw [(alone.1 o hx).2.2 fails m, (joined.1 o hx).2.2 fails m]
          exact ⟨fun _ bad => (nomatch bad), fun _ bad => bad⟩
      · rw [(alone.1 o hx).1 fails, (joined.1 o hx).1 fails, List.length_cons,
          show i + (pre.length + 1) = i + 1 + pre.length by omega]
        exact ih (i + 1) (after o)

/-- A failed `VERIFY` frame of a run is one of its frames, counted from the first index. -/
private theorem runFrames_verifyFailed_index {be : BlockEnvironment fork} {env : FrameTxEnv}
    {gp : Nat} {pc : Address → Option Address} :
    ∀ (frames : List Frame) (k : Nat) (loop : FrameLoop) (j : Nat),
      runFrames fork be env gp pc frames k loop = .error (.invalid (.verifyFailed j)) →
      k ≤ j ∧ j < k + frames.length
  | [], k, loop, j, h => by
    rw [runFrames] at h
    cases h
  | f :: rest, k, loop, j, h => by
    have ih := fun k loop => runFrames_verifyFailed_index (be := be) (env := env) (gp := gp)
      (pc := pc) rest k loop j
    rw [runFrames] at h
    generalize (if f.flags.atomicBatch = true ∧ loop.batch.isNone = true then
      { loop with batch := some ⟨k, loop.run⟩ } else loop) = L at h
    simp only [bind, Except.bind, Except.mapError, throw, throwThe, MonadExceptOf.throw] at h
    -- A frame of a failed batch is skipped, and the next frames run from `k + 1`.
    by_cases hs : L.skip = true
    · rw [ite_eq_left hs] at h
      have := ih _ _ h
      simp only [List.length_cons]
      omega
    rw [ite_eq_right hs] at h
    by_cases hsend : f.mode = FrameMode.sender ∧ (!L.run.st.senderApproved) = true
    · rw [ite_eq_left hsend] at h
      cases h
    rw [ite_eq_right hsend] at h
    split at h
    · -- An abort of the frame is no failed `VERIFY` frame.
      rename_i heq
      split at heq
      · cases heq
        cases h
      · cases heq
    · -- The frame fails at `k`, returns, or the next frames run from `k + 1`.
      repeat' (first
        | (have := ih _ _ h; simp only [List.length_cons]; omega)
        | (cases h; done)
        | (cases h; simp only [List.length_cons]; omega)
        | split at h)

/-- A run of proof and `VERIFY` frames outside atomic batches runs first, then the frames after.

Without the second condition, a batch can cross the split, and the end of a run drops its state. -/
theorem runFrames_append_of_ok {be : BlockEnvironment fork} {env : FrameTxEnv} {gp : Nat}
    {pc : Address → Option Address} {pre : List Frame} (rest : List Frame)
    (hmode : ∀ f ∈ pre, f.mode = .proof ∨ f.mode = .verify)
    (hnb : ∀ f ∈ pre, f.flags.atomicBatch = false) {i : Nat} {run r : FrameRun}
    (ok : runFrames fork be env gp pc pre i ⟨run, none, false⟩ = .ok r) :
    runFrames fork be env gp pc (pre ++ rest) i ⟨run, none, false⟩ =
      runFrames fork be env gp pc rest (i + pre.length) ⟨r, none, false⟩ :=
  (runFrames_append rest pre i run hmode hnb).1 r ok

/-- A run of proof and `VERIFY` frames outside atomic batches fails as they do, whatever follows. -/
theorem runFrames_append_of_error {be : BlockEnvironment fork} {env : FrameTxEnv} {gp : Nat}
    {pc : Address → Option Address} {pre : List Frame} (rest : List Frame)
    (hmode : ∀ f ∈ pre, f.mode = .proof ∨ f.mode = .verify)
    (hnb : ∀ f ∈ pre, f.flags.atomicBatch = false) {i : Nat} {run : FrameRun}
    {e : FrameExecError}
    (bad : runFrames fork be env gp pc pre i ⟨run, none, false⟩ = .error e) :
    runFrames fork be env gp pc (pre ++ rest) i ⟨run, none, false⟩ = .error e :=
  (runFrames_append rest pre i run hmode hnb).2 e bad

/-! ## The escrow of the validation prefix -/

/-- A prefix that sets a payer succeeds again at any escrow the payer covers. -/
theorem runFrames_native_escrow_replay_of_le {env : FrameTxEnv} {pre rest : List Frame}
    -- The transaction's frames are the prefix, then the rest.
    (hframes : env.tx.frames = pre ++ rest)
    -- No frame of the prefix is in an atomic batch.
    (hnb : ∀ f ∈ pre, f.flags.atomicBatch = false)
    {be1 be2 : BlockEnvironment fork}
    -- Both blocks have the same verifiers and coinbase.
    (hver : be1.verifiers = be2.verifiers) (hcb : be1.coinbase = be2.coinbase)
    -- The replay can use another gas price and another precompile map.
    {gp1 : Nat} (gp2 : Nat) {pc1 : Address → Option Address} (pc2 : Address → Option Address)
    {s : TransactionState}
    -- Both maps select the protocol verifier or the native default code.
    (hshape : ∀ f ∈ pre, NativeValidationFrame fork env pc1 pc2 s f)
    -- The first run of the prefix succeeds.
    {r1 : FrameRun} (hrun : runFrames fork be1 env gp1 pc1 pre 0 (.start env.tx s) = .ok r1)
    -- It records a payer.
    {P : Address} (hpayer : r1.st.payer = some P) {c : Nat}
    -- The initial balance covers the new escrow.
    (enough : c ≤ (s.getAccount P).balance.toNat) :
    -- The prefix succeeds at the new escrow.
    ∃ r2, runFrames fork be2 { env with maxCost := c } gp2 pc2 pre 0 (.start env.tx s) = .ok r2 ∧
      -- The remaining frames start from this result and can still fail.
      runFrames fork be2 { env with maxCost := c } gp2 pc2 env.tx.frames 0
        (.start env.tx s) =
        runFrames fork be2 { env with maxCost := c } gp2 pc2 rest pre.length
          { run := r2, batch := none, skip := false } ∧
      -- The approvals, receipts and journal agree at the boundary.
      r2.st = r1.st ∧ r2.receipts = r1.receipts ∧ r2.journal = r1.journal := by
  obtain ⟨r2, ok, same⟩ := (runFrames_unpaid (be2 := be2) (gp2 := gp2) (pc2 := pc2) hver hcb c s
    pre 0 (FrameLoop.start env.tx s).run r1 hnb hshape rfl (fun _ => rfl) rfl hrun P hpayer).1
    enough
  have split := runFrames_append_of_ok rest
    (fun f hf => (hshape f hf).elim (fun h => .inl h.1) (fun h => .inr h.1)) hnb ok
  refine ⟨r2, ok, ?_, same⟩
  rw [show ({ env with maxCost := c } : FrameTxEnv).tx.frames = pre ++ rest from hframes,
    ← Nat.zero_add pre.length]
  exact split

/-- A verification in the prefix fails if the escrow exceeds the payer's initial balance. -/
theorem runFrames_native_escrow_replay_of_lt {env : FrameTxEnv} {pre rest : List Frame}
    -- The transaction's frames are the prefix, then the rest.
    (hframes : env.tx.frames = pre ++ rest)
    -- No frame of the prefix is in an atomic batch.
    (hnb : ∀ f ∈ pre, f.flags.atomicBatch = false)
    {be1 be2 : BlockEnvironment fork}
    -- Both blocks have the same verifiers and coinbase.
    (hver : be1.verifiers = be2.verifiers) (hcb : be1.coinbase = be2.coinbase)
    -- The replay can use another gas price and another precompile map.
    {gp1 : Nat} (gp2 : Nat) {pc1 : Address → Option Address} (pc2 : Address → Option Address)
    {s : TransactionState}
    -- Both maps select the protocol verifier or the native default code.
    (hshape : ∀ f ∈ pre, NativeValidationFrame fork env pc1 pc2 s f)
    -- The first run of the prefix succeeds.
    {r1 : FrameRun} (hrun : runFrames fork be1 env gp1 pc1 pre 0 (.start env.tx s) = .ok r1)
    -- It records a payer.
    {P : Address} (hpayer : r1.st.payer = some P) {c : Nat}
    -- The initial balance falls short of the new escrow.
    (short : (s.getAccount P).balance.toNat < c) :
    -- A verification fails within the prefix.
    ∃ i < pre.length, runFrames fork be2 { env with maxCost := c } gp2 pc2 pre 0
        (.start env.tx s) = .error (.invalid (.verifyFailed i)) ∧
      -- The transaction reports that same failure.
      runFrames fork be2 { env with maxCost := c } gp2 pc2 env.tx.frames 0
        (.start env.tx s) = .error (.invalid (.verifyFailed i)) := by
  obtain ⟨i, bad⟩ := (runFrames_unpaid (be2 := be2) (gp2 := gp2) (pc2 := pc2) hver hcb c s pre 0
    (FrameLoop.start env.tx s).run r1 hnb hshape rfl (fun _ => rfl) rfl hrun P hpayer).2
    short
  have within := (runFrames_verifyFailed_index pre 0 _ i bad).2
  refine ⟨i, by omega, bad, ?_⟩
  rw [show ({ env with maxCost := c } : FrameTxEnv).tx.frames = pre ++ rest from hframes]
  exact runFrames_append_of_error rest
    (fun f hf => (hshape f hf).elim (fun h => .inl h.1) (fun h => .inr h.1)) hnb bad

/-- The largest escrow at a fixed blob price decides replay at every admitted base fee. -/
theorem runFrames_native_all_baseFees_iff
    -- Blocks carry a blob base fee from Dencun, before frame transactions start at Hegotá.
    (hfork : Fork.dencun ≤ fork) {env : FrameTxEnv} {pre rest : List Frame}
    -- The transaction's frames are the prefix, then the rest.
    (hframes : env.tx.frames = pre ++ rest)
    -- No frame of the prefix is in an atomic batch.
    (hnb : ∀ f ∈ pre, f.flags.atomicBatch = false)
    {be1 : BlockEnvironment fork} {gp1 : Nat} {pc1 : Address → Option Address}
    (pc2 : Address → Option Address) {s : TransactionState}
    -- Both maps select the protocol verifier or the native default code.
    (hshape : ∀ f ∈ pre, NativeValidationFrame fork env pc1 pc2 s f)
    -- The first run of the prefix succeeds.
    {r1 : FrameRun} (hrun : runFrames fork be1 env gp1 pc1 pre 0 (.start env.tx s) = .ok r1)
    -- It records a payer.
    {P : Address} (hpayer : r1.st.payer = some P) {maxGas blobBaseFee : Nat}
    -- The maximum gas is any positive number.
    --
    -- With no gas, the escrow is the blob fee, which the bound exceeds when the tip is nonzero.
    --
    -- A blob fee above the maximum fee admits no base fee.
    (gas : 0 < maxGas) (blob : frameBlobGas env.tx * blobBaseFee ≤ env.tx.fees.maxFee) :
    -- Each block environment has the same verifiers and coinbase, and the fixed blob base fee.
    --
    -- The budget can admit more base fees than the chain reaches.
    --
    -- The prefix succeeds and the rest starts with the same approvals, receipts and journal.
    --
    -- The largest escrow is the maximum fee, less the gas budget's remainder at a zero tip.
    --
    -- That remainder is modulo the maximum gas.
    (∀ (be2 : BlockEnvironment fork) fees,
      be1.verifiers = be2.verifiers → be1.coinbase = be2.coinbase →
      blobGasPriceOf be2 = blobBaseFee →
      frameFees env.tx maxGas (baseFeeOf be2) blobBaseFee = .ok fees → ∃ r2,
        runFrames fork be2 { env with maxCost := fees.maxCost } fees.gasPrice pc2 pre 0
          (.start env.tx s) = .ok r2 ∧
        runFrames fork be2 { env with maxCost := fees.maxCost } fees.gasPrice pc2 env.tx.frames 0
          (.start env.tx s) =
          runFrames fork be2 { env with maxCost := fees.maxCost } fees.gasPrice pc2 rest
            pre.length { run := r2, batch := none, skip := false } ∧
        r2.st = r1.st ∧ r2.receipts = r1.receipts ∧ r2.journal = r1.journal) ↔
      env.tx.fees.maxFee - (if env.tx.fees.maxPriorityFeePerGas = 0 then
        (env.tx.fees.maxFee - frameBlobGas env.tx * blobBaseFee) % maxGas else 0) ≤
          (s.getAccount P).balance.toNat := by
  constructor
  · intro all
    obtain ⟨fees, admitted, worst⟩ := frameFees_maxCost_eq_maxFee_sub_mod gas blob
    -- The block at the largest admitted base fee, with the fixed blob base fee.
    let be2 : BlockEnvironment fork := { be1 with
      baseFeePerGas := fun _ => (env.tx.fees.maxFee - frameBlobGas env.tx * blobBaseFee) / maxGas
      blobGasPrice := some blobBaseFee }
    have london : Fork.london ≤ fork := Nat.le_trans (by decide) hfork
    have base : baseFeeOf be2 =
        (env.tx.fees.maxFee - frameBlobGas env.tx * blobBaseFee) / maxGas := by
      simp only [baseFeeOf, london, dite_true, be2]
    have blobPrice : blobGasPriceOf be2 = blobBaseFee := by
      simp only [blobGasPriceOf, hfork, dite_true, BlockEnvironment.blobBaseFee, be2,
        Option.getD_some]
    rw [← worst]
    apply Nat.not_lt.mp
    intro short
    obtain ⟨r2, ok, -⟩ := all be2 fees rfl rfl blobPrice (base ▸ admitted)
    obtain ⟨_, _, bad, -⟩ := runFrames_native_escrow_replay_of_lt hframes hnb (be1 := be1)
      (be2 := be2) rfl rfl fees.gasPrice pc2 hshape hrun hpayer short
    nomatch ok.symm.trans bad
  · intro enough be2 fees hver hcb _ admitted
    exact runFrames_native_escrow_replay_of_le hframes hnb hver hcb
      fees.gasPrice pc2 hshape hrun hpayer
      (Nat.le_trans (maxCost_le_maxFee_sub_mod admitted) enough)

/-! ## Prefixes that verify only accounts without code -/

/-- Every verification of a codeless target outside the two dispatch tables is native. -/
private theorem nativeValidationFrame_of_empty {env : FrameTxEnv} {s : TransactionState}
    {pc1 pc2 : Address → Option Address} {pre : List Frame}
    -- In both runs, a proof at a protocol verifier or a `VERIFY` frame at an account without code.
    (hshape : ∀ f ∈ pre,
      (f.mode = .proof ∧ isProtocolVerifier fork (env.tx.resolveTarget f) = true) ∨
      (f.mode = .verify ∧
        frameHasPrecompile fork pc1 (env.tx.resolveTarget f) = false ∧
        frameHasPrecompile fork pc2 (env.tx.resolveTarget f) = false ∧
        isProtocolVerifier fork (env.tx.resolveTarget f) = false ∧
        (s.getAccount (env.tx.resolveTarget f)).codeHash = EMPTY_CODE_HASH))
    -- The empty code hash suffices for the native branch.
    : ∀ f ∈ pre, NativeValidationFrame fork env pc1 pc2 s f := by
  intro f hf
  rcases hshape f hf with proof | ⟨mode, pc, pc', verifier, empty⟩
  · exact .inl proof
  · exact .inr ⟨mode, pc, pc', verifier, .inl empty⟩

/-- A transaction whose prefix sets a payer passes the prefix again at an escrow the payer covers.

It keeps the approval context, the receipts and the journal at that point.

The balance is the one before the frames run. -/
theorem runFrames_escrow_replay_of_le {env : FrameTxEnv} {pre rest : List Frame}
    -- The transaction's frames are the prefix, then the rest.
    (hframes : env.tx.frames = pre ++ rest)
    -- No frame of the prefix is in an atomic batch.
    (hnb : ∀ f ∈ pre, f.flags.atomicBatch = false)
    -- The second run can be in another block with the same verifiers and coinbase.
    {be1 be2 : BlockEnvironment fork}
    (hver : be1.verifiers = be2.verifiers) (hcb : be1.coinbase = be2.coinbase)
    -- It can also take another gas price and other precompiles.
    {gp1 : Nat} (gp2 : Nat) {pc1 : Address → Option Address} (pc2 : Address → Option Address)
    {s : TransactionState}
    -- In both runs, a proof at a protocol verifier or a `VERIFY` frame at an account without code.
    (hshape : ∀ f ∈ pre,
      (f.mode = .proof ∧ isProtocolVerifier fork (env.tx.resolveTarget f) = true) ∨
      (f.mode = .verify ∧
        frameHasPrecompile fork pc1 (env.tx.resolveTarget f) = false ∧
        frameHasPrecompile fork pc2 (env.tx.resolveTarget f) = false ∧
        isProtocolVerifier fork (env.tx.resolveTarget f) = false ∧
        (s.getAccount (env.tx.resolveTarget f)).codeHash = EMPTY_CODE_HASH))
    -- The prefix runs to `r1` and sets the payer; the transaction's run passes through `r1`.
    {r1 : FrameRun} (hrun : runFrames fork be1 env gp1 pc1 pre 0 (.start env.tx s) = .ok r1)
    {P : Address} (hpayer : r1.st.payer = some P) {c : Nat}
    (enough : c ≤ (s.getAccount P).balance.toNat) :
    ∃ r2, runFrames fork be2 { env with maxCost := c } gp2 pc2 env.tx.frames 0
        (.start env.tx s) =
        runFrames fork be2 { env with maxCost := c } gp2 pc2 rest pre.length
          ⟨r2, none, false⟩ ∧
      r2.st = r1.st ∧ r2.receipts = r1.receipts ∧ r2.journal = r1.journal := by
  obtain ⟨r2, -, past, same⟩ := runFrames_native_escrow_replay_of_le hframes hnb hver hcb gp2 pc2
    (nativeValidationFrame_of_empty hshape) hrun hpayer enough
  exact ⟨r2, past, same⟩

/-- At an escrow above the payer's balance, a transaction fails at a `VERIFY` frame of its prefix.

The prefix sets the payer, and the balance is the one before the frames run. -/
theorem runFrames_escrow_replay_of_lt {env : FrameTxEnv} {pre rest : List Frame}
    -- The transaction's frames are the prefix, then the rest.
    (hframes : env.tx.frames = pre ++ rest)
    -- No frame of the prefix is in an atomic batch.
    (hnb : ∀ f ∈ pre, f.flags.atomicBatch = false)
    -- The second run can be in another block with the same verifiers and coinbase.
    {be1 be2 : BlockEnvironment fork}
    (hver : be1.verifiers = be2.verifiers) (hcb : be1.coinbase = be2.coinbase)
    -- It can also take another gas price and other precompiles.
    {gp1 : Nat} (gp2 : Nat) {pc1 : Address → Option Address} (pc2 : Address → Option Address)
    {s : TransactionState}
    -- In both runs, a proof at a protocol verifier or a `VERIFY` frame at an account without code.
    (hshape : ∀ f ∈ pre,
      (f.mode = .proof ∧ isProtocolVerifier fork (env.tx.resolveTarget f) = true) ∨
      (f.mode = .verify ∧
        frameHasPrecompile fork pc1 (env.tx.resolveTarget f) = false ∧
        frameHasPrecompile fork pc2 (env.tx.resolveTarget f) = false ∧
        isProtocolVerifier fork (env.tx.resolveTarget f) = false ∧
        (s.getAccount (env.tx.resolveTarget f)).codeHash = EMPTY_CODE_HASH))
    -- The prefix runs to `r1` and sets the payer; the transaction's run passes through `r1`.
    {r1 : FrameRun} (hrun : runFrames fork be1 env gp1 pc1 pre 0 (.start env.tx s) = .ok r1)
    {P : Address} (hpayer : r1.st.payer = some P) {c : Nat}
    (short : (s.getAccount P).balance.toNat < c) :
    ∃ i < pre.length, runFrames fork be2 { env with maxCost := c } gp2 pc2 env.tx.frames 0
      (.start env.tx s) = .error (.invalid (.verifyFailed i)) := by
  obtain ⟨i, within, -, bad⟩ := runFrames_native_escrow_replay_of_lt hframes hnb hver hcb gp2 pc2
    (nativeValidationFrame_of_empty hshape) hrun hpayer short
  exact ⟨i, within, bad⟩

/-- At a fixed blob base fee, a transaction passes its prefix at each base fee its budget admits.

That holds exactly when the payer's balance before the frames run covers the largest escrow.

Each block environment has the verifiers and coinbase of the first run, and any admitted base fee.
-/
theorem runFrames_all_baseFees_iff
    -- Blocks carry a blob base fee from Dencun; frame transactions start later, at Hegotá.
    (hfork : Fork.dencun ≤ fork) {env : FrameTxEnv} {pre rest : List Frame}
    -- The transaction's frames are the prefix, then the rest.
    (hframes : env.tx.frames = pre ++ rest)
    -- No frame of the prefix is in an atomic batch.
    (hnb : ∀ f ∈ pre, f.flags.atomicBatch = false)
    {be1 : BlockEnvironment fork} {gp1 : Nat} {pc1 : Address → Option Address}
    (pc2 : Address → Option Address) {s : TransactionState}
    -- In both runs, a proof at a protocol verifier or a `VERIFY` frame at an account without code.
    (hshape : ∀ f ∈ pre,
      (f.mode = .proof ∧ isProtocolVerifier fork (env.tx.resolveTarget f) = true) ∨
      (f.mode = .verify ∧
        frameHasPrecompile fork pc1 (env.tx.resolveTarget f) = false ∧
        frameHasPrecompile fork pc2 (env.tx.resolveTarget f) = false ∧
        isProtocolVerifier fork (env.tx.resolveTarget f) = false ∧
        (s.getAccount (env.tx.resolveTarget f)).codeHash = EMPTY_CODE_HASH))
    -- The prefix runs to `r1` and sets the payer; the transaction's run passes through `r1`.
    {r1 : FrameRun} (hrun : runFrames fork be1 env gp1 pc1 pre 0 (.start env.tx s) = .ok r1)
    {P : Address} (hpayer : r1.st.payer = some P) {maxGas blobBaseFee : Nat}
    -- The maximum gas is any positive number.
    --
    -- With no gas, the escrow is the blob fee, which the bound exceeds when the tip is nonzero.
    --
    -- A blob fee above the maximum fee admits no base fee.
    (gas : 0 < maxGas) (blob : frameBlobGas env.tx * blobBaseFee ≤ env.tx.fees.maxFee) :
    -- Each block environment has the same verifiers and coinbase, and the fixed blob base fee.
    --
    -- Its base fee is any that the budget admits, not only one that a chain reaches.
    --
    -- Past the prefix, the run goes on with the rest of the frames.
    --
    -- The largest escrow is the maximum fee, less the gas budget's remainder at a zero tip.
    --
    -- That remainder is modulo the maximum gas.
    (∀ (be2 : BlockEnvironment fork) fees,
      be1.verifiers = be2.verifiers → be1.coinbase = be2.coinbase →
      blobGasPriceOf be2 = blobBaseFee →
      frameFees env.tx maxGas (baseFeeOf be2) blobBaseFee = .ok fees → ∃ r2,
        runFrames fork be2 { env with maxCost := fees.maxCost } fees.gasPrice pc2 env.tx.frames 0
          (.start env.tx s) =
          runFrames fork be2 { env with maxCost := fees.maxCost } fees.gasPrice pc2 rest
            pre.length ⟨r2, none, false⟩) ↔
      env.tx.fees.maxFee - (if env.tx.fees.maxPriorityFeePerGas = 0 then
        (env.tx.fees.maxFee - frameBlobGas env.tx * blobBaseFee) % maxGas else 0) ≤
          (s.getAccount P).balance.toNat := by
  rw [← runFrames_native_all_baseFees_iff hfork hframes hnb pc2
    (nativeValidationFrame_of_empty hshape) hrun hpayer gas blob]
  constructor
  · intro all be2 fees hver hcb price admitted
    obtain ⟨r, past⟩ := all be2 fees hver hcb price admitted
    have enough : fees.maxCost ≤ (s.getAccount P).balance.toNat := by
      apply Nat.not_lt.mp
      intro short
      obtain ⟨i, within, bad⟩ := runFrames_escrow_replay_of_lt hframes hnb hver hcb fees.gasPrice
        pc2 hshape hrun hpayer short
      -- A failure of the suffix cannot have an index inside the prefix.
      exact Nat.not_le.mpr within (runFrames_verifyFailed_index rest pre.length _ i
        (past.symm.trans bad)).1
    exact runFrames_native_escrow_replay_of_le hframes hnb hver hcb
      fees.gasPrice pc2 (nativeValidationFrame_of_empty hshape) hrun hpayer enough
  · intro all be2 fees hver hcb price admitted
    obtain ⟨r2, -, past, -⟩ := all be2 fees hver hcb price admitted
    exact ⟨r2, past⟩

end EthLib.Execution.Transactions
