module

public import EthLib.Execution.Proofs.Transactions.FrameFees
public import EthLib.Execution.Proofs.Transactions.FrameSteps
public import EthLib.Execution.Proofs.Transactions.ProofFrame

/-!
# Proofs: the escrow that the validation prefix of a frame transaction reserves

A run of proof frames and default `VERIFY` frames splits off the front of a transaction's run.

When that prefix sets a payer, the run passes it at an escrow exactly when the payer covers it.

At a fixed blob base fee, the largest escrow over the admitted base fees decides every block.

Sources: [EIP-8141, validation prefix][prefix] and [EIP-8141, fee budget][budget].

[prefix]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#validation-prefix-and-execution-body
[budget]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#fee-budget
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork}

/-! ## Codes -/

/-- Whether every account has the same code hash in both states. -/
private def SameCodes (a b : TransactionState) : Prop :=
  ∀ x, (b.getAccount x).codeHash = (a.getAccount x).codeHash

/-- A change of one account that keeps its code hash keeps every code hash. -/
private theorem sameCodes_modifyState {s s' : TransactionState} {address : Address}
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

/-- An accepted approval keeps every code hash. -/
private theorem sameCodes_of_approved {state state' : TransactionState} {view : FrameView}
    {pool pool' : Nat} {st st' : FrameTxState} {scope : Nat}
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st') :
    SameCodes state state' :=
  rel_of_approved (P := SameCodes) (fun _ _ => rfl) (fun hab hbc x => (hbc x).trans (hab x))
    (fun h => sameCodes_modifyState (fun _ _ e => by cases e; rfl) h)
    (fun h => sameCodes_modifyState (fun _ _ e => by cases e; rfl) h) h

/-- Whether both runs use a protocol verifier or the `VERIFY` default code of a codeless account. -/
private def Shape (fork : Fork) (env : FrameTxEnv) (pc1 pc2 : Address → Option Address)
    (s : TransactionState) (f : Frame) : Prop :=
  (f.mode = .proof ∧ isProtocolVerifier fork (env.tx.resolveTarget f) = true) ∨
    (f.mode = .verify ∧
      frameHasPrecompile fork pc1 (env.tx.resolveTarget f) = false ∧
      frameHasPrecompile fork pc2 (env.tx.resolveTarget f) = false ∧
      isProtocolVerifier fork (env.tx.resolveTarget f) = false ∧
      (s.getAccount (env.tx.resolveTarget f)).codeHash = EMPTY_CODE_HASH)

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

/-- An approval of the default `VERIFY` code holds at another escrow that the payer covers.

At a larger escrow, it is refused.

An approval without payment holds at another escrow at any state, and keeps the state. -/
private theorem defaultVerifyCode_escrow {state state' : TransactionState} {env : FrameTxEnv}
    {c i : Nat} {rs : List FrameReceipt} {pool pool' : Nat} {st st' : FrameTxState} {f : Frame}
    (h : defaultVerifyCode fork state ⟨env, i, rs⟩ pool st f = .approved state' pool' st') :
    (st'.payer = st.payer ∧ state' = state ∧ ∀ other : TransactionState,
      defaultVerifyCode fork other ⟨withEscrow env c, i, rs⟩ pool st f =
        .approved other pool' st') ∨
    (st.payer = none ∧ ∃ t, st'.payer = some t ∧ env.maxCost ≤ funds state t ∧
      (c ≤ funds state t → ∃ s2,
        defaultVerifyCode fork state ⟨withEscrow env c, i, rs⟩ pool st f = .approved s2 pool' st') ∧
      (funds state t < c →
        defaultVerifyCode fork state ⟨withEscrow env c, i, rs⟩ pool st f = .refused)) := by
  obtain ⟨scopeNonzero, dataEmpty, claim, approval⟩ := defaultVerifyCode_eq_approved_iff.mp h
  have replay {other result : TransactionState}
      (ha : attemptApproval fork other ⟨withEscrow env c, i, rs⟩ pool st (f.flags.toNat % 4) =
        .approved result pool' st') :
      defaultVerifyCode fork other ⟨withEscrow env c, i, rs⟩ pool st f =
        .approved result pool' st' :=
    defaultVerifyCode_eq_approved_iff.mpr ⟨scopeNonzero, dataEmpty, claim, ha⟩
  cases frame : (⟨env, i, rs⟩ : FrameView).frame? with
  | none =>
    unfold attemptApproval at approval
    rw [frame] at approval
    cases approval
  | some g =>
    cases pay : (f.flags.toNat % 4).testBit 0 with
    | false =>
      obtain ⟨same, -, rfl⟩ := attemptApproval_approved_noPayment approval pay
      exact .inl ⟨rfl, same, fun s =>
        replay (attemptApproval_withMaxCost_of_noPayment approval pay c s)⟩
    | true =>
      obtain ⟨-, unpaid, -, solvent, payer, -⟩ :=
        attemptApproval_approved_payment approval frame pay
      refine .inr ⟨unpaid, _, payer, solvent, fun enough => ?_, fun short => ?_⟩
      · obtain ⟨s2, ha⟩ := attemptApproval_withMaxCost_of_le approval frame pay enough
        exact ⟨s2, replay ha⟩
      · exact defaultVerifyCode_eq_refused_iff.mpr (.inr (.inr (.inr
          (attemptApproval_eq_refused_of_balance_lt pool st frame pay short))))

/-- What the loop holds after a `VERIFY` frame whose default code approved. -/
private def granted (be : BlockEnvironment fork) (env : FrameTxEnv) (f : Frame) (run : FrameRun)
    (state : TransactionState) (pool : Nat) (st : FrameTxState) : FrameRun :=
  let base : FrameRun := { run with state := { run.state with transientStorage := ∅ } }
  let t := env.tx.resolveTarget f
  after ⟨⟨.success, ⟨accountAccessCost fork (AccessKind.of t (frameWarm fork be base)),
      f.limits.state.toNat - pool⟩, []⟩, 0,
    { state := state, st := st, receipts := run.receipts,
      journal := { run.journal with warmAddresses := (frameWarm fork be base).insert t } }⟩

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
    -- The target has no code.
    (hcode : (run.state.getAccount (env.tx.resolveTarget f)).codeHash = EMPTY_CODE_HASH) :
    -- The frame starts with empty transient storage.
    let base : FrameRun := { run with state := { run.state with transientStorage := ∅ } }
    let t := env.tx.resolveTarget f
    -- The default code sees the state after the target read.
    let code := defaultVerifyCode fork (base.state.recordAccountRead t) ⟨env, i, run.receipts⟩
      f.limits.state.toNat run.st f
    -- A successful run paid for access and obtained approval.
    (∀ r, runFrames fork be env gp pc (f :: rest) i ⟨run, none, false⟩ = .ok r →
      accountAccessCost fork (AccessKind.of t (frameWarm fork be base)) ≤ f.limits.execution.toNat ∧
        ∃ state pool st, code = .approved state pool st) ∧
    -- Once the frame can pay for access, approval advances the loop.
    (accountAccessCost fork (AccessKind.of t (frameWarm fork be base)) ≤ f.limits.execution.toNat →
      (∀ state pool st, code = .approved state pool st →
        runFrames fork be env gp pc (f :: rest) i ⟨run, none, false⟩ =
          runFrames fork be env gp pc rest (i + 1)
            ⟨granted be env f run state pool st, none, false⟩) ∧
      -- Refusal invalidates the transaction at this frame.
      (code = .refused → runFrames fork be env gp pc (f :: rest) i ⟨run, none, false⟩ =
        .error (.invalid (.verifyFailed i)))) := by
  intro base t code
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
    -- Each outcome of the code fixes the outcome of the frame; an abort closes by rewriting.
    all_goals rw [exec, show defaultVerifyCode fork (base.state.recordAccountRead t)
      ⟨env, i, run.receipts⟩ f.limits.state.toNat run.st f = _ from h]
    · exact ⟨_, rfl, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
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

/-- A granted approval keeps every code hash. -/
private theorem sameCodes_granted {s0 : TransactionState} {run : FrameRun} {env env' : FrameTxEnv}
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
  rw [sameCodes_of_approved grant x, TransactionState.getAccount_recordAccountRead]
  exact codes x

/-- After payment, replay preserves the payer, approvals, receipts and journal. -/
private theorem runFrames_paid {be1 be2 : BlockEnvironment fork}
    -- Both blocks use the same verifiers.
    (hver : be1.verifiers = be2.verifiers)
    -- The same beneficiary starts warm.
    (hcb : be1.coinbase = be2.coinbase) {env : FrameTxEnv}
    (c : Nat) {gp1 gp2 : Nat} {pc1 pc2 : Address → Option Address} (s0 : TransactionState) :
    ∀ (frames : List Frame) (i : Nat) (run1 run2 r1 : FrameRun),
      -- No frame belongs to an atomic batch.
      (∀ f ∈ frames, f.flags.atomicBatch = false) →
      -- Both maps leave verification to the same default code or protocol verifier.
      (∀ f ∈ frames, Shape fork env pc1 pc2 s0 f) →
      -- The runs agree on approvals, receipts and journal.
      run2.st = run1.st → run2.receipts = run1.receipts → run2.journal = run1.journal →
      -- The first run already has a payer.
      run1.st.payer.isSome = true →
      -- Neither run has changed an account's code hash.
      SameCodes s0 run1.state → SameCodes s0 run2.state →
      -- The first run succeeds.
      runFrames fork be1 env gp1 pc1 frames i ⟨run1, none, false⟩ = .ok r1 →
      -- The payer stays the same.
      r1.st.payer = run1.st.payer ∧ ∃ r2,
        -- The replay succeeds with the same approvals, receipts and journal.
        runFrames fork be2 (withEscrow env c) gp2 pc2 frames i ⟨run2, none, false⟩ = .ok r2 ∧
          r2.st = r1.st ∧ r2.receipts = r1.receipts ∧ r2.journal = r1.journal
  | [], i, run1, run2, r1, _, _, h1, h2, h3, _, _, _, ok => by
    rw [runFrames] at ok
    cases ok
    exact ⟨rfl, run2, (by rw [runFrames]), h1, h2, h3⟩
  | f :: rest, i, run1, run2, r1, hnb, hsh, h1, h2, h3, paid, k1, k2, ok => by
    have nb := hnb f List.mem_cons_self
    have hnb' := fun g hg => hnb g (List.mem_cons_of_mem f hg)
    have hsh' := fun g hg => hsh g (List.mem_cons_of_mem f hg)
    obtain ⟨state2, st2, rs2, j2⟩ := run2
    dsimp only at h1 h2 h3 k2
    subst h1 h2 h3
    rcases hsh f List.mem_cons_self with ⟨mode, hp⟩ | ⟨mode, hpre1, hpre2, hnp, hcode⟩
    · obtain ⟨receipt, steps⟩ := runFrames_proof (be2 := be2) (gp2 := gp2) (pc2 := pc2) hver c rest
        mode nb hp ok
      obtain ⟨e1, -⟩ := steps run1
      obtain ⟨-, e2⟩ := steps ⟨state2, run1.st, run1.receipts, run1.journal⟩
      rw [e1] at ok
      rw [e2]
      refine runFrames_paid hver hcb c s0 rest (i + 1) (after ⟨receipt, 0,
        { run1 with state := { run1.state with transientStorage := ∅ } }⟩)
        _ r1 hnb' hsh' ?_ ?_ ?_ ?_ ?_ ?_ ok
      · rfl
      · rfl
      · rfl
      · exact paid
      · exact k1
      · exact k2
    · have v1 := runFrames_verify (be := be1) (env := env) (gp := gp1) (pc := pc1) (i := i)
        (run := run1) rest mode nb hpre1 hnp ((k1 _).trans hcode)
      have v2 := runFrames_verify (be := be2) (env := withEscrow env c) (gp := gp2) (pc := pc2)
        (i := i) (run := ⟨state2, run1.st, run1.receipts, run1.journal⟩) rest mode nb
        hpre2 hnp ((k2 _).trans hcode)
      obtain ⟨cost, state, pool, st, code⟩ := v1.1 r1 ok
      have e1 := (v1.2 cost).1 state pool st code
      have warm : ∀ a b : TransactionState,
          frameWarm fork be2 ⟨a, run1.st, run1.receipts, run1.journal⟩ =
            frameWarm fork be1 ⟨b, run1.st, run1.receipts, run1.journal⟩ := fun _ _ => by
        unfold frameWarm
        rw [hcb]
      rcases defaultVerifyCode_escrow (c := c) code with ⟨same, -, again⟩ | ⟨unpaid, -⟩
      · have cost2 := v2.2 (by
          rw [warm _ { run1.state with transientStorage := ∅ }]
          exact cost)
        have e2 := cost2.1 _ _ _ (again _)
        rw [e1] at ok
        rw [e2, ← same]
        refine runFrames_paid hver hcb c s0 rest (i + 1)
          (granted be1 env f run1 state pool st) _ r1 hnb' hsh' ?_ ?_ ?_ ?_ ?_ ?_ ok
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
        · exact sameCodes_granted k1 code
        · exact sameCodes_granted (run := ⟨state2, run1.st, run1.receipts, run1.journal⟩) k2
            (again _)
      · rw [unpaid] at paid
        cases paid

/-- Both runs agree up to payment, where the payer's initial balance determines the outcome. -/
private theorem runFrames_unpaid {be1 be2 : BlockEnvironment fork}
    -- Both blocks use the same verifiers.
    (hver : be1.verifiers = be2.verifiers)
    -- The same beneficiary starts warm.
    (hcb : be1.coinbase = be2.coinbase) {env : FrameTxEnv}
    (c : Nat) {gp1 gp2 : Nat} {pc1 pc2 : Address → Option Address} (s0 : TransactionState) :
    ∀ (frames : List Frame) (i : Nat) (run r1 : FrameRun),
      -- No frame belongs to an atomic batch.
      (∀ f ∈ frames, f.flags.atomicBatch = false) →
      -- Both maps leave verification to the same default code or protocol verifier.
      (∀ f ∈ frames, Shape fork env pc1 pc2 s0 f) →
      -- No payer has approved yet.
      run.st.payer = none →
      -- Every account still has its initial value.
      (∀ x, run.state.getAccount x = s0.getAccount x) →
      -- The first run succeeds.
      runFrames fork be1 env gp1 pc1 frames i ⟨run, none, false⟩ = .ok r1 →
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
  | [], i, run, r1, _, _, unpaid, _, ok, P, payer => by
    rw [runFrames] at ok
    cases ok
    rw [unpaid] at payer
    cases payer
  | f :: rest, i, run, r1, hnb, hsh, unpaid, same, ok, P, payer => by
    have nb := hnb f List.mem_cons_self
    have hnb' := fun g hg => hnb g (List.mem_cons_of_mem f hg)
    have hsh' := fun g hg => hsh g (List.mem_cons_of_mem f hg)
    have codes : SameCodes s0 run.state := fun x => congrArg Account.codeHash (same x)
    rcases hsh f List.mem_cons_self with ⟨mode, hp⟩ | ⟨mode, hpre1, hpre2, hnp, hcode⟩
    · obtain ⟨receipt, steps⟩ := runFrames_proof (be2 := be2) (gp2 := gp2) (pc2 := pc2) hver c rest
        mode nb hp ok
      obtain ⟨e1, e2⟩ := steps run
      rw [e1] at ok
      rw [e2]
      refine runFrames_unpaid hver hcb c s0 rest (i + 1) _ r1 hnb' hsh' ?_ ?_ ok P payer
      · exact unpaid
      · exact same
    · have v1 := runFrames_verify (be := be1) (env := env) (gp := gp1) (pc := pc1) (i := i)
        (run := run) rest mode nb hpre1 hnp ((codes _).trans hcode)
      have v2 := runFrames_verify (be := be2) (env := withEscrow env c) (gp := gp2) (pc := pc2)
        (i := i) (run := run) rest mode nb hpre2 hnp ((codes _).trans hcode)
      have warm : ∀ a : FrameRun, frameWarm fork be2 a = frameWarm fork be1 a := fun _ => by
        unfold frameWarm
        rw [hcb]
      have next : ∀ state pool st, granted be2 (withEscrow env c) f run state pool st =
          granted be1 env f run state pool st := fun _ _ _ => by
        unfold granted
        dsimp only
        rw [warm]
      obtain ⟨cost, state, pool, st, code⟩ := v1.1 r1 ok
      have e1 := (v1.2 cost).1 state pool st code
      have cost2 := v2.2 (by rw [warm]; exact cost)
      rw [e1] at ok
      rcases defaultVerifyCode_escrow (c := c) code with
        ⟨keep, eq, again⟩ | ⟨-, t, pays, -, more, less⟩
      · -- An execution-only approval keeps the accounts.
        have e2 := cost2.1 _ _ _ (again _)
        rw [e2, next, ← eq]
        refine runFrames_unpaid hver hcb c s0 rest (i + 1) _ r1 hnb' hsh' ?_ ?_ ok P payer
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
            r1.st.payer = st.payer ∧ ∃ r2,
              runFrames fork be2 (withEscrow env c) gp2 pc2 rest (i + 1)
                ⟨granted be1 env f run s2 pool st, none, false⟩ = .ok r2 ∧
                r2.st = r1.st ∧ r2.receipts = r1.receipts ∧ r2.journal = r1.journal := by
          intro s2 code2
          refine runFrames_paid hver hcb c s0 rest (i + 1)
            (granted be1 env f run state pool st) _ r1 hnb' hsh' ?_ ?_ ?_ ?_ ?_ ?_ ok
          · rfl
          · rfl
          · rfl
          · show st.payer.isSome = true
            rw [pays]
            rfl
          · exact sameCodes_granted codes code
          · exact sameCodes_granted codes code2
        have who : r1.st.payer = st.payer := (runFrames_paid (be2 := be2) (gp2 := gp2) (pc2 := pc2)
          hver hcb env.maxCost s0 rest (i + 1)
          (granted be1 env f run state pool st) (granted be1 env f run state pool st)
          r1 hnb' hsh' rfl rfl rfl (by
            show st.payer.isSome = true
            rw [pays]
            rfl) (sameCodes_granted codes code) (sameCodes_granted codes code) ok).1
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
        have e2 := cost2.1 _ _ _ code2
        rw [e2, next]
        exact (later s2 code2).2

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
  obtain ⟨r2, ok, same⟩ := (runFrames_unpaid (be2 := be2) (gp2 := gp2) (pc2 := pc2) hver hcb c s
    pre 0 (FrameLoop.start env.tx s).run r1 hnb hshape rfl (fun _ => rfl) hrun P hpayer).1 enough
  have split := runFrames_append_of_ok rest
    (fun f hf => (hshape f hf).elim (fun h => .inl h.1) (fun h => .inr h.1)) hnb ok
  refine ⟨r2, ?_, same⟩
  rw [show ({ env with maxCost := c } : FrameTxEnv).tx.frames = pre ++ rest from hframes,
    ← Nat.zero_add pre.length]
  exact split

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
  obtain ⟨i, bad⟩ := (runFrames_unpaid (be2 := be2) (gp2 := gp2) (pc2 := pc2) hver hcb c s pre 0
    (FrameLoop.start env.tx s).run r1 hnb hshape rfl (fun _ => rfl) hrun P hpayer).2
    short
  have within := (runFrames_verifyFailed_index pre 0 _ i bad).2
  refine ⟨i, by omega, ?_⟩
  rw [show ({ env with maxCost := c } : FrameTxEnv).tx.frames = pre ++ rest from hframes]
  exact runFrames_append_of_error rest
    (fun f hf => (hshape f hf).elim (fun h => .inl h.1) (fun h => .inr h.1)) hnb bad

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
    obtain ⟨r2, past⟩ := all be2 fees rfl rfl blobPrice (base ▸ admitted)
    obtain ⟨i, within, bad⟩ := runFrames_escrow_replay_of_lt hframes hnb (be1 := be1) (be2 := be2)
      rfl rfl fees.gasPrice pc2 hshape hrun hpayer short
    -- A failed `VERIFY` frame of the rest has an index of at least the length of the prefix.
    have after := (runFrames_verifyFailed_index rest pre.length _ i (past.symm.trans bad)).1
    omega
  · intro enough be2 fees hver hcb _ admitted
    obtain ⟨r2, past, -⟩ := runFrames_escrow_replay_of_le hframes hnb hver hcb fees.gasPrice
      pc2 hshape hrun hpayer (Nat.le_trans (maxCost_le_maxFee_sub_mod admitted) enough)
    exact ⟨r2, past⟩

end EthLib.Execution.Transactions
