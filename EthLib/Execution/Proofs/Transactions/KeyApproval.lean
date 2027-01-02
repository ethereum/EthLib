module

public import EthLib.Execution.Transactions.FrameProcess
import EthLib.Execution.Proofs.Transactions.DefaultVerify
import EthLib.Execution.Proofs.Transactions.ProofFrame
import EthLib.Execution.Proofs.Evm.Instructions.FrameData

/-!
# Native approval before a sequence of set-key frames

[Proof frames][proof] and [native verification][default] leave a live sender's key slots alone.

If the sender has no code, these frames incur no [state gas charges][gas].

[proof]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#proof-frames
[default]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#default-code
[gas]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#state-gas-attribution-and-refills
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.FrameTransactions EthLib.Execution.State

variable {be : BlockEnvironment .hegota} {env : FrameTxEnv} {gp : Nat}
  {pc : Address → Option Address} {final : FrameRun}

/-- Apply one frame's refills to earlier receipts and append its own receipt. -/
def FrameOutcome.settle (o : FrameOutcome) : FrameRun :=
  { o.run with
    receipts := applyRefunds o.run.receipts o.run.st.refunds ++ [o.receipt]
    st := { o.run.st with refunds := ∅ }
    journal := { o.run.journal with refund := o.run.journal.refund + o.refund } }

/-- Outside a batch, the loop executes the frame and resumes with its refills applied. -/
theorem runFrames_unbatched_step {f : Frame} {rest : List Frame} {i : Nat} {run : FrameRun}
    -- The loop starts with no batch or skip.
    (ok : runFrames .hegota be env gp pc (f :: rest) i
      { run, batch := none, skip := false } = .ok final)
    -- The frame opens no batch.
    (nb : f.flags.atomicBatch = false) :
    -- Execution starts with empty transient storage.
    ∃ o, executeFrame .hegota be env gp pc i f
        { run with state := { run.state with transientStorage := ∅ } } = .ok o ∧
      -- A failed verification would have invalidated the transaction.
      (f.mode = .verify → o.receipt.status ≠ .failure) ∧
      -- Stopping after this frame or continuing from it uses the same settled run.
      (∀ more, runFrames .hegota be env gp pc (f :: more) i
        { run, batch := none, skip := false } =
        runFrames .hegota be env gp pc more (i + 1)
          { run := o.settle, batch := none, skip := false }) ∧
      -- Processing the remaining frames gives the same result.
      runFrames .hegota be env gp pc rest (i + 1)
        { run := o.settle, batch := none, skip := false } = .ok final := by
  rw [runFrames] at ok
  simp only [nb, Bool.false_eq_true, false_and, ↓reduceIte] at ok
  split at ok
  · cases ok
  rename_i allowed
  obtain ⟨o, hx, ok⟩ := bind_ok_iff.mp ok
  refine ⟨o, mapError_ok_iff.mp hx, ?_⟩
  split at ok
  · cases ok
  rename_i claim
  change (if _ then _ else _) = _ at ok
  split at ok
  · cases ok
  rename_i valid
  refine ⟨fun m bad => valid ⟨m, bad⟩, fun more => ?_, ok⟩
  rw [runFrames]
  simp only [nb, Bool.false_eq_true, false_and, ↓reduceIte, allowed, hx]
  change (if _ then _ else _) = _
  rw [ite_eq_right claim, ite_eq_right valid]
  rfl

/-- The sender stays live and keeps its code hash and both views of storage. -/
private structure KeyStart (sender : Address) (initial state : TransactionState) : Prop where
  original : ∀ slot,
    state.getStorageOriginal sender slot = initial.getStorageOriginal sender slot
  current : ∀ slot, state.getStorage sender slot = initial.getStorage sender slot
  empty : (state.getAccount sender).codeHash = EMPTY_CODE_HASH
  alive : state.isAccountAlive sender = true

/-- An approval of payment changes the nonce and balance but cannot delete the sender. -/
private theorem KeyStart.approval {initial state paid : TransactionState} {view : FrameView}
    -- The pool and approval context before and after approval.
    {pool left scope : Nat} {st approved : FrameTxState}
    -- The sender is live and its storage still agrees with the initial state.
    (valid : KeyStart view.env.tx.sender initial state)
    -- The approval succeeded.
    (h : attemptApproval .hegota state view pool st scope = .approved paid left approved) :
    -- The sender needs no creation charge and keeps its slots.
    left = pool ∧ KeyStart view.env.tx.sender initial paid ∧
      -- Approval makes no slot charges or refills.
      approved.owners = st.owners ∧ approved.refunds = st.refunds := by
  have journal : approved.owners = st.owners ∧ approved.refunds = st.refunds := by
    unfold attemptApproval at h
    simp only [Id.run, pure] at h
    repeat' split at h
    all_goals cases h <;> exact ⟨rfl, rfl⟩
  rcases attemptApproval_pool h with
    ⟨rfl, rfl, -⟩ | ⟨mid, payer, _, -, gas, inc, debit, -, -, guard⟩
  · exact ⟨rfl, valid, journal⟩
  have nonce := TransactionState.nonce_incrementNonce (UInt64.ne_of_lt guard) inc
  have nonempty : mid.getAccount view.env.tx.sender ≠ EMPTY_ACCOUNT := by
    intro eq
    rw [eq] at nonce
    exact Nat.succ_ne_zero _ nonce.symm
  -- Even if the sender pays its whole balance, the nonzero nonce remains.
  have kept : (paid.getAccount view.env.tx.sender).nonce =
      (mid.getAccount view.env.tx.sender).nonce ∧
      (paid.getAccount view.env.tx.sender).codeHash =
        (mid.getAccount view.env.tx.sender).codeHash := by
    obtain ⟨self, other⟩ := TransactionState.getAccount_setAccountBalance debit
    by_cases same : view.env.tx.sender = payer
    · rw [same, self]
      exact ⟨rfl, rfl⟩
    · simp only [TransactionState.getAccount, other _ same, and_self]
  have stays : paid.getAccount view.env.tx.sender ≠ EMPTY_ACCOUNT := by
    rw [← kept.1] at nonce
    intro eq
    rw [eq] at nonce
    exact Nat.succ_ne_zero _ nonce.symm
  refine ⟨by simp [gas, nonceStateGas, valid.alive], ⟨?_, ?_, ?_, ?_⟩, journal⟩
  · rw [TransactionState.getStorageOriginal_modifyState debit,
      TransactionState.getStorageOriginal_modifyState inc]
    exact valid.original
  · intro slot
    rw [TransactionState.getStorage_modifyState debit]
    split
    · rename_i gone
      exact False.elim (stays (by simp [TransactionState.getAccount, gone.1, gone.2]))
    · exact (TransactionState.getStorage_modifyState_self inc (.inr nonempty) slot).trans
        (valid.current slot)
  · rw [kept.2, (TransactionState.getAccount_incrementNonce inc).1]
    exact valid.empty
  · cases dead : paid.isAccountAlive view.env.tx.sender with
    | true => rfl
    | false =>
      exact (stays (TransactionState.isAccountAlive_eq_false_iff_getAccount_eq_empty.mp dead)).elim

/-- Before the first sender frame, no key slot has a charge or an owner. -/
private structure KeyPrefix (sender : Address) (state : TransactionState) (i : Nat)
    (run : FrameRun) : Prop where
  length : run.receipts.length = i
  free : ∀ r ∈ run.receipts, r.gasUsed.state = 0
  refunds : run.st.refunds = ∅
  owners : run.st.owners = ∅
  valid : KeyStart sender state run.state

/-- A frame without storage charges or changes extends the prefix. -/
private theorem KeyPrefix.next {sender : Address} {state : TransactionState} {i : Nat}
    {run : FrameRun} {o : FrameOutcome}
    -- No earlier frame incurred a charge.
    (start : KeyPrefix sender state i run)
    -- Execution leaves earlier receipts in place.
    (previous : o.run.receipts = run.receipts)
    -- The frame pays no state gas.
    (free : o.receipt.gasUsed.state = 0)
    -- The owners stay the same.
    (owners : o.run.st.owners = run.st.owners)
    -- The frame makes no new refund.
    (refunds : o.run.st.refunds = run.st.refunds)
    -- The sender still has its original storage and empty code.
    (valid : KeyStart sender state o.run.state) :
    -- The next frame starts without charges.
    KeyPrefix sender state (i + 1) o.settle := by
  refine ⟨by simp [FrameOutcome.settle, applyRefunds, previous, start.length], ?_, rfl,
    owners.trans start.owners, valid⟩
  intro r hr
  simp only [FrameOutcome.settle, previous, applyRefunds, refunds, start.refunds, List.mem_append,
    List.mem_mapIdx, List.mem_singleton] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl
  · simp [start.free _ (List.getElem_mem hj)]
  · exact free

/-- A proof frame can keep verifier reads but no writes. -/
private theorem KeyPrefix.proof {state : TransactionState} {i : Nat} {run : FrameRun}
    {f : Frame} {o : FrameOutcome}
    -- No slot charge exists yet.
    (start : KeyPrefix env.tx.sender state i run)
    -- The frame proves a claim.
    (mode : f.mode = .proof)
    -- Execution starts with transient storage cleared.
    (hx : executeFrame .hegota be env gp pc i f
      { run with state := { run.state with transientStorage := ∅ } } = .ok o) :
    -- The proof preserves the key slots and the charges.
    KeyPrefix env.tx.sender state (i + 1) o.settle := by
  rw [executeFrame_of_proof mode] at hx
  obtain ⟨⟨holds, seen⟩, claim, rfl⟩ := map_ok_iff.mp hx
  obtain ⟨same, block, created⟩ := proveClaim_sameWrites claim
  refine start.next rfl rfl rfl rfl ?_
  change KeyStart env.tx.sender state seen
  refine ⟨?_, fun slot => (same.getStorage block _ slot).trans (start.valid.current slot), ?_, ?_⟩
  · intro slot
    simp only [TransactionState.getStorageOriginal, block, created]
    exact start.valid.original slot
  · rw [same.getAccount block]
    exact start.valid.empty
  · rw [TransactionState.isAccountAlive, same.getAccountOptional block]
    exact start.valid.alive

/-- Verification at the live sender incurs no creation charge. -/
private theorem KeyPrefix.verify {state : TransactionState} {i : Nat} {run : FrameRun}
    {f : Frame} {o : FrameOutcome}
    -- Only proofs have run.
    (start : KeyPrefix env.tx.sender state i run)
    -- The frame requests verification.
    (mode : f.mode = .verify)
    -- The target is the sender.
    (target : env.tx.resolveTarget f = env.tx.sender)
    -- No precompile takes precedence.
    (pre : frameHasPrecompile .hegota pc env.tx.sender = false)
    -- The sender is not a protocol verifier.
    (protocol : isProtocolVerifier .hegota env.tx.sender = false)
    -- Execution returned an outcome.
    (hx : executeFrame .hegota be env gp pc i f
      { run with state := { run.state with transientStorage := ∅ } } = .ok o)
    -- Verification did not fail.
    (ok : o.receipt.status ≠ .failure) :
    -- The sender can now set a key without creating an account.
    KeyPrefix env.tx.sender state (i + 1) o.settle := by
  let base : FrameRun := { run with state := { run.state with transientStorage := ∅ } }
  by_cases enough : accountAccessCost .hegota
      (AccessKind.of (env.tx.resolveTarget f) (frameWarm .hegota be base)) ≤
      f.limits.execution.toNat
  · rw [executeFrame_eq_of_defaultVerify mode (by rw [target, pre]) (by rw [target, protocol])
      (by rw [target]; exact start.valid.empty) enough] at hx
    split at hx <;> cases hx <;> try exact (ok rfl).elim
    rename_i paid left st approved
    have grant := (defaultVerifyCode_eq_approved_iff.mp approved).2.2.2
    obtain ⟨pool, valid, owners, refunds⟩ :=
      KeyStart.approval (initial := state)
        ⟨start.valid.original, start.valid.current, start.valid.empty, start.valid.alive⟩ grant
    exact start.next rfl (by dsimp only; rw [pool, Nat.sub_self]) owners refunds valid
  · rw [executeFrame_of_lt_access (by rw [mode]; decide) (Nat.lt_of_not_le enough)] at hx
    cases hx
    exact (ok rfl).elim

/-- Proofs followed by native sender verification leave no owner or charge in the key slots. -/
theorem runFrames_key_approval {state : TransactionState} {proofs rest : List Frame}
    {verify : Frame}
    -- Proof frames precede verification and open no batch.
    (hp : ∀ f ∈ proofs, f.mode = .proof ∧ f.flags.atomicBatch = false)
    -- The next frame requests verification.
    (mode : verify.mode = .verify)
    -- The frame opens no batch.
    (nb : verify.flags.atomicBatch = false)
    -- The target is the sender.
    (target : env.tx.resolveTarget verify = env.tx.sender)
    -- No precompile takes precedence.
    (pre : frameHasPrecompile .hegota pc env.tx.sender = false)
    -- The sender is not a protocol verifier.
    (protocol : isProtocolVerifier .hegota env.tx.sender = false)
    -- The sender has no code.
    (empty : (state.getAccount env.tx.sender).codeHash = EMPTY_CODE_HASH)
    -- The sender needs no account creation.
    (alive : state.isAccountAlive env.tx.sender = true)
    -- The loop runs the prefix and all remaining frames.
    (ok : runFrames .hegota be env gp pc (proofs ++ verify :: rest) 0
      (.start env.tx state) = .ok final) :
    -- The same run continues after verification, with no open batch or skip.
    ∃ run : FrameRun, runFrames .hegota be env gp pc rest (proofs.length + 1)
        { run, batch := none, skip := false } = .ok final ∧
      -- The prefix alone returns this very run.
      runFrames .hegota be env gp pc (proofs ++ [verify]) 0
        (.start env.tx state) = .ok run ∧
      -- There is one receipt per frame.
      run.receipts.length = proofs.length + 1 ∧
      -- None of these receipts charges state gas.
      (∀ r ∈ run.receipts, r.gasUsed.state = 0) ∧
      -- No refund is pending.
      run.st.refunds = ∅ ∧
      -- No earlier frame owns a slot charge.
      run.st.owners = ∅ ∧
      -- Each slot retains its value at transaction start.
      (∀ slot, run.state.getStorageOriginal env.tx.sender slot =
        state.getStorageOriginal env.tx.sender slot) ∧
      -- The current values are unchanged too.
      (∀ slot, run.state.getStorage env.tx.sender slot = state.getStorage env.tx.sender slot) ∧
      -- The sender still has no code.
      (run.state.getAccount env.tx.sender).codeHash = EMPTY_CODE_HASH ∧
      -- A later installation need not create its account.
      run.state.isAccountAlive env.tx.sender = true := by
  have advance {i : Nat} {run : FrameRun} (start : KeyPrefix env.tx.sender state i run)
      (ran : runFrames .hegota be env gp pc (proofs ++ verify :: rest) i
        { run, batch := none, skip := false } = .ok final) :
      ∃ next, runFrames .hegota be env gp pc rest (i + proofs.length + 1)
          { run := next, batch := none, skip := false } = .ok final ∧
        runFrames .hegota be env gp pc (proofs ++ [verify]) i
          { run, batch := none, skip := false } = .ok next ∧
        KeyPrefix env.tx.sender state (i + proofs.length + 1) next := by
    clear ok
    induction proofs generalizing i run with
    | nil =>
      obtain ⟨o, hx, success, step, tail⟩ := runFrames_unbatched_step ran nb
      exact ⟨_, tail, (step []).trans rfl, start.verify mode target pre protocol hx (success mode)⟩
    | cons f fs ih =>
      obtain ⟨proof, single⟩ := hp f List.mem_cons_self
      obtain ⟨o, hx, -, step, tail⟩ := runFrames_unbatched_step ran single
      rw [List.length_cons, Nat.add_comm fs.length, ← Nat.add_assoc]
      obtain ⟨next, restOk, preOk, valid⟩ :=
        ih (fun g h => hp g (List.mem_cons_of_mem _ h)) (start.proof proof hx) tail
      exact ⟨next, restOk, (step _).trans preOk, valid⟩
  have initial : KeyPrefix env.tx.sender state 0 (.start env.tx state : FrameLoop).run :=
    ⟨rfl, by simp [FrameLoop.start], rfl, rfl, fun _ => rfl, fun _ => rfl, empty, alive⟩
  obtain ⟨run, tail, preOk, before⟩ := advance initial ok
  rw [Nat.zero_add] at tail before
  exact ⟨run, tail, preOk, before.length, before.free, before.refunds, before.owners,
    before.valid.original, before.valid.current, before.valid.empty, before.valid.alive⟩

end EthLib.Execution.Transactions
