module

public import EthLib.Execution.Proofs.Transactions.FramePaid
public import EthLib.Execution.Proofs.Transactions.FrameReceiptTransport
public import EthLib.Execution.Proofs.Transactions.FrameVerify
import EthLib.Execution.Proofs.Evm.Call.Approvals

/-!
# The approval frames of an included transaction

The [validation prefix][prefix] ends at the first frame that commits payment.

[Approval][approve] survives only if the call and its enclosing calls succeed.

[prefix]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#validation-prefix-and-execution-body
[approve]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#approve-instruction-0xaa
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.FrameTransactions EthLib.Execution.State

variable {fork : Fork} {be : BlockEnvironment fork} {env : FrameTxEnv} {gp : Nat}
  {pc : Address → Option Address} {state : TransactionState} {k : Nat} {f : Frame}
  {before after final : FrameRun}

/-- An approval counts at frame exit, after any rollback of an inner call. -/
private def Changed (a b : FrameTxState) : Prop :=
  b.senderApproved ≠ a.senderApproved ∨ b.payer ≠ a.payer

/-- Only a successful native approval or a successful call can change the approvals. -/
private theorem executeFrame_approvals {o : FrameOutcome}
    -- The view of the frame agrees with the transaction.
    (atIndex : env.tx.frames[k]? = some f)
    -- The frame runs from the current loop state.
    (ran : executeFrame fork be env gp pc k f before = .ok o)
    -- At least one approval changed.
    (change : Changed before.st o.run.st) :
    -- The frame succeeded and had permission for each change.
    o.receipt.status = .success ∧ FrameApprovals env.tx f before.st o.run.st := by
  unfold executeFrame at ran
  dsimp only at ran
  generalize env.tx.resolveTarget f = target at ran
  generalize frameOrigin env f = origin at ran
  generalize (if f.value ≠ 0 then (before.state.recordAccountRead target).recordAccountRead
    origin else before.state.recordAccountRead target) = s at ran
  -- Proof frames and failures before dispatch keep both approvals.
  by_cases proof : f.mode = .proof
  · rw [ite_eq_left proof] at ran
    obtain ⟨⟨_, _⟩, -, ran⟩ := bind_ok_iff.mp ran
    cases ran
    exact (change.elim (· rfl) (· rfl)).elim
  rw [ite_eq_right proof] at ran
  by_cases short : f.limits.execution.toNat <
      accountAccessCost fork (AccessKind.of target (frameWarm fork be before))
  · rw [ite_eq_left short] at ran
    cases ran
    exact (change.elim (· rfl) (· rfl)).elim
  rw [ite_eq_right short] at ran
  rcases frameResult_cases ran with ⟨-, ran⟩ | ⟨-, ran⟩
  · -- Both kinds of native verification check the requested scope.
    split at ran
    · rename_i approved
      cases ran
      obtain ⟨_, approval⟩ := verifyApproval_approved approved
      exact ⟨rfl, .of_approved approval atIndex⟩
    all_goals cases ran
    all_goals exact (change.elim (· rfl) (· rfl)).elim
  split at ran
  · cases ran
    exact (change.elim (· rfl) (· rfl)).elim
  -- A vouch, a keyed delegation and a key change leave the approvals alone.
  split at ran
  · unfold executeVouch at ran
    dsimp only at ran
    repeat' split at ran
    all_goals cases ran; exact (change.elim (· rfl) (· rfl)).elim
  split at ran
  · split at ran <;> cases ran <;> exact (change.elim (· rfl) (· rfl)).elim
  split at ran
  · cases ran
    unfold executeSetKey applySetKey at change
    dsimp only at change
    repeat' split at change
    all_goals exact (change.elim (· rfl) (· rfl)).elim
  split at ran
  · split at ran <;> cases ran; exact (change.elim (· rfl) (· rfl)).elim
  rename_i first prep
  obtain ⟨⟨evm, _⟩, call, ran⟩ := bind_ok_iff.mp ran
  split at ran
  case isFalse => cases ran; exact (change.elim (· rfl) (· rfl)).elim
  rename_i success
  -- The call starts with the approvals and frame view of this iteration.
  obtain ⟨context, view⟩ := framePrepare_frame prep
  have rules := FrameApprovals.of_processMessage call view atIndex
    (Option.isNone_iff_eq_none.mp success)
  rw [context] at rules
  -- A failed set-delegate operation discards the effects of the call.
  split at ran
  · split at ran <;> cases ran <;>
      first | exact ⟨rfl, rules⟩ | exact (change.elim (· rfl) (· rfl)).elim
  · cases ran
    exact ⟨rfl, rules⟩

/-- A frame that commits an approval, with its execution and settled receipt. -/
structure ApprovalFrame (be : BlockEnvironment fork) (env : FrameTxEnv) (gp : Nat)
    (pc : Address → Option Address) (k : Nat) (f : Frame) (before after final : FrameRun) :
    Prop where
  /-- The transaction has this frame at the given index. -/
  frame : env.tx.frames[k]? = some f
  /-- Neither this frame nor its predecessor has the atomic batch flag. -/
  outside : inAtomicBatch env.tx.frames k = false
  /-- The result changes the execution approval or the payer. -/
  changed : after.st.senderApproved ≠ before.st.senderApproved ∨ after.st.payer ≠ before.st.payer
  /-- The frame runs successfully and the loop records its result. -/
  executed : ∃ o, executeFrame fork be env gp pc k f before.clearTransient = .ok o ∧
    o.receipt.status = .success ∧ after = o.record
  /-- The remaining frames run from that result with no open batch. -/
  suffix : runFrames fork be env gp pc (env.tx.frames.drop (k + 1)) (k + 1)
    { run := after, batch := none, skip := false } = .ok final
  /-- The final receipt at this index still reports success. -/
  receipt : ∃ r, final.receipts[k]? = some r ∧ r.status = .success

/-- Later refills may change state gas, but they preserve the status of this receipt. -/
private theorem success_of_record {o : FrameOutcome}
    -- The frame succeeds and the loop records its receipt at the right index.
    (ok : o.receipt.status = .success) (count : o.record.receipts.length = k + 1)
    -- The rest of the run starts outside a batch.
    (within : k < env.tx.frames.length)
    (rest : runFrames fork be env gp pc (env.tx.frames.drop (k + 1)) (k + 1)
      { run := o.record, batch := none, skip := false } = .ok final) :
    -- Settlement keeps the status of that receipt.
    ∃ r, final.receipts[k]? = some r ∧ r.status = .success := by
  have rel := runFrames_receipts_take_forall₂
    (R := fun a b : FrameReceipt => a.status = b.status)
    (fun _ _ same => same) (fun _ _ _ same => same) within
    (List.forall₂_same.mpr fun _ _ => rfl) count rest
  obtain ⟨len, atPos⟩ := List.forall₂_iff_get.mp rel
  have lt : k < (final.receipts.take (k + 1)).length := by rw [len, count]; omega
  have same := atPos k lt (by omega)
  simp only [List.get_eq_getElem, List.getElem_take] at same
  have prev : (applyRefunds o.run.receipts o.run.st.refunds).length = k := by
    simpa only [FrameOutcome.record, List.length_append, List.length_singleton,
      Nat.add_right_cancel_iff] using count
  have last : o.record.receipts[k]? = some o.receipt := by
    simp only [FrameOutcome.record, List.getElem?_append_right (Nat.le_of_eq prev), prev,
      Nat.sub_self, List.getElem?_cons_zero]
  rw [List.getElem?_eq_getElem (by omega)] at last
  rw [Option.some.inj last, ok] at same
  exact ⟨_, List.getElem?_eq_getElem _, same⟩

/-- The loop can resume here, and its checkpoint agrees on both approvals. -/
private structure Reached (be : BlockEnvironment fork) (env : FrameTxEnv) (gp : Nat)
    (pc : Address → Option Address) (state : TransactionState) (k : Nat) (loop : FrameLoop) :
    Prop where
  resume : ∀ more, runFrames fork be env gp pc (env.tx.frames.take k ++ more) 0
    (.start env.tx state) = runFrames fork be env gp pc more k loop
  saved : ∀ p, loop.batch = some p → ¬Changed p.run.st loop.run.st

variable {loop : FrameLoop} {v : FrameValidation}

private theorem Reached.alone (h : Reached be env gp pc state k loop) :
    runFrames fork be env gp pc (env.tx.frames.take k) 0 (.start env.tx state) = .ok loop.run := by
  simpa only [List.append_nil, runFrames] using h.resume []

private theorem Reached.rest (h : Reached be env gp pc state k loop)
    (ran : runFrames fork be env gp pc env.tx.frames 0 (.start env.tx state) = .ok final) :
    runFrames fork be env gp pc (env.tx.frames.drop k) k loop = .ok final := by
  rw [← h.resume, List.take_append_drop, ran]

/-- A change to either approval rules out a batch, including its last frame. -/
private theorem outside_of_change {a b : FrameTxState}
    -- Inclusion validates the batch flags.
    (valid : validateFrameTransaction fork env.tx = .ok v)
    -- This frame changed the approvals with the required permission.
    (atIndex : env.tx.frames[k]? = some f)
    (rules : FrameApprovals env.tx f a b) (change : Changed a b) :
    -- The frame has no batch flag and belongs to no batch.
    f.flags.atomicBatch = false ∧ inAtomicBatch env.tx.frames k = false := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp atIndex
  have scope : env.tx.frames[k].flags.hasApprovalScope = true := by
    rcases change with exec | pay
    · simp [FrameFlags.hasApprovalScope, (rules.execution exec).2.1]
    · simp [FrameFlags.hasApprovalScope, (rules.payment pay).2.2.1]
  have outside := Bool.eq_false_iff.mpr fun inside =>
    Bool.noConfusion (scope.symm.trans
      ((validateFrameTransaction_batchesAndApprovals valid k lt).2.1 inside))
  refine ⟨?_, outside⟩
  simp [inAtomicBatch, atIndex] at outside
  exact outside.1

/-- The next prefix either keeps both approvals or commits a successful, authorized frame. -/
private theorem Reached.next
    -- The transaction passes the static checks.
    (valid : validateFrameTransaction fork env.tx = .ok v)
    -- The full list runs to completion.
    (ran : runFrames fork be env gp pc env.tx.frames 0 (.start env.tx state) = .ok final)
    -- The loop reaches the frame at this index.
    (h : Reached be env gp pc state k loop) (lt : k < env.tx.frames.length) :
    -- The next loop state is reached with the same checkpoint invariant.
    ∃ next, Reached be env gp pc state (k + 1) next ∧
      -- A change must come from this frame.
      (Changed loop.run.st next.run.st →
        FrameApprovals env.tx env.tx.frames[k] loop.run.st next.run.st ∧
        ApprovalFrame be env gp pc k env.tx.frames[k] loop.run next.run final) := by
  have rest := h.rest ran
  rw [List.drop_eq_getElem_cons lt] at rest
  obtain ⟨next, step, ends, checkpoint, result⟩ := runFrames_next rest
  have atIndex := List.getElem?_eq_getElem lt
  have resume : ∀ more, runFrames fork be env gp pc (env.tx.frames.take (k + 1) ++ more) 0
      (.start env.tx state) = runFrames fork be env gp pc more (k + 1) next := by
    intro more
    rw [List.take_add_one, atIndex, List.append_assoc, h.resume]
    exact step more
  by_cases change : Changed loop.run.st next.run.st
  case neg =>
    refine ⟨next, ⟨resume, ?_⟩, fun bad => absurd bad change⟩
    intro p hp
    rcases checkpoint p hp with start | old
    · rw [start]
      exact change
    -- A carried checkpoint still agrees after a skip or a rollback.
    have kept := h.saved p old
    simp only [Changed, not_or, not_not] at change kept ⊢
    exact ⟨change.1.trans kept.1, change.2.trans kept.2⟩
  -- Neither a skip nor a rollback can account for the change.
  rcases result with same | ⟨p, old, back⟩ | ⟨o, executed, recorded⟩
  · rw [same] at change
    exact (change.elim (· rfl) (· rfl)).elim
  · rw [back] at change
    exact absurd (change.imp Ne.symm Ne.symm) (h.saved p old)
  rw [recorded] at change
  obtain ⟨ok, rules⟩ := executeFrame_approvals atIndex executed change
  obtain ⟨flag, outside⟩ := outside_of_change valid atIndex rules change
  obtain ⟨skip, closed⟩ := ends flag
  have reached : Reached be env gp pc state (k + 1) next :=
    ⟨resume, fun _ hp => by rw [closed] at hp; cases hp⟩
  refine ⟨next, reached, fun _ => ?_⟩
  have suffix := reached.rest ran
  rw [show next = { run := next.run, batch := none, skip := false } from
    by rw [← closed, ← skip]] at suffix
  rw [recorded] at suffix ⊢
  refine ⟨⟨rules.execution, rules.payment⟩, atIndex, outside, change,
    ⟨o, executed, ok, rfl⟩, suffix,
    success_of_record ok ?_ lt suffix⟩
  -- The prefix run has one receipt for each frame, including this one.
  have prefixRun := reached.alone
  rw [recorded] at prefixRun
  have count := runFrames_receipts_length (all := env.tx.frames.take (k + 1)) (index := 0)
    (Nat.zero_le _) rfl prefixRun
  rw [count, List.length_take, Nat.min_eq_left lt]

/-- The run of every prefix agrees with the next one on the source of any approval. -/
private theorem prefix_runs
    -- The frame list passed validation.
    (valid : validateFrameTransaction fork env.tx = .ok v)
    -- The full list runs to completion.
    (ran : runFrames fork be env gp pc env.tx.frames 0 (.start env.tx state) = .ok final) :
    -- Each prefix starts with the actual state and transaction.
    ∃ runs : Nat → FrameRun, (∀ k, runFrames fork be env gp pc (env.tx.frames.take k) 0
        (.start env.tx state) = .ok (runs k)) ∧
      -- Every change comes from a successful frame with permission.
      ∀ k (lt : k < env.tx.frames.length), Changed (runs k).st (runs (k + 1)).st →
        FrameApprovals env.tx env.tx.frames[k] (runs k).st (runs (k + 1)).st ∧
        ApprovalFrame be env gp pc k env.tx.frames[k] (runs k) (runs (k + 1)) final := by
  have reach : ∀ i, i ≤ env.tx.frames.length → ∃ l, Reached be env gp pc state i l := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨.start env.tx state, fun _ => rfl, fun _ h => nomatch h⟩
    | succ i ih =>
      intro lt
      obtain ⟨l, h⟩ := ih (Nat.le_of_succ_le lt)
      obtain ⟨next, reached, -⟩ := h.next valid ran lt
      exact ⟨next, reached⟩
  have alone : ∀ i, ∃ r, runFrames fork be env gp pc (env.tx.frames.take i) 0
      (.start env.tx state) = .ok r := by
    intro i
    rcases Nat.le_total i env.tx.frames.length with le | le
    · obtain ⟨l, h⟩ := reach i le
      exact ⟨l.run, h.alone⟩
    · rw [List.take_of_length_le le]
      exact ⟨final, ran⟩
  -- Determinism identifies each chosen run with the run at that point of the loop.
  obtain ⟨runs, prefixRun⟩ := Classical.axiomOfChoice alone
  refine ⟨runs, prefixRun, fun i lt => ?_⟩
  obtain ⟨l, h⟩ := reach i (Nat.le_of_lt lt)
  obtain ⟨next, reached, step⟩ := h.next valid ran lt
  rw [Except.ok.inj ((prefixRun i).symm.trans h.alone),
    Except.ok.inj ((prefixRun (i + 1)).symm.trans reached.alone)]
  exact step

/-- A value that can only change from its initial value has a single boundary. -/
private theorem change_index {α : Type} {a b : α} {m n : Nat} (x : Nat → α)
    -- By m the value differs from its initial value.
    (start : x 0 = a) (stop : x m = b) (ne : b ≠ a) (le : m ≤ n)
    -- Only the initial value can change.
    (once : ∀ k, k < n → x (k + 1) ≠ x k → x k = a) :
    -- The change at index i separates the two values.
    ∃ i, i < m ∧ ∀ k, k ≤ n → x k = if i < k then b else a := by
  classical
  have steady : ∀ i, x i ≠ a → ∀ k, i ≤ k → k ≤ n → x k = x i := by
    intro i diff k h
    induction h with
    | refl => exact fun _ => rfl
    | @step j _ ih =>
      intro le
      have prev := ih (Nat.le_of_succ_le le)
      have same : x (j + 1) = x j :=
        Classical.byContradiction fun bad => diff (prev.symm.trans (once j le bad))
      exact same.trans prev
  have first : ∀ m, m ≤ n → x m ≠ a →
      ∃ i, i < m ∧ x (i + 1) ≠ a ∧ ∀ k, k ≤ i → x k = a := by
    intro m
    induction m with
    | zero => exact fun _ bad => absurd start bad
    | succ m ih =>
      intro le changed
      by_cases same : x m = a
      · refine ⟨m, Nat.lt_succ_self _, changed, fun k h => ?_⟩
        exact Classical.byContradiction fun diff =>
          diff ((steady k diff m h (Nat.le_of_succ_le le)).symm.trans same)
      · obtain ⟨i, lt, rest⟩ := ih (Nat.le_of_succ_le le) same
        exact ⟨i, Nat.lt_succ_of_lt lt, rest⟩
  obtain ⟨i, lt, diff, before⟩ := first m le (fun e => ne (stop.symm.trans e))
  have later := steady _ diff
  refine ⟨i, lt, fun k hk => ?_⟩
  split
  · exact (later k (by assumption) hk).trans ((later m lt le).symm.trans stop)
  · exact before k (by omega)

/-- Processing returns the receipts from the run that paid the fees. -/
private theorem settled_receipts {out : FrameTxOutput} {fees : FrameFees} {base blob : Nat}
    (exec : processFrameTransaction fork be v env fees base blob state pc = .ok out)
    (ran : runFrames fork be env fees.gasPrice pc env.tx.frames 0 (.start env.tx state) =
      .ok final) :
    final.receipts = out.receipts := by
  unfold processFrameTransaction at exec
  simp only [ran, bind, Except.bind] at exec
  repeat' split at exec
  all_goals cases exec
  rfl

/-- An included frame transaction that settles has committed execution and payment approvals. -/
theorem processFrameTransaction_approval_frames
    -- The transaction, its inclusion result and the output of processing.
    {chainId : UInt64} {used : BlockGas} {tx : FrameTransaction}
    {included : FrameIncluded fork} {out : FrameTxOutput} {base blob : Nat}
    -- Inclusion checks the batch and approval flags.
    (check : checkFrameInclusion chainId be used state tx = .ok included)
    -- Processing uses the state, environment and fees from those checks.
    (exec : processFrameTransaction fork be included.validation (included.env tx)
      included.fees base blob included.state pc = .ok out) :
    -- Frame i approves execution and frame j approves payment, possibly together.
    ∃ (runs : Nat → FrameRun) (i j : Nat) (sender payer : Frame), i ≤ j ∧ j < tx.frames.length ∧
      -- Each prefix runs from the same initial state, with the full transaction in view.
      (∀ k, runFrames fork be (included.env tx) included.fees.gasPrice pc (tx.frames.take k)
        0 (.start tx included.state) = .ok (runs k)) ∧
      -- Execution is approved exactly after frame i.
      (∀ k, k ≤ tx.frames.length →
        (runs k).st.senderApproved = if i < k then true else false) ∧
      -- The first paid prefix ends at frame j and every later prefix has the same payer.
      (∀ k, k ≤ tx.frames.length →
        (runs k).st.payer = if j < k then some out.payer else none) ∧
      -- The execution frame succeeds outside a batch and keeps its success status.
      ApprovalFrame be (included.env tx) included.fees.gasPrice pc i sender
        (runs i) (runs (i + 1)) (runs tx.frames.length) ∧
      -- The same holds for the payment frame, even when a sponsor pays.
      ApprovalFrame be (included.env tx) included.fees.gasPrice pc j payer
        (runs j) (runs (j + 1)) (runs tx.frames.length) ∧
      -- The execution flag authorizes the sender.
      sender.flags.approveExecution = true ∧ tx.resolveTarget sender = tx.sender ∧
      -- The payment flag authorizes the payer of the transaction.
      payer.flags.approvePayment = true ∧ tx.resolveTarget payer = out.payer ∧
      -- The output keeps the final receipts.
      (runs tx.frames.length).receipts = out.receipts ∧
      -- Settlement credits the refund to that payer and the tip to the coinbase.
      FramePaid fork be (included.env tx) base blob out out.payer
        (runs tx.frames.length).state out.state := by
  have valid := validateFrameTransaction_of_check (checkFrameInclusion_ok check).1
  obtain ⟨final, ran, paid, credits⟩ := processFrameTransaction_eq_ok exec
  have receipts := settled_receipts exec ran
  obtain ⟨runs, prefixRun, step⟩ := prefix_runs valid ran
  have start : runs 0 = (FrameLoop.start tx included.state).run := Except.ok.inj
    ((prefixRun 0).symm.trans rfl)
  have finish := prefixRun tx.frames.length
  change runFrames _ _ _ _ _ (tx.frames.take tx.frames.length) _ _ = _ at finish
  rw [List.take_length] at finish
  have last := Except.ok.inj (finish.symm.trans ran)
  subst final
  -- Payment can only replace an empty payer.
  obtain ⟨j, hj, payment⟩ := change_index (fun k => (runs k).st.payer)
    (a := none) (n := tx.frames.length) (by rw [start]; rfl) paid (by simp) (Nat.le_refl _)
    (fun k lt diff => ((step k lt (.inr diff)).1.payment diff).1)
  have payDiff : (runs (j + 1)).st.payer ≠ (runs j).st.payer := by
    simp [payment _ hj, payment _ (Nat.le_of_lt hj)]
  obtain ⟨payRules, payFrame⟩ := step j hj (.inr payDiff)
  obtain ⟨-, target, payFlag, approved⟩ := payRules.payment payDiff
  -- The sender must have approved execution no later than this frame.
  obtain ⟨i, bound, execution⟩ := change_index (fun k => (runs k).st.senderApproved)
    (a := false) (n := tx.frames.length) (by rw [start]; rfl) approved (by decide) hj
    (fun k lt diff => Bool.eq_false_iff.mpr fun yes =>
      diff ((((step k lt (.inl diff)).1.execution diff).1).trans yes.symm))
  have order : i ≤ j := Nat.le_of_lt_succ bound
  have hi := Nat.lt_of_le_of_lt order hj
  have execDiff : (runs (i + 1)).st.senderApproved ≠ (runs i).st.senderApproved := by
    simp [execution _ hi, execution _ (Nat.le_of_lt hi)]
  obtain ⟨execRules, execFrame⟩ := step i hi (.inl execDiff)
  obtain ⟨-, execFlag, sender⟩ := execRules.execution execDiff
  rw [payment _ hj, ite_eq_left (Nat.lt_succ_self _)] at target
  exact ⟨runs, i, j, _, _, order, hj, prefixRun, execution, payment, execFrame, payFrame,
    execFlag, sender, payFlag, (Option.some.inj target).symm, receipts, credits⟩

end EthLib.Execution.Transactions
