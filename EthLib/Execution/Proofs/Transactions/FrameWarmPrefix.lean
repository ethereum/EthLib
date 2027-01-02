module

public import EthLib.Execution.Proofs.Transactions.FrameWarm
public import EthLib.Execution.Proofs.Transactions.FrameReceiptTransport

/-!
# Warmth at each frame of a processed transaction

The [batch flags][batch] locate the [checkpoint][warm] restored on failure.

The settled [receipt][receipt] still gives the execution charge of the frame at that index.

[batch]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#behavior
[warm]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#cross-frame-interactions
[receipt]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#receipt-encoding
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.GasCosts
open EthLib.Execution.FrameTransactions EthLib.Execution.State

variable {fork : Fork} {be : BlockEnvironment fork} {env : FrameTxEnv} {gp i : Nat}
  {pc : Address → Option Address} {f : Frame} {r : FrameRun} {o : FrameOutcome}
  {s : TransactionState} {loop : FrameLoop}

/-- Remove the trailing frames whose batch flags tie them to the next frame. -/
def beforeFrameBatch (pre : List Frame) : List Frame :=
  (pre.reverse.dropWhile (·.flags.atomicBatch)).reverse

/-- A frame outside a batch or at its end makes the whole prefix the next checkpoint. -/
theorem beforeFrameBatch_append (pre : List Frame) (f : Frame) :
    beforeFrameBatch (pre ++ [f]) =
      if f.flags.atomicBatch then beforeFrameBatch pre else pre ++ [f] := by
  cases h : f.flags.atomicBatch <;> simp [beforeFrameBatch, h]

/-- The two access sets, without the refund that the loop accounts for separately. -/
def FrameRun.accesses (r : FrameRun) :=
  (r.journal.warmAddresses, r.journal.warmKeys)

/-- What the prefix and the receipt determine about the change in warmth at one position. -/
def FrameAccessAt (be : BlockEnvironment fork) (env : FrameTxEnv) (gp : Nat)
    (pc : Address → Option Address) (s : TransactionState) (i : Nat) (f : Frame)
    (status : FrameStatus) (gas : Nat) : Prop :=
  let run := fun fs => runFrames fork be env gp pc fs 0 (.start env.tx s)
  let pre := env.tx.frames.take i
  ∃ entry exit : FrameRun,
    -- Run the actual transaction up to, then through, this frame.
    run pre = .ok entry ∧ run (pre ++ [f]) = .ok exit ∧
    -- A skip keeps both sets and pays nothing.
    ((status = .skipped ∧ gas = 0 ∧ exit.state = entry.state ∧
      exit.accesses = entry.accesses) ∨
      ∃ o, executeFrame fork be env gp pc i f entry.clearTransient = .ok o ∧
        -- Rollback and refills preserve status and execution gas.
        o.receipt.status = status ∧ o.receipt.gasUsed.execution = gas ∧
        -- Even a rollback keeps reads for the block access list.
        o.run.state.ReadsLe exit.state ∧
        -- Failure restores both sets at the start of the batch, or at entry outside one.
        if status = .failure then
          ∃ saved, run (beforeFrameBatch pre) = .ok saved ∧ exit.accesses = saved.accesses
        else exit.accesses = o.run.accesses)

private def checkpoint (l : FrameLoop) : FrameRun :=
  match l.batch with
  | none => l.run
  | some point => point.run

-- The continuation fixes the precise loop state even when the prefix ends inside a batch.
private structure Reached (be : BlockEnvironment fork) (env : FrameTxEnv) (gp : Nat)
    (pc : Address → Option Address) (s : TransactionState) (i : Nat) (l : FrameLoop) : Prop where
  next : ∀ tail, runFrames fork be env gp pc (env.tx.frames.take i ++ tail) 0 (.start env.tx s) =
    runFrames fork be env gp pc tail i l
  saved : runFrames fork be env gp pc (beforeFrameBatch (env.tx.frames.take i)) 0
    (.start env.tx s) = .ok (checkpoint l)

private theorem Reached.advance {next : FrameLoop}
    -- The prefix reaches the current loop.
    (atFrame : Reached be env gp pc s i loop)
    -- This frame comes next.
    (found : env.tx.frames[i]? = some f)
    -- Advancing one frame works for any continuation.
    (step : ∀ tail, runFrames fork be env gp pc (f :: tail) i loop =
      runFrames fork be env gp pc tail (i + 1) next)
    -- The batch flag determines which checkpoint to keep.
    (batch : checkpoint next =
      if f.flags.atomicBatch then checkpoint loop else next.run) :
    -- The longer prefix reaches the new loop.
    Reached be env gp pc s (i + 1) next := by
  have taken : env.tx.frames.take (i + 1) = env.tx.frames.take i ++ [f] := by
    rw [List.take_add_one, found]
    rfl
  constructor
  · intro tail
    rw [taken, List.append_assoc, List.singleton_append, atFrame.next, step]
  · rw [taken, beforeFrameBatch_append, batch]
    split
    · exact atFrame.saved
    · rw [atFrame.next, step []]
      rfl

-- A rollback may change logs and state gas, so relate only status and execution gas.
private def Recorded (be : BlockEnvironment fork) (env : FrameTxEnv) (gp : Nat)
    (pc : Address → Option Address) (s : TransactionState) (receipt : FrameReceipt)
    (i : Nat) : Prop :=
  ∀ f, env.tx.frames[i]? = some f →
    FrameAccessAt be env gp pc s i f receipt.status receipt.gasUsed.execution

private theorem Reached.entry (h : Reached be env gp pc s i loop) :
    runFrames fork be env gp pc (env.tx.frames.take i) 0 (.start env.tx s) = .ok loop.run := by
  simpa only [List.append_nil, runFrames.eq_1] using h.next []

private theorem Reached.record {next : FrameLoop} {receipt : FrameReceipt}
    -- The prefix reaches the current loop.
    (atFrame : Reached be env gp pc s i loop)
    -- This frame comes next.
    (found : env.tx.frames[i]? = some f)
    -- Running this one frame reaches the next loop.
    (step : ∀ tail, runFrames fork be env gp pc (f :: tail) i loop =
      runFrames fork be env gp pc tail (i + 1) next)
    -- Either the loop skipped the frame, or the executor returned its receipt.
    (effect : (receipt = skippedReceipt ∧ next.run.state = loop.run.state ∧
        next.run.accesses = loop.run.accesses) ∨
      ∃ o, executeFrame fork be env gp pc i f loop.run.clearTransient = .ok o ∧
        receipt = o.receipt ∧ o.run.state.ReadsLe next.run.state ∧
        next.run.accesses = if receipt.status = .failure then (checkpoint loop).accesses
          else o.run.accesses) :
    -- The resulting receipt describes this position.
    Recorded be env gp pc s receipt i := by
  intro g hg
  cases found.symm.trans hg
  refine ⟨loop.run, next.run, atFrame.entry, ?_, ?_⟩
  · dsimp only
    rw [atFrame.next, step []]
    rfl
  rcases effect with ⟨rfl, state, same⟩ | ⟨o, ran, rfl, reads, same⟩
  · exact .inl ⟨rfl, rfl, state, same⟩
  refine .inr ⟨o, ran, rfl, rfl, reads, ?_⟩
  split at same
  · rename_i failure
    rw [ite_eq_left failure]
    exact ⟨_, atFrame.saved, same⟩
  · rename_i success
    rw [ite_eq_right success]
    exact same

private theorem runFrames_recorded {final : FrameRun}
    (rest : List Frame) (i : Nat) (loop : FrameLoop)
    -- This suffix finishes the transaction.
    (ok : runFrames fork be env gp pc rest i loop = .ok final)
    -- The suffix starts at the next index.
    (remaining : env.tx.frames.drop i = rest)
    -- The prefix determines this loop and its checkpoint.
    (here : Reached be env gp pc s i loop)
    -- Each earlier receipt already identifies its frame and access sets.
    (past : ReceiptsRelate (Recorded be env gp pc s) (List.range env.tx.frames.length) i loop) :
    -- Every final receipt describes its own position.
    List.Forall₂ (Recorded be env gp pc s) final.receipts (List.range env.tx.frames.length) := by
  induction rest generalizing i loop with
  | nil =>
    cases ok
    have done := List.drop_eq_nil_iff.mp remaining
    simpa only [List.take_of_length_le (show (List.range env.tx.frames.length).length ≤ i
      by simpa using done)] using past.1
  | cons f tail ih =>
    have found : env.tx.frames[i]? = some f := by rw [← List.head?_drop, remaining]; rfl
    have rest : env.tx.frames.drop (i + 1) = tail := by rw [← List.tail_drop, remaining]; rfl
    have lt := (List.getElem?_eq_some_iff.mp found).1
    let refs := List.range env.tx.frames.length
    have take : refs.take (i + 1) = refs.take i ++ [i] := by
      rw [List.take_add_one, show refs[i]? = some i by simp [refs, lt]]
      rfl
    -- Keep the continuation for every suffix, including the empty one.
    have step := fun more => runFrames.eq_2 fork be env gp pc i loop f more
    generalize opening : (if f.flags.atomicBatch = true ∧ loop.batch.isNone = true then
      { loop with batch := some ⟨i, loop.run⟩ } else loop) = opened at step
    have same : opened.run = loop.run := by rw [← opening]; split <;> rfl
    have point : checkpoint opened = checkpoint loop := by
      rw [← opening]
      split
      · rename_i h
        simp [checkpoint, Option.isNone_iff_eq_none.mp h.2]
      · rfl
    have inside : f.flags.atomicBatch = true → opened.batch ≠ none := by
      intro flag
      rw [← opening]
      cases h : loop.batch <;> simp [flag, h]
    have prior : ReceiptsRelate (Recorded be env gp pc s) refs i opened := by
      rw [← opening]
      split
      · refine ⟨past.1, fun p hp => ?_⟩
        cases hp
        exact ⟨Nat.le_refl _, past.1⟩
      · exact past
    by_cases skip : opened.skip = true
    · simp only [skip, ↓reduceIte] at step
      rw [step] at ok
      apply ih (i + 1) _ ok rest
      · refine here.advance found step ?_
        rw [← point]
        cases flag : f.flags.atomicBatch
        · rfl
        · have has := inside flag
          cases h : opened.batch
          · exact (has h).elim
          · simp [checkpoint, h]
      · have recorded := here.record (receipt := skippedReceipt) found step
          (.inl ⟨rfl, by rw [← same]; split <;> rfl, by rw [← same]; split <;> rfl⟩)
        have rel := List.rel_append prior.1 (List.Forall₂.cons recorded .nil)
        dsimp only at rel
        rw [← take] at rel
        split
        · exact ⟨rel, fun p hp =>
            ⟨Nat.le_succ_of_le (prior.2 p hp).1, (prior.2 p hp).2⟩⟩
        · exact ⟨rel, fun _ hp => nomatch hp⟩
    replace step := fun more => (step more).trans (ite_eq_right skip)
    dsimp only at step
    by_cases denied : f.mode = .sender ∧ !opened.run.st.senderApproved = true
    · have bad := ((step tail).trans (ite_eq_left denied)).symm.trans ok
      cases bad
    replace step := fun more => (step more).trans (ite_eq_right denied)
    obtain ⟨o, executed, -⟩ := bind_ok_iff.mp ((step tail).symm.trans ok)
    replace step := fun more => (step more).trans (by rw [executed])
    by_cases proof : f.mode = .proof ∧ o.receipt.status = .failure
    · have bad := ((step tail).trans (ite_eq_left proof)).symm.trans ok
      cases bad
    replace step := fun more => (step more).trans (ite_eq_right proof)
    by_cases verify : f.mode = .verify ∧ o.receipt.status = .failure
    · have bad := ((step tail).trans (ite_eq_left verify)).symm.trans ok
      cases bad
    replace step := fun more => (step more).trans (ite_eq_right verify)
    have ran := mapError_ok_iff.mp executed
    change executeFrame fork be env gp pc i f opened.run.clearTransient = .ok o at ran
    rw [step] at ok
    apply ih (i + 1) _ ok rest
    · refine here.advance found step ?_
      rw [← point]
      cases flag : f.flags.atomicBatch <;> cases h : opened.batch
      · rfl
      · by_cases failed : o.receipt.status = .failure <;> simp [checkpoint, failed]
      · exact (inside flag h).elim
      · by_cases failed : o.receipt.status = .failure <;> simp [checkpoint, h, failed]
    · have returned := executeFrame_run_receipts ran
      have effect := executeFrame_warmth ran
      have recorded := here.record (receipt := o.receipt) found step (Or.inr
        ⟨o, by rw [← same]; exact ran, rfl, by
          repeat' split
          all_goals exact ⟨fun _ h => h, fun _ _ h => h⟩, by
          rw [← point]
          cases h : opened.batch
          · simp only [checkpoint, h]
            split
            · rename_i failed
              rw [ite_eq_right (fun eq => proof ⟨eq, failed⟩)] at effect
              rcases effect with ⟨_, restored⟩ | ⟨success, _⟩
              · change o.run.accesses = opened.run.clearTransient.accesses
                unfold FrameRun.accesses
                rw [restored]
              · cases failed.symm.trans success
            · rfl
          · simp only [checkpoint, h]
            repeat' split
            all_goals rfl⟩)
      -- The refill changes only state gas, and an unroll also clears the logs.
      refine prior.after (run := { o.run with
        receipts := applyRefunds o.run.receipts o.run.st.refunds ++ [o.receipt]
        st := { o.run.st with refunds := ∅ }
        journal := { o.run.journal with refund := o.run.journal.refund + o.refund } })
        (fun _ _ h => h) ?_ (o.receipt.status = .failure)
        (opened.batch.isSome ∧ !f.flags.atomicBatch)
      rw [take]
      refine List.rel_append ?_ (.cons recorded .nil)
      rw [returned]
      exact applyRefunds_forall₂ (fun _ _ _ h => h) prior.1 _

/-- Each receipt gives the charge and change in warmth at its position in the actual run. -/
theorem processFrameTransaction_accessAt
    -- The transaction inputs, the output and a settled receipt.
    {v : FrameValidation} {fees : FrameFees} {base blob : Nat}
    {out : FrameTxOutput} {receipt : FrameReceipt}
    -- The transaction ran through settlement.
    (ok : processFrameTransaction fork be v env fees base blob s pc = .ok out)
    -- The frame and the receipt have the same index.
    (found : env.tx.frames[i]? = some f) (paid : out.receipts[i]? = some receipt) :
    -- The two prefixes and the actual charge follow from the run.
    FrameAccessAt be env fees.gasPrice pc s i f receipt.status receipt.gasUsed.execution := by
  unfold processFrameTransaction at ok
  obtain ⟨final, ran, ok⟩ := bind_ok_iff.mp ok
  -- The credits at settlement leave the frame receipts unchanged.
  split at ok
  · obtain ⟨_, _, ok⟩ := bind_ok_iff.mp ok
    obtain ⟨_, _, ok⟩ := bind_ok_iff.mp ok
    cases ok
    have all := runFrames_recorded (s := s) _ 0 _ ran rfl
      ⟨fun _ => rfl, rfl⟩ ⟨.nil, fun _ hp => nomatch hp⟩
    change final.receipts[i]? = some receipt at paid
    obtain ⟨within, rfl⟩ := List.getElem?_eq_some_iff.mp paid
    have pos : i < (List.range env.tx.frames.length).length := by
      rw [List.length_range]
      exact (List.getElem?_eq_some_iff.mp found).1
    have atIndex := (List.forall₂_iff_get.mp all).2 i within pos
    rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_range] at atIndex
    exact atIndex f found
  · cases ok

/-- From Hegotá, the prefix sets the entry price of a zero-value DEFAULT frame. -/
theorem FrameAccessAt.default_charge {status : FrameStatus} {gas : Nat}
    -- The frame has a receipt from Hegotá or later.
    (h : FrameAccessAt be env gp pc s i f status gas) (hf : .hegota ≤ fork)
    -- The frame runs without a transfer.
    (mode : f.mode = .default) (zero : f.value = 0) (active : status ≠ .skipped) :
    -- Both runs start with the transaction itself.
    let run := fun fs => runFrames fork be env gp pc fs 0 (.start env.tx s)
    let pre := env.tx.frames.take i
    -- The shorter run determines the price in the longer one.
    ∃ entry exit : FrameRun, run pre = .ok entry ∧ run (pre ++ [f]) = .ok exit ∧
      -- The target is warm at entry or the full cold price applies.
      let target := env.tx.resolveTarget f
      let price := if target ∈ frameWarm fork be entry then 100 else 3000
      let budget := f.limits.execution.toNat
      -- Entry can exhaust the frame before it records a read.
      if budget < price then status = .failure ∧ gas = budget else
        target ∈ exit.state.accountReads ∧ price ≤ gas ∧ gas ≤ budget := by
  obtain ⟨entry, exit, before, after, skip | ⟨o, ran, rfl, rfl, reads, _⟩⟩ := h
  · exact (active skip.1).elim
  refine ⟨entry, exit, before, after, ?_⟩
  have paid := executeFrame_default_charge mode zero ran
  have price : accountAccessCost fork (AccessKind.of (env.tx.resolveTarget f)
      (frameWarm fork be entry.clearTransient)) =
      (if env.tx.resolveTarget f ∈ frameWarm fork be entry then 100 else 3000) := by
    have gl : .glamsterdam ≤ fork := Nat.le_trans (by decide : Fork.glamsterdam ≤ .hegota) hf
    change accountAccessCost fork (AccessKind.of (env.tx.resolveTarget f)
      (frameWarm fork be entry)) = _
    unfold AccessKind.of
    split
    · rfl
    · exact ite_eq_left gl
  dsimp only at paid ⊢
  rw [price] at paid
  by_cases short : f.limits.execution.toNat <
      (if env.tx.resolveTarget f ∈ frameWarm fork be entry then 100 else 3000)
  · rw [ite_eq_left short] at paid ⊢
    rw [paid.1]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right short] at paid ⊢
    exact ⟨reads.accountReads _ paid.1, paid.2.1, paid.2.2.1⟩

/-- After a failure, the checkpoint sets the next entry price even for a recorded read. -/
theorem FrameAccessAt.charge_after_failure
    {next : Frame} {spent gas : Nat} {status : FrameStatus}
    -- The receipt records a failure here and the next frame runs.
    (failed : FrameAccessAt be env gp pc s i f .failure spent)
    -- The failed frame occupies this index.
    (found : env.tx.frames[i]? = some f)
    -- The next receipt gives its status and charge.
    (later : FrameAccessAt be env gp pc s (i + 1) next status gas)
    -- No skip separates the failure and the call.
    (active : status ≠ .skipped)
    -- The next frame calls its target without a transfer.
    (hf : .hegota ≤ fork) (mode : next.mode = .default) (zero : next.value = 0) :
    -- Both runs start with the transaction itself.
    let run := fun fs => runFrames fork be env gp pc fs 0 (.start env.tx s)
    let pre := env.tx.frames.take i
    -- The flags locate the checkpoint before the failed frame.
    ∃ saved entry restored : FrameRun,
      run (beforeFrameBatch pre) = .ok saved ∧ run pre = .ok entry ∧
      run (pre ++ [f]) = .ok restored ∧
      -- Reads from inside the batch survive, but both warm sets revert.
      entry.state.ReadsLe restored.state ∧ restored.accesses = saved.accesses ∧
      -- The next frame uses the restored journal.
      let target := env.tx.resolveTarget next
      let budget := next.limits.execution.toNat
      -- A target touched only inside the failed batch costs 3000 again.
      (target ∉ frameWarm fork be saved →
        target ∉ frameWarm fork be restored ∧
        if budget < 3000 then status = .failure ∧ gas = budget else
          3000 ≤ gas ∧ gas ≤ budget) ∧
      -- An earlier touch still counts.
      (target ∈ frameWarm fork be saved →
        if budget < 100 then status = .failure ∧ gas = budget else
          100 ≤ gas ∧ gas ≤ budget) := by
  obtain ⟨entry, restored, before, after, skip | ⟨o, ran, _, _, reads, same⟩⟩ := failed
  · cases skip.1
  rw [ite_eq_left rfl] at same
  obtain ⟨saved, prior, sets⟩ := same
  obtain ⟨start, finish, atNext, _, charge⟩ := later.default_charge hf mode zero active
  dsimp only at atNext after
  rw [List.take_add_one, found] at atNext
  cases Except.ok.inj (after.symm.trans atNext)
  refine ⟨saved, entry, restored, prior, before, after, ?_, sets, ?_⟩
  · have le := (FrameSteps.executeFrame_readsLe ran).trans reads
    exact ⟨le.accountReads, le.storageReads⟩
  have warm : frameWarm fork be restored = frameWarm fork be saved := by
    unfold frameWarm
    rw [show restored.journal.warmAddresses = saved.journal.warmAddresses from
      congrArg Prod.fst sets]
  dsimp only at charge ⊢
  rw [warm] at charge ⊢
  constructor
  · intro cold
    rw [ite_eq_right cold] at charge
    refine ⟨cold, ?_⟩
    split at charge
    · rename_i short
      rwa [ite_eq_left short]
    · rename_i enough
      rw [ite_eq_right enough]
      exact charge.2
  · intro retained
    rw [ite_eq_left retained] at charge
    split at charge
    · rename_i short
      rwa [ite_eq_left short]
    · rename_i enough
      rw [ite_eq_right enough]
      exact charge.2

end EthLib.Execution.Transactions
