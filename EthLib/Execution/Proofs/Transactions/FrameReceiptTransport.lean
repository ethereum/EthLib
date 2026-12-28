module

public import EthLib.Execution.Proofs.Transactions.FrameGasBound

/-!
# Proofs: frame-local receipt transport through EIP-8141 settlement

Any frame-local receipt relation lifts through skips, refunds, and rollback to settlement.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.FrameTransactions
open EthLib.Execution.State EthLib.Execution.Transactions

variable {P : FrameReceipt → Frame → Prop}

/-- Every prefix that can be restored must satisfy the same relation. -/
private def Saved (P : FrameReceipt → Frame → Prop) (fs : List Frame)
    (i : Nat) (l : FrameLoop) : Prop :=
  List.Forall₂ P l.run.receipts (fs.take i) ∧
    ∀ c, l.batch = some c → c.first ≤ i ∧
      List.Forall₂ P c.run.receipts (fs.take c.first)

private theorem restore {fs : List Frame} {i : Nat} {r : FrameRun} {c : FrameCheckpoint}
    (undo : ∀ a f, P a f → P (EthLib.Execution.Transactions.FrameReceipt.unrolled a) f)
    (now : List.Forall₂ P r.receipts (fs.take i))
    (past : List.Forall₂ P c.run.receipts (fs.take c.first)) (le : c.first ≤ i) :
    List.Forall₂ P (r.rollback c).receipts (fs.take i) := by
  have split := List.take_append_drop c.first (fs.take i)
  rw [List.take_take, Nat.min_eq_left le] at split
  rw [← split]
  refine List.rel_append past ?_
  have tail := List.forall₂_drop c.first now
  generalize r.receipts.drop c.first = rs, (fs.take i).drop c.first = gs at tail ⊢
  induction tail with
  | nil => exact .nil
  | cons h _ ih => exact .cons (undo _ _ h) ih

/-- Advancing one loop step preserves the relation on both current and checkpointed prefixes. -/
private theorem advance {fs : List Frame} {i : Nat} {l : FrameLoop} {r : FrameRun}
    -- Rolling back an atomic batch preserves the relation on unrolled receipts.
    (undo : ∀ a f, P a f → P (EthLib.Execution.Transactions.FrameReceipt.unrolled a) f)
    -- The loop invariant holds before this step.
    (saved : Saved P fs i l)
    -- The newly extended run satisfies the relation on the next prefix.
    (next : List.Forall₂ P r.receipts (fs.take (i+1)))
    -- Whether the frame failed and whether the atomic batch ends here.
    (failed ends : Prop) [Decidable failed] [Decidable ends] :
    -- Update the loop state with the new run.
    let u := { l with run := r }
    -- The loop invariant still holds after handling failure and batch close.
    Saved P fs (i+1) (match u.batch with
      | some c =>
        if failed then
          if ends then { u with run := r.rollback c, batch := none }
          else { u with run := r.rollback c, skip := true }
        else if ends then { u with batch := none } else u
      | none => u) := by
  have carry : ∀ c, l.batch = some c → c.first ≤ i+1 ∧
      List.Forall₂ P c.run.receipts (fs.take c.first) :=
    fun c h => ⟨Nat.le_succ_of_le (saved.2 c h).1, (saved.2 c h).2⟩
  dsimp only
  split
  · rename_i c hc
    have back := restore (r := r) undo next (carry c hc).2 (carry c hc).1
    split
    · split
      · exact ⟨back, fun _ h => nomatch h⟩
      · exact ⟨back, carry⟩
    · split
      · exact ⟨next, fun _ h => nomatch h⟩
      · exact ⟨next, carry⟩
  · exact ⟨next, carry⟩

private theorem refill {rs : List FrameReceipt} {fs : List Frame}
    (stable : ∀ a f n, P a f →
      P { a with gasUsed := { a.gasUsed with state := a.gasUsed.state - n } } f)
    (h : List.Forall₂ P rs fs) (m : Std.ExtTreeMap Nat Nat) :
    List.Forall₂ P (EthLib.Execution.Transactions.applyRefunds rs m) fs := by
  rw [List.forall₂_iff_get] at h ⊢
  refine ⟨by simp [EthLib.Execution.Transactions.applyRefunds, h.1], fun i hi hj => ?_⟩
  have atIndex := h.2 i (by simpa [EthLib.Execution.Transactions.applyRefunds] using hi) hj
  simp only [List.get_eq_getElem, EthLib.Execution.Transactions.applyRefunds,
    List.getElem_mapIdx] at atIndex ⊢
  exact stable _ _ _ atIndex

variable {fork : Fork} {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
  {precompiles : Address → Option Address}

/-- Running the remaining frames lifts the relation to the full frame list. -/
private theorem walk {price : Nat}
    -- Skipped frames satisfy the relation.
    (skip : ∀ f, P skippedReceipt f)
    -- Atomic-batch rollback preserves the relation.
    (undo : ∀ a f, P a f → P (EthLib.Execution.Transactions.FrameReceipt.unrolled a) f)
    -- Indexed state-gas refunds preserve the relation.
    (stable : ∀ a f n, P a f →
      P { a with gasUsed := { a.gasUsed with state := a.gasUsed.state - n } } f)
    -- Each executed frame keeps prior receipts and satisfies the relation.
    (step : ∀ i f r o, executeFrame fork blockEnv env price precompiles i f r = .ok o →
      o.run.receipts = r.receipts ∧ P o.receipt f)
    -- The complete list of frames in the transaction.
    (fs : List Frame) :
    -- Any successful suffix run from a valid loop state satisfies the relation on all frames.
    ∀ (xs : List Frame) (i : Nat) (l : FrameLoop) (r : FrameRun),
      runFrames fork blockEnv env price precompiles xs i l = .ok r →
      fs.drop i = xs → Saved P fs i l → List.Forall₂ P r.receipts fs
  | [], i, l, r, h, hd, s => by
    cases h
    rw [← List.take_of_length_le (List.drop_eq_nil_iff.mp hd)]
    exact s.1
  | f :: xs, i, l, r, h, hd, s => by
    have pos : fs[i]? = some f := by rw [← List.head?_drop, hd]; rfl
    have rest : fs.drop (i+1) = xs := by rw [← List.tail_drop, hd]; rfl
    have take : fs.take (i+1) = fs.take i ++ [f] := by rw [List.take_add_one, pos]; rfl
    rw [runFrames] at h
    have opened : Saved P fs i (if f.flags.atomicBatch = true ∧ l.batch.isNone = true then
        { l with batch := some ⟨i, l.run⟩ } else l) := by
      split
      · refine ⟨s.1, fun c hc => ?_⟩
        cases hc
        exact ⟨Nat.le_refl _, s.1⟩
      · exact s
    generalize (if f.flags.atomicBatch = true ∧ l.batch.isNone = true then
        { l with batch := some ⟨i, l.run⟩ } else l) = u at h opened
    by_cases hs : u.skip = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at h
      refine walk skip undo stable step fs xs (i+1) _ r h rest ?_
      have k : List.Forall₂ P (u.run.receipts ++ [skippedReceipt]) (fs.take i ++ [f]) :=
        List.rel_append opened.1 (List.Forall₂.cons (skip f) .nil)
      rw [← take] at k
      split
      · exact ⟨k, fun c hc => ⟨Nat.le_succ_of_le (opened.2 c hc).1, (opened.2 c hc).2⟩⟩
      · exact ⟨k, fun _ hc => nomatch hc⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at h
    extract_lets r0 src run0 ends jp at h
    split at h
    · cases h
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    have ⟨keep, fresh⟩ := step _ _ _ _ (mapError_ok_iff.mp ho)
    extract_lets receipt r1 st1 journal1 r2 rr l1 l2 jp2 at h
    have k : List.Forall₂ P r2.receipts (fs.take (i+1)) := by
      rw [take]
      refine List.rel_append ?_ (.cons fresh .nil)
      rw [show r1.receipts = u.run.receipts from keep]
      exact refill stable opened.1 _
    split at h
    · cases h
    change (if _ then _ else _) = _ at h
    split at h
    · cases h
    exact walk skip undo stable step fs xs (i+1) _ r h rest (advance undo opened k _ _)

/-- Lift a frame-local receipt law to the ordered receipts returned by settlement. -/
theorem processFrameTransaction_receipts_forall₂ {validation : FrameValidation} {fees : FrameFees}
    {baseFee blobBaseFee : Nat} {state : TransactionState} {out : FrameTxOutput}
    -- The frame-local relation between a receipt and its frame.
    (P : FrameReceipt → Frame → Prop)
    -- Skipped frames satisfy the relation.
    (skip : ∀ f, P skippedReceipt f)
    -- Rolling back an atomic batch preserves the relation on unrolled receipts.
    (undo : ∀ a f, P a f → P (EthLib.Execution.Transactions.FrameReceipt.unrolled a) f)
    -- Indexed state-gas refunds preserve the relation.
    (stable : ∀ a f n, P a f →
      P { a with gasUsed := { a.gasUsed with state := a.gasUsed.state - n } } f)
    -- Each executed frame keeps prior receipts and produces a receipt satisfying the relation.
    (step : ∀ i f r o, executeFrame fork blockEnv env fees.gasPrice precompiles i f r = .ok o →
      o.run.receipts = r.receipts ∧ P o.receipt f)
    -- Settlement of the frame transaction succeeds.
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    -- Every settled receipt satisfies the relation for its corresponding frame.
    List.Forall₂ P out.receipts env.tx.frames := by
  unfold processFrameTransaction at h
  obtain ⟨run, hr, h⟩ := bind_ok_iff.mp h
  have law := walk skip undo stable step env.tx.frames _ 0 _ run hr rfl
    ⟨.nil, fun _ hc => nomatch hc⟩
  cases hp : run.st.payer with
  | none => rw [hp] at h; cases h
  | some payer =>
    rw [hp] at h
    dsimp only at h
    obtain ⟨paid, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨tipped, -, h⟩ := bind_ok_iff.mp h
    cases h
    exact law


end EthLib.Execution.Transactions
