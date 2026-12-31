module

public import EthLib.Execution.Proofs.Transactions.FrameSubstitution
import EthLib.Execution.Proofs.Evm.ViewRun
import EthLib.Execution.Proofs.Transactions.FirstFrameView
import EthLib.Execution.Proofs.Transactions.FrameInclusion
import EthLib.Execution.Proofs.Transactions.FrameReads
import EthLib.Execution.Proofs.Transactions.FrameSteps
import EthLib.Execution.Proofs.Transactions.FrameValidity
import EthLib.Execution.Proofs.Transactions.FrameViewMap
import EthLib.Execution.Proofs.Transactions.HasClaim

/-!
# Execution after replacing unsigned proof bytes

For protocol proofs, acceptance of each replacement suffices to replay a completed run.

For contract proofs, compare two completed runs and allow different records of reads.

Source: [EIP-8141, Unsigned proof bytes][proofs].

[proofs]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#unsigned-proof-bytes
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.FrameTransactions EthLib.Execution.State

variable {fork : Fork} {block : BlockEnvironment fork} {env : FrameTxEnv}
  {frames : List Frame} {gasPrice index : Nat} {precompiles : Address → Option Address}
  {f g : Frame} {run : FrameRun}

section Unchanged

variable (changes : List.Forall₂ ProofReplacement env.tx.frames frames)

include changes

-- A contract verifier still receives its original calldata.
private theorem proofMessage_of_proofReplacements (code : ByteArray) :
    proofMessage fork block { env with tx := { env.tx with frames } }
        gasPrice precompiles index f run code =
      (proofViewMap changes).message
        (proofMessage fork block env gasPrice precompiles index f run code) := by
  simp only [proofMessage, ViewMap.message, Option.map_some,
    proofViewMap_apply changes env rfl]
  rfl

private theorem verifierCall_eq
    -- Both contract calls start with the same state, code and substate.
    (state : TransactionState) (code : ByteArray) (sub : Substate) :
    -- Each call returns the same success bit and records the same reads.
    (do
      let ⟨e, _⟩ ← processMessage (Meter := FrameGasMeter) fork
        (proofMessage fork block { env with tx := { env.tx with frames } }
          gasPrice precompiles index f run code) state sub
      return (e.error.isNone, state.withReadsOf e.state)) =
    (do
      let ⟨e, _⟩ ← processMessage (Meter := FrameGasMeter) fork
        (proofMessage fork block env gasPrice precompiles index f run code) state sub
      return (e.error.isNone, state.withReadsOf e.state)) := by
  let result := fun m : Message fork => do
    let ⟨e, _⟩ ← processMessage (Meter := FrameGasMeter) fork m state sub
    return (e.error.isNone, state.withReadsOf e.state)
  change result _ = result _
  rw [proofMessage_of_proofReplacements changes]
  unfold result
  erw [ViewMap.processMessage_message, bind_map_left]
  rfl

/-- An unchanged proof frame has the same result, even when its verifier is a contract. -/
theorem proveClaim_of_proofReplacements :
    proveClaim fork block { env with tx := { env.tx with frames } }
        gasPrice precompiles index f run =
      proveClaim fork block env gasPrice precompiles index f run := by
  -- The final machine has a different view, but the verifier returns only success and reads.
  simp only [proveClaim, verifierCall_eq changes]
  rfl

private theorem frameCall_of_proofReplacements :
    frameCall fork block { env with tx := { env.tx with frames } }
        gasPrice precompiles index f run =
      let call := frameCall fork block env gasPrice precompiles index f run
      ((proofViewMap changes).message call.1, call.2) := by
  simp only [frameCall, ViewMap.message, Option.map_some, proofViewMap_apply changes env rfl]
  rfl

private theorem executeFrame_same :
    executeFrame fork block { env with tx := { env.tx with frames } }
        gasPrice precompiles index f run =
      executeFrame fork block env gasPrice precompiles index f run := by
  -- First compare the native operations and the charges at entry to an EVM call.
  simp only [executeFrame, proveClaim_of_proofReplacements changes,
    verifyKeyCheck_of_proofReplacements changes, verifyApproval_of_proofReplacements changes,
    executeVouch_of_proofReplacements changes, keyedSetDelegateCheck_of_proofReplacements changes,
    executeSetKey_of_proofReplacements changes, setDelegateOperation_of_proofReplacements changes,
    frameCall_of_proofReplacements changes, ViewMap.prepareFirstFrame_message]
  repeat' first | rfl | refine if_congr Iff.rfl ?_ ?_
  -- Both entries fail alike or yield the same machine with a changed view.
  simp only [frameOrigin, FrameTransaction.resolveTarget]
  generalize prepareFirstFrame (Meter := FrameGasMeter) _ _ _ _ _ _ = first
  cases first with
  | error => rfl
  | ok first =>
    simp only [Functor.map, Except.map]
    erw [ViewMap.processMessage_message, bind_map_left]
    rfl

end Unchanged

/-- A frame and its accepted replacement give the same approvals, payer, state, receipt, refund. -/
theorem executeFrame_of_acceptedReplacement
    (changes : List.Forall₂ ProofReplacement env.tx.frames frames)
    (change : AcceptedReplacement block env f g) :
    executeFrame fork block { env with tx := { env.tx with frames } }
        gasPrice precompiles index g run =
      executeFrame fork block env gasPrice precompiles index f run := by
  by_cases same : f = g
  · subst g
    exact executeFrame_same changes
  · obtain ⟨first, second⟩ := change.2.resolve_left same
    exact executeFrame_of_acceptsProtocolProof change.1 first second frames

/-- From the same index and loop state, the remaining frames run alike, rollback and skips too.

The remaining frames may be any suffix of the transaction, which every frame still sees whole. -/
theorem runFrames_of_acceptedReplacements {fs gs : List Frame}
    -- Every frame sees the full transaction, even when the loop has reached a suffix.
    (changes : List.Forall₂ ProofReplacement env.tx.frames frames)
    -- Each remaining pair is unchanged or has two accepted protocol proofs.
    (remaining : List.Forall₂ (AcceptedReplacement block env) fs gs)
    -- The runs start at the same index from the same loop state, batch and skip flag included.
    (index : Nat) (loop : FrameLoop) :
    -- Both runs return the same state, approvals, receipts and journal or the same error.
    runFrames fork block { env with tx := { env.tx with frames } }
        gasPrice precompiles gs index loop =
      runFrames fork block env gasPrice precompiles fs index loop := by
  induction remaining generalizing index loop with
  | nil => rfl
  | @cons f g fs gs change _ ih =>
    have fields : g.mode = f.mode ∧ g.flags = f.flags := by
      rcases change.1 with rfl | ⟨_, _, rfl, _, _⟩ <;> exact ⟨rfl, rfl⟩
    -- The same flags open or close a batch and determine whether to keep skipping.
    --
    -- Both calls clear transient storage and apply the same refunds before the next step.
    simp only [runFrames, fields.1, fields.2,
      executeFrame_of_acceptedReplacement changes change, ih]

private theorem unusedGas_eq {fs gs : List Frame}
    -- Pair the same receipts with the frames before and after replacement.
    (changes : List.Forall₂ ProofReplacement fs gs) (rs : List FrameReceipt) :
    -- Each pair leaves the same total unused in the two gas pools.
    ((gs.zip rs).map fun (f, r) =>
      (f.limits.execution.toNat - r.gasUsed.execution) +
        (f.limits.state.toNat - r.gasUsed.state)) =
    ((fs.zip rs).map fun (f, r) =>
      (f.limits.execution.toNat - r.gasUsed.execution) +
        (f.limits.state.toNat - r.gasUsed.state)) := by
  induction changes generalizing rs with
  | nil => rfl
  | cons change _ ih =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      simp only [List.zip_cons_cons, List.map_cons, ih]
      rcases change with rfl | ⟨_, _, rfl, _, _⟩ <;> rfl

-- The burn, the tip and the payer refund depend on the fees and blobs outside the frames.
private theorem frameDisbursement_withFrames (tx : FrameTransaction) (frames : List Frame)
    (maxCost gasUsed baseFee blobBaseFee : Nat) :
    frameDisbursement { tx with frames } maxCost gasUsed baseFee blobBaseFee =
      frameDisbursement tx maxCost gasUsed baseFee blobBaseFee := rfl

/-- Replacing accepted protocol proofs preserves the entire result, including both fee credits. -/
theorem processFrameTransaction_of_acceptedReplacements
    -- At each position the frame stays, or its protocol verifier accepts the old and new proof.
    (changes : List.Forall₂ (AcceptedReplacement block env) env.tx.frames frames)
    -- Both transactions use the same validation, prices, state and precompile map.
    (validation : FrameValidation) (fees : FrameFees) (baseFee blobBaseFee : Nat)
    (state : TransactionState) (precompiles : Address → Option Address) :
    -- The outputs agree after the payer refund and the coinbase credit.
    processFrameTransaction fork block validation { env with tx := { env.tx with frames } }
        fees baseFee blobBaseFee state precompiles =
      processFrameTransaction fork block validation env fees baseFee blobBaseFee state
        precompiles := by
  have shape : List.Forall₂ ProofReplacement env.tx.frames frames :=
    changes.imp fun _ _ h => h.1
  -- Settlement reads the frames again only to pair each receipt with its frame's gas limits.
  simp only [processFrameTransaction, runFrames_of_acceptedReplacements shape changes,
    unusedGas_eq shape, frameDisbursement_withFrames]
  rfl

/-- New proofs that their protocol verifiers accept keep inclusion and the full output.

The original transaction must run to an output, so each of its own proofs passed. -/
theorem processFrameTransaction_ok_of_acceptedReplacements
    -- The chain, the gas already used, the initial state, the transaction and its inclusion.
    {chainId : UInt64} {used : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork} {out : FrameTxOutput}
    -- The original transaction passes the inclusion checks in this block.
    (admitted : checkFrameInclusion chainId block used state tx = .ok included)
    -- At each position the frame stays, or a protocol verifier accepts its new proof.
    --
    -- The check reads only the target, sender and signature hash, which the replacement keeps.
    (changes : List.Forall₂ (fun f g => ProofReplacement f g ∧
      (f = g ∨ AcceptsProtocolProof block (included.env tx) g)) tx.frames frames)
    -- The original transaction runs to an output.
    (completed : processFrameTransaction fork block included.validation (included.env tx)
      included.fees (baseFeeOf block) (blobGasPriceOf block) included.state precompiles = .ok out) :
    -- The replacement passes the same checks with the same validation, fees and starting state.
    checkFrameInclusion chainId block used state { tx with frames } = .ok included ∧
    -- It returns the same state, payer, receipts, settlement and ordered logs.
    processFrameTransaction fork block included.validation (included.env { tx with frames })
      included.fees (baseFeeOf block) (blobGasPriceOf block) included.state precompiles =
        .ok out := by
  have shape : List.Forall₂ ProofReplacement tx.frames frames := changes.imp fun _ _ h => h.1
  have valid := validateFrameTransaction_of_check (checkFrameInclusion_ok admitted).1
  -- A changed frame shares the mode and target of its new copy, so its own proof passed.
  have accepted : List.Forall₂ (AcceptedReplacement block (included.env tx)) tx.frames frames :=
    forall₂_imp_of_mem changes fun f g mem ⟨change, kept⟩ => by
      refine ⟨change, kept.imp_right fun second => ⟨?_, second⟩⟩
      rcases change with rfl | ⟨-, _, rfl, -, -⟩
      · exact second
      · have holds := processFrameTransaction_proveProtocolInput valid completed mem second.1
          second.2.1
        exact ⟨second.1, second.2.1, holds.1, holds.2⟩
  exact ⟨(checkFrameInclusion_of_proofReplacements chainId block used state shape).trans admitted,
    (processFrameTransaction_of_acceptedReplacements accepted _ _ _ _ _ _).trans completed⟩

/-! ## Replacements at any verifier

Compare the runs after removing the recorded reads, including those in a batch checkpoint.
-/

private def effects (s : TransactionState) : TransactionState :=
  { s with accountReads := ∅, storageReads := ∅ }

private def runEffects (x : FrameRun) : FrameRun :=
  { x with state := effects x.state }

private def outcomeEffects (x : FrameOutcome) : FrameOutcome :=
  { x with run := runEffects x.run }

private def loopEffects (x : FrameLoop) : FrameLoop :=
  { x with run := runEffects x.run
           batch := x.batch.map fun p => { p with run := runEffects p.run } }

private theorem sameRun {x y : FrameRun} (h : runEffects x = runEffects y) :
    y = { x with state := x.state.withReadsOf y.state } := by
  exact congrArg (fun a => { a with state := a.state.withReadsOf y.state }) h.symm

-- A proof frame in a successful run kept only its reads and paid the whole execution limit.
private theorem proof_effects {o : FrameOutcome} (mode : f.mode = .proof)
    (h : executeFrame fork block env gasPrice precompiles index f run = .ok o)
    (ok : o.receipt.status ≠ .failure) :
    outcomeEffects o =
      { receipt := { status := .success, logs := []
                     gasUsed := { execution := f.limits.execution.toNat, state := 0 } }
        refund := 0, run := runEffects run } := by
  rw [executeFrame_of_proof mode] at h
  obtain ⟨⟨holds, state⟩, claim, rfl⟩ := map_ok_iff.mp h
  cases holds
  · exact False.elim (ok rfl)
  rw [(proveClaim_readsMore claim).rest]
  rfl

private theorem executeFrame_effects {other : FrameRun} {a b : FrameOutcome}
    -- The transaction views come from the original and replacement frames.
    (changes : List.Forall₂ ProofReplacement env.tx.frames frames)
    -- The frames at the current position agree except for unsigned proof bytes.
    (change : ProofReplacement f g)
    -- All earlier effects agree except for recorded reads.
    (before : runEffects run = runEffects other)
    -- The original frame returns an outcome.
    (left : executeFrame fork block env gasPrice precompiles index f run = .ok a)
    -- The replacement frame also returns an outcome.
    (right : executeFrame fork block { env with tx := { env.tx with frames } }
      gasPrice precompiles index g other = .ok b)
    -- The original frame did not fail a claim.
    (ok : ¬ (f.mode = .proof ∧ a.receipt.status = .failure))
    -- The replacement frame did not fail a claim either.
    (ok' : ¬ (g.mode = .proof ∧ b.receipt.status = .failure)) :
    -- Only the recorded reads can differ in the two outcomes.
    outcomeEffects a = outcomeEffects b := by
  by_cases mode : f.mode = .proof
  · have fields : g.mode = .proof ∧ g.limits = f.limits := by
      rcases change with rfl | ⟨_, _, rfl, _, _⟩ <;> exact ⟨mode, rfl⟩
    rw [proof_effects mode left (fun h => ok ⟨mode, h⟩),
      proof_effects fields.1 right (fun h => ok' ⟨fields.1, h⟩), fields.2, before]
  -- An ordinary frame is unchanged, but sees the replacement view and different earlier reads.
  have same : f = g := change.resolve_right fun h => mode h.1
  subst g
  rw [executeFrame_same changes] at right
  -- Add each run's reads to the other and compare both results with that one execution.
  obtain ⟨r, q, join⟩ := ReadMap.join
    (show other.state = run.state.withReadsOf other.state from
      congrArg FrameRun.state (sameRun before))
  have joined : { run with state := r.state run.state } =
      { other with state := q.state other.state } := by
    rw [join]
    exact congrArg (fun x => { x with state := q.state other.state }) before
  have eq := congrArg (executeFrame fork block env gasPrice precompiles index f) joined
  rw [executeFrame_readMap r mode, executeFrame_readMap q mode, left, right, map_ok, map_ok] at eq
  have paired := congrArg outcomeEffects (Except.ok.inj eq)
  exact paired

-- A rollback reads the saved writes and receipts, but keeps the reads made since the checkpoint.
private theorem loopEffects_after (l : FrameLoop) (x : FrameRun)
    -- The receipt determines failure and the frame flags determine the end of the batch.
    (failed ends : Prop) [Decidable failed] [Decidable ends] :
    -- Install the new run before handling the batch.
    let updated := { l with run := x }
    let finish := fun (a : FrameLoop) =>
      match a.batch with
      | some p =>
        if failed then
          if ends then { a with run := a.run.rollback p, batch := none }
          else { a with run := a.run.rollback p, skip := true }
        else if ends then { a with batch := none } else a
      | none => a
    -- Discarding the reads commutes with closing or rolling back the batch.
    loopEffects (finish updated) = finish { loopEffects l with run := runEffects x } := by
  simp only [loopEffects]
  cases l.batch <;> simp only [Option.map]
  split
  · split <;> rfl
  · split <;> rfl

private theorem runFrames_effects {fs gs : List Frame}
    -- Only proof bytes may change anywhere in the transaction.
    (changes : List.Forall₂ ProofReplacement env.tx.frames frames)
    -- The remaining frames also satisfy the replacement condition in pairs.
    (remaining : List.Forall₂ ProofReplacement fs gs)
    -- The live runs and any saved checkpoints agree except for reads.
    {l l' : FrameLoop} {x y : FrameRun} (before : loopEffects l = loopEffects l')
    -- The original transaction completes the loop.
    (left : runFrames fork block env gasPrice precompiles fs index l = .ok x)
    -- The replacement transaction also completes the loop.
    (right : runFrames fork block { env with tx := { env.tx with frames } }
      gasPrice precompiles gs index l' = .ok y) :
    -- Both loops return the same effects.
    runEffects x = runEffects y := by
  induction remaining generalizing index l l' with
  | nil =>
    cases left
    cases right
    exact congrArg FrameLoop.run before
  | @cons f g fs gs change _ ih =>
    have fields : g.mode = f.mode ∧ g.flags = f.flags := by
      rcases change with rfl | ⟨_, _, rfl, _, _⟩ <;> exact ⟨rfl, rfl⟩
    rw [runFrames] at left right
    rw [fields.1, fields.2] at right
    -- Open the same batch and save matching checkpoints.
    have opening (a : FrameLoop) :
        loopEffects (if f.flags.atomicBatch = true ∧ a.batch.isNone = true then
          { a with batch := some ⟨index, a.run⟩ } else a) =
        (if f.flags.atomicBatch = true ∧ (loopEffects a).batch.isNone = true then
          { loopEffects a with batch := some ⟨index, (loopEffects a).run⟩ }
        else loopEffects a) := by
      simp only [loopEffects, Option.isNone_map]
      split <;> rfl
    have paired := (opening l).trans (by rw [before, ← opening l'])
    generalize (if f.flags.atomicBatch = true ∧ l.batch.isNone = true then
      { l with batch := some ⟨index, l.run⟩ } else l) = a at paired left
    generalize (if f.flags.atomicBatch = true ∧ l'.batch.isNone = true then
      { l' with batch := some ⟨index, l'.run⟩ } else l') = b at paired right
    have skip := congrArg FrameLoop.skip paired
    change a.skip = b.skip at skip
    -- Skipped frames append one empty receipt and may close the failed batch.
    by_cases hskip : a.skip = true
    · rw [ite_eq_left hskip] at left
      rw [ite_eq_left (skip.symm.trans hskip)] at right
      refine ih ?_ left right
      split
      · exact congrArg (fun l => { l with run := { l.run with
          receipts := l.run.receipts ++ [skippedReceipt] } }) paired
      · exact congrArg (fun l => { l with run := { l.run with
          receipts := l.run.receipts ++ [skippedReceipt] }, batch := none, skip := false }) paired
    rw [ite_eq_right hskip] at left
    rw [ite_eq_right (show b.skip ≠ true from fun h => hskip (skip.trans h))] at right
    extract_lets r0 src run0 ends jp at left
    extract_lets r1 src' run1 tx' ends' jp' at right
    -- Both frames ran, and a failed claim would have invalidated its transaction.
    split at left
    · cases left
    split at right
    · cases right
    obtain ⟨o, ho, left⟩ := bind_ok_iff.mp left
    obtain ⟨p, hp, right⟩ := bind_ok_iff.mp right
    extract_lets receipt x1 st1 journal1 x2 l1 l2 jp2 jp3 at left
    extract_lets receipt' y1 st2 journal2 y2 l1' l2' jp2' jp3' at right
    split at left
    · cases left
    rename_i ok
    split at right
    · cases right
    rename_i ok'
    have step := executeFrame_effects changes change
      (run := { a.run with state := { a.run.state with transientStorage := ∅ } })
      (other := { b.run with state := { b.run.state with transientStorage := ∅ } })
      (by
        have eq := congrArg (fun l => { l.run with
          state := { l.run.state with transientStorage := ∅ } }) paired
        exact eq)
      (mapError_ok_iff.mp ho) (mapError_ok_iff.mp hp) ok (by rw [fields.1]; exact ok')
    change (if _ then _ else _) = _ at left right
    split at left
    · cases left
    split at right
    · cases right
    refine ih ?_ left right
    -- Refills, refunds, the batch end and rollback all depend only on these effects.
    refine (loopEffects_after a x2 (receipt.status = .failure) ends).trans
      (Eq.trans ?_ (loopEffects_after b y2 (receipt'.status = .failure) ends').symm)
    have result : p = { o with run := { o.run with
        state := o.run.state.withReadsOf p.run.state } } := by
      exact congrArg (fun z => { z with run := { z.run with
        state := z.run.state.withReadsOf p.run.state } }) step.symm
    have batch : a.batch.isSome = b.batch.isSome := by
      simpa only [loopEffects, Option.isSome_map] using
        congrArg (fun l => l.batch.isSome) paired
    dsimp only [x2, y2, st1, st2, journal1, journal2, x1, y1, receipt, receipt', ends, ends']
    rw [paired, batch]
    have receiptEq := congrArg FrameOutcome.receipt step.symm
    change p.receipt = o.receipt at receiptEq
    simp only [receiptEq]
    rw [result]
    rfl

-- Each fee credit reads and updates the same balance, even with different earlier reads.
private theorem credit_effects {s t u v : TransactionState} {address : Address} {amount : U256}
    (before : t = s.withReadsOf t)
    (left : s.createEther fork address amount = .ok u)
    (right : t.createEther fork address amount = .ok v) :
    v = u.withReadsOf v := by
  obtain ⟨r, q, join⟩ := ReadMap.join before
  have h := congrArg (fun z => z.createEther fork address amount) join
  rw [ReadMap.createEther, ReadMap.createEther, left, right, map_ok, map_ok] at h
  have eq := congrArg (fun z => z.withReadsOf v) (Except.ok.inj h).symm
  exact eq

/-- Replacing proof bytes in two completed runs preserves all effects except recorded reads. -/
theorem processFrameTransaction_effects_of_proofReplacements
    {chainId : UInt64} {used : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork} {out other : FrameTxOutput}
    -- One inclusion check fixes the gas limits, prices and initial state of both executions.
    (admitted : checkFrameInclusion chainId block used state tx = .ok included)
    -- Each changed proof keeps the encoded claim and the proof length.
    (changes : List.Forall₂ ProofReplacement tx.frames frames)
    -- The original transaction completes with the standard precompiles.
    (left : processFrameTransaction fork block included.validation (included.env tx)
      included.fees (baseFeeOf block) (blobGasPriceOf block) included.state some = .ok out)
    -- The replacement completes from the same state with the same precompiles.
    (right : processFrameTransaction fork block included.validation
      (included.env { tx with frames })
      included.fees (baseFeeOf block) (blobGasPriceOf block) included.state some = .ok other) :
    -- The replacement passes the same inclusion checks.
    checkFrameInclusion chainId block used state { tx with frames } = .ok included ∧
    -- Only the recorded reads can differ after both fee credits.
    other = { out with state := out.state.withReadsOf other.state } := by
  refine ⟨(checkFrameInclusion_of_proofReplacements chainId block used state changes).trans
    admitted, ?_⟩
  unfold processFrameTransaction at left right
  obtain ⟨x, hx, left⟩ := bind_ok_iff.mp left
  obtain ⟨y, hy, right⟩ := bind_ok_iff.mp right
  have paired := runFrames_effects (env := included.env tx) (frames := frames)
    changes changes (l := .start tx included.state) (l' := .start { tx with frames } included.state)
    rfl hx hy
  -- The receipt at each position is paired with the same limits in both transactions.
  rw [sameRun paired] at right
  simp only [FrameIncluded.env, unusedGas_eq changes, frameDisbursement_withFrames] at left right
  split at left <;> rename_i payerEq <;> try cases left
  rw [payerEq] at right
  obtain ⟨paid, hp, left⟩ := bind_ok_iff.mp left
  obtain ⟨paid', hp', right⟩ := bind_ok_iff.mp right
  have paidEq := credit_effects rfl (mapError_ok_iff.mp hp) (mapError_ok_iff.mp hp')
  obtain ⟨tipped, ht, left⟩ := bind_ok_iff.mp left
  obtain ⟨tipped', ht', right⟩ := bind_ok_iff.mp right
  have tipEq := credit_effects paidEq (mapError_ok_iff.mp ht) (mapError_ok_iff.mp ht')
  cases left
  cases right
  rw [tipEq]
  rfl

end EthLib.Execution.Transactions
