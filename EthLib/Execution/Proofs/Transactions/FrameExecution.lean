module

public import EthLib.Execution.Proofs.Transactions.ContractVerifier
public import EthLib.Execution.Proofs.Transactions.FrameReads
public import EthLib.Execution.Proofs.Transactions.FrameSubstitution
import EthLib.Execution.Proofs.Evm.ViewRun
import EthLib.Execution.Proofs.Transactions.FirstFrameView
import EthLib.Execution.Proofs.Transactions.FrameInclusion
import EthLib.Execution.Proofs.Transactions.FramePaid
import EthLib.Execution.Proofs.Transactions.FrameSteps
import EthLib.Execution.Proofs.Transactions.FrameTransientStorage
import EthLib.Execution.Proofs.Transactions.FrameValidity
import EthLib.Execution.Proofs.Transactions.FrameViewMap
import EthLib.Execution.Proofs.Transactions.HasClaim

/-!
# Execution after replacing unsigned proof bytes

For protocol proofs, acceptance of each replacement suffices to replay a completed run.

At any verifier, two completed runs agree except in their records of reads.

For checked runs with standard precompiles and direct code, only precompile reads can differ.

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

-- A proof frame that does not fail changes only its reads and uses its whole execution limit.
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
    -- Each frame of the replacement transaction changes at most the unsigned proof bytes.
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
  have join := ReadMap.join
    (show other.state = run.state.withReadsOf other.state from
      congrArg FrameRun.state (sameRun before))
  have joined : { run with state := (ReadMap.addReads other.state).state run.state } =
      { other with state := (ReadMap.addReads run.state).state other.state } := by
    rw [join]
    exact congrArg (fun x => { x with state := (ReadMap.addReads run.state).state other.state })
      before
  have eq := congrArg (executeFrame fork block env gasPrice precompiles index f) joined
  rw [executeFrame_readMap _, executeFrame_readMap _, left, right, map_ok, map_ok] at eq
  have paired := congrArg outcomeEffects (Except.ok.inj eq)
  exact paired

-- A rollback restores the saved writes but keeps the reads made since the checkpoint.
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
  have h := congrArg (fun z => z.createEther fork address amount) (ReadMap.join before)
  rw [ReadMap.createEther_state, ReadMap.createEther_state, left, right, map_ok, map_ok] at h
  have eq := congrArg (fun z => z.withReadsOf v) (Except.ok.inj h).symm
  exact eq

/-- Replacing proof bytes in two completed runs preserves all effects except recorded reads. -/
theorem processFrameTransaction_effects_of_proofReplacements
    {output replacedOutput : FrameTxOutput}
    -- Each changed proof keeps the encoded claim and the proof length.
    (changes : List.Forall₂ ProofReplacement env.tx.frames frames)
    -- Both transactions use the same validation, prices, state and precompile map.
    {validation : FrameValidation} {fees : FrameFees} {baseFee blobBaseFee : Nat}
    {state : TransactionState} {precompiles : Address → Option Address}
    -- The original transaction completes.
    (original : processFrameTransaction fork block validation env fees baseFee blobBaseFee state
      precompiles = .ok output)
    -- The replacement transaction also completes.
    (replaced : processFrameTransaction fork block validation
      { env with tx := { env.tx with frames } } fees baseFee blobBaseFee state precompiles =
        .ok replacedOutput) :
    -- Only the recorded reads can differ after both fee credits.
    replacedOutput = { output with state := output.state.withReadsOf replacedOutput.state } := by
  unfold processFrameTransaction at original replaced
  obtain ⟨x, hx, original⟩ := bind_ok_iff.mp original
  obtain ⟨y, hy, replaced⟩ := bind_ok_iff.mp replaced
  have paired := runFrames_effects (frames := frames) changes changes
    (l := .start env.tx state) (l' := .start { env.tx with frames } state) rfl hx hy
  -- The receipt at each position is paired with the same limits in both transactions.
  rw [sameRun paired] at replaced
  simp only [unusedGas_eq changes, frameDisbursement_withFrames] at original replaced
  split at original <;> rename_i payerEq <;> try cases original
  rw [payerEq] at replaced
  obtain ⟨paid, hp, original⟩ := bind_ok_iff.mp original
  obtain ⟨paid', hp', replaced⟩ := bind_ok_iff.mp replaced
  have paidEq := credit_effects rfl (mapError_ok_iff.mp hp) (mapError_ok_iff.mp hp')
  obtain ⟨tipped, ht, original⟩ := bind_ok_iff.mp original
  obtain ⟨tipped', ht', replaced⟩ := bind_ok_iff.mp replaced
  have tipEq := credit_effects paidEq (mapError_ok_iff.mp ht) (mapError_ok_iff.mp ht')
  cases original
  cases replaced
  rw [tipEq]
  rfl

/-! ## Reads after checked proof replacements

Add every [permitted precompile][pure] to both records to compare the remaining reads.

[pure]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#pure-context
-/

private def addPure (fork : Fork) : ReadMap where
  accounts t := pureCallees fork ∪ t
  storage t := t
  accounts_insert t a := by
    apply Std.ExtTreeSet.ext_mem
    intro b
    simp only [Std.ExtTreeSet.mem_union_iff, Std.ExtTreeSet.mem_insert, or_left_comm]
  storage_insert _ _ _ := rfl

private def masked (fork : Fork) (x : FrameRun) : FrameRun :=
  { x with state := (addPure fork).state x.state }

-- A proof frame records its contract verifier, whereas a native proof reads no account.
private def verifierRead (fork : Fork) (target : Address) (s : TransactionState) :=
  if isProtocolVerifier fork target then s else s.recordAccountRead target

private theorem masked_claim {t : TransactionState}
    -- The proof runs at its actual position with the standard precompiles.
    (hf : .hegota ≤ fork) (atIndex : env.tx.frames[index]? = some f) (mode : f.mode = .proof)
    -- The state supplies each permitted precompile's code without delegation.
    (available : PrecompileCodeAvailable fork run.state)
    -- Its verifier accepts the claim.
    (ok : proveClaim fork block env gasPrice some index f run = .ok (true, t)) :
    -- Only the read of the verifier can remain after adding the permitted precompiles.
    (addPure fork).state t =
      verifierRead fork (env.tx.resolveTarget f) ((addPure fork).state run.state) := by
  obtain ⟨storage, accounts⟩ := proveClaim_reads_of_success hf atIndex mode available ok
  let target := env.tx.resolveTarget f
  have reads : pureCallees fork ∪ t.accountReads =
      (verifierRead fork target ((addPure fork).state run.state)).accountReads := by
    unfold target
    apply Std.ExtTreeSet.ext_mem
    intro a
    cases ha : pureCallee fork a
    · unfold verifierRead
      split <;> rename_i protocol <;>
        simp [ReadMap.state, addPure, Std.ExtTreeSet.mem_union_iff, mem_pureCallees_iff, ha,
          accounts a ha, protocol, TransactionState.recordAccountRead, or_comm]
      exact or_congr_right eq_comm
    · unfold verifierRead
      split <;>
        simp [ReadMap.state, addPure, Std.ExtTreeSet.mem_union_iff, mem_pureCallees_iff, ha,
          TransactionState.recordAccountRead]
  -- Verification preserves all writes and every other field.
  have rest := (proveClaim_readsMore ok).rest
  conv => lhs; arg 2; rw [rest]
  simp only [ReadMap.state, addPure, TransactionState.withReadsOf, storage, reads]
  unfold verifierRead
  split <;> rfl

-- Proofs consume their whole execution limit and add no state charge, logs or refund.
private def afterProof (x : FrameRun) (limit : Nat) (s : TransactionState) : FrameRun :=
  { x with state := s, st := { x.st with refunds := ∅ }
           receipts := applyRefunds x.receipts x.st.refunds ++
             [{ status := .success, logs := [], gasUsed := { execution := limit, state := 0 } }] }

private theorem proof_step {fs : List Frame} {x : FrameRun}
    -- The fork enforces purity and the index selects this frame.
    (hf : .hegota ≤ fork) (atIndex : env.tx.frames[index]? = some f)
    -- This proof frame cannot open a batch.
    (mode : f.mode = .proof) (single : f.flags.atomicBatch = false)
    -- All permitted precompiles have direct code available.
    (available : PrecompileCodeAvailable fork run.state)
    -- The run from here completes.
    (ok : runFrames fork block env gasPrice some (f :: fs) index
      { run, batch := none, skip := false } = .ok x) :
    -- The next run still supplies those precompiles.
    ∃ next, PrecompileCodeAvailable fork next.state ∧
      -- After adding them to the reads, only the verifier itself can add an account.
      masked fork next = afterProof (masked fork run) f.limits.execution.toNat
        (verifierRead fork (env.tx.resolveTarget f) (masked fork run.clearTransient).state) ∧
      -- The remaining frames run from that state.
      runFrames fork block env gasPrice some fs (index + 1)
        { run := next, batch := none, skip := false } = .ok x := by
  rw [runFrames] at ok
  simp only [single, Bool.false_eq_true, false_and, ite_false, mode, reduceCtorEq,
    executeFrame_of_proof mode] at ok
  obtain ⟨out, exec, tail⟩ := bind_ok_iff.mp ok
  obtain ⟨⟨holds, t⟩, claim, rfl⟩ := map_ok_iff.mp (mapError_ok_iff.mp exec)
  cases holds
  · cases tail
  have keep : PrecompileCodeAvailable fork t := by
    rw [(proveClaim_readsMore claim).rest]
    exact available
  refine ⟨afterProof run f.limits.execution.toNat t, keep, ?_, ?_⟩
  · unfold masked afterProof
    rw [masked_claim (run := run.clearTransient) hf atIndex mode available claim]
  · simpa only [reduceCtorEq, ite_true, and_false, ite_false, Int.add_zero, afterProof] using tail

private theorem runFrames_masked {fs gs : List Frame} {other x y : FrameRun}
    -- The fork enforces the pure context.
    {validation : FrameValidation} (hf : .hegota ≤ fork)
    -- Validation puts all proofs first, outside any atomic batch.
    (valid : validateFrameTransaction fork env.tx = .ok validation)
    -- The transactions differ only in proof bytes.
    (changes : List.Forall₂ ProofReplacement env.tx.frames frames)
    -- Pair the remaining frames in order.
    (remaining : List.Forall₂ ProofReplacement fs gs)
    -- Both runs are at the same position.
    (pos : env.tx.frames.drop index = fs) (pos' : frames.drop index = gs)
    -- The prefix has kept the precompile code.
    (available : PrecompileCodeAvailable fork run.state)
    -- Only reads of permitted precompiles can differ.
    (before : masked fork run = masked fork other)
    -- The original loop completes from this position outside a batch.
    (left : runFrames fork block env gasPrice some fs index
      { run, batch := none, skip := false } = .ok x)
    -- The replacement loop also completes.
    (right : runFrames fork block { env with tx := { env.tx with frames } } gasPrice some gs
      index { run := other, batch := none, skip := false } = .ok y) :
    -- Adding the permitted reads to both final runs makes them equal.
    masked fork x = masked fork y := by
  obtain ⟨leading, rules⟩ := validateFrameTransaction_proofFrames valid
  induction remaining generalizing index run other with
  | nil =>
    cases left
    cases right
    exact before
  | @cons f g fs gs change tail ih =>
    have here : env.tx.frames[index]? = some f := by rw [← List.head?_drop, pos]; rfl
    have there : frames[index]? = some g := by rw [← List.head?_drop, pos']; rfl
    by_cases mode : f.mode = .proof
    · have single : f.flags.atomicBatch = false := by
        rw [(rules f (List.mem_of_getElem? here) mode).2.2.1]
        rfl
      have fields : g.mode = .proof ∧ g.flags = f.flags ∧ g.limits = f.limits ∧
          g.target = f.target := by
        rcases change with rfl | ⟨_, _, rfl, _, _⟩ <;> exact ⟨mode, rfl, rfl, rfl⟩
      -- A proof reads but cannot replace the code needed by the next proof.
      have avail : PrecompileCodeAvailable fork (masked fork other).state := by
        rw [← before]
        exact available
      obtain ⟨a, next, ha, left⟩ := proof_step hf here mode single available left
      obtain ⟨b, -, hb, right⟩ := proof_step
        (env := { env with tx := { env.tx with frames } }) (run := other) hf there fields.1
        ((congrArg FrameFlags.atomicBatch fields.2.1).trans single) avail right
      refine ih (by rw [← List.drop_drop, pos]; rfl) (by rw [← List.drop_drop, pos']; rfl)
        next ?_ left right
      have clear : masked fork run.clearTransient = masked fork other.clearTransient :=
        congrArg FrameRun.clearTransient before
      rw [ha, hb, before, clear, fields.2.2.1]
      simp only [FrameTransaction.resolveTarget, fields.2.2.2]
    -- At the first non-proof, validation rules out any later proof.
    have unchanged : List.Forall₂ (AcceptedReplacement block env) (f :: fs) (g :: gs) := by
      refine forall₂_imp_of_mem (.cons change tail) fun a b mem related => ⟨related, .inl ?_⟩
      refine related.resolve_right fun proof => mode ?_
      rw [← pos] at mem
      obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.mp mem
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp here
      cases j with
      | zero => exact proof.1
      | succ j => exact leading (index + (j + 1)) index (by omega) (by omega) proof.1
    rw [runFrames_of_acceptedReplacements changes unchanged] at right
    -- Both executions of this suffix start alike once the earlier reads are added.
    have joined : (FrameLoop.mk run none false).mapReads (addPure fork) =
        (FrameLoop.mk other none false).mapReads (addPure fork) :=
      congrArg (fun r => FrameLoop.mk r none false) before
    have same := congrArg (runFrames fork block env gasPrice some (f :: fs) index) joined
    rw [runFrames_readMap, runFrames_readMap, left, right, map_ok, map_ok] at same
    exact Except.ok.inj same

private theorem masked_credit {s t u v : TransactionState} {address : Address} {amount : U256}
    (before : (addPure fork).state s = (addPure fork).state t)
    (left : s.createEther fork address amount = .ok u)
    (right : t.createEther fork address amount = .ok v) :
    (addPure fork).state u = (addPure fork).state v := by
  have same := congrArg (fun a => a.createEther fork address amount) before
  rw [ReadMap.createEther_state, ReadMap.createEther_state, left, right, map_ok, map_ok] at same
  exact Except.ok.inj same

/-- Checked replacements preserve storage reads and all account reads outside pure precompiles. -/
theorem processFrameTransaction_reads_of_proofReplacements
    -- The chain, earlier gas use, starting state, transaction and two outputs.
    {chainId : UInt64} {used : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork} {out out' : FrameTxOutput}
    -- The transaction passes the checks for this position.
    (admitted : checkFrameInclusion chainId block used state tx = .ok included)
    -- Each permitted precompile has available code without delegation before the checks.
    (available : PrecompileCodeAvailable fork state)
    -- Each changed proof keeps its claim and length.
    (changes : List.Forall₂ ProofReplacement tx.frames frames)
    -- The original transaction completes with the standard precompiles.
    (original : processFrameTransaction fork block included.validation (included.env tx)
      included.fees (baseFeeOf block) (blobGasPriceOf block) included.state = .ok out)
    -- The replacement completes under the same checks.
    (replaced : processFrameTransaction fork block included.validation
      (included.env { tx with frames }) included.fees (baseFeeOf block) (blobGasPriceOf block)
      included.state = .ok out') :
    -- The two settled states record the same storage reads.
    out.state.storageReads = out'.state.storageReads ∧
      -- A differing account read must be a permitted precompile.
      ∀ a, pureCallee fork a = false →
        (a ∈ out.state.accountReads ↔ a ∈ out'.state.accountReads) := by
  have valid := validateFrameTransaction_of_check (checkFrameInclusion_ok admitted).1
  have start : PrecompileCodeAvailable fork included.state := by
    rw [checkFrameInclusion_state admitted]
    exact available
  obtain ⟨x, hx, -, mid, refund, tip⟩ := processFrameTransaction_eq_ok original
  obtain ⟨y, hy, -, mid', refund', tip'⟩ := processFrameTransaction_eq_ok replaced
  have same := runFrames_masked (env := included.env tx) (frames := frames)
    (run := (FrameLoop.start tx included.state).run)
    (other := (FrameLoop.start { tx with frames } included.state).run)
    included.since valid changes changes (index := 0) rfl rfl start rfl hx hy
  -- The two credits use the same payer and settlement, even when the payer is the coinbase.
  have result := processFrameTransaction_effects_of_proofReplacements
    (env := included.env tx) (frames := frames) changes original replaced
  rw [congrArg FrameTxOutput.payer result, congrArg FrameTxOutput.settlement result] at refund'
  rw [congrArg FrameTxOutput.settlement result] at tip'
  have paid := masked_credit (congrArg FrameRun.state same) refund refund'
  have final := masked_credit paid tip tip'
  have storage := congrArg TransactionState.storageReads final
  refine ⟨storage, fun a ha => ?_⟩
  have mem := congrArg (fun s => a ∈ s.accountReads) final
  simpa only [addPure, ReadMap.state, Std.ExtTreeSet.mem_union_iff, mem_pureCallees_iff,
    ha, Bool.false_eq_true, false_or, eq_iff_iff] using mem

end EthLib.Execution.Transactions
