module

public import EthLib.Execution.Proofs.Transactions.FrameSubstitution
import EthLib.Execution.Proofs.Evm.ViewRun
import EthLib.Execution.Proofs.Transactions.FirstFrameView
import EthLib.Execution.Proofs.Transactions.FrameInclusion
import EthLib.Execution.Proofs.Transactions.FrameValidity
import EthLib.Execution.Proofs.Transactions.FrameViewMap

/-!
# Execution after replacing unsigned proof bytes

Replacing accepted protocol proofs of the same claim and length preserves execution and settlement.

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
  erw [ViewMap.processMessage_eq, bind_map_left]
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
    frameCall_of_proofReplacements changes, ViewMap.prepareFirstFrame_eq]
  repeat' first | rfl | refine if_congr Iff.rfl ?_ ?_
  -- Both entries fail alike or yield the same machine with a changed view.
  simp only [frameOrigin, FrameTransaction.resolveTarget]
  generalize prepareFirstFrame (Meter := FrameGasMeter) _ _ _ _ _ _ = first
  cases first with
  | error => rfl
  | ok first =>
    simp only [Functor.map, Except.map]
    erw [ViewMap.processMessage_eq, bind_map_left]
    rfl

end Unchanged

/-- Each frame sees the same approvals, payer, state, receipts, refund and warm accesses. -/
theorem executeFrame_of_acceptedReplacement
    (changes : List.Forall₂ ProofReplacement env.tx.frames frames)
    (change : AcceptedReplacement block env f g) :
    executeFrame fork block { env with tx := { env.tx with frames } }
        gasPrice precompiles index g run =
      executeFrame fork block env gasPrice precompiles index f run := by
  by_cases same : f = g
  · subst g
    exact executeFrame_same changes
  · exact change.executeFrame_of_ne same frames

/-- A common checkpoint and journal give equal runs, including rollback and skipped frames. -/
theorem runFrames_of_acceptedReplacements {fs gs : List Frame}
    -- Every frame sees the full transaction, even when the loop has reached a suffix.
    (changes : List.Forall₂ ProofReplacement env.tx.frames frames)
    -- Each remaining pair is unchanged or has two accepted protocol proofs.
    (remaining : List.Forall₂ (AcceptedReplacement block env) fs gs)
    -- The runs start at the same index with the same open batch, if any.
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

/-- The burn, the tip and the payer refund depend on the fees and blobs outside the frames. -/
theorem frameDisbursement_withFrames (tx : FrameTransaction) (frames : List Frame)
    (maxCost gasUsed baseFee blobBaseFee : Nat) :
    frameDisbursement { tx with frames } maxCost gasUsed baseFee blobBaseFee =
      frameDisbursement tx maxCost gasUsed baseFee blobBaseFee := rfl

/-- Replacing accepted protocol proofs preserves the entire result, including both fee credits. -/
theorem processFrameTransaction_of_acceptedReplacements
    -- Both checks accept at every position where the proof changes.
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
  -- Only unused gas still pairs each receipt with its original budgets.
  simp only [processFrameTransaction, runFrames_of_acceptedReplacements shape changes,
    unusedGas_eq shape, frameDisbursement_withFrames]
  rfl

/-- An included transaction keeps its canonical signing hash and all resolved claims. -/
theorem signatureHash_and_claims_of_proofReplacements
    -- Inclusion supplies the signature hash used in both environments.
    {chainId : UInt64} {used : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork}
    -- The original transaction passed the checks for this block.
    (admitted : checkFrameInclusion chainId block used state tx = .ok included)
    -- Replacements preserve the raw claim prefix at each position.
    (changes : List.Forall₂ ProofReplacement tx.frames frames) :
    -- The replacement has the same 40-byte hash that inclusion computed.
    frameSignatureHash40 { tx with frames } = .ok included.validation.signatureHash40 ∧
    -- Its canonical hash is the same 32-byte prefix.
    frameSignatureHash { tx with frames } = .ok included.validation.signatureHash ∧
    -- Resolution substitutes the same hash bytes for each zero message of length 32 or 40.
    List.Forall₂ (fun f g => (included.env { tx with frames }).resolvedClaim g.data =
      (included.env tx).resolvedClaim f.data) tx.frames frames := by
  have other := (checkFrameInclusion_of_proofReplacements chainId block used state changes).trans
    admitted
  have valid := validateFrameTransaction_of_check (checkFrameInclusion_ok other).1
  exact ⟨(validateFrameTransaction_ok valid).2.2.2.2.2.2.2.2.1,
    frameSignatureHash_of_validate valid, changes.imp fun _ _ h => h.resolvedClaim _⟩

/-- Replacing accepted protocol proofs preserves inclusion, the full output and the fee split. -/
theorem processFrameTransaction_ok_of_acceptedReplacements
    -- The block, initial state and gas already used are fixed.
    {chainId : UInt64} {used : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork} {out : FrameTxOutput}
    -- Frame transactions require Hegotá or later, as witnessed by the inclusion result.
    (admitted : checkFrameInclusion chainId block used state tx = .ok included)
    -- At each changed position both proofs must pass after paying for warm access.
    (changes : List.Forall₂ (AcceptedReplacement block (included.env tx)) tx.frames frames)
    -- Only the original execution is assumed to complete.
    (completed : processFrameTransaction fork block included.validation (included.env tx)
      included.fees (baseFeeOf block) (blobGasPriceOf block) included.state precompiles = .ok out) :
    -- The replacement passes the same checks with the same validation, fees and starting state.
    checkFrameInclusion chainId block used state { tx with frames } = .ok included ∧
    -- It returns the same state, payer, receipts, settlement and ordered logs.
    processFrameTransaction fork block included.validation (included.env { tx with frames })
      included.fees (baseFeeOf block) (blobGasPriceOf block) included.state precompiles = .ok out ∧
    -- The same amount burns and the payer and coinbase receive the same credits.
    frameDisbursement { tx with frames } included.fees.maxCost out.settlement.gasUsed
        (baseFeeOf block) (blobGasPriceOf block) =
      frameDisbursement tx included.fees.maxCost out.settlement.gasUsed
        (baseFeeOf block) (blobGasPriceOf block) := by
  have shape : List.Forall₂ ProofReplacement tx.frames frames := changes.imp fun _ _ h => h.1
  exact ⟨(checkFrameInclusion_of_proofReplacements chainId block used state shape).trans admitted,
    (processFrameTransaction_of_acceptedReplacements changes _ _ _ _ _ _).trans completed,
    frameDisbursement_withFrames _ _ _ _ _ _⟩

end EthLib.Execution.Transactions
