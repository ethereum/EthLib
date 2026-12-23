module

public import EthLib.Execution.Proofs.Transactions.FrameWitness
public import EthLib.Execution.Proofs.Transactions.ProofFrame
import EthLib.Execution.Proofs.Transactions.FrameInclusion
import EthLib.Execution.Proofs.Transactions.FrameReservation
import EthLib.Execution.Proofs.Transactions.FrameValidity

/-!
# Proofs: acceptance and rejection of replacement proofs

An accepted [protocol proof][protocol] costs the full frame limit and leaves the state unchanged.

A protocol verifier that rejects its proof [invalidates the transaction][behavior] at that index.

[protocol]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#protocol-verifiers
[behavior]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.FrameTransactions EthLib.Execution.State

/-- A proof frame whose target is a protocol verifier at this fork, and whose proof it accepts.

The frame limit covers the warm access charge.

The verifier accepts the resolved claim and the proof with the gas left after that charge. -/
def AcceptsProtocolProof {fork : Fork} (block : BlockEnvironment fork) (env : FrameTxEnv)
    (f : Frame) : Prop :=
  f.mode = .proof ∧ isProtocolVerifier fork (env.tx.resolveTarget f) = true ∧
    accountAccessCost fork .warm ≤ f.limits.execution.toNat ∧
    proveProtocolInput block.verifiers (env.tx.resolveTarget f) (verifierInput env f)
      (f.limits.execution.toNat - accountAccessCost fork .warm) = true

/-- A frame stays the same, or a protocol verifier accepts its old and new proof of one claim.

The raw claim and the proof length stay fixed.

A changed proof at a contract verifier is left out: the precompile reads it records can differ.
-/
def AcceptedReplacement {fork : Fork} (block : BlockEnvironment fork) (env : FrameTxEnv)
    (f g : Frame) : Prop :=
  ProofReplacement f g ∧
    (f = g ∨ AcceptsProtocolProof block env f ∧ AcceptsProtocolProof block env g)

variable {fork : Fork} {block : BlockEnvironment fork} {env : FrameTxEnv} {f g : Frame}
  {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat} {run : FrameRun}

/-- An accepted protocol proof leaves the state unchanged, including its record of reads. -/
theorem AcceptsProtocolProof.proveClaim (accepts : AcceptsProtocolProof block env f) :
    proveClaim fork block env gasPrice precompiles index f run = .ok (true, run.state) := by
  obtain ⟨_, protocol, paid, accepted⟩ := accepts
  rw [proveClaim_of_isProtocolVerifier protocol, decide_eq_true paid, accepted]
  rfl

/-- A successful protocol proof costs the full execution limit, with no state gas or refund. -/
theorem AcceptsProtocolProof.executeFrame (accepts : AcceptsProtocolProof block env f) :
    executeFrame fork block env gasPrice precompiles index f run =
      .ok { receipt := { status := .success, gasUsed := {
              execution := f.limits.execution.toNat, state := 0 }, logs := [] },
            refund := 0, run } := by
  rw [executeFrame_of_proof accepts.1, accepts.proveClaim]
  rfl

/-- Two accepted proofs of the same claim and length at one position give the same outcome. -/
theorem executeFrame_of_acceptsProtocolProof (change : ProofReplacement f g)
    (first : AcceptsProtocolProof block env f) (second : AcceptsProtocolProof block env g)
    (frames : List Frame) :
    executeFrame fork block { env with tx := { env.tx with frames } }
        gasPrice precompiles index g run =
      executeFrame fork block env gasPrice precompiles index f run := by
  -- The second check reads only the sender and signature hash from the environment.
  have other : AcceptsProtocolProof block { env with tx := { env.tx with frames } } g := second
  rw [first.executeFrame, other.executeFrame]
  rcases change with rfl | ⟨_, _, rfl, _, _⟩ <;> rfl

/-- A protocol proof that fails its access charge or verification invalidates the run. -/
theorem runFrames_of_rejectedProtocolProof {rest : List Frame} {loop : FrameLoop}
    (reached : loop.skip = false) (mode : f.mode = .proof)
    (protocol : isProtocolVerifier fork (env.tx.resolveTarget f) = true)
    (rejected : ¬ AcceptsProtocolProof block env f) :
    runFrames fork block env gasPrice precompiles (f :: rest) index loop =
      .error (.invalid (.claimFailed index)) := by
  have fails : (decide (accountAccessCost fork .warm ≤ f.limits.execution.toNat) &&
      proveProtocolInput block.verifiers (env.tx.resolveTarget f) (verifierInput env f)
        (f.limits.execution.toNat - accountAccessCost fork .warm)) = false := by
    rw [← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact fun paid => rejected ⟨mode, protocol, paid⟩
  exact runFrames_claimFailed reached mode (by
    rw [executeFrame_of_proof mode, proveClaim_of_isProtocolVerifier protocol, fails]
    rfl) rfl

/-- After a successful proof prefix, a rejected protocol proof invalidates the transaction. -/
theorem processFrameTransaction_of_rejectedProtocolProof
    -- The chain, prior gas use, state, transaction and fees.
    {chainId : UInt64} {used : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork} {baseFee blobBaseFee : Nat}
    -- The transaction passes the inclusion checks in this block.
    (admitted : checkFrameInclusion chainId block used state tx = .ok included)
    -- This index selects the frame in the transaction.
    (position : tx.frames[index]? = some f)
    -- The selected frame is a proof frame.
    (mode : f.mode = .proof)
    -- All earlier frames ran successfully, with the same transaction environment.
    (prior : runFrames fork block (included.env tx) included.fees.gasPrice precompiles
      (tx.frames.take index) 0 (.start tx included.state) = .ok run)
    -- Its target is a protocol verifier.
    (protocol : isProtocolVerifier fork (tx.resolveTarget f) = true)
    -- The access or verification fails under the actual gas limit.
    (rejected : ¬ AcceptsProtocolProof block (included.env tx) f) :
    -- Processing fails at this index, before settlement.
    processFrameTransaction fork block included.validation (included.env tx) included.fees
      baseFee blobBaseFee included.state precompiles = .error (.invalid (.claimFailed index)) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp position
  have valid := validateFrameTransaction_of_check (checkFrameInclusion_ok admitted).1
  obtain ⟨leading, rules⟩ := validateFrameTransaction_proofFrames valid
  have proof (g : Frame) (mem : g ∈ tx.frames.take index) : g.mode = .proof := by
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp mem
    exact leading index j hi (Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)) mode
  have unbatched (g : Frame) (mem : g ∈ tx.frames.take index) : g.flags.atomicBatch = false := by
    rw [(rules g (List.mem_of_mem_take mem) (proof g mem)).2.2.1]
    rfl
  have split := runFrames_append_of_ok (tx.frames.drop index)
    (fun g mem => .inl (proof g mem)) unbatched prior
  rw [List.take_append_drop, List.drop_eq_getElem_cons hi, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hi), Nat.zero_add] at split
  apply processFrameTransaction_of_runFrames_invalid
  exact split.trans (runFrames_of_rejectedProtocolProof rfl mode protocol rejected)

end EthLib.Execution.Transactions
