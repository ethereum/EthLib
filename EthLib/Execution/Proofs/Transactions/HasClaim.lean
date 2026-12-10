module

public import EthLib.Execution.Proofs.Evm.ProtocolVerifiers
public import EthLib.Execution.Proofs.Transactions.ProofFrame
public import EthLib.Execution.Transactions.FrameInclusion
import EthLib.Base.Proofs.Address
import EthLib.Execution.Proofs.Transactions.FrameInclusion
import EthLib.Execution.Proofs.Transactions.FrameValidity

/-!
# Proofs: `HASCLAIM` soundness for frame transactions

A frame transaction runs every proof frame before any other frame, and rejects a failed claim.

So any `HASCLAIM` query that holds in an accepted transaction comes from a proved claim.

At a protocol verifier, the frame's limit covered the warm access, and the verifier check passed.

In an included transaction, the secp256k1 and P-256 verifiers accept the proof.

At the leanSPHINCS verifier under leanVM's check, the proof is a verifying signature.

Source: [EIP-8141, Proof Frames][proof-frames] and [EIP-8141, `HASCLAIM`][hasclaim].

[proof-frames]: https://github.com/ethereum/EIPs/blob/8f98797088b5383c6ed99727c44322bf453a813d/EIPS/eip-8141.md#proof-frames
[hasclaim]: https://github.com/ethereum/EIPs/blob/8f98797088b5383c6ed99727c44322bf453a813d/EIPS/eip-8141.md#hasclaim-instruction-0xb4
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Cryptography.HashSignatures
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

/-! ## The claims of a transaction -/

/-- `HASCLAIM` answers true exactly when a proof frame of the transaction states the claim.

The frame names the verifier as its target, and its key and message are those of the claim. -/
theorem FrameTxEnv.hasClaim_eq_true_iff {env : FrameTxEnv} {verifier key msg : U256} :
    env.hasClaim verifier key msg = true ↔
      ∃ frame ∈ env.tx.frames, frame.mode = .proof ∧
        (env.tx.resolveTarget frame).toU256 = verifier ∧
        (frame.resolveClaim (U256.fromBeBytes env.signatureHash)).1 = key ∧
        (frame.resolveClaim (U256.fromBeBytes env.signatureHash)).2.1 = msg := by
  unfold FrameTxEnv.hasClaim
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-! ## Leading proof frames -/

/-- Every frame in a leading prefix of proof frames without the batch flag proves its claim.

Each claim runs on the writes, the block, the created accounts and the pending code of `base`.

It also runs before any frame approves, since a proof frame keeps the approval state. -/
private theorem runFrames_leading_proof {fork : Fork} {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address}
    {base : TransactionState} :
    ∀ (frames : List Frame) (index : Nat) (loop : FrameLoop) (run : FrameRun),
      runFrames fork blockEnv env gasPrice precompiles frames index loop = .ok run →
      loop.skip = false → loop.batch = none →
      SameWrites { loop.run.state with transientStorage := ∅ } base →
      loop.run.state.parent = base.parent →
      loop.run.state.createdAccounts = base.createdAccounts →
      loop.run.state.pendingCode = base.pendingCode → loop.run.st = {} →
      ∀ (k : Nat) (hk : k < frames.length),
        (∀ (j : Nat) (hj : j ≤ k),
          (frames[j]'(Nat.lt_of_le_of_lt hj hk)).mode = .proof ∧
            (frames[j]'(Nat.lt_of_le_of_lt hj hk)).flags.atomicBatch = false) →
        ∃ (run0 : FrameRun) (state1 : TransactionState),
          SameWrites run0.state base ∧ run0.state.parent = base.parent ∧
            run0.state.createdAccounts = base.createdAccounts ∧
            run0.state.pendingCode = base.pendingCode ∧ run0.st = {} ∧
            proveClaim fork blockEnv env gasPrice precompiles (index + k) (frames[k]'hk) run0 =
              .ok (true, state1)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | frame :: rest, index, loop, run, hrun, hskip, hbatch, hwrites, hparent, hcreated, hpending,
      hst, k, hk, hpre => by
    obtain ⟨hmode, hflag⟩ := hpre 0 (Nat.zero_le _)
    dsimp only [List.getElem_cons_zero] at hmode hflag
    rw [runFrames] at hrun
    have hnoOpen : ¬(frame.flags.atomicBatch = true ∧ loop.batch.isNone = true) := by
      rw [hflag]
      exact fun hc => Bool.false_ne_true hc.1
    have hnoSkip : ¬loop.skip = true := by
      rw [hskip]
      exact Bool.false_ne_true
    have hnoSender : ¬(frame.mode = .sender ∧ (!loop.run.st.senderApproved) = true) := by
      rw [hmode]
      exact fun hc => FrameMode.noConfusion hc.1
    simp only [hnoOpen, hnoSkip, hnoSender, ↓reduceIte] at hrun
    obtain ⟨outcome, hout, htail⟩ := bind_ok_iff.mp hrun
    have hexec := mapError_ok_iff.mp hout
    rw [executeFrame_of_proof hmode] at hexec
    cases hclaim :
        proveClaim fork blockEnv env gasPrice precompiles index frame
          { loop.run with state := { loop.run.state with transientStorage := ∅ } } with
    | error e =>
      rw [hclaim] at hexec
      cases hexec
    | ok claim =>
      rw [hclaim] at hexec
      dsimp only [Except.map] at hexec
      injection hexec with houtcome
      subst houtcome
      rcases claim with ⟨holds, state1⟩
      cases holds with
      | false =>
        have hfail : frame.mode = .proof ∧ FrameStatus.failure = .failure := ⟨hmode, rfl⟩
        simp only [hfail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at htail
        cases htail
      | true =>
        cases k with
        | zero =>
          rw [Nat.add_zero]
          exact ⟨{ loop.run with state := { loop.run.state with transientStorage := ∅ } }, state1,
            hwrites, hparent, hcreated, hpending, hst, hclaim⟩
        | succ k1 =>
          have hnoClaimFail : ¬(frame.mode = .proof ∧ FrameStatus.success = .failure) :=
            fun hc => FrameStatus.noConfusion hc.2
          have hnoVerify : ¬(frame.mode = .verify ∧ FrameStatus.success = .failure) :=
            fun hc => FrameStatus.noConfusion hc.2
          have hnoAssert : ¬(frame.mode = .assert ∧ FrameStatus.success = .failure) :=
            fun hc => FrameStatus.noConfusion hc.2
          simp only [↓reduceIte, hnoClaimFail, hnoVerify, hnoAssert, hbatch] at htail
          have hk1 : k1 < rest.length := Nat.lt_of_succ_lt_succ hk
          -- The claim only reads, so the next frame starts from the same writes and block.
          obtain ⟨hsame, hsameParent, hsameCreated⟩ := proveClaim_sameWrites hclaim
          have hsamePending := proveClaim_pendingCode hclaim
          have hnext : SameWrites { state1 with transientStorage := ∅ } base :=
            ⟨hsame.accountWrites.trans hwrites.accountWrites,
              hsame.storageWrites.trans hwrites.storageWrites,
              hsame.codeWrites.trans hwrites.codeWrites,
              hsame.storageClears.trans hwrites.storageClears, hwrites.transientStorage⟩
          obtain ⟨run0, state2, hrec⟩ :=
            runFrames_leading_proof rest (index + 1) _ run htail (by split <;> rfl)
              (by split <;> rfl) (by split <;> exact hnext)
              (by split <;> exact hsameParent.trans hparent)
              (by split <;> exact hsameCreated.trans hcreated)
              (by split <;> exact hsamePending.trans hpending)
              (by split <;> simp only [hst]) k1 hk1 fun j hj => by
                have hstep := hpre (j + 1) (Nat.succ_le_succ hj)
                simpa only [List.getElem_cons_succ] using hstep
          have hidx : index + 1 + k1 = index + (k1 + 1) := by omega
          rw [hidx] at hrec
          exact ⟨run0, state2, hrec⟩

/-- Under the static rules, every frame up to a proof frame is an unbatched proof frame. -/
private theorem leading_proof_of_validateFrameTransaction {fork : Fork} {tx : FrameTransaction}
    {validation : FrameValidation} (hval : validateFrameTransaction fork tx = .ok validation)
    {i : Nat} (hi : i < tx.frames.length) (hmode : (tx.frames[i]'hi).mode = .proof) :
    ∀ (j : Nat) (hj : j ≤ i),
      (tx.frames[j]'(Nat.lt_of_le_of_lt hj hi)).mode = .proof ∧
        (tx.frames[j]'(Nat.lt_of_le_of_lt hj hi)).flags.atomicBatch = false := by
  obtain ⟨hprefix, hrules⟩ := validateFrameTransaction_proofFrames hval
  intro j hj
  have hjlt : j < tx.frames.length := Nat.lt_of_le_of_lt hj hi
  have hmodej : (tx.frames[j]'hjlt).mode = .proof := by
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact hmode
    · exact hprefix i j hi hlt hmode
  have hflags := (hrules (tx.frames[j]'hjlt) (List.getElem_mem hjlt) hmodej).2.2.1
  exact ⟨hmodej, by rw [hflags]; rfl⟩

/-! ## `HASCLAIM` soundness -/

/-- Any `HASCLAIM` query that holds in an accepted frame transaction comes from a proved claim.

The claim runs on the writes of the start, with no transient storage, and on its block.

It keeps the created accounts and the pending code of the start, before any frame approves.

The receipts, the journal, the reads and the adopted code of its run are left free.

A proof frame reads none of them. -/
theorem processFrameTransaction_hasClaim {fork : Fork} {blockEnv : BlockEnvironment fork}
    {validation : FrameValidation} {env : FrameTxEnv} {fees : FrameFees}
    {baseFee blobBaseFee : Nat} {state : TransactionState}
    {precompiles : Address → Option Address} {out : FrameTxOutput}
    {verifier key msg : U256}
    (hval : validateFrameTransaction fork env.tx = .ok validation)
    (hproc : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee
      state precompiles = .ok out)
    (hclaim : env.hasClaim verifier key msg = true) :
    ∃ (i : Nat) (hi : i < env.tx.frames.length) (run0 : FrameRun) (state1 : TransactionState),
      SameWrites run0.state { state with transientStorage := ∅ } ∧
        run0.state.parent = state.parent ∧ run0.state.createdAccounts = state.createdAccounts ∧
        run0.state.pendingCode = state.pendingCode ∧ run0.st = {} ∧
        (env.tx.frames[i]'hi).mode = .proof ∧
        (env.tx.resolveTarget (env.tx.frames[i]'hi)).toU256 = verifier ∧
        ((env.tx.frames[i]'hi).resolveClaim (U256.fromBeBytes env.signatureHash)).1 = key ∧
        ((env.tx.frames[i]'hi).resolveClaim (U256.fromBeBytes env.signatureHash)).2.1 = msg ∧
        proveClaim fork blockEnv env fees.gasPrice precompiles i (env.tx.frames[i]'hi) run0 =
          .ok (true, state1) := by
  obtain ⟨frame, hmem, hmode, htarget, hkey, hmsg⟩ := FrameTxEnv.hasClaim_eq_true_iff.mp hclaim
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  unfold processFrameTransaction at hproc
  obtain ⟨run, hrun, -⟩ := bind_ok_iff.mp hproc
  obtain ⟨run0, state1, hwrites, hparent, hcreated, hpending, hst, hproved⟩ :=
    runFrames_leading_proof env.tx.frames 0 (.start env.tx state) run hrun rfl rfl
      (SameWrites.refl _) rfl rfl rfl rfl i hi
      (leading_proof_of_validateFrameTransaction hval hi hmode)
  rw [Nat.zero_add] at hproved
  exact ⟨i, hi, run0, state1, hwrites, hparent, hcreated, hpending, hst, hmode, htarget, hkey,
    hmsg, hproved⟩

/-- At a protocol verifier, a `HASCLAIM` match covered warm access and passed the check. -/
theorem processFrameTransaction_hasClaim_of_isProtocolVerifier {fork : Fork}
    {blockEnv : BlockEnvironment fork} {validation : FrameValidation} {env : FrameTxEnv}
    {fees : FrameFees} {baseFee blobBaseFee : Nat} {state : TransactionState}
    {precompiles : Address → Option Address} {out : FrameTxOutput}
    {address : Address} {key msg : U256}
    (hval : validateFrameTransaction fork env.tx = .ok validation)
    (hproc : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee
      state precompiles = .ok out)
    (hver : isProtocolVerifier fork address = true)
    (hclaim : env.hasClaim address.toU256 key msg = true) :
    ∃ frame ∈ env.tx.frames,
      frame.mode = .proof ∧
        env.tx.resolveTarget frame = address ∧
        claimWord frame.data 0 = key ∧
        (frame.resolveClaim (U256.fromBeBytes env.signatureHash)).2.1 = msg ∧
        accountAccessCost fork false ≤ frame.limits.execution.toNat ∧
        proveWithProtocolVerifier blockEnv.verifiers address key.toBeBytes msg.toBeBytes
          (frame.data.extract PROOF_CLAIM_LENGTH frame.data.size)
          (frame.limits.execution.toNat - accountAccessCost fork false) = true := by
  obtain ⟨i, hi, run0, state1, -, -, -, -, -, hmode, htargetU, hkey, hmsg, hproved⟩ :=
    processFrameTransaction_hasClaim hval hproc hclaim
  have htarget : env.tx.resolveTarget (env.tx.frames[i]'hi) = address :=
    Address.toU256_injective htargetU
  have hproto : isProtocolVerifier fork (env.tx.resolveTarget (env.tx.frames[i]'hi)) = true :=
    htarget ▸ hver
  rw [proveClaim_of_isProtocolVerifier hproto, htarget, hkey, hmsg] at hproved
  injection hproved with hpair
  obtain ⟨hholds, -⟩ := Prod.mk.inj hpair
  rw [Bool.and_eq_true, decide_eq_true_eq] at hholds
  exact ⟨env.tx.frames[i]'hi, List.getElem_mem hi, hmode, htarget, hkey, hmsg,
    hholds.1, hholds.2⟩

/-- In an included transaction, a `HASCLAIM` match at a protocol verifier passed the check.

Its frame's limit covered warm access. -/
theorem checkFrameInclusion_hasClaim_of_isProtocolVerifier {fork : Fork} {chainId : UInt64}
    {blockEnv : BlockEnvironment fork} {used : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork}
    {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    {out : FrameTxOutput} {address : Address} {key msg : U256}
    (hinc : checkFrameInclusion chainId blockEnv used state tx = .ok included)
    (hproc : processFrameTransaction fork blockEnv included.validation (included.env tx)
      included.fees baseFee blobBaseFee included.state precompiles = .ok out)
    (hver : isProtocolVerifier fork address = true)
    (hclaim : (included.env tx).hasClaim address.toU256 key msg = true) :
    ∃ frame ∈ tx.frames,
      frame.mode = .proof ∧
        tx.resolveTarget frame = address ∧
        claimWord frame.data 0 = key ∧
        (frame.resolveClaim (U256.fromBeBytes included.validation.signatureHash)).2.1 = msg ∧
        accountAccessCost fork false ≤ frame.limits.execution.toNat ∧
        proveWithProtocolVerifier blockEnv.verifiers address key.toBeBytes msg.toBeBytes
          (frame.data.extract PROOF_CLAIM_LENGTH frame.data.size)
          (frame.limits.execution.toNat - accountAccessCost fork false) = true := by
  have hcheck := (checkFrameInclusion_ok hinc).1
  unfold checkFrameTransaction at hcheck
  split at hcheck
  swap
  · cases hcheck
  have hval : validateFrameTransaction fork tx = .ok included.validation :=
    mapError_ok_iff.mp hcheck
  exact processFrameTransaction_hasClaim_of_isProtocolVerifier (env := included.env tx)
    hval hproc hver hclaim

/-- At the secp256k1 verifier, a `HASCLAIM` match has a proof that the verifier accepts.

The frame's limit covers warm access and the verifier's gas. -/
theorem checkFrameInclusion_hasClaim_secp256k1 {fork : Fork} {chainId : UInt64}
    {blockEnv : BlockEnvironment fork} {used : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork}
    {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    {out : FrameTxOutput} {key msg : U256}
    (hinc : checkFrameInclusion chainId blockEnv used state tx = .ok included)
    (hproc : processFrameTransaction fork blockEnv included.validation (included.env tx)
      included.fees baseFee blobBaseFee included.state precompiles = .ok out)
    (hclaim : (included.env tx).hasClaim SECP256K1_VERIFIER.toU256 key msg = true) :
    ∃ frame ∈ tx.frames,
      frame.mode = .proof ∧
        tx.resolveTarget frame = SECP256K1_VERIFIER ∧
        claimWord frame.data 0 = key ∧
        (frame.resolveClaim (U256.fromBeBytes included.validation.signatureHash)).2.1 = msg ∧
        accountAccessCost fork false + SECP256K1_VERIFIER_GAS ≤
          frame.limits.execution.toNat ∧
        secp256k1Verifier key.toBeBytes msg.toBeBytes
          (frame.data.extract PROOF_CLAIM_LENGTH frame.data.size) = true := by
  obtain ⟨frame, hmem, hmode, htarget, hkey, hmsg, haccess, hprove⟩ :=
    checkFrameInclusion_hasClaim_of_isProtocolVerifier hinc hproc
      (isProtocolVerifier_SECP256K1_VERIFIER included.since) hclaim
  obtain ⟨hgas, hverify⟩ := proveWithProtocolVerifier_secp256k1_iff.mp hprove
  exact ⟨frame, hmem, hmode, htarget, hkey, hmsg, by omega, hverify⟩

/-- At the P-256 verifier, a `HASCLAIM` match has a proof that the verifier accepts.

The frame's limit covers warm access and the verifier's gas. -/
theorem checkFrameInclusion_hasClaim_p256 {fork : Fork} {chainId : UInt64}
    {blockEnv : BlockEnvironment fork} {used : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork}
    {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    {out : FrameTxOutput} {key msg : U256}
    (hinc : checkFrameInclusion chainId blockEnv used state tx = .ok included)
    (hproc : processFrameTransaction fork blockEnv included.validation (included.env tx)
      included.fees baseFee blobBaseFee included.state precompiles = .ok out)
    (hclaim : (included.env tx).hasClaim P256_VERIFIER.toU256 key msg = true) :
    ∃ frame ∈ tx.frames,
      frame.mode = .proof ∧
        tx.resolveTarget frame = P256_VERIFIER ∧
        claimWord frame.data 0 = key ∧
        (frame.resolveClaim (U256.fromBeBytes included.validation.signatureHash)).2.1 = msg ∧
        accountAccessCost fork false + P256_VERIFIER_GAS ≤
          frame.limits.execution.toNat ∧
        p256Verifier key.toBeBytes msg.toBeBytes
          (frame.data.extract PROOF_CLAIM_LENGTH frame.data.size) = true := by
  obtain ⟨frame, hmem, hmode, htarget, hkey, hmsg, haccess, hprove⟩ :=
    checkFrameInclusion_hasClaim_of_isProtocolVerifier hinc hproc
      (isProtocolVerifier_P256_VERIFIER included.since) hclaim
  obtain ⟨hgas, hverify⟩ := proveWithProtocolVerifier_p256_iff.mp hprove
  exact ⟨frame, hmem, hmode, htarget, hkey, hmsg, by omega, hverify⟩

/-- At the leanSPHINCS verifier under leanVM's check, a `HASCLAIM` match has a valid signature.

The frame's limit covers warm access and the verifier's gas. -/
theorem checkFrameInclusion_hasClaim_leanSphincs {fork : Fork} {chainId : UInt64}
    {blockEnv : BlockEnvironment fork} {used : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork}
    {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    {out : FrameTxOutput} {key msg : U256}
    (hver : blockEnv.verifiers = .leanVM)
    (hinc : checkFrameInclusion chainId blockEnv used state tx = .ok included)
    (hproc : processFrameTransaction fork blockEnv included.validation (included.env tx)
      included.fees baseFee blobBaseFee included.state precompiles = .ok out)
    (hclaim : (included.env tx).hasClaim LEANSPHINCS_VERIFIER.toU256 key msg = true) :
    ∃ frame ∈ tx.frames,
      frame.mode = .proof ∧
        tx.resolveTarget frame = LEANSPHINCS_VERIFIER ∧
        claimWord frame.data 0 = key ∧
        (frame.resolveClaim (U256.fromBeBytes included.validation.signatureHash)).2.1 = msg ∧
        accountAccessCost fork false + LEANSPHINCS_VERIFIER_GAS ≤
          frame.limits.execution.toNat ∧
        ∃ signature : Sphincs.Signature,
          frame.data.extract PROOF_CLAIM_LENGTH frame.data.size = ⟨signature.bytes.toArray⟩ ∧
          Sphincs.verify ⟨key.toBeBytes⟩ ⟨msg.toBeBytes⟩ signature = true := by
  obtain ⟨frame, hmem, hmode, htarget, hkey, hmsg, haccess, hprove⟩ :=
    checkFrameInclusion_hasClaim_of_isProtocolVerifier hinc hproc
      (isProtocolVerifier_LEANSPHINCS_VERIFIER included.since) hclaim
  rw [hver, proveWithProtocolVerifier_leanVM_leanSphincs] at hprove
  obtain ⟨hgas, signature, hbytes, hverify⟩ := hprove
  exact ⟨frame, hmem, hmode, htarget, hkey, hmsg, by omega, signature, hbytes, hverify⟩

end EthLib.Execution.Transactions
