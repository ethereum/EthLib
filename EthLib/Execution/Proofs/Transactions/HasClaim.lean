module

public import EthLib.Execution.Proofs.Transactions.ProofFrame
public import EthLib.Execution.Transactions.FrameInclusion
import EthLib.Base.Proofs.Address
import EthLib.Execution.Proofs.FrameTransactions.Claims
import EthLib.Execution.Proofs.Transactions.FrameInclusion
import EthLib.Execution.Proofs.Transactions.FrameValidity

/-!
# Proofs: `HASCLAIM` soundness for frame transactions

A frame transaction runs every proof frame before any other frame, and rejects a failed claim.

So any query on claims that holds in an accepted transaction comes from a proved claim.

A query names a verifier and an encoded claim. `HASCLAIM` reads the claim from memory.

An account without code asks for the claim of a 32-byte key on a 32-byte message.

`HASCLAIM` asks the same of that claim in memory, with a zero message for the signature hash.

At a protocol verifier, the frame's limit covered the warm access, and the verifier check passed.

In an included transaction, the secp256k1 verifier accepts the proof.

Under the checks that reject every proof, no claim of the leanSPHINCS verifier holds.

Source: [EIP-8141, Proof Frames][proof-frames] and [EIP-8141, `HASCLAIM`][hasclaim].

[proof-frames]: https://github.com/ethereum/EIPs/blob/e20631d9bdb1971a07c4670519237f5477c8d6cf/EIPS/eip-8141.md#proof-frames
[hasclaim]: https://github.com/ethereum/EIPs/blob/e20631d9bdb1971a07c4670519237f5477c8d6cf/EIPS/eip-8141.md#hasclaim-instruction-0xb4
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

/-! ## The claims of a transaction -/

/-- A claim that the data holds keeps its length once resolved, a zero 40-byte message too. -/
theorem FrameTxEnv.size_resolvedClaim (env : FrameTxEnv) {data : ByteArray}
    (fits : claimLength data ≤ data.size) :
    (env.resolvedClaim data).size = claimLength data :=
  size_resolveClaim fits (by simp [bytesOfVector, ByteArray.size])

/-- A query on claims answers true exactly when a proof frame of the transaction has the claim.

The frame names the verifier as its target, and its resolved claim is the queried bytes. -/
theorem FrameTxEnv.provesClaim_eq_true_iff {env : FrameTxEnv} {verifier : U256}
    {claim : ByteArray} :
    env.provesClaim verifier claim = true ↔
      ∃ frame ∈ env.tx.frames, frame.mode = .proof ∧
        (env.tx.resolveTarget frame).toU256 = verifier ∧
        env.resolvedClaim frame.data = claim := by
  unfold FrameTxEnv.provesClaim
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

/-- `HASCLAIM` answers true on a slice exactly when it is one valid claim that a proof frame has.

Both the claim of the frame and the slice are resolved against the signature hash. -/
theorem FrameTxEnv.hasClaim_eq_true_iff {env : FrameTxEnv} {verifier : U256}
    {slice : ByteArray} :
    env.hasClaim verifier slice = true ↔
      -- The slice is a valid claim, and its length bytes cover the whole slice.
      validClaim slice = true ∧ claimLength slice = slice.size ∧
        -- A proof frame of the verifier has the same claim once both are resolved.
        ∃ frame ∈ env.tx.frames, frame.mode = .proof ∧
          (env.tx.resolveTarget frame).toU256 = verifier ∧
          env.resolvedClaim frame.data = env.resolvedClaim slice := by
  unfold FrameTxEnv.hasClaim
  simp only [Bool.and_eq_true, beq_iff_eq, FrameTxEnv.provesClaim_eq_true_iff, and_assoc]

/-- `HASCLAIM` on the claim of a nonzero key with a zero message asks for the signature hash.

It is the 66-byte query of an account without code, as the canonical paymaster makes it. -/
theorem FrameTxEnv.hasClaim_wordClaim_zero {env : FrameTxEnv} {verifier key : U256}
    (hkey : key ≠ 0) :
    env.hasClaim verifier (wordClaim key 0) =
      env.provesWordClaim verifier key (U256.fromBeBytes env.signatureHash) := by
  simp only [FrameTxEnv.hasClaim, FrameTxEnv.provesWordClaim, validClaim_wordClaim 0 hkey,
    claimLength_wordClaim, size_wordClaim, FrameTxEnv.resolvedClaim, resolveClaim_wordClaim_zero,
    FrameTxEnv.signatureHash]
  rfl

/-- `HASCLAIM` on the claim of a nonzero key with a nonzero message asks for that message. -/
theorem FrameTxEnv.hasClaim_wordClaim_of_ne {env : FrameTxEnv} {verifier key msg : U256}
    (hkey : key ≠ 0) (hmsg : msg ≠ 0) :
    env.hasClaim verifier (wordClaim key msg) = env.provesWordClaim verifier key msg := by
  simp only [FrameTxEnv.hasClaim, FrameTxEnv.provesWordClaim, validClaim_wordClaim msg hkey,
    claimLength_wordClaim, size_wordClaim, FrameTxEnv.resolvedClaim,
    resolveClaim_wordClaim_of_ne key hmsg]
  rfl

/-! ## Leading proof frames -/

/-- Every frame in a leading prefix of proof frames without the batch flag proves its claim.

Each claim runs on the writes, the block, the created accounts and the pending code of `base`.

It also runs before any frame approves, since a proof frame keeps the approval state. -/
private theorem runFrames_leading_proof {fork : Fork} {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address}
    {base : TransactionState} :
    -- Take frames from position `index`, a loop state `loop` and a run `run`.
    ∀ (frames : List Frame) (index : Nat) (loop : FrameLoop) (run : FrameRun),
      -- The frames run from `loop` and give `run`.
      runFrames fork blockEnv env gasPrice precompiles frames index loop = .ok run →
      -- The loop skips no frame.
      loop.skip = false →
      -- No batch is open.
      loop.batch = none →
      -- The state of the loop, with no transient storage, has the writes of `base`.
      SameWrites { loop.run.state with transientStorage := ∅ } base →
      -- It has the block of `base`.
      loop.run.state.blockState = base.blockState →
      -- It has the created accounts of `base`.
      loop.run.state.createdAccounts = base.createdAccounts →
      -- It has the pending code of `base`.
      loop.run.state.pendingCode = base.pendingCode →
      -- The approval context is the initial one: nothing approved and no charge outstanding.
      loop.run.st = {} →
      -- Take a position `k` among the frames.
      ∀ (k : Nat) (hk : k < frames.length),
        -- Each frame up to `k` is a proof frame without the batch flag.
        (∀ (j : Nat) (hj : j ≤ k),
          (frames[j]'(Nat.lt_of_le_of_lt hj hk)).mode = .proof ∧
            (frames[j]'(Nat.lt_of_le_of_lt hj hk)).flags.atomicBatch = false) →
        -- Some run `run0` and state `state1` exist.
        ∃ (run0 : FrameRun) (state1 : TransactionState),
          -- The state of `run0` has the writes and the block of `base`.
          SameWrites run0.state base ∧ run0.state.blockState = base.blockState ∧
            -- It has the created accounts of `base`.
            run0.state.createdAccounts = base.createdAccounts ∧
            -- It has the pending code of `base`, and the initial approval context.
            run0.state.pendingCode = base.pendingCode ∧ run0.st = {} ∧
            -- The claim of frame `k` runs on `run0` and is proved.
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
          simp only [↓reduceIte, hnoClaimFail, hnoVerify, hbatch] at htail
          have hk1 : k1 < rest.length := Nat.lt_of_succ_lt_succ hk
          -- The claim only reads, so the next frame starts from the same writes and block.
          obtain ⟨hsame, hsameParent, hsameCreated⟩ := proveClaim_sameWrites hclaim
          have hsamePending := proveClaim_pendingCode hclaim
          have hnext : SameWrites { state1 with transientStorage := ∅ } base :=
            ⟨hsame.accountWrites.trans hwrites.accountWrites,
              hsame.storageWrites.trans hwrites.storageWrites,
              hsame.codeWrites.trans hwrites.codeWrites,
              hsame.storageClears.trans hwrites.storageClears, hwrites.transientStorage,
              hsame.vouchStorage.trans hwrites.vouchStorage⟩
          obtain ⟨run0, state2, hrec⟩ :=
            runFrames_leading_proof rest (index + 1) _ run htail rfl rfl hnext
              (hsameParent.trans hparent) (hsameCreated.trans hcreated)
              (hsamePending.trans hpending) (by simp only [hst]) k1 hk1 fun j hj => by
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

/-- Any query on claims that holds in an accepted frame transaction comes from a proved claim.

The claim runs on the writes of the start, with no transient storage, and on its block.

It keeps the created accounts and the pending code of the start, before any frame approves.

The receipts, the journal, the reads and the adopted code of its run are left free.

A proof frame reads none of them. -/
theorem processFrameTransaction_provesClaim {fork : Fork} {blockEnv : BlockEnvironment fork}
    {validation : FrameValidation} {env : FrameTxEnv} {fees : FrameFees}
    {baseFee blobBaseFee : Nat} {state : TransactionState}
    {precompiles : Address → Option Address} {out : FrameTxOutput}
    {verifier : U256} {claim : ByteArray}
    -- The transaction is valid and runs to an output.
    (hval : validateFrameTransaction fork env.tx = .ok validation)
    (hproc : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee
      state precompiles = .ok out)
    -- The query on claims holds.
    (hclaim : env.provesClaim verifier claim = true) :
    ∃ (i : Nat) (hi : i < env.tx.frames.length) (run0 : FrameRun) (state1 : TransactionState),
      -- The run of the claim starts from the writes, accounts and code of the start.
      SameWrites run0.state { state with transientStorage := ∅ } ∧
        run0.state.blockState = state.blockState ∧
        run0.state.createdAccounts = state.createdAccounts ∧
        run0.state.pendingCode = state.pendingCode ∧ run0.st = {} ∧
        -- Frame `i` is a proof frame of the verifier, and its resolved claim is the query.
        (env.tx.frames[i]'hi).mode = .proof ∧
        (env.tx.resolveTarget (env.tx.frames[i]'hi)).toU256 = verifier ∧
        env.resolvedClaim (env.tx.frames[i]'hi).data = claim ∧
        -- Its claim holds.
        proveClaim fork blockEnv env fees.gasPrice precompiles i (env.tx.frames[i]'hi) run0 =
          .ok (true, state1) := by
  obtain ⟨frame, hmem, hmode, htarget, hres⟩ := FrameTxEnv.provesClaim_eq_true_iff.mp hclaim
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  unfold processFrameTransaction at hproc
  obtain ⟨run, hrun, -⟩ := bind_ok_iff.mp hproc
  obtain ⟨run0, state1, hwrites, hparent, hcreated, hpending, hst, hproved⟩ :=
    runFrames_leading_proof env.tx.frames 0 (.start env.tx state) run hrun rfl rfl
      (SameWrites.refl _) rfl rfl rfl rfl i hi
      (leading_proof_of_validateFrameTransaction hval hi hmode)
  rw [Nat.zero_add] at hproved
  exact ⟨i, hi, run0, state1, hwrites, hparent, hcreated, hpending, hst, hmode, htarget, hres,
    hproved⟩

/-- At a protocol verifier, a proved claim covered warm access and passed the check.

The verifier takes the claim, then the proof of the frame. -/
theorem processFrameTransaction_provesClaim_of_isProtocolVerifier {fork : Fork}
    {blockEnv : BlockEnvironment fork} {validation : FrameValidation} {env : FrameTxEnv}
    {fees : FrameFees} {baseFee blobBaseFee : Nat} {state : TransactionState}
    {precompiles : Address → Option Address} {out : FrameTxOutput}
    {address : Address} {claim : ByteArray}
    -- The transaction is valid and runs to an output.
    (hval : validateFrameTransaction fork env.tx = .ok validation)
    (hproc : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee
      state precompiles = .ok out)
    -- The query names a protocol verifier and holds.
    (hver : isProtocolVerifier fork address = true)
    (hclaim : env.provesClaim address.toU256 claim = true) :
    ∃ frame ∈ env.tx.frames,
      -- A proof frame of that verifier has the queried claim.
      frame.mode = .proof ∧
        env.tx.resolveTarget frame = address ∧
        env.resolvedClaim frame.data = claim ∧
        -- Its limit covers the warm access, and the verifier accepts the claim and the proof.
        accountAccessCost fork .warm ≤ frame.limits.execution.toNat ∧
        proveProtocolInput blockEnv.verifiers address (claim ++ frame.proof)
          (frame.limits.execution.toNat - accountAccessCost fork .warm) = true := by
  obtain ⟨i, hi, run0, state1, -, -, -, -, -, hmode, htargetU, hres, hproved⟩ :=
    processFrameTransaction_provesClaim hval hproc hclaim
  have htarget : env.tx.resolveTarget (env.tx.frames[i]'hi) = address :=
    Address.toU256_injective htargetU
  have hproto : isProtocolVerifier fork (env.tx.resolveTarget (env.tx.frames[i]'hi)) = true :=
    htarget ▸ hver
  rw [proveClaim_of_isProtocolVerifier hproto, htarget, verifierInput, hres] at hproved
  injection hproved with hpair
  obtain ⟨hholds, -⟩ := Prod.mk.inj hpair
  rw [Bool.and_eq_true, decide_eq_true_eq] at hholds
  exact ⟨env.tx.frames[i]'hi, List.getElem_mem hi, hmode, htarget, hres, hholds.1, hholds.2⟩

/-- In a frame transaction that runs to an output, each proof frame at a protocol verifier passed.

Its limit covered the warm access, and the verifier accepted its resolved claim and proof. -/
theorem processFrameTransaction_proveProtocolInput {fork : Fork}
    {blockEnv : BlockEnvironment fork} {validation : FrameValidation} {env : FrameTxEnv}
    {fees : FrameFees} {baseFee blobBaseFee : Nat} {state : TransactionState}
    {precompiles : Address → Option Address} {out : FrameTxOutput} {frame : Frame}
    -- The transaction is valid.
    (hval : validateFrameTransaction fork env.tx = .ok validation)
    -- It runs to an output.
    (hproc : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee
      state precompiles = .ok out)
    -- The frame is one of its frames.
    (hmem : frame ∈ env.tx.frames)
    -- It is a proof frame.
    (hmode : frame.mode = .proof)
    -- Its target is a protocol verifier.
    (hver : isProtocolVerifier fork (env.tx.resolveTarget frame) = true) :
    -- Its limit covers the warm access, and the verifier accepts the claim and the proof.
    accountAccessCost fork .warm ≤ frame.limits.execution.toNat ∧
      proveProtocolInput blockEnv.verifiers (env.tx.resolveTarget frame)
        (verifierInput env frame)
        (frame.limits.execution.toNat - accountAccessCost fork .warm) = true := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  unfold processFrameTransaction at hproc
  obtain ⟨run, hrun, -⟩ := bind_ok_iff.mp hproc
  obtain ⟨run0, state1, -, -, -, -, -, hproved⟩ :=
    runFrames_leading_proof env.tx.frames 0 (.start env.tx state) run hrun rfl rfl
      (SameWrites.refl _) rfl rfl rfl rfl i hi
      (leading_proof_of_validateFrameTransaction hval hi hmode)
  rw [proveClaim_of_isProtocolVerifier hver] at hproved
  injection hproved with hpair
  obtain ⟨hholds, -⟩ := Prod.mk.inj hpair
  rw [Bool.and_eq_true, decide_eq_true_eq] at hholds
  exact hholds

/-- In an included transaction, a proved claim of a protocol verifier passed the check.

Its frame's limit covered warm access. -/
theorem checkFrameInclusion_provesClaim_of_isProtocolVerifier {fork : Fork} {chainId : UInt64}
    {blockEnv : BlockEnvironment fork} {used : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork}
    {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    {out : FrameTxOutput} {address : Address} {claim : ByteArray}
    -- The transaction is included and runs to an output.
    (hinc : checkFrameInclusion chainId blockEnv used state tx = .ok included)
    (hproc : processFrameTransaction fork blockEnv included.validation (included.env tx)
      included.fees baseFee blobBaseFee included.state precompiles = .ok out)
    -- The query names a protocol verifier and holds.
    (hver : isProtocolVerifier fork address = true)
    (hclaim : (included.env tx).provesClaim address.toU256 claim = true) :
    ∃ frame ∈ tx.frames,
      -- A proof frame of that verifier has the queried claim.
      frame.mode = .proof ∧
        tx.resolveTarget frame = address ∧
        (included.env tx).resolvedClaim frame.data = claim ∧
        -- Its limit covers the warm access, and the verifier accepts the claim and the proof.
        accountAccessCost fork .warm ≤ frame.limits.execution.toNat ∧
        proveProtocolInput blockEnv.verifiers address (claim ++ frame.proof)
          (frame.limits.execution.toNat - accountAccessCost fork .warm) = true := by
  exact processFrameTransaction_provesClaim_of_isProtocolVerifier (env := included.env tx)
    (validateFrameTransaction_of_check (checkFrameInclusion_ok hinc).1) hproc hver hclaim

/-- At the secp256k1 verifier, a proved 66-byte claim of a key on a message has an accepted proof.

The frame's resolved claim is the queried key and message, with both length bytes 32.

The frame's limit covers warm access and the verifier's gas. -/
theorem checkFrameInclusion_provesWordClaim_secp256k1 {fork : Fork} {chainId : UInt64}
    {blockEnv : BlockEnvironment fork} {used : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork}
    {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    {out : FrameTxOutput} {key msg : U256}
    -- The transaction is included and runs to an output.
    (hinc : checkFrameInclusion chainId blockEnv used state tx = .ok included)
    (hproc : processFrameTransaction fork blockEnv included.validation (included.env tx)
      included.fees baseFee blobBaseFee included.state precompiles = .ok out)
    -- A proof frame of the secp256k1 verifier has the claim of the key on the message.
    (hclaim : (included.env tx).provesWordClaim SECP256K1_VERIFIER.toU256 key msg = true) :
    ∃ frame ∈ tx.frames,
      -- A proof frame of that verifier resolves to the 32-byte key and message.
      frame.mode = .proof ∧
        tx.resolveTarget frame = SECP256K1_VERIFIER ∧
        (included.env tx).resolvedClaim frame.data = wordClaim key msg ∧
        -- Its limit covers the access and the price, and the signature verifies.
        accountAccessCost fork .warm + SECP256K1_VERIFIER_GAS ≤
          frame.limits.execution.toNat ∧
        secp256k1Verifier key.toBeBytes msg.toBeBytes frame.proof = true := by
  obtain ⟨frame, hmem, hmode, htarget, hres, haccess, hprove⟩ :=
    checkFrameInclusion_provesClaim_of_isProtocolVerifier hinc hproc
      (isProtocolVerifier_SECP256K1_VERIFIER included.since) hclaim
  obtain ⟨hgas, hverify⟩ := proveProtocolInput_wordClaim_secp256k1_iff.mp hprove
  exact ⟨frame, hmem, hmode, htarget, hres, by omega, hverify⟩

/-- Under the checks that reject every proof, no claim of the leanSPHINCS verifier holds. -/
theorem checkFrameInclusion_not_provesClaim_leanSphincs_of_rejectAll {fork : Fork}
    {chainId : UInt64}
    {blockEnv : BlockEnvironment fork} {used : BlockGas} {state : TransactionState}
    {tx : FrameTransaction} {included : FrameIncluded fork}
    {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address}
    {out : FrameTxOutput} {claim : ByteArray}
    -- The checks reject every proof.
    (hver : blockEnv.verifiers = .rejectAll)
    -- The transaction is included and runs to an output.
    (hinc : checkFrameInclusion chainId blockEnv used state tx = .ok included)
    (hproc : processFrameTransaction fork blockEnv included.validation (included.env tx)
      included.fees baseFee blobBaseFee included.state precompiles = .ok out) :
    (included.env tx).provesClaim LEANSPHINCS_VERIFIER.toU256 claim = false := by
  rcases hb : (included.env tx).provesClaim LEANSPHINCS_VERIFIER.toU256 claim with _ | _
  · rfl
  obtain ⟨frame, hmem, hmode, htarget, hres, haccess, hprove⟩ :=
    checkFrameInclusion_provesClaim_of_isProtocolVerifier hinc hproc
      (isProtocolVerifier_LEANSPHINCS_VERIFIER included.since) hb
  rw [hver, proveProtocolInput_rejectAll_leanSphincs] at hprove
  cases hprove

end EthLib.Execution.Transactions
