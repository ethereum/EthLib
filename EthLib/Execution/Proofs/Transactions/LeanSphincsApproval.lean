module

public import EthLib.Execution.Proofs.Transactions.FrameKey
public import EthLib.Execution.Proofs.Transactions.FrameVerify
import EthLib.Base.Proofs.Bytes
import EthLib.Execution.Proofs.FrameTransactions.Claims
import EthLib.Execution.Proofs.Transactions.FrameInclusion
import EthLib.Execution.Proofs.Transactions.ProofFrame

/-!
# Keyed approval with leanSPHINCS

The [account key][key] check allows two widths of the [signature hash][hash].

The [leanSPHINCS verifier][verifier] requires all 40 bytes in the [resolved claim][proof].

So a keyed account with a leanSPHINCS key approves only a signature over the full 40-byte hash.

[key]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#account-key
[hash]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#signature-hash
[verifier]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#protocol-verifiers
[proof]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#proof-frames
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork}

/-- The verifier accepts only a 40-byte key, a 40-byte message and a 6772-byte signature. -/
private theorem leanSphincs_input
    -- The checks of the block, and the key, the message, the signature and the gas of one query.
    {verifiers : ProofVerifiers} {key msg proof : ByteArray} {gas : Nat}
    -- The static claim limit prevents either length from wrapping.
    (bound : key.size + msg.size ≤ 128)
    -- The verifier accepts the two length bytes, the key, the message and the proof.
    (accepted : proveProtocolInput verifiers LEANSPHINCS_VERIFIER
      (ByteArray.mk #[key.size.toUInt8, msg.size.toUInt8] ++ key ++ msg ++ proof) gas = true) :
    -- The gas covers the verifier.
    LEANSPHINCS_VERIFIER_GAS ≤ gas ∧
    -- The first length byte requires a full public key.
    key.size = 40 ∧
    -- The second requires a full message.
    msg.size = 40 ∧
    -- The remaining bytes form one signature.
    proof.size = 6772 ∧
    -- The block's check read those exact bytes.
    verifiers.leanSphincs key msg proof = true := by
  obtain ⟨paid, checked⟩ := proveProtocolInput_leanSphincs_iff.mp accepted
  obtain ⟨size, first, second, verified⟩ := leanSphincsVerifier_eq_true_iff.mp checked
  -- Read the two length bytes before splitting the input at fixed offsets.
  simp only [ByteArray.append_assoc, byteArray_getElem?_append,
    show (ByteArray.mk #[key.size.toUInt8, msg.size.toUInt8]).size = 2 from rfl,
    show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte] at first second
  have hk : key.size.toUInt8 = 40 := Option.some.inj first
  have hm : msg.size.toUInt8 = 40 := Option.some.inj second
  have width (n : Nat) (small : n < 256) (byte : n.toUInt8 = 40) : n = 40 := by
    have h := congrArg UInt8.toNat byte
    rwa [Nat.toUInt8_eq, UInt8.toNat_ofNat_of_lt' small] at h
  have k := width _ (by omega) hk
  have m := width _ (by omega) hm
  rw [hk, hm] at size verified
  let header := ByteArray.mk #[40, 40]
  have two : header.size = 2 := rfl
  have start : (header ++ key).size = 42 := by rw [ByteArray.size_append, two, k]
  have stop : (header ++ key ++ msg).size = 82 := by rw [ByteArray.size_append, start, m]
  -- The last 6772 bytes of the 6854-byte input are exactly the frame proof.
  refine ⟨paid, k, m, ?_, ?_⟩
  · rw [ByteArray.size_append, stop] at size
    change 82 + proof.size = 6854 at size
    omega
  · have readKey := byteArray_extract_append_append_size header key (msg ++ proof)
    have readMsg := byteArray_extract_append_append_size (header ++ key) msg proof
    rw [two, k, ← ByteArray.append_assoc, ← ByteArray.append_assoc] at readKey
    rw [start, m, ← ByteArray.append_assoc] at readMsg
    have readProof := ByteArray.extract_append_eq_right (a := header ++ key ++ msg) (b := proof)
      stop.symm ByteArray.size_append
    rw [readKey, readMsg, readProof] at verified
    exact verified

/-- The frame carries either the literal digest or the 40 zero bytes that stand for it. -/
private theorem leanSphincs_message
    -- The data contains the entire claim.
    {data key digest : ByteArray} (fits : claimLength data ≤ data.size)
    -- Both fields are 40 bytes long.
    (hk : key.size = 40) (hd : digest.size = 40)
    -- Resolution gives the key and digest.
    (resolved : resolveClaim data digest = ByteArray.mk #[40, 40] ++ key ++ digest) :
    -- The original message occupies bytes 42 through 81.
    data.extract 42 82 = digest ∨ (data.extract 42 82).data.all (· == 0) = true := by
  have start : (ByteArray.mk #[40, 40] ++ key).size = 42 := by simp [hk]
  have length := size_resolveClaim fits hd
  rw [resolved, ByteArray.size_append, start, hd] at length
  -- The first byte survives resolution, so the message starts at byte 42 in both forms.
  have first := congrArg (·[0]?) (extract_resolveClaim digest fits)
  rw [resolved] at first
  have read (b : ByteArray) : (b.extract 0 (2 + claimKeyLength data))[0]? = b[0]? := by
    simp only [byteArray_getElem?_eq_data, ByteArray.data_extract, Array.getElem?_extract]
    simp
  rw [read, read, ByteArray.append_assoc, byteArray_getElem?_append, ite_eq_left (by decide)]
    at first
  have k : claimKeyLength data = 40 := by
    rw [claimKeyLength, ← first]
    rfl
  unfold resolveClaim at resolved
  dsimp only at resolved
  split at resolved
  · rename_i zero
    right
    simpa only [k, ← length] using zero.2
  · left
    have literal := congrArg (fun b => b.extract 42 82) resolved
    rw [ByteArray.extract_extract, ← length, ByteArray.extract_append_eq_right start.symm
      (by rw [start, hd])] at literal
    exact literal

/-- The block's leanSPHINCS check accepted a proof under this key for the full signature hash.

Acceptance by that check says nothing on who signed. -/
def HasLeanSphincsProof (blockEnv : BlockEnvironment fork) (included : FrameIncluded fork)
    (tx : FrameTransaction) (key : ByteArray) : Prop :=
  let digest := bytesOfVector included.validation.signatureHash40
  -- The digest is the 40-byte signature hash of this transaction.
  frameSignatureHash40 tx = .ok included.validation.signatureHash40 ∧
  -- The public key has the length of a leanSPHINCS key.
  key.size = LEANSPHINCS_PUBLIC_KEY_LENGTH ∧
  -- A proof frame in the same transaction targets the leanSPHINCS verifier.
  ∃ frame ∈ tx.frames, frame.mode = .proof ∧
    tx.resolveTarget frame = LEANSPHINCS_VERIFIER ∧
    -- On the wire, the frame carries the digest itself, or the 40 zero bytes that stand for it.
    (frame.data.extract 42 82 = digest ∨ (frame.data.extract 42 82).data.all (· == 0) = true) ∧
    -- The resolved claim is the key followed by the full digest.
    (included.env tx).resolvedClaim frame.data = ByteArray.mk #[40, 40] ++ key ++ digest ∧
    -- The frame covers warm access and verification.
    accountAccessCost fork .warm + LEANSPHINCS_VERIFIER_GAS ≤ frame.limits.execution.toNat ∧
    -- The proof after the 82-byte claim has the length of a leanSPHINCS signature.
    frame.proof.size = LEANSPHINCS_SIGNATURE_LENGTH ∧
    -- The block's leanSPHINCS check accepts the key, the full digest and the proof.
    blockEnv.verifiers.leanSphincs key digest frame.proof = true

variable {chainId : UInt64} {blockEnv : BlockEnvironment fork} {used : BlockGas}
  {state : TransactionState} {tx : FrameTransaction} {included : FrameIncluded fork}
  {baseFee blobBaseFee : Nat} {precompiles : Address → Option Address} {out : FrameTxOutput}

/-- A key query that matches at the leanSPHINCS verifier was accepted on the full 40-byte hash.

Acceptance by the block's check says nothing on who signed. -/
theorem checkFrameInclusion_provesKey_leanSphincs
    -- The transaction passes inclusion.
    (hinc : checkFrameInclusion chainId blockEnv used state tx = .ok included)
    -- The same transaction runs through settlement.
    (hproc : processFrameTransaction fork blockEnv included.validation (included.env tx)
      included.fees baseFee blobBaseFee included.state precompiles = .ok out)
    -- The key query matches at either digest width.
    {key : ByteArray} (matchKey : provesKey (included.env tx) LEANSPHINCS_VERIFIER key = true) :
    -- The proof covers the whole 40-byte signature hash.
    HasLeanSphincsProof blockEnv included tx key := by
  have valid := validateFrameTransaction_of_check (checkFrameInclusion_ok hinc).1
  obtain ⟨-, -, -, -, -, -, -, -, hash, -⟩ := validateFrameTransaction_ok valid
  obtain ⟨f, mem, mode, target, msg, widths, resolved⟩ := provesKey_eq_true_iff.mp matchKey
  -- Processing proves the same query that the account check found.
  obtain ⟨frame, member, proof, address, claim, access, accepted⟩ :=
    checkFrameInclusion_provesClaim_of_isProtocolVerifier hinc hproc
      (isProtocolVerifier_LEANSPHINCS_VERIFIER included.since)
      (FrameTxEnv.provesClaim_eq_true_iff.mpr ⟨f, mem, mode, target, resolved⟩)
  -- Resolution preserves the static bound, even for a zero message.
  have shape := ((validateFrameTransaction_proofFrames valid).2 frame member proof).2.2.2
  obtain ⟨-, upper, fits⟩ := claimLength_bounds_of_validClaim shape
  rw [← FrameTxEnv.size_resolvedClaim (included.env tx) fits, claim, ByteArray.size_append,
    ByteArray.size_append] at upper
  change 2 + key.size + msg.size ≤ 130 at upper
  obtain ⟨paid, hk, hm, sig, verified⟩ := leanSphincs_input (by omega) accepted
  -- The verifier's 40-byte message length rules out the 32-byte hash.
  simp only [List.mem_cons, List.not_mem_nil, or_false] at widths
  rcases widths with rfl | rfl
  · simp only [size_bytesOfVector] at hm
    exact False.elim ((by decide : (32 : Nat) ≠ 40) hm)
  rw [hk, hm] at claim
  exact ⟨hash, hk, frame, member, proof, address, leanSphincs_message fits hk hm claim, claim,
    by omega, sig, verified⟩

/-- A keyed verification passes only with the stored leanSPHINCS key accepted on the full hash. -/
theorem checkFrameInclusion_keyedVerify_leanSphincs
    -- The verification frame follows an arbitrary prefix of the transaction.
    {pre rest : List Frame} {frame : Frame} {before : FrameRun} {target : Address}
    -- The transaction passes inclusion.
    (hinc : checkFrameInclusion chainId blockEnv used state tx = .ok included)
    -- The same transaction runs through settlement.
    (hproc : processFrameTransaction fork blockEnv included.validation (included.env tx)
      included.fees baseFee blobBaseFee included.state precompiles = .ok out)
    -- The prefix fixes the position of this frame.
    (frames : tx.frames = pre ++ frame :: rest)
    -- Its run includes all earlier writes and rollbacks.
    (preceding : runFrames fork blockEnv (included.env tx) included.fees.gasPrice precompiles
      pre 0 (.start tx included.state) = .ok before)
    -- The frame requests verification.
    (mode : frame.mode = .verify)
    -- The resolved target is the account to check.
    (ht : tx.resolveTarget frame = target)
    -- The target has the keyed indicator at this step.
    (keyed : isKeyedAccount fork before.state target = true)
    -- No precompile takes precedence.
    (hp : frameHasPrecompile fork precompiles target = false)
    -- The target itself is outside the set of protocol verifiers.
    (hv : isProtocolVerifier fork target = false)
    -- The first 20 bytes of the first storage word select leanSPHINCS.
    (stored : (Vector.ofFn fun i =>
      (before.state.getStorage target KEY_SLOT.toBeBytes).toBeBytes[i.val] : Address) =
        LEANSPHINCS_VERIFIER) :
    -- The first two words hold the entire key.
    let word := (before.state.getStorage target KEY_SLOT.toBeBytes).toBeBytes
    let next := (before.state.getStorage target (KEY_SLOT + 1).toBeBytes).toBeBytes
    -- The length byte after the verifier is 40.
    word[20].toNat = 40 ∧
    -- The accepted signature uses the next 40 bytes, excluding the padding.
    HasLeanSphincsProof blockEnv included tx
      ((bytesOfVector word ++ bytesOfVector next).extract 21 61) := by
  have valid := validateFrameTransaction_of_check (checkFrameInclusion_ok hinc).1
  -- The actual step has the unique result of running the earlier frames.
  obtain ⟨current, outcome, reached, ran, success⟩ :=
    exists_executeFrame_of_verify (env := included.env tx) valid hproc frames mode
  have same : current = before := Except.ok.inj (reached.symm.trans preceding)
  subst current
  obtain ⟨-, -, -, read, -⟩ := executeFrame_keyedVerify_success
    (run := before.clearTransient) ht keyed hp hv mode ran success
  -- Clearing transient storage and recording the account read preserve its storage words.
  obtain ⟨-, upper, -, matched⟩ := (checkAccountKey_eq_some_true_iff _ _ _ _ _).mp read
  let word := (before.state.getStorage target KEY_SLOT.toBeBytes).toBeBytes
  let k := word[20].toNat
  let two := bytesOfVector word ++
    bytesOfVector (before.state.getStorage target (KEY_SLOT + 1).toBeBytes).toBeBytes
  let three := two ++
    bytesOfVector (before.state.getStorage target (KEY_SLOT + 2).toBeBytes).toBeBytes
  let data := if 43 < k then three else two
  change k ≤ 64 at upper
  change provesKey (included.env tx) (Vector.ofFn fun i => word[i.val])
    (data.extract 21 (21 + k)) = true at matched
  rw [stored] at matched
  have accepted := checkFrameInclusion_provesKey_leanSphincs hinc hproc matched
  -- The stored length fits in the words that the check read, so the slice loses no bytes.
  have size : (data.extract 21 (21 + k)).size = k := by
    unfold data
    split <;> simp only [three, two, ByteArray.size_extract, ByteArray.size_append,
      size_bytesOfVector] <;> omega
  have width : k = 40 := size.symm.trans accepted.2.1
  refine ⟨width, ?_⟩
  -- A 40-byte key needs no third word.
  unfold data at accepted
  rw [width, ite_eq_right (by decide)] at accepted
  exact accepted

end EthLib.Execution.Transactions
