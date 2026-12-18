module

public import EthLib.Execution.Proofs.Transactions.FrameGasBound
public import EthLib.Execution.Proofs.Transactions.ProofFrame
import EthLib.Execution.Proofs.Evm.Gas.Prices
import EthLib.Execution.Proofs.Transactions.FrameGas
import EthLib.Base.Proofs.Bytes

/-!
# Proofs: leanSPHINCS proof frames and the call data floor

From Glamsterdam, each frame of 5748 data bytes or more adds at least 367936 gas to the floor.

It encodes to at least 5749 bytes, and the floor prices each at 64 gas.

The floor must fit in the cap of EIP-7825, so a valid frame transaction has at most 45 of them.

From Hegotá, a proof frame that the leanSPHINCS verifier proves has exactly that size.

Its data is a claim of 66 bytes, then the 5682-byte proof.

That is the input of the earlier leanSPHINCS rule, with a 32-byte key hash, that EthLib keeps.

Sources: [EIP-8141][eip-8141], [EIP-7976][eip-7976] and [EIP-7825][eip-7825].

[eip-8141]: https://github.com/ethereum/EIPs/blob/e20631d9bdb1971a07c4670519237f5477c8d6cf/EIPS/eip-8141.md#gas-accounting
[eip-7976]: https://github.com/ethereum/EIPs/blob/75fa26cc90d42dbb34e34fa69e7363ae7cc4c7e0/EIPS/eip-7976.md#specification
[eip-7825]: https://github.com/ethereum/EIPs/blob/75fa26cc90d42dbb34e34fa69e7363ae7cc4c7e0/EIPS/eip-7825.md#gas-cap
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

/-- Each frame with at least `n` data bytes adds at least `64 * (n + 1)` to the floor sum. -/
private theorem filter_length_mul_le (n : Nat) :
    ∀ frames : List Frame,
      64 * (n + 1) * (frames.filter fun f => decide (n ≤ f.data.size)).length ≤
        64 * (frames.map fun f => f.data.size + 1).sum
  | [] => by simp
  | f :: rest => by
    have ih := filter_length_mul_le n rest
    by_cases hf : n ≤ f.data.size
    · -- The frame counts: its bytes pay for its share.
      simp only [List.filter_cons, hf, decide_true, ite_true, List.length_cons,
        List.map_cons, List.sum_cons] at ih ⊢
      rw [Nat.mul_succ]
      omega
    · -- The frame does not count, and its bytes only add.
      simp only [List.filter_cons, hf, decide_false, Bool.false_eq_true, ite_false,
        List.map_cons, List.sum_cons] at ih ⊢
      omega

/-- A frame whose verifier input splits with a proof of more than 223 bytes has its claim in 66.

Its data is the 66-byte claim, then the proof: a longer key or message leaves the proof short. -/
private theorem data_size_of_verifierInputParts {env : FrameTxEnv} {frame : Frame}
    {key msg : Bytes32} {proof : ByteArray}
    (h : verifierInputParts (verifierInput env frame) = some (key, msg, proof))
    (hsize : 223 < proof.size) :
    frame.data.size = 66 + proof.size := by
  unfold verifierInputParts at h
  split at h
  · cases h
  rename_i hparts
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, -, rfl⟩ := h
  simp only [not_or, Decidable.not_not] at hparts
  obtain ⟨hlong, -, h1⟩ := hparts
  rw [ByteArray.size_extract, Nat.min_self] at hsize ⊢
  have hk : claimKeyLength frame.data < 256 := UInt8.toNat_lt _
  have hproof : frame.proof.size = frame.data.size - claimLength frame.data := by
    simp [Frame.proof]
  -- The resolved claim is the encoded claim, or its key with a hash for a zero message.
  have hshape : env.resolvedClaim frame.data = frame.data.extract 0 (claimLength frame.data) ∨
      ((claimMessageLength frame.data = 32 ∨ claimMessageLength frame.data = 40) ∧
        env.resolvedClaim frame.data = frame.data.extract 0 (2 + claimKeyLength frame.data) ++
          (bytesOfVector env.signatureHash40).extract 0 (claimMessageLength frame.data)) := by
    unfold FrameTxEnv.resolvedClaim resolveClaim
    dsimp only
    split
    · rename_i hz
      exact .inr ⟨hz.1, rfl⟩
    · exact .inl rfl
  have hinput : verifierInput env frame = env.resolvedClaim frame.data ++ frame.proof := rfl
  rw [hinput] at hlong h1 hsize ⊢
  rw [ByteArray.size_append] at hlong hsize ⊢
  rcases hshape with hlit | ⟨hm, hzero⟩
  · rw [hlit, ByteArray.size_extract] at hsize hlong ⊢
    unfold claimLength at hproof hsize hlong ⊢
    omega
  · -- The second byte of the input is that of the data, so the message has 32 bytes.
    have htwo : 2 ≤ frame.data.size := by
      refine Nat.le_of_not_lt fun hshort => ?_
      have hnone : frame.data[1]? = none := getElem?_neg _ _ (by omega)
      simp [claimMessageLength, hnone] at hm
    have hprefix : 2 ≤ (frame.data.extract 0 (2 + claimKeyLength frame.data)).size := by
      rw [ByteArray.size_extract]
      omega
    have hsecond : frame.data[1]? = some 32 := by
      have hinner : 1 < (frame.data.extract 0 (2 + claimKeyLength frame.data)).size := by omega
      have houter : 1 < (frame.data.extract 0 (2 + claimKeyLength frame.data) ++
          (bytesOfVector env.signatureHash40).extract 0 (claimMessageLength frame.data)).size := by
        rw [ByteArray.size_append]
        omega
      rw [← h1, hzero, byteArray_getElem?_append, byteArray_getElem?_append]
      simp only [houter, hinner, ↓reduceIte, byteArray_getElem?_eq_data, ByteArray.data_extract,
        Array.getElem?_extract]
      simp
      omega
    have hm32 : claimMessageLength frame.data = 32 := by
      simp [claimMessageLength, hsecond]
    have hhash : (bytesOfVector env.signatureHash40).size = 40 := by simp [bytesOfVector]
    rw [hzero, ByteArray.size_append, ByteArray.size_extract, ByteArray.size_extract, hhash,
      hm32] at hsize hlong ⊢
    unfold claimLength at hproof
    rw [hm32] at hproof
    omega

/-- From Glamsterdam, the floor of a valid frame transaction is at least 12000 gas.

It grows by at least 367936 gas per frame of 5748 data bytes or more. -/
theorem calldataFloor_ge_frames {fork : Fork} {tx : FrameTransaction} {v : FrameValidation}
    (glamsterdam : .glamsterdam ≤ fork) (valid : validateFrameTransaction fork tx = .ok v) :
    FRAME_TX_INTRINSIC_COST + 367936 *
        (tx.frames.filter fun f =>
          decide (66 + LEANSPHINCS_PROOF_LENGTH ≤ f.data.size)).length ≤
      v.intrinsic.calldataFloor := by
  obtain ⟨-, -, -, -, -, -, -, -, hgas, -⟩ := validateFrameTransaction_ok valid
  have hfl := frameIntrinsicGas_calldataFloor_ge hgas
  rw [TX_DATA_TOKEN_FLOOR_of_glamsterdam_le glamsterdam] at hfl
  have hk := filter_length_mul_le (66 + LEANSPHINCS_PROOF_LENGTH) tx.frames
  have hb : FRAME_TX_INTRINSIC_COST ≤ floorBaseGas tx := by
    unfold floorBaseGas; omega
  have h5682 : LEANSPHINCS_PROOF_LENGTH = 5682 := rfl
  have h4 : TX_DATA_TOKEN_STANDARD = 4 := rfl
  rw [h5682] at hk ⊢
  rw [h4] at hfl
  omega

/-- From Hegotá, a proof frame that the leanSPHINCS verifier proves has 5748 data bytes. -/
theorem proveClaim_leanSphincs_size {fork : Fork} {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat}
    {frame : Frame} {run : FrameRun} {st : TransactionState}
    (hegota : .hegota ≤ fork) (target : env.tx.resolveTarget frame = LEANSPHINCS_VERIFIER)
    (holds : proveClaim fork blockEnv env gasPrice precompiles index frame run = .ok (true, st)) :
    frame.data.size = 66 + LEANSPHINCS_PROOF_LENGTH := by
  have hpv : isProtocolVerifier fork (env.tx.resolveTarget frame) = true := by
    rw [target]
    exact isProtocolVerifier_LEANSPHINCS_VERIFIER hegota
  rw [proveClaim_of_isProtocolVerifier hpv] at holds
  simp only [Except.ok.injEq, Prod.mk.injEq, Bool.and_eq_true] at holds
  obtain ⟨⟨-, hp⟩, -⟩ := holds
  rw [target] at hp
  have hs : LEANSPHINCS_VERIFIER ≠ SECP256K1_VERIFIER := by decide
  -- The input splits into a 32-byte key, a 32-byte message and the proof.
  unfold proveProtocolInput at hp
  split at hp
  case h_2 => cases hp
  rename_i key msg proof hparts
  -- Only the leanSPHINCS case is left, and it checks the length of the proof.
  rcases proveWithProtocolVerifier_eq_true_iff.mp hp with ⟨ha, -⟩ | ⟨-, -, hv⟩
  · exact absurd ha hs
  have hsz := (leanSphincsVerifier_eq_true_iff.mp hv).1
  have h5682 : LEANSPHINCS_PROOF_LENGTH = 5682 := rfl
  rw [h5682] at hsz ⊢
  rw [data_size_of_verifierInputParts hparts (by omega), hsz]

/-- From Glamsterdam, a valid frame transaction has at most 45 frames of 5748 data bytes or more.

The count covers the proof frames that the leanSPHINCS verifier proves, which have that size. -/
theorem sphincsSizedFrames_le_45 {fork : Fork} {tx : FrameTransaction} {v : FrameValidation}
    (glamsterdam : .glamsterdam ≤ fork) (valid : validateFrameTransaction fork tx = .ok v) :
    (tx.frames.filter fun f =>
        decide (66 + LEANSPHINCS_PROOF_LENGTH ≤ f.data.size)).length ≤
      45 := by
  have hfloor := calldataFloor_ge_frames glamsterdam valid
  -- The static rules keep the floor within the cap of EIP-7825.
  obtain ⟨-, -, -, -, -, -, -, -, -, hcap, -⟩ := validateFrameTransaction_ok valid
  have h12000 : FRAME_TX_INTRINSIC_COST = 12000 := rfl
  have hmax : TX_MAX_GAS_LIMIT = 16777216 := rfl
  rw [hmax] at hcap
  rw [h12000] at hfloor
  omega

/-- From Glamsterdam, a frame transaction that runs uses at least 12000 gas.

It uses at least 367936 more per frame of 5748 data bytes or more. -/
theorem processFrameTransaction_frames_le_gasUsed {fork : Fork} {v : FrameValidation}
    {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {fees : FrameFees}
    {baseFee blobBaseFee : Nat} {state : TransactionState}
    {precompiles : Address → Option Address} {out : FrameTxOutput}
    (glamsterdam : .glamsterdam ≤ fork) (valid : validateFrameTransaction fork env.tx = .ok v)
    (h : processFrameTransaction fork blockEnv v env fees baseFee blobBaseFee state precompiles =
      .ok out) :
    FRAME_TX_INTRINSIC_COST + 367936 * (env.tx.frames.filter fun f =>
        decide (66 + LEANSPHINCS_PROOF_LENGTH ≤ f.data.size)).length ≤
      out.settlement.gasUsed :=
  Nat.le_trans (calldataFloor_ge_frames glamsterdam valid)
    (processFrameTransaction_calldataFloor_le_gasUsed h)

end EthLib.Execution.Transactions
