module

public import EthLib.Execution.Proofs.Transactions.FrameGasBound
public import EthLib.Execution.Proofs.Transactions.ProofFrame
import EthLib.Execution.Proofs.Evm.Gas.Prices
import EthLib.Execution.Proofs.Transactions.FrameGas
import EthLib.Base.Proofs.Bytes
import EthLib.Execution.Proofs.FrameTransactions.Claims

/-!
# Proofs: leanSPHINCS proof frames and the call data floor

From Glamsterdam, a valid frame transaction has at most 50 frames of 6854 data bytes or more.

The limit is 38 when none of those frames pays the lower proof rate.

From Hegotá, a proof frame that the leanSPHINCS verifier proves has exactly that size.

Its data is a claim of 82 bytes, a 40-byte key and a 40-byte message, then the 6772-byte signature.

Sources: [EIP-8141][eip-8141], [gas accounting][gas], [EIP-7976][eip-7976] and [EIP-7825][eip-7825].

[eip-8141]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#protocol-verifiers
[gas]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#gas-accounting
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

/-- Sum a lower bound for frames with at least 6854 data bytes, allowing for cheaper proofs. -/
private theorem filter_length_mul_le (fork : Fork) (price : Nat) (frames : List Frame)
    -- The lower bound allows for the 16 gas saved on each protocol proof byte.
    (bound : ∀ f ∈ frames, LEANSPHINCS_INPUT_LENGTH ≤ f.data.size →
      price + 16 * proofFloorBytes fork f ≤ 64 * (f.data.size + 1)) :
    -- Count only frames of the given size or larger.
    price * (frames.filter fun f => decide (LEANSPHINCS_INPUT_LENGTH ≤ f.data.size)).length +
      16 * (frames.map (proofFloorBytes fork)).sum ≤
        64 * (frames.map fun f => f.data.size + 1).sum := by
  induction frames with
  | nil => simp
  | cons f rest ih =>
    have tail := ih (fun g hg => bound g (List.mem_cons_of_mem f hg))
    simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
    split
    · -- This frame counts, so include its share of the floor.
      rename_i hf
      have := bound f List.mem_cons_self hf
      rw [List.length_cons, Nat.mul_succ]
      omega
    · -- The remaining data of a smaller frame also pays for its discount.
      have := proofFloorBytes_le_data_size fork f
      omega

/-- The floor covers the base and a given price for each frame of 6854 data bytes or more. -/
private theorem calldataFloor_ge_of_frame_bound {fork : Fork} {tx : FrameTransaction}
    {v : FrameValidation} (price : Nat)
    -- The transaction passes its checks from Glamsterdam.
    (glamsterdam : .glamsterdam ≤ fork) (valid : validateFrameTransaction fork tx = .ok v)
    -- Each large frame pays at least the given price.
    (bound : ∀ f ∈ tx.frames, LEANSPHINCS_INPUT_LENGTH ≤ f.data.size →
      price + 16 * proofFloorBytes fork f ≤ 64 * (f.data.size + 1)) :
    -- The floor covers the base and that price for every large frame.
    FRAME_TX_INTRINSIC_COST + price *
      (tx.frames.filter fun f => decide (LEANSPHINCS_INPUT_LENGTH ≤ f.data.size)).length ≤
        v.intrinsic.calldataFloor := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hgas, -⟩ := validateFrameTransaction_ok valid
  have hfl := frameIntrinsicGas_calldataFloor_ge hgas
  rw [frameFloorGas, txDataTokenFloor_of_glamsterdam_le glamsterdam,
    TX_DATA_TOKEN_STANDARD, PROOF_FLOOR_GAS_PER_BYTE] at hfl
  have := filter_length_mul_le fork price tx.frames bound
  omega

/-- A verifier input of more than 552 bytes has as many bytes as the data of its frame.

A claim may run past the end of the data, and then the input has at most 40 bytes more. -/
private theorem data_size_of_verifierInput {env : FrameTxEnv} {frame : Frame}
    (hsize : 552 < (verifierInput env frame).size) :
    frame.data.size = (verifierInput env frame).size := by
  have hk : claimKeyLength frame.data < 256 := UInt8.toNat_lt _
  have hm : claimMessageLength frame.data < 256 := UInt8.toNat_lt _
  have hproof := frame.proof_size
  have hinput : verifierInput env frame = env.resolvedClaim frame.data ++ frame.proof := rfl
  rw [hinput, ByteArray.size_append] at hsize ⊢
  by_cases fits : claimLength frame.data ≤ frame.data.size
  · -- The resolved claim keeps its length, and the proof is the rest of the data.
    have hhash : (bytesOfVector env.signatureHash40).size = 40 := by simp [bytesOfVector]
    rw [FrameTxEnv.resolvedClaim, size_resolveClaim fits hhash, hproof]
    omega
  · -- A claim past the end leaves no proof, and the data, at most 512 bytes, bounds the claim.
    exfalso
    have hhash : (bytesOfVector env.signatureHash40).size = 40 := by simp [bytesOfVector]
    have hclaim : (env.resolvedClaim frame.data).size ≤ frame.data.size + 40 := by
      unfold FrameTxEnv.resolvedClaim resolveClaim
      dsimp only
      split
      · simp only [ByteArray.size_append, ByteArray.size_extract, hhash]
        omega
      · simp only [ByteArray.size_extract]
        omega
    unfold claimLength at fits hproof
    omega

/-- From Glamsterdam, the floor of a valid frame transaction is at least 9000 gas.

It grows by at least 330112 gas per frame of 6854 data bytes or more. -/
theorem calldataFloor_ge_frames {fork : Fork} {tx : FrameTransaction} {v : FrameValidation}
    (glamsterdam : .glamsterdam ≤ fork) (valid : validateFrameTransaction fork tx = .ok v) :
    FRAME_TX_INTRINSIC_COST + 330112 *
        (tx.frames.filter fun f =>
          decide (LEANSPHINCS_INPUT_LENGTH ≤ f.data.size)).length ≤
      v.intrinsic.calldataFloor := by
  apply calldataFloor_ge_of_frame_bound _ glamsterdam valid
  intro f hf large
  have h6854 : LEANSPHINCS_INPUT_LENGTH = 6854 := rfl
  unfold proofFloorBytes
  rw [Frame.proof_size]
  split
  · -- At least 66 claim bytes and one framing byte cost 64 each, the rest at least 48.
    rename_i eligible
    have claim := ((validateFrameTransaction_proofFrames valid).2 f hf eligible.1).2.2.2
    have := claimLength_bounds_of_validClaim claim
    omega
  · -- With no discount all bytes cost 64 gas each.
    omega

/-- From Hegotá, a proof frame that the leanSPHINCS verifier proves has 6854 data bytes. -/
theorem proveClaim_leanSphincs_size {fork : Fork} {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat}
    {frame : Frame} {run : FrameRun} {st : TransactionState}
    (hegota : .hegota ≤ fork) (target : env.tx.resolveTarget frame = LEANSPHINCS_VERIFIER)
    (holds : proveClaim fork blockEnv env gasPrice precompiles index frame run = .ok (true, st)) :
    frame.data.size = LEANSPHINCS_INPUT_LENGTH := by
  have hpv : isProtocolVerifier fork (env.tx.resolveTarget frame) = true := by
    rw [target]
    exact isProtocolVerifier_LEANSPHINCS_VERIFIER hegota
  rw [proveClaim_of_isProtocolVerifier hpv] at holds
  simp only [Except.ok.injEq, Prod.mk.injEq, Bool.and_eq_true] at holds
  obtain ⟨⟨-, hp⟩, -⟩ := holds
  rw [target] at hp
  -- The input has an 82-byte claim with a 40-byte key and message, then a 6772-byte signature.
  have hsize := (leanSphincsVerifier_eq_true_iff.mp (proveProtocolInput_leanSphincs_iff.mp hp).2).1
  have h6854 : LEANSPHINCS_INPUT_LENGTH = 6854 := rfl
  rw [data_size_of_verifierInput (env := env) (by omega), hsize]

/-- From Glamsterdam, a valid frame transaction has at most 50 frames of 6854 data bytes or more.

This includes every proof frame that the leanSPHINCS verifier accepts from Hegotá. -/
theorem sphincsSizedFrames_le_50 {fork : Fork} {tx : FrameTransaction} {v : FrameValidation}
    (glamsterdam : .glamsterdam ≤ fork) (valid : validateFrameTransaction fork tx = .ok v) :
    (tx.frames.filter fun f => decide (LEANSPHINCS_INPUT_LENGTH ≤ f.data.size)).length ≤ 50 := by
  have hfloor := calldataFloor_ge_frames glamsterdam valid
  -- The static rules keep the floor within the cap of EIP-7825.
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hcap, -⟩ := validateFrameTransaction_ok valid
  rw [TX_MAX_GAS_LIMIT] at hcap
  rw [FRAME_TX_INTRINSIC_COST] at hfloor
  omega

/-- At most 38 frames of 6854 data bytes or more fit if they all pay the full rate.

From Hegotá this excludes the proof frames of the leanSPHINCS verifier, which pay the lower rate. -/
theorem sphincsSizedFrames_le_38 {fork : Fork} {tx : FrameTransaction} {v : FrameValidation}
    (glamsterdam : .glamsterdam ≤ fork) (valid : validateFrameTransaction fork tx = .ok v)
    -- No frame of that size pays the lower proof rate.
    (full : ∀ f ∈ tx.frames, LEANSPHINCS_INPUT_LENGTH ≤ f.data.size →
      proofFloorBytes fork f = 0) :
    (tx.frames.filter fun f => decide (LEANSPHINCS_INPUT_LENGTH ≤ f.data.size)).length ≤ 38 := by
  -- At 64 gas each, the 6854 data bytes and one framing byte cost 438720 gas.
  have hfloor := calldataFloor_ge_of_frame_bound 438720 glamsterdam valid (by
    intro f hf large
    rw [full f hf large]
    have : LEANSPHINCS_INPUT_LENGTH = 6854 := rfl
    omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hcap, -⟩ := validateFrameTransaction_ok valid
  rw [TX_MAX_GAS_LIMIT] at hcap
  rw [FRAME_TX_INTRINSIC_COST] at hfloor
  omega

/-- From Glamsterdam, a frame transaction that runs uses at least 9000 gas.

It uses at least 330112 more per frame of 6854 data bytes or more. -/
theorem processFrameTransaction_frames_le_gasUsed {fork : Fork} {v : FrameValidation}
    {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {fees : FrameFees}
    {baseFee blobBaseFee : Nat} {state : TransactionState}
    {precompiles : Address → Option Address} {out : FrameTxOutput}
    -- The transaction passes its checks from Glamsterdam.
    (glamsterdam : .glamsterdam ≤ fork) (valid : validateFrameTransaction fork env.tx = .ok v)
    -- Executing it gives this output.
    (h : processFrameTransaction fork blockEnv v env fees baseFee blobBaseFee state precompiles =
      .ok out) :
    -- Settlement covers the base and at least 330112 gas per large frame.
    FRAME_TX_INTRINSIC_COST + 330112 * (env.tx.frames.filter fun f =>
        decide (LEANSPHINCS_INPUT_LENGTH ≤ f.data.size)).length ≤
      out.settlement.gasUsed :=
  Nat.le_trans (calldataFloor_ge_frames glamsterdam valid)
    (processFrameTransaction_calldataFloor_le_gasUsed h)

end EthLib.Execution.Transactions
