module

public import EthLib.Execution.Proofs.Transactions.FrameGasBound
public import EthLib.Execution.Proofs.Transactions.ProofFrame
import EthLib.Execution.Proofs.Evm.Gas.Prices
import EthLib.Execution.Proofs.Transactions.FrameGas
import EthLib.Base.Proofs.Bytes
import EthLib.Execution.Proofs.FrameTransactions.Claims

/-!
# Proofs: leanSPHINCS proof frames and the call data floor

From Glamsterdam, each frame of 6854 data bytes or more adds at least 438720 gas to the floor.

It encodes to at least 6855 bytes, and the floor prices each at 64 gas.

The floor must fit in the cap of EIP-7825, so a valid frame transaction has at most 38 of them.

From Hegotá, a proof frame that the leanSPHINCS verifier proves has exactly that size.

Its data is a claim of 82 bytes, a 40-byte key and a 40-byte message, then the 6772-byte signature.

[EIP-8141][base] sets the base price and defines the [verifier][eip-8141].

[EIP-7976][eip-7976] prices the bytes and [EIP-7825][eip-7825] caps the gas.

[base]: https://github.com/ethereum/EIPs/blob/cd68a8f704038dd75361225044e852582f1d4ed1/EIPS/eip-8141.md#constants

[eip-8141]: https://github.com/ethereum/EIPs/blob/4cebdca7c381465dfe83f761be46786e8c63489c/EIPS/eip-8141.md#protocol-verifiers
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

/-- A verifier input of more than 552 bytes has as many bytes as the data of its frame.

A claim may run past the end of the data, and then the input has at most 40 bytes more. -/
private theorem data_size_of_verifierInput {env : FrameTxEnv} {frame : Frame}
    (hsize : 552 < (verifierInput env frame).size) :
    frame.data.size = (verifierInput env frame).size := by
  have hk : claimKeyLength frame.data < 256 := UInt8.toNat_lt _
  have hm : claimMessageLength frame.data < 256 := UInt8.toNat_lt _
  have hproof : frame.proof.size = frame.data.size - claimLength frame.data := by
    simp [Frame.proof]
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

It grows by at least 438720 gas per frame of 6854 data bytes or more. -/
theorem calldataFloor_ge_frames {fork : Fork} {tx : FrameTransaction} {v : FrameValidation}
    (glamsterdam : .glamsterdam ≤ fork) (valid : validateFrameTransaction fork tx = .ok v) :
    FRAME_TX_INTRINSIC_COST + 438720 *
        (tx.frames.filter fun f =>
          decide (LEANSPHINCS_INPUT_LENGTH ≤ f.data.size)).length ≤
      v.intrinsic.calldataFloor := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hgas, -⟩ := validateFrameTransaction_ok valid
  have hfl := frameIntrinsicGas_calldataFloor_ge hgas
  rw [TX_DATA_TOKEN_FLOOR_of_glamsterdam_le glamsterdam] at hfl
  have hk := filter_length_mul_le LEANSPHINCS_INPUT_LENGTH tx.frames
  have h6854 : LEANSPHINCS_INPUT_LENGTH = 6854 := rfl
  have h4 : TX_DATA_TOKEN_STANDARD = 4 := rfl
  rw [h6854] at hk ⊢
  rw [h4] at hfl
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
  -- The verifier checks the length of its whole input: the resolved claim, then the proof.
  have hsize := (leanSphincsVerifier_eq_true_iff.mp (proveProtocolInput_leanSphincs_iff.mp hp).2).1
  have h6854 : LEANSPHINCS_INPUT_LENGTH = 6854 := rfl
  rw [data_size_of_verifierInput (env := env) (by omega), hsize]

/-- From Glamsterdam, a valid frame transaction has at most 38 frames of 6854 data bytes or more.

The count covers the proof frames that the leanSPHINCS verifier proves, which have that size. -/
theorem sphincsSizedFrames_le_38 {fork : Fork} {tx : FrameTransaction} {v : FrameValidation}
    (glamsterdam : .glamsterdam ≤ fork) (valid : validateFrameTransaction fork tx = .ok v) :
    (tx.frames.filter fun f =>
        decide (LEANSPHINCS_INPUT_LENGTH ≤ f.data.size)).length ≤
      38 := by
  have hfloor := calldataFloor_ge_frames glamsterdam valid
  -- The static rules keep the floor within the cap of EIP-7825.
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hcap, -⟩ := validateFrameTransaction_ok valid
  have hbase : FRAME_TX_INTRINSIC_COST = 9000 := rfl
  have hmax : TX_MAX_GAS_LIMIT = 16777216 := rfl
  rw [hmax] at hcap
  rw [hbase] at hfloor
  omega

/-- From Glamsterdam, a frame transaction that runs uses at least 9000 gas.

It uses at least 438720 more per frame of 6854 data bytes or more. -/
theorem processFrameTransaction_frames_le_gasUsed {fork : Fork} {v : FrameValidation}
    {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {fees : FrameFees}
    {baseFee blobBaseFee : Nat} {state : TransactionState}
    {precompiles : Address → Option Address} {out : FrameTxOutput}
    (glamsterdam : .glamsterdam ≤ fork) (valid : validateFrameTransaction fork env.tx = .ok v)
    (h : processFrameTransaction fork blockEnv v env fees baseFee blobBaseFee state precompiles =
      .ok out) :
    FRAME_TX_INTRINSIC_COST + 438720 * (env.tx.frames.filter fun f =>
        decide (LEANSPHINCS_INPUT_LENGTH ≤ f.data.size)).length ≤
      out.settlement.gasUsed :=
  Nat.le_trans (calldataFloor_ge_frames glamsterdam valid)
    (processFrameTransaction_calldataFloor_le_gasUsed h)

end EthLib.Execution.Transactions
