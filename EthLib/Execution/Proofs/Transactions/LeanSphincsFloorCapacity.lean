module

public import EthLib.Execution.Proofs.Transactions.FrameGasBound
public import EthLib.Execution.Proofs.Transactions.ProofFrame
import EthLib.Execution.Proofs.Evm.Gas.Prices
import EthLib.Execution.Proofs.Transactions.FrameGas

/-!
# Proofs: leanSPHINCS proof frames and the call data floor

From Glamsterdam, each frame of 7804 data bytes or more adds at least 499931 gas to the floor.

The floor must fit in the cap of EIP-7825, so a valid frame transaction has at most 33 of them.

From Hegotá, a proof frame that the leanSPHINCS verifier proves has exactly that size.

Sources: [EIP-8141][eip-8141], [EIP-7976][eip-7976] and [EIP-7825][eip-7825].

[eip-8141]: https://github.com/ethereum/EIPs/blob/8f98797088b5383c6ed99727c44322bf453a813d/EIPS/eip-8141.md#gas-accounting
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

/-- Each frame with at least `n` data bytes adds at least `475 + 64 * n` to the floor sum. -/
private theorem filter_length_mul_le (n : Nat) :
    ∀ frames : List Frame,
      (FRAME_TX_PER_FRAME_COST + 64 * n) *
          (frames.filter fun f => decide (n ≤ f.data.size)).length ≤
        FRAME_TX_PER_FRAME_COST * frames.length + 64 * (frames.map fun f => f.data.size).sum
  | [] => by simp
  | f :: rest => by
    have ih := filter_length_mul_le n rest
    have h475 : FRAME_TX_PER_FRAME_COST = 475 := rfl
    rw [h475] at ih ⊢
    by_cases hf : n ≤ f.data.size
    · -- The frame counts: its price and its bytes pay for its share.
      simp only [List.filter_cons, hf, decide_true, ite_true, List.length_cons,
        List.map_cons, List.sum_cons] at ih ⊢
      rw [Nat.mul_succ]
      omega
    · -- The frame does not count, and its price and bytes only add.
      simp only [List.filter_cons, hf, decide_false, Bool.false_eq_true, ite_false,
        List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
      omega

/-- From Glamsterdam, the floor of a valid frame transaction is at least 12000 gas.

It grows by at least 499931 gas per frame of 7804 data bytes or more. -/
theorem calldataFloor_ge_frames {fork : Fork} {tx : FrameTransaction} {v : FrameValidation}
    (glamsterdam : .glamsterdam ≤ fork) (valid : validateFrameTransaction fork tx = .ok v) :
    FRAME_TX_INTRINSIC_COST + 499931 *
        (tx.frames.filter fun f =>
          decide (PROOF_CLAIM_LENGTH + LEANSPHINCS_SIGNATURE_LENGTH ≤ f.data.size)).length ≤
      v.intrinsic.calldataFloor := by
  obtain ⟨-, -, -, -, -, -, -, -, hgas, -⟩ := validateFrameTransaction_ok valid
  have hfl := frameIntrinsicGas_calldataFloor_ge hgas
  rw [TX_DATA_TOKEN_FLOOR_of_glamsterdam_le glamsterdam] at hfl
  have hk := filter_length_mul_le (PROOF_CLAIM_LENGTH + LEANSPHINCS_SIGNATURE_LENGTH) tx.frames
  have hb : FRAME_TX_INTRINSIC_COST + FRAME_TX_PER_FRAME_COST * tx.frames.length ≤
      frameBaseGas tx := by
    unfold frameBaseGas; omega
  have h64 : PROOF_CLAIM_LENGTH = 64 := rfl
  have h7740 : LEANSPHINCS_SIGNATURE_LENGTH = 7740 := rfl
  have h475 : FRAME_TX_PER_FRAME_COST = 475 := rfl
  have h4 : TX_DATA_TOKEN_STANDARD = 4 := rfl
  rw [h64, h7740] at hk ⊢
  rw [h475] at hk hb
  rw [h4] at hfl
  omega

/-- From Hegotá, a proof frame that the leanSPHINCS verifier proves has 7804 data bytes. -/
theorem proveClaim_leanSphincs_size {fork : Fork} {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat}
    {frame : Frame} {run : FrameRun} {st : TransactionState}
    (hegota : .hegota ≤ fork) (target : env.tx.resolveTarget frame = LEANSPHINCS_VERIFIER)
    (holds : proveClaim fork blockEnv env gasPrice precompiles index frame run = .ok (true, st)) :
    frame.data.size = PROOF_CLAIM_LENGTH + LEANSPHINCS_SIGNATURE_LENGTH := by
  have hpv : isProtocolVerifier fork (env.tx.resolveTarget frame) = true := by
    rw [target]
    exact isProtocolVerifier_LEANSPHINCS_VERIFIER hegota
  rw [proveClaim_of_isProtocolVerifier hpv] at holds
  simp only [Except.ok.injEq, Prod.mk.injEq, Bool.and_eq_true] at holds
  obtain ⟨⟨-, hp⟩, -⟩ := holds
  rw [target] at hp
  have hs : LEANSPHINCS_VERIFIER ≠ SECP256K1_VERIFIER := by decide
  have hp2 : LEANSPHINCS_VERIFIER ≠ P256_VERIFIER := by decide
  -- Only the leanSPHINCS case is left, and it reads the bytes after the 64-byte claim.
  rcases proveWithProtocolVerifier_eq_true_iff.mp hp with ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨-, -, hv⟩
  · exact absurd ha hs
  · exact absurd ha hp2
  have hsz := (leanSphincsVerifier_eq_true_iff.mp hv).1
  have hr : ∀ sigHash, (frame.resolveClaim sigHash).2.2 =
      frame.data.extract PROOF_CLAIM_LENGTH frame.data.size := fun _ => rfl
  rw [hr, ByteArray.size_extract] at hsz
  have h64 : PROOF_CLAIM_LENGTH = 64 := rfl
  have h7740 : LEANSPHINCS_SIGNATURE_LENGTH = 7740 := rfl
  rw [h64, h7740] at hsz ⊢
  omega

/-- From Glamsterdam, a valid frame transaction has at most 33 frames of 7804 data bytes or more.

The count covers the proof frames that the leanSPHINCS verifier proves, which have that size. -/
theorem sphincsSizedFrames_le_33 {fork : Fork} {tx : FrameTransaction} {v : FrameValidation}
    (glamsterdam : .glamsterdam ≤ fork) (valid : validateFrameTransaction fork tx = .ok v) :
    (tx.frames.filter fun f =>
        decide (PROOF_CLAIM_LENGTH + LEANSPHINCS_SIGNATURE_LENGTH ≤ f.data.size)).length ≤
      33 := by
  have hfloor := calldataFloor_ge_frames glamsterdam valid
  -- The static rules keep the floor within the cap of EIP-7825.
  obtain ⟨-, -, -, -, -, -, -, -, -, hcap, -⟩ := validateFrameTransaction_ok valid
  have h12000 : FRAME_TX_INTRINSIC_COST = 12000 := rfl
  have hmax : TX_MAX_GAS_LIMIT = 16777216 := rfl
  rw [hmax] at hcap
  rw [h12000] at hfloor
  omega

/-- From Glamsterdam, a frame transaction that runs uses at least 12000 gas.

It uses at least 499931 more per frame of 7804 data bytes or more. -/
theorem processFrameTransaction_frames_le_gasUsed {fork : Fork} {v : FrameValidation}
    {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {fees : FrameFees}
    {baseFee blobBaseFee : Nat} {state : TransactionState}
    {precompiles : Address → Option Address} {out : FrameTxOutput}
    (glamsterdam : .glamsterdam ≤ fork) (valid : validateFrameTransaction fork env.tx = .ok v)
    (h : processFrameTransaction fork blockEnv v env fees baseFee blobBaseFee state precompiles =
      .ok out) :
    FRAME_TX_INTRINSIC_COST + 499931 * (env.tx.frames.filter fun f =>
        decide (PROOF_CLAIM_LENGTH + LEANSPHINCS_SIGNATURE_LENGTH ≤ f.data.size)).length ≤
      out.settlement.gasUsed :=
  Nat.le_trans (calldataFloor_ge_frames glamsterdam valid)
    (processFrameTransaction_calldataFloor_le_gasUsed h)

end EthLib.Execution.Transactions
