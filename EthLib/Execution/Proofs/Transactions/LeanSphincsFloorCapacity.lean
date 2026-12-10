module

public import EthLib.Execution.Proofs.Transactions.FrameGasBound
public import EthLib.Execution.Proofs.Transactions.ProofFrame

/-!
# Proofs: leanSPHINCS proof frames and the call data floor

From Hegota, a leanSPHINCS proof frame carries 7804 bytes and adds 499931 gas to the floor.

The EIP-7825 gas cap therefore bounds a valid frame transaction to at most 33 such frames.

Sources: [EIP-8141][eip-8141], [EIP-7976][eip-7976] and [EIP-7825][eip-7825].

[eip-8141]: https://github.com/ethereum/EIPs/blob/75fa26cc90d42dbb34e34fa69e7363ae7cc4c7e0/EIPS/eip-8141.md#gas-accounting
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

/-- Frames with at least `n` data bytes each contribute `475 + 64 * n` to the floor gas sum. -/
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
      simp only [List.filter_cons, hf, decide_true, ite_true, List.length_cons, List.map_cons,
        List.sum_cons]
      rw [Nat.mul_succ]
      omega
    · -- The frame does not count, and its price and bytes only add.
      simp only [List.filter_cons, hf, decide_false, Bool.false_eq_true, ite_false,
        List.length_cons, List.map_cons, List.sum_cons]
      omega

/-- From Glamsterdam the floor is at least the base gas plus 64 gas per byte of frame data. -/
theorem calldataFloor_ge {fork : Fork} {tx : FrameTransaction} {g : FrameIntrinsicGas}
    (glamsterdam : .glamsterdam ≤ fork) (h : frameIntrinsicGas fork tx = .ok g) :
    frameBaseGas tx + 64 * (tx.frames.map fun f => f.data.size).sum ≤ g.calldataFloor := by
  unfold frameIntrinsicGas at h
  cases hn : nonceCalldata fork tx with
  | error e => simp [hn, bind, Except.bind] at h
  | ok nd =>
    simp only [hn, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    -- EIP-7976: 16 gas per floor token from Glamsterdam.
    have hfl : (gasSchedule fork).TX_DATA_TOKEN_FLOOR = 16 := by
      simp [gasSchedule, glamsterdam]
    simp only [hfl, TX_DATA_TOKEN_STANDARD]
    omega

/-- From Glamsterdam the floor is at least `12000` plus `499931` per leanSPHINCS-sized frame. -/
theorem leanSphincs_frames_floor {fork : Fork} {tx : FrameTransaction} {v : FrameValidation}
    (glamsterdam : .glamsterdam ≤ fork) (valid : validateFrameTransaction fork tx = .ok v) :
    12000 + 499931 * (tx.frames.filter fun f =>
        decide (PROOF_CLAIM_LENGTH + LEANSPHINCS_SIGNATURE_LENGTH ≤ f.data.size)).length ≤
      v.intrinsic.calldataFloor := by
  have hv := validateFrameTransaction_ok valid
  have hfl := calldataFloor_ge glamsterdam hv.2.2.2.2.2.2.2.2.1
  have hk := filter_length_mul_le (PROOF_CLAIM_LENGTH + LEANSPHINCS_SIGNATURE_LENGTH) tx.frames
  have hb : FRAME_TX_INTRINSIC_COST + FRAME_TX_PER_FRAME_COST * tx.frames.length ≤
      frameBaseGas tx := by
    unfold frameBaseGas; omega
  have h64 : PROOF_CLAIM_LENGTH = 64 := rfl
  have h7740 : LEANSPHINCS_SIGNATURE_LENGTH = 7740 := rfl
  have h475 : FRAME_TX_PER_FRAME_COST = 475 := rfl
  have h12000 : FRAME_TX_INTRINSIC_COST = 12000 := rfl
  rw [h64, h7740] at hk ⊢
  rw [h475] at hk hb
  rw [h12000] at hb
  omega

/-- The settlement never charges the payer less than the floor. -/
theorem settleFrameGas_floor_le (standardGasLimit calldataFloor unused refund stateGas : Nat) :
    calldataFloor ≤
      (settleFrameGas standardGasLimit calldataFloor unused refund stateGas).gasUsed := by
  unfold settleFrameGas
  dsimp only
  omega

/-- A frame transaction that runs charges its payer at least the floor of its validation. -/
theorem processFrameTransaction_floor_le {fork : Fork} {blockEnv : BlockEnvironment fork}
    {validation : FrameValidation} {env : FrameTxEnv} {fees : FrameFees}
    {baseFee blobBaseFee : Nat} {state : TransactionState}
    {precompiles : Address → Option Address} {out : FrameTxOutput}
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    validation.intrinsic.calldataFloor ≤ out.settlement.gasUsed := by
  unfold processFrameTransaction at h
  obtain ⟨run, -, h⟩ := bind_ok_iff.mp h
  cases hp : run.st.payer with
  | none =>
    -- No payer: the transaction is invalid and has no output.
    rw [hp] at h
    cases h
  | some payer =>
    -- A payer is set: the output carries the settlement.
    rw [hp] at h
    obtain ⟨paid, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨tipped, -, h⟩ := bind_ok_iff.mp h
    obtain ⟨deleted, -, h⟩ := bind_ok_iff.mp h
    cases h
    exact settleFrameGas_floor_le _ _ _ _ _

/-- From Hegota the leanSPHINCS verifier is a protocol verifier. -/
theorem isProtocolVerifier_leanSphincs {fork : Fork} (hegota : .hegota ≤ fork) :
    isProtocolVerifier fork LEANSPHINCS_VERIFIER = true := by
  unfold isProtocolVerifier
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hegota, by decide⟩

/-- A proof frame whose claim the leanSPHINCS verifier proves has exactly 7804 data bytes. -/
theorem proveClaim_leanSphincs_size {fork : Fork} {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} {index : Nat}
    {frame : Frame} {run : FrameRun} {st : TransactionState}
    (hegota : .hegota ≤ fork) (target : env.tx.resolveTarget frame = LEANSPHINCS_VERIFIER)
    (holds : proveClaim fork blockEnv env gasPrice precompiles index frame run = .ok (true, st)) :
    frame.data.size = PROOF_CLAIM_LENGTH + LEANSPHINCS_SIGNATURE_LENGTH := by
  have hpv : isProtocolVerifier fork (env.tx.resolveTarget frame) = true := by
    rw [target]; exact isProtocolVerifier_leanSphincs hegota
  rw [proveClaim_of_isProtocolVerifier hpv] at holds
  simp only [Except.ok.injEq, Prod.mk.injEq, Bool.and_eq_true] at holds
  obtain ⟨⟨-, hp⟩, -⟩ := holds
  rw [target] at hp
  have hs : LEANSPHINCS_VERIFIER ≠ SECP256K1_VERIFIER := by decide
  have hp2 : LEANSPHINCS_VERIFIER ≠ P256_VERIFIER := by decide
  -- The verifier takes the bytes after the 64-byte claim, and accepts only 7740 of them.
  have hl : ∀ verifiers key msg (proof : ByteArray),
      leanSphincsVerifier verifiers key msg proof =
        (decide (proof.size = LEANSPHINCS_SIGNATURE_LENGTH) &&
          verifiers.leanSphincs key msg proof) :=
    fun _ _ _ _ => rfl
  have hr : ∀ sigHash, (frame.resolveClaim sigHash).2.2 =
      frame.data.extract PROOF_CLAIM_LENGTH frame.data.size := fun _ => rfl
  simp only [proveWithProtocolVerifier, protocolVerifierGas, hs, hp2, ite_false, ite_true,
    Bool.and_eq_true, decide_eq_true_eq, hl, hr] at hp
  obtain ⟨-, hsz, -⟩ := hp
  rw [ByteArray.size_extract] at hsz
  have h64 : PROOF_CLAIM_LENGTH = 64 := rfl
  have h7740 : LEANSPHINCS_SIGNATURE_LENGTH = 7740 := rfl
  rw [h64, h7740] at hsz ⊢
  omega

/-- From Hegota, a valid frame transaction holds at most 33 leanSPHINCS-sized proof frames.

Each adds 499931 gas to the EIP-7976 floor, 33 is tight under EIP-7825, and the payer pays it. -/
theorem leanSphincs_proofFrames_floor_capacity
    {fork : Fork} {tx : FrameTransaction} {v : FrameValidation}
    (hegota : .hegota ≤ fork) (valid : validateFrameTransaction fork tx = .ok v) :
    FRAME_TX_PER_FRAME_COST + TX_DATA_TOKEN_STANDARD * (gasSchedule fork).TX_DATA_TOKEN_FLOOR *
        (PROOF_CLAIM_LENGTH + LEANSPHINCS_SIGNATURE_LENGTH) = 499931 ∧
    (∀ (blockEnv : BlockEnvironment fork) (env : FrameTxEnv) (gasPrice : Nat)
        (precompiles : Address → Option Address) (index : Nat) (frame : Frame) (run : FrameRun)
        (st : TransactionState),
      env.tx.resolveTarget frame = LEANSPHINCS_VERIFIER →
      proveClaim fork blockEnv env gasPrice precompiles index frame run = .ok (true, st) →
      frame.data.size = PROOF_CLAIM_LENGTH + LEANSPHINCS_SIGNATURE_LENGTH) ∧
    FRAME_TX_INTRINSIC_COST + 499931 * (tx.frames.filter fun f =>
        decide (PROOF_CLAIM_LENGTH + LEANSPHINCS_SIGNATURE_LENGTH ≤ f.data.size)).length ≤
      v.intrinsic.calldataFloor ∧
    (tx.frames.filter fun f =>
        decide (PROOF_CLAIM_LENGTH + LEANSPHINCS_SIGNATURE_LENGTH ≤ f.data.size)).length ≤ 33 ∧
    FRAME_TX_INTRINSIC_COST + 499931 * 33 ≤ TX_MAX_GAS_LIMIT ∧
    TX_MAX_GAS_LIMIT < FRAME_TX_INTRINSIC_COST + 499931 * 34 ∧
    (∀ (blockEnv : BlockEnvironment fork) (env : FrameTxEnv) (fees : FrameFees)
        (baseFee blobBaseFee : Nat) (state : TransactionState)
        (precompiles : Address → Option Address) (out : FrameTxOutput),
      processFrameTransaction fork blockEnv v env fees baseFee blobBaseFee state precompiles =
        .ok out →
      FRAME_TX_INTRINSIC_COST + 499931 * (tx.frames.filter fun f =>
          decide (PROOF_CLAIM_LENGTH + LEANSPHINCS_SIGNATURE_LENGTH ≤ f.data.size)).length ≤
        out.settlement.gasUsed) := by
  have glamsterdam : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) hegota
  have hfl : (gasSchedule fork).TX_DATA_TOKEN_FLOOR = 16 := by
    simp [gasSchedule, glamsterdam]
  have hfloor := leanSphincs_frames_floor glamsterdam valid
  -- The static rules keep the floor within the cap of EIP-7825.
  have hcap := (validateFrameTransaction_ok valid).2.2.2.2.2.2.2.2.2.1
  have h12000 : FRAME_TX_INTRINSIC_COST = 12000 := rfl
  have hmax : TX_MAX_GAS_LIMIT = 16777216 := rfl
  rw [hmax] at hcap
  rw [h12000, hmax]
  refine ⟨?_, ?_, hfloor, ?_, by decide, by decide, ?_⟩
  · rw [hfl]; decide
  · intro blockEnv env gasPrice precompiles index frame run st target holds
    exact proveClaim_leanSphincs_size hegota target holds
  · omega
  · intro blockEnv env fees baseFee blobBaseFee state precompiles out h
    have := processFrameTransaction_floor_le h
    omega

end EthLib.Execution.Transactions
