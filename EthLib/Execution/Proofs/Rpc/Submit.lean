module

public import EthLib.Execution.Rpc.Methods
public import EthLib.Execution.Proofs.Network.RawTransaction
public import EthLib.Execution.Proofs.State.Tracker
public import EthLib.Execution.Proofs.Rpc.Errors
public import EthLib.Execution.Proofs.Transactions.Envelope
public import EthLib.Execution.Proofs.Transactions.Network
import EthLib.Execution.Proofs.Transactions.FrameInclusion
import EthLib.Execution.Proofs.Transactions.FrameValidity

/-!
# Proofs: the submission of a raw transaction

The hash that a submission returns is the hash of the transaction that its raw form holds.

A frame transaction must pass inclusion and its run at the sender's current nonce.

The code of a failed check lies in a group that the method lists and names one kind of error.
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Transactions
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- A frame submission succeeds exactly when inclusion and the run both succeed.

The result is the signature hash that the inclusion check computed. -/
theorem ChainView.checkSubmission_frame_eq_ok_iff {v : ChainView}
    -- The next block can hold its excess blob gas.
    {fits : v.nextExcessBlobGas < 2 ^ 64} {tx : FrameTransactions.FrameTransaction} {h : Hash32} :
    -- A successful check returns the hash of the frame transaction.
    v.checkSubmission fits (.frame tx) = .ok h ↔
      -- The frame inclusion checks pass in the next block, with no gas used before.
      ∃ inc out, checkFrameInclusion v.config.chainId (v.nextEnvironment fits)
          { execution := 0, state := 0, blob := 0 } v.submissionState tx = .ok inc ∧
        -- The frames run with the same fees and state that passed those checks.
        processFrameTransaction _ (v.nextEnvironment fits) inc.validation (inc.env tx) inc.fees
          (baseFeeOf (v.nextEnvironment fits)) (blobGasPriceOf (v.nextEnvironment fits))
          inc.state = .ok out ∧
        -- The result is the signature hash that the inclusion checks computed.
        inc.validation.signatureHash = h := by
  simp only [ChainView.checkSubmission, bind_ok_iff, mapError_ok_iff, discard_ok_iff,
    pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨inc, hi, _, ⟨out, hr⟩, hh⟩
    exact ⟨inc, out, hi, hr, hh⟩
  · rintro ⟨inc, out, hi, hr, hh⟩
    exact ⟨inc, hi, (), ⟨out, hr⟩, hh⟩

/-- Submission succeeds exactly when decoding, any sidecar and the local check all succeed. -/
theorem ChainView.sendRawTransaction_eq_ok_iff {v : ChainView} {bytes : ByteArray} {h : Hash32} :
    -- The submission returns the hash.
    v.sendRawTransaction bytes = .ok h ↔
      -- The bytes decode at the fork of the next block.
      ∃ raw, decodeRawTransaction (v.head.submissionFork v.config) bytes = .ok raw ∧
        -- A network form passes the checks of its blobs.
        (∀ w, raw = .network w →
          validateNetwork v.kzgSetup (v.head.submissionFork v.config) w = .ok ()) ∧
        -- The next excess blob gas fits 64 bits, and the local check returns the hash.
        ∃ fits, v.checkSubmission fits raw.tx = .ok h := by
  unfold ChainView.sendRawTransaction
  simp only [bind_ok_iff, mapError_ok_iff]
  apply exists_congr
  intro raw
  apply and_congr_right
  intro _
  cases raw <;> by_cases fits : v.nextExcessBlobGas < 2 ^ 64 <;>
    simp [fits, bind_unit_ok_iff, mapError_ok_iff, throw, throwThe, MonadExceptOf.throw]

/-- The hash of an accepted submission is the hash of the transaction of its raw form.

That transaction leaves out the blobs, the commitments and the proofs of a network form. -/
theorem ChainView.sendRawTransaction_hash {v : ChainView} {bytes : ByteArray} {h : Hash32}
    (hok : v.sendRawTransaction bytes = .ok h) :
    ∃ raw, decodeRawTransaction (v.head.submissionFork v.config) bytes = .ok raw ∧
      transactionHash raw.tx = .ok h := by
  obtain ⟨raw, hd, -, fits, hc⟩ := sendRawTransaction_eq_ok_iff.mp hok
  refine ⟨raw, hd, ?_⟩
  generalize raw.tx = tx at hc ⊢
  cases tx with
  | frame tx =>
    obtain ⟨inc, -, hi, -, rfl⟩ := checkSubmission_frame_eq_ok_iff.mp hc
    have valid := validateFrameTransaction_of_check (checkFrameInclusion_ok hi).1
    exact transactionHash_frame_of_signatureHash (frameSignatureHash_of_validate valid)
  | _ =>
    obtain ⟨_, -, hh⟩ := bind_ok_iff.mp hc
    exact mapError_ok_iff.mp hh

/-- An accepted frame transaction has the sender's nonce at the head. -/
theorem ChainView.nonce_eq_of_sendRawTransaction_frame {v : ChainView} {bytes : ByteArray}
    {h : Hash32} {raw : RawTransaction} {tx : FrameTransactions.FrameTransaction}
    -- The submission succeeded.
    (hok : v.sendRawTransaction bytes = .ok h)
    -- Its bytes decode at the fork of the next block.
    (hd : decodeRawTransaction (v.head.submissionFork v.config) bytes = .ok raw)
    -- The payload is a frame transaction, with or without a sidecar.
    (ht : raw.tx = .frame tx) :
    -- The sender has its nonce, with zero for an absent account.
    ((v.head.postState.getAccountOptional tx.sender).getD State.EMPTY_ACCOUNT).nonce =
      tx.nonce := by
  obtain ⟨r, hr, -, fits, hc⟩ := sendRawTransaction_eq_ok_iff.mp hok
  rw [hd, Except.ok.injEq] at hr
  rw [← hr, ht] at hc
  obtain ⟨_, _, hi, -⟩ := checkSubmission_frame_eq_ok_iff.mp hc
  have hn := (checkFrameNonce_eq_ok_iff _ _).mp (checkFrameInclusion_checkFrameNonce hi)
  refine UInt64.toNat_inj.mp ?_
  simpa [ChainView.submissionState, State.TransactionState.ofBlock,
    State.TransactionState.getAccount, State.TransactionState.getAccountOptional] using hn

/-- A network form is accepted only when its counts, its versioned hashes and its proofs pass. -/
theorem ChainView.validateNetwork_of_sendRawTransaction {v : ChainView} {bytes : ByteArray}
    {h : Hash32} {w : NetworkBlobTransaction} (hok : v.sendRawTransaction bytes = .ok h)
    (hd : decodeRawTransaction (v.head.submissionFork v.config) bytes = .ok (.network w)) :
    validateNetwork v.kzgSetup (v.head.submissionFork v.config) w = .ok () := by
  obtain ⟨raw, hr, hv, -⟩ := sendRawTransaction_eq_ok_iff.mp hok
  exact hv w (Except.ok.inj (hr.symm.trans hd))

/-- A network form is accepted only when its KZG proofs verify. -/
theorem ChainView.proofsVerify_of_sendRawTransaction {v : ChainView} {bytes : ByteArray}
    {h : Hash32} {w : NetworkBlobTransaction} (hok : v.sendRawTransaction bytes = .ok h)
    (hd : decodeRawTransaction (v.head.submissionFork v.config) bytes = .ok (.network w)) :
    proofsVerify v.kzgSetup (v.head.submissionFork v.config) w = .ok true :=
  ((validateNetwork_eq_ok_iff _ _ _).mp (validateNetwork_of_sendRawTransaction hok hd)).2.2.2

/-- An accepted submission of a type other than 3 and 6 has the Keccak-256 hash of its bytes.

A frame transaction, of type 6, uses its canonical signature hash. -/
theorem ChainView.sendRawTransaction_keccak {v : ChainView} {bytes : ByteArray} {h : Hash32}
    (hok : v.sendRawTransaction bytes = .ok h) (hType : bytes.data[0]? ≠ some 3)
    (hFrame : bytes.data[0]? ≠ some FrameTransactions.FRAME_TX_TYPE) :
    h = keccak256 bytes := by
  obtain ⟨raw, hd, hh⟩ := ChainView.sendRawTransaction_hash hok
  cases raw with
  | network w =>
    have hn := (decodeRawTransaction_eq_ok_iff _ _ _).mp hd
    have h0 := getElem?_zero_of_decodeNetwork hn
    cases hw : w.tx with
    | blob b => simp [hw, BlobCarrier.type] at h0; exact absurd h0 hType
    | frame f =>
      simp only [hw, BlobCarrier.type] at h0
      exact absurd h0 hFrame
  | plain t =>
    have hdt := ((decodeRawTransaction_eq_ok_iff _ _ _).mp hd).1
    have he := (encodeTransaction_of_decodeTransaction hdt).1
    cases t with
    | frame f =>
      -- The bytes of a frame transaction start with its type.
      simp only [encodeTransaction, map_ok_iff] at he
      obtain ⟨payload, -, rfl⟩ := he
      refine absurd ?_ hFrame
      simp only [typedBytes, ByteArray.data_append]
      rw [Array.getElem?_append_left (by simp)]
      rfl
    | _ =>
      simp only [RawTransaction.tx, transactionHash, he] at hh
      cases hh
      rfl

/-- The method answers `eth_sendRawTransaction` with the transaction hash on success. -/
theorem ChainView.dispatchMethod_sendRawTransaction (v : ChainView) (j : Lean.Json) :
    v.dispatchMethod "eth_sendRawTransaction" [j] =
      (ChainView.readParam (Serialization.JsonRpc.bytes "transaction") j >>= fun b =>
        hash32Json <$> v.sendRawTransaction b) := rfl

/-- The next block in which a transaction is checked has the base fee that the header rule gives.

That holds from London, and the base fee is 0 before. -/
theorem ChainView.baseFeeOf_nextEnvironment (v : ChainView)
    (fits : v.nextExcessBlobGas < 2 ^ 64) :
    baseFeeOf (v.nextEnvironment fits) =
      if .london ≤ v.head.submissionFork v.config then
        Blocks.expectedBaseFeeAcross v.head.block.header
      else 0 := by
  unfold baseFeeOf
  split <;> simp_all [ChainView.nextEnvironment]

/-- When both agree on London, the next block has the base fee that `eth_baseFee` returns. -/
theorem ChainView.baseFeeOf_nextEnvironment_eq_baseFee (v : ChainView)
    (fits : v.nextExcessBlobGas < 2 ^ 64)
    (agree : .london ≤ v.head.submissionFork v.config ↔ .london ≤ v.head.feeHistoryFork v.config) :
    baseFeeOf (v.nextEnvironment fits) = v.baseFee := by
  rw [ChainView.baseFeeOf_nextEnvironment]
  by_cases h : .london ≤ v.head.submissionFork v.config
  · simp [h, ChainView.baseFee, BlockRecord.nextBaseFee, agree.mp h]
  · simp [h, ChainView.baseFee, BlockRecord.nextBaseFee, mt agree.mpr h]

/-- The sender has at least the nonce of the transaction in the state of the future nonce.

The nonce of the transaction must be below the greatest nonce, which the state leaves alone. -/
theorem withFutureNonce_nonce (state : State.TransactionState) (sender : Address)
    (tx : Transaction)
    -- The nonce of the transaction is below the greatest nonce of EIP-2681.
    (below : tx.nonce.toNat < State.MAX_NONCE.toNat) :
    -- So the nonce of the transaction is never above that of the sender.
    tx.nonce.toNat ≤ ((withFutureNonce state sender tx).getAccount sender).nonce.toNat := by
  unfold withFutureNonce
  dsimp only
  split
  · rename_i hlt
    have hmax := hlt.2
    rw [State.MAX_NONCE_toNat] at hmax
    simp [State.TransactionState.getAccount,
      State.TransactionState.getAccountOptional_setAccount_self]
    omega
  · rename_i hnot
    omega

/-- Each code that names the condition of a failed check is in a group that the method lists.

It lies in the range of that group. -/
theorem rpcCode_mem {e : InclusionError} {c : ErrorCode} (h : rpcCode e = some c) :
    ∃ g ∈ submitErrorGroups, c ∈ g.errors ∧
      ∃ r, g.range = some r ∧ r.1 ≤ c.code ∧ c.code ≤ r.2 := by
  have hc : c ∈ [intrinsicGasTooLow, gasLimitAboveBlock, priorityFeeAboveCap, invalidSender,
      feeCapBelowBaseFee, nonceTooLow, nonceTooHigh, insufficientFunds] := by
    unfold rpcCode at h
    split at h <;> first | (cases h; simp; done) | cases h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Two failed checks with the same code are of the same kind. -/
theorem rpcCode_injective {e₁ e₂ : InclusionError} {c₁ c₂ : ErrorCode}
    (h₁ : rpcCode e₁ = some c₁) (h₂ : rpcCode e₂ = some c₂) (hc : c₁.code = c₂.code) :
    e₁.code = e₂.code := by
  unfold rpcCode at h₁ h₂
  split at h₁ <;> split at h₂ <;> cases h₁ <;> cases h₂
  all_goals first | rfl | (exfalso; revert hc; decide +kernel)

end EthLib.Execution.Rpc
