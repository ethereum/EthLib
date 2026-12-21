module

public import EthLib.Execution.Rpc.Methods
public import EthLib.Execution.Proofs.State.Tracker
public import EthLib.Execution.Proofs.Rpc.Errors
public import EthLib.Execution.Proofs.Transactions.Envelope
public import EthLib.Execution.Proofs.Transactions.Network

/-!
# Proofs: the submission of a raw transaction

From Dencun, a blob transaction is read only in its network form.

The hash that a submission returns is the hash of the transaction that its raw form holds.

A network form is accepted only when its blobs pass their checks, KZG proofs included.

The next block in which a transaction is checked has the next base fee of the fee history.

A future nonce never fails the checks of the nonce.

The code of a failed check is in a group that the method lists.

It lies in the range of that group.

Two failed checks get the same code only when they are of the same kind.
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Transactions
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- The raw form decodes to a network form exactly when the decoder of that form reads it.

It decodes to a plain form exactly when the decoder of a block reads a transaction from it.

That transaction is never a blob transaction.
-/
theorem decodeRawTransaction_eq_ok_iff (fork : Fork) (bytes : ByteArray) (raw : RawTransaction) :
    decodeRawTransaction fork bytes = .ok raw ↔
      match raw with
      | .plain tx => decodeTransaction fork bytes = .ok tx ∧ tx.type ≠ .blob
      | .network w => decodeNetwork fork bytes = .ok w := by
  -- A decoded transaction is a blob transaction exactly when its first byte is 3.
  have head {tx : Transaction} (h : decodeTransaction fork bytes = .ok tx) :
      tx.type = .blob ↔ bytes.data[0]? = some 3 :=
    type_eq_blob_iff_of_encodeTransaction (encodeTransaction_of_decodeTransaction h).1
  -- Bytes that decode to a network form start with 3, and the fork is from Dencun.
  have net {w : NetworkBlobTransaction} (h : decodeNetwork fork bytes = .ok w) :
      bytes.data[0]? = some 3 ∧ .dencun ≤ fork :=
    ⟨getElem?_zero_of_decodeNetwork h, ((decodeNetwork_eq_ok_iff _ _ _).mp h).1⟩
  by_cases hc : bytes.data[0]? = some 3 ∧ .dencun ≤ fork
  · -- Under the guard, a decoded block transaction starts with 3, so it is a blob transaction.
    simp only [decodeRawTransaction, hc, and_self, ↓reduceIte]
    cases raw with
    | plain tx =>
      simp only [map_ok_iff, reduceCtorEq, and_false, exists_false, false_iff, not_and,
        Decidable.not_not]
      exact fun h => (head h).mpr hc.1
    | network w =>
      simp only [map_ok_iff, RawTransaction.network.injEq, exists_eq_right]
  · simp only [decodeRawTransaction, hc, ↓reduceIte, mapError_ok_iff]
    cases raw with
    | plain tx =>
      simp only [map_ok_iff, RawTransaction.plain.injEq, exists_eq_right]
      refine ⟨fun h => ⟨h, fun h3 => hc ⟨(head h).mp h3, ?_⟩⟩, fun h => h.1⟩
      -- A blob transaction decodes only from Dencun, so the guard would have held.
      have hFork := (encodeTransaction_of_decodeTransaction h).2
      have : tx.type.since = .dencun := by rw [h3]; rfl
      exact this ▸ hFork
    | network w =>
      simp only [map_ok_iff, reduceCtorEq, and_false, exists_false, false_iff]
      exact fun h => hc (net h)

/-- The hash of an accepted submission is the hash of the transaction of its raw form.

That transaction leaves out the blobs, the commitments and the proofs of a network form. -/
theorem ChainView.sendRawTransaction_hash {v : ChainView} {bytes : ByteArray} {h : Hash32}
    (hok : v.sendRawTransaction bytes = .ok h) :
    ∃ raw, decodeRawTransaction (v.head.submissionFork v.config) bytes = .ok raw ∧
      transactionHash raw.tx = .ok h := by
  unfold ChainView.sendRawTransaction at hok
  simp only [Except.mapError, bind, Except.bind] at hok
  rcases hd : decodeRawTransaction (v.head.submissionFork v.config) bytes with e | raw
  · rw [hd] at hok
    simp at hok
  · refine ⟨raw, rfl, ?_⟩
    rw [hd] at hok
    rcases raw with tx | w <;> dsimp only [RawTransaction.tx] at hok ⊢
    · repeat' (split at hok)
      all_goals first | (cases hok; done) | (cases hok; assumption)
    · rcases hv : validateNetwork v.kzgSetup (v.head.submissionFork v.config) w with e | u <;>
        rw [hv] at hok
      · cases hok
      · dsimp only at hok
        repeat' (split at hok)
        all_goals first | (cases hok; done) | (cases hok; assumption)

/-- A network form is accepted only when its counts, its versioned hashes and its proofs pass. -/
theorem ChainView.validateNetwork_of_sendRawTransaction {v : ChainView} {bytes : ByteArray}
    {h : Hash32} {w : NetworkBlobTransaction} (hok : v.sendRawTransaction bytes = .ok h)
    (hd : decodeRawTransaction (v.head.submissionFork v.config) bytes = .ok (.network w)) :
    validateNetwork v.kzgSetup (v.head.submissionFork v.config) w = .ok () := by
  unfold ChainView.sendRawTransaction at hok
  simp only [Except.mapError, bind, Except.bind, hd] at hok
  rcases hv : validateNetwork v.kzgSetup (v.head.submissionFork v.config) w with e | u
  · rw [hv] at hok
    cases hok
  · rfl

/-- A network form is accepted only when its KZG proofs verify. -/
theorem ChainView.proofsVerify_of_sendRawTransaction {v : ChainView} {bytes : ByteArray}
    {h : Hash32} {w : NetworkBlobTransaction} (hok : v.sendRawTransaction bytes = .ok h)
    (hd : decodeRawTransaction (v.head.submissionFork v.config) bytes = .ok (.network w)) :
    proofsVerify v.kzgSetup (v.head.submissionFork v.config) w = .ok true :=
  ((validateNetwork_eq_ok_iff _ _ _).mp (validateNetwork_of_sendRawTransaction hok hd)).2.2

/-- An accepted submission whose first byte is not 3 has the Keccak-256 hash of its bytes.

Only a blob transaction, of type 3, comes in a network form. -/
theorem ChainView.sendRawTransaction_keccak {v : ChainView} {bytes : ByteArray} {h : Hash32}
    (hok : v.sendRawTransaction bytes = .ok h) (hType : bytes.data[0]? ≠ some 3) :
    h = keccak256 bytes := by
  obtain ⟨raw, hd, hh⟩ := ChainView.sendRawTransaction_hash hok
  unfold decodeRawTransaction at hd
  simp only [hType, false_and, ite_false] at hd
  rcases hdt : decodeTransaction (v.head.submissionFork v.config) bytes with e | t
  · rw [hdt] at hd
    cases hd
  · rw [hdt] at hd
    cases hd
    have he := (encodeTransaction_of_decodeTransaction hdt).1
    simp only [RawTransaction.tx, transactionHash, he] at hh
    cases hh
    rfl

/-- The method answers `eth_sendRawTransaction` with the hash of the bytes that it reads. -/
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
    (guard : tx.nonce.toNat < State.MAX_NONCE.toNat) :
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
  split at h₁ <;> split at h₂ <;>
    first | (cases h₁; cases h₂) | cases h₁ | cases h₂
  all_goals first | rfl | (exfalso; revert hc; decide +kernel)

end EthLib.Execution.Rpc
