module

public import EthLib.Execution.Network.Pool
public import EthLib.Execution.Proofs.Transactions.EcdsaDisabled
public import EthLib.Execution.Proofs.Transactions.Inclusion
public import EthLib.Execution.Proofs.FrameTransactions.Codec

/-!
# Proofs: the pool of transactions

Every transaction that passes the block inclusion check passes pool admission at the same state.

The pool also allows future nonces.

From Hegotá, it rejects a transaction whose recovered sender has disabled ECDSA.

No transaction that a node may broadcast whole carries blobs, not even a frame transaction.
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Transactions

variable {fork : Fork} {chainId : UInt64} {state : TransactionState} {tx : Transaction}

/-- The pool accepts a transaction exactly when it passes its own checks and the sender checks.

Its nonce must be at least the sender's and the balance must cover the maximum fees and value.

From Hegotá the sender's code must also be available and must not disable ECDSA. -/
theorem admitToPool_eq_ok_iff {sender : Address} :
    admitToPool fork chainId state tx = .ok sender ↔
      ∃ gas, checkTransaction fork chainId tx = .ok (sender, gas) ∧
        (state.getAccount sender).nonce ≤ tx.nonce.toNat ∧
        tx.maxGasFee + tx.value.toNat ≤ (state.getAccount sender).balance.toNat ∧
        (fork ≥ .hegota → ∃ code, state.getCode (state.getAccount sender).codeHash = .ok code ∧
          Evm.isEcdsaDisabledDelegation code = false) := by
  have pass {c : Bool} {e : InclusionError} {u : Unit} : failIf c e = .ok u ↔ c = false := by
    cases c <;> simp [failIf]
  by_cases h : fork ≥ .hegota <;>
    simp [admitToPool, h, bind_ok_iff, mapError_ok_iff, map_ok_iff, pass, decide_eq_false_iff_not,
      Nat.not_lt, Prod.exists]
  · exact ⟨fun ⟨_, ht, hn, hb, code, hc, hd, rfl⟩ => ⟨ht, hn, hb, code, hc, hd⟩,
      fun ⟨ht, hn, hb, code, hc, hd⟩ => ⟨sender, ht, hn, hb, code, hc, hd, rfl⟩⟩
  · exact ⟨fun ⟨_, ht, hn, hb, rfl⟩ => ⟨ht, hn, hb⟩,
      fun ⟨ht, hn, hb⟩ => ⟨sender, ht, hn, hb, rfl⟩⟩

/-- From Hegotá, once the transaction, nonce and balance pass, only the sender's code remains.

The pool rejects exactly the 23-byte indicator of EIP-7851. -/
theorem admitToPool_eq_of_getCode {sender : Address} {gas : Nat} {code : ByteArray}
    (hf : fork ≥ .hegota) (ht : checkTransaction fork chainId tx = .ok (sender, gas))
    (hn : (state.getAccount sender).nonce ≤ tx.nonce.toNat)
    (hb : tx.maxGasFee + tx.value.toNat ≤ (state.getAccount sender).balance.toNat)
    (hc : state.getCode (state.getAccount sender).codeHash = .ok code) :
    admitToPool fork chainId state tx =
      if code.size = 23 ∧ code.extract 0 3 = ⟨#[0xef, 0x01, 0x01]⟩
      then .error (.senderNotEoa sender) else .ok sender := by
  have disabled : Evm.isEcdsaDisabledDelegation code = true ↔
      code.size = 23 ∧ code.extract 0 3 = ⟨#[0xef, 0x01, 0x01]⟩ := by
    simp only [Evm.isEcdsaDisabledDelegation, Bool.and_eq_true, decide_eq_true_eq]
    rfl
  by_cases h : Evm.isEcdsaDisabledDelegation code = true <;>
    simp [admitToPool, ht, Nat.not_lt.mpr hn, Nat.not_lt.mpr hb, hf, hc, failIf, Except.mapError,
      bind, Except.bind, pure, Except.pure, ← disabled, h]

/-- From Hegotá, if the earlier checks pass, a failed code read reports the sender's code hash. -/
theorem admitToPool_eq_missingCode {sender : Address} {gas : Nat} {error : State.StateError}
    (hf : fork ≥ .hegota) (ht : checkTransaction fork chainId tx = .ok (sender, gas))
    (hn : (state.getAccount sender).nonce ≤ tx.nonce.toNat)
    (hb : tx.maxGasFee + tx.value.toNat ≤ (state.getAccount sender).balance.toNat)
    (hc : state.getCode (state.getAccount sender).codeHash = .error error) :
    admitToPool fork chainId state tx =
      .error (.missingCode (state.getAccount sender).codeHash) := by
  simp [admitToPool, ht, Nat.not_lt.mpr hn, Nat.not_lt.mpr hb, hf, hc, failIf, Except.mapError,
    bind, Except.bind]

/-- A transaction that may enter the next block at a state is kept by a pool at that state.

So a pool never refuses what the next block could include. -/
theorem admitToPool_of_checkInclusion {env : Evm.BlockEnvironment fork} {used : BlockGas}
    {included : Included} (h : checkInclusion chainId env used state tx = .ok included) :
    admitToPool fork chainId state tx = .ok included.sender := by
  obtain ⟨run, rfl⟩ := checkInclusion_steps h
  -- The transaction alone passes, with the sender and the intrinsic gas of the block's check.
  have alone : checkTransaction fork chainId tx = .ok (run.sender, run.intrinsicGas) :=
    checkTransaction_eq_ok_iff.mpr ⟨run.chainOk, run.senderOk, run.intrinsicGasOk, run.contentsOk⟩
  -- The result holds the sender of the run.
  dsimp only [CheckInclusionRun.result]
  refine admitToPool_eq_ok_iff.mpr ⟨_, alone, Nat.le_of_eq run.nonceOk.symm, run.balanceOk, fun _ =>
    ⟨run.code, run.codeOk, ?_⟩⟩
  -- A disabled key would have failed the block's check of the sender.
  exact Bool.eq_false_iff.mpr fun hd =>
    checkSender_ne_ok_of_isEcdsaDisabledDelegation run.codeOk hd false run.checkSender_ok

/-- A transaction that the pool keeps, with a nonce ahead of its sender's, enters no block yet.

A block needs the nonce of the sender at that state, while the pool takes any nonce from it on. -/
theorem admitToPool_future_nonce {sender : Address}
    (h : admitToPool fork chainId state tx = .ok sender)
    (ahead : (state.getAccount sender).nonce < tx.nonce.toNat)
    (env : Evm.BlockEnvironment fork) (used : BlockGas) (included : Included) :
    checkInclusion chainId env used state tx ≠ .ok included := by
  intro hIncluded
  -- The pool names the sender that the block's check names.
  have same := admitToPool_of_checkInclusion hIncluded
  rw [h] at same
  cases same
  obtain ⟨run, rfl⟩ := checkInclusion_steps hIncluded
  have hNonce := run.nonceOk
  -- The result holds the sender of the run.
  dsimp only [CheckInclusionRun.result] at ahead
  omega

/-- A node disconnects a peer only for a transaction of a type that no fork defines. -/
theorem peerAction_eq_disconnect_iff {error : InclusionError} :
    peerAction error = .disconnect ↔
      ∃ type, error = .transaction (.unsupportedType type) ∧ typeFork type = none := by
  cases error with
  | transaction e =>
    cases e with
    | unsupportedType type => cases h : typeFork type <;> simp [peerAction, h]
    | _ => simp [peerAction]
  | _ => simp [peerAction]

/-- The transactions that a node may send whole hold no blob transaction. -/
theorem transactions_no_blob (txs : List Transaction) :
    ∀ tx ∈ txs.filter mayBroadcastWhole, ∀ blob, tx ≠ .blob blob := by
  intro tx member blob same
  subst same
  simp [mayBroadcastWhole, mayBroadcastType, Transaction.type, BLOB_TX_TYPE] at member

/-- The transactions that a node may send whole carry no blobs. -/
theorem blobHashes_of_mayBroadcastWhole {tx : Transaction} (h : mayBroadcastWhole tx = true) :
    tx.blobHashes = [] := by
  cases tx <;> simp_all [mayBroadcastWhole, mayBroadcastType, Transaction.type, BLOB_TX_TYPE,
    Transaction.blobHashes, List.isEmpty_iff]

/-- The wire form of a transaction may go whole exactly when the transaction may.

The fork must have the kind of the transaction. -/
theorem mayBroadcastWire_of_encodeTransaction {fork : Fork} {t : Transaction}
    {bytes raw : ByteArray} (h : encodeTransaction t = .ok bytes) (hFork : t.typeAddedAt ≤ fork) :
    mayBroadcastWire fork ⟨.bytes bytes, raw⟩ = mayBroadcastWhole t := by
  -- A frame transaction: the payload after its type decodes back to it at the fork.
  cases t with
  | frame f =>
    simp only [encodeTransaction, map_ok_iff] at h
    obtain ⟨payload, hp, rfl⟩ := h
    have hget : (typedBytes FrameTransactions.FRAME_TX_TYPE payload).data[0]? =
        some FRAME_TX_TYPE := by
      simp only [typedBytes, ByteArray.data_append]
      rw [Array.getElem?_append_left (by simp)]
      rfl
    have hegota : Fork.hegota ≤ fork := Nat.le_trans (hegota_le_frameFork f) hFork
    have hd : Transactions.decodeFramePayload fork payload = .ok f :=
      (decodeFramePayload_eq_ok_iff hegota).mpr ⟨hp, hFork⟩
    simp only [mayBroadcastWire, hget, hegota, true_and, ↓reduceIte, extract_typedBytes,
      mayBroadcastFrame, hd, mayBroadcastWhole]
  | _ =>
  obtain ⟨h0, hLegacy, hTyped⟩ := encodeTransaction_head h
  have hget : bytes.data[0]? = some bytes[0] := Array.getElem?_eq_getElem (by simpa using h0)
  -- The first byte is not the frame type: a legacy one is at least `0xc0`, a typed one below 6.
  have hne : bytes[0] ≠ FRAME_TX_TYPE := by
    first
    | (have := hLegacy.mp rfl
       intro e
       rw [e] at this
       exact absurd this (by decide))
    | (rw [hTyped (by simp [Transaction.type])]
       simp [Transaction.type, FRAME_TX_TYPE, FrameTransactions.FRAME_TX_TYPE])
  have hiff := type_eq_three_iff_of_encodeTransaction h
  rw [hget, Option.some.injEq] at hiff
  simp only [mayBroadcastWire, mayBroadcastWhole, mayBroadcastType, hget, hne, and_false,
    ↓reduceIte]
  -- Both sides compare a type with 3, and the two types are 3 together.
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, BLOB_TX_TYPE]
  exact not_congr hiff.symm

end EthLib.Execution.Network
