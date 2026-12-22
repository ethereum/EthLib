module

public import EthLib.Execution.Network.Pool
public import EthLib.Execution.Proofs.State.Credited
public import EthLib.Execution.Proofs.Transactions.Inclusion

/-!
# Proofs: the pool of transactions

A node keeps a transaction exactly when three things hold:

- it passes the checks of a transaction alone;
- its nonce is at least that of its sender;
- its sender holds its cost.

So the pool keeps each transaction that the next block could include.

It also keeps a transaction whose nonce is ahead of its sender's, which no block can include yet.

A Transactions message built from the transactions that may go whole holds no blob transaction.
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Transactions

variable {fork : Fork} {chainId : UInt64} {state : TransactionState} {tx : Transaction}

/-- A node keeps a transaction exactly when three things hold.

The transaction alone passes, and names its sender.

Its nonce is at least the nonce of the sender.

The sender holds the most it can cost, with the value it sends. -/
theorem admitToPool_eq_ok_iff {sender : Address} :
    admitToPool fork chainId state tx = .ok sender ↔
      ∃ gas, checkTransaction fork chainId tx = .ok (sender, gas) ∧
        (state.getAccount sender).nonce.toNat ≤ tx.nonce.toNat ∧
        tx.maxGasFee + tx.value.toNat ≤ (state.getAccount sender).balance.toNat := by
  unfold admitToPool
  cases hc : checkTransaction fork chainId tx with
  | error e => simp [Except.mapError, bind, Except.bind]
  | ok p =>
    obtain ⟨s, g⟩ := p
    simp only [Except.mapError, bind, Except.bind, failIf, pure, Except.pure]
    constructor
    · intro h
      split at h
      · cases h
      split at h
      · cases h
      cases h
      exact ⟨g, rfl, by simp_all, by simp_all⟩
    · rintro ⟨g', hp, hn, hb⟩
      cases hp
      have fresh : ¬ tx.nonce.toNat < (state.getAccount sender).nonce.toNat := by omega
      have funded : ¬ (state.getAccount sender).balance.toNat < tx.maxGasFee + tx.value.toNat := by
        omega
      simp [fresh, funded]

/-- A transaction that a pool keeps at a state is kept at any state that only credits its sender.

The two states are read at the same fork and for the same chain. -/
theorem admitToPool_of_onlyCredited {later : TransactionState} {sender : Address}
    (h : admitToPool fork chainId state tx = .ok sender)
    (credited : (state.getAccount sender).OnlyCredited (later.getAccount sender)) :
    admitToPool fork chainId later tx = .ok sender := by
  obtain ⟨gas, alone, fresh, funds⟩ := admitToPool_eq_ok_iff.mp h
  exact admitToPool_eq_ok_iff.mpr ⟨gas, alone, credited.nonce ▸ fresh,
    Nat.le_trans funds (BitVec.le_def.mp credited.balance)⟩

/-- A transaction that may enter the next block at a state is kept by a pool at that state.

So a pool never refuses what the next block could include. -/
theorem admitToPool_of_checkInclusion {env : Evm.BlockEnvironment fork} {used : BlockGas}
    {included : Included} (h : checkInclusion chainId env used state tx = .ok included) :
    admitToPool fork chainId state tx = .ok included.sender := by
  obtain ⟨run, rfl⟩ := checkInclusion_steps h
  -- The transaction alone passes, with the sender and the intrinsic gas of the block's check.
  have alone : checkTransaction fork chainId tx = .ok (run.sender, run.intrinsicGas) := by
    simp [checkTransaction, run.chainOk, run.senderOk, run.intrinsicGasOk, run.contentsOk, bind,
      Except.bind, pure, Except.pure]
  -- The result holds the sender of the run.
  dsimp only [CheckInclusionRun.result]
  exact admitToPool_eq_ok_iff.mpr ⟨_, alone, by have := run.nonceOk; omega, run.balanceOk⟩

/-- A transaction that the pool keeps, with a nonce ahead of its sender's, enters no block yet.

A block needs the nonce of the sender at that state, while the pool takes any nonce from it on. -/
theorem admitToPool_future_nonce {sender : Address}
    (h : admitToPool fork chainId state tx = .ok sender)
    (ahead : (state.getAccount sender).nonce.toNat < tx.nonce.toNat)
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

/-- A node disconnects a peer only for a type byte that no fork defines: 0, or no type's byte. -/
theorem peerAction_eq_disconnect_iff {error : InclusionError} :
    peerAction error = .disconnect ↔
      ∃ type, error = .transaction (.unsupportedType type) ∧
        (type = 0 ∨ TxType.ofByte? type = none) := by
  cases error with
  | transaction e =>
    cases e with
    | unsupportedType type =>
      cases h : TxType.ofByte? type with
      | none => simp [peerAction, h]
      | some t =>
        obtain rfl := TxType.ofByte?_eq_some_iff.mp h
        cases t <;> simp [peerAction, TxType.ofByte?_toByte] <;> decide
    | _ => simp [peerAction]
  | _ => simp [peerAction]

/-- The transactions that a node may send whole hold no blob transaction. -/
theorem transactions_no_blob (txs : List Transaction) :
    ∀ tx ∈ txs.filter mayBroadcastWhole, ∀ blob, tx ≠ .blob blob := by
  intro tx member blob same
  subst same
  simp [mayBroadcastWhole, mayBroadcastType, Transaction.type] at member

/-- The wire form of a transaction may go whole exactly when the transaction may. -/
theorem mayBroadcastWire_of_encodeTransaction {t : Transaction} {bytes raw : ByteArray}
    (h : encodeTransaction t = .ok bytes) :
    mayBroadcastWire ⟨.bytes bytes, raw⟩ = mayBroadcastWhole t := by
  obtain ⟨h0, hLegacy, hTyped⟩ := encodeTransaction_head h
  have hget : bytes.data[0]? = some bytes[0] := Array.getElem?_eq_getElem (by simpa using h0)
  simp only [mayBroadcastWire, mayBroadcastWhole, hget]
  by_cases hl : t.type = .legacy
  · -- A legacy transaction starts with a byte of no type, and it is no blob transaction.
    have hNone := TxType.ofByte?_eq_none_of_le
      (UInt8.le_trans (by decide : (0x80 : UInt8) ≤ 0xc0) (hLegacy.mp hl))
    rw [hNone, hl]
    rfl
  · -- A typed transaction starts with the byte of its type.
    rw [hTyped hl, TxType.ofByte?_toByte]
    rfl

end EthLib.Execution.Network
