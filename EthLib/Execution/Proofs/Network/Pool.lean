module

public import EthLib.Execution.Network.Pool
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
        (state.getAccount sender).nonce ≤ tx.nonce.toNat ∧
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
      have fresh : ¬ tx.nonce.toNat < (state.getAccount sender).nonce := by omega
      have funded : ¬ (state.getAccount sender).balance.toNat < tx.maxGasFee + tx.value.toNat := by
        omega
      simp [fresh, funded]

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

/-- The wire form of a transaction may go whole exactly when the transaction may. -/
theorem mayBroadcastWire_of_encodeTransaction {t : Transaction} {bytes raw : ByteArray}
    (h : encodeTransaction t = .ok bytes) :
    mayBroadcastWire ⟨.bytes bytes, raw⟩ = mayBroadcastWhole t := by
  obtain ⟨h0, -, -⟩ := encodeTransaction_head h
  have hget : bytes.data[0]? = some bytes[0] := Array.getElem?_eq_getElem (by simpa using h0)
  have hiff := type_eq_three_iff_of_encodeTransaction h
  rw [hget, Option.some.injEq] at hiff
  simp only [mayBroadcastWire, mayBroadcastWhole, mayBroadcastType, hget]
  -- Both sides compare a type with 3, and the two types are 3 together.
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, BLOB_TX_TYPE]
  exact not_congr hiff.symm

end EthLib.Execution.Network
