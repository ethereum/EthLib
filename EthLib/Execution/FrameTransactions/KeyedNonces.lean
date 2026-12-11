module

public import EthLib.Execution.FrameTransactions.Errors
public import EthLib.Execution.FrameTransactions.Types
public import EthLib.Execution.State.Tracker

/-!
# `FrameTransactions.KeyedNonces`

The nonces of a frame transaction: the account nonce, or keyed sequences in the nonce manager.

[EIP-8250][eip-8250] defines the slots, the stateful check and the consumption.

The protocol reads and writes the slots outside the access lists and outside `SSTORE` pricing.

The block access list still records them as ordinary storage.

[eip-8250]: https://github.com/ethereum/EIPs/blob/bdec619add117cc7d79d21a0d6551216016b4104/EIPS/eip-8250.md#nonce-state
-/

@[expose] public section

namespace EthLib.Execution.FrameTransactions

open EthLib.Base
open EthLib.Execution.State

/-- The slot of the nonce manager that holds the sequence of a sender for a key. -/
def nonceSlot (sender : Address) (key : U256) : Bytes32 :=
  -- EIP-8250, Nonce state: the Keccak-256 hash of the 32-byte sender, then the 32-byte key.
  Cryptography.Hash.Keccak.keccak256
    ⟨(sender.toU256.toBeBytes.toArray ++ key.toBeBytes.toArray)⟩

/-- The current sequence of a sender for a key: the word of its slot, where an absent slot is 0. -/
def currentNonceSeq (state : TransactionState) (sender : Address) (key : U256) : Nat :=
  (state.getStorage NONCE_MANAGER (nonceSlot sender key)).toNat

/-- The state with a read of the slot of each key recorded, for the block access list. -/
def recordNonceReads (state : TransactionState) (sender : Address) (keys : List U256) :
    TransactionState :=
  keys.foldl (fun s key => s.recordStorageRead NONCE_MANAGER (nonceSlot sender key)) state

/-- Check that a domain holds the sequence of the transaction. -/
def checkSequence (current seq : Nat) : Except NonceError Unit :=
  if seq < current then .error (.tooLow current seq)
  else if current < seq then .error (.tooHigh current seq)
  else .ok ()

/-- Check the nonce domain of a frame transaction against its sequence, before any frame runs.

It returns the state with the reads that the check makes. -/
def checkNonceSet (state : TransactionState) (tx : FrameTransaction) :
    Except NonceError TransactionState := do
  -- EIP-8250, Stateful validity: no keys selects the account nonce, which must equal the sequence.
  if tx.nonceKeys.isEmpty then
    checkSequence (state.getAccount tx.sender).nonce tx.nonceSeq.toNat
    return state.recordAccountRead tx.sender
  for key in tx.nonceKeys do
    let current := currentNonceSeq state tx.sender key
    -- The single-use sequence asks that every key is unused.
    if tx.nonceSeq.toNat = MAX_NONCE_SEQ then
      unless current = 0 do throw (.keyUsed current)
    -- Any other sequence asks that every key holds it.
    else checkSequence current tx.nonceSeq.toNat
  return recordNonceReads state tx.sender tx.nonceKeys

/-- The number of selected keys still unused, each of which the consumption creates. -/
def countFirstUses (state : TransactionState) (tx : FrameTransaction) : Nat :=
  -- EIP-8250, Nonce consumption: the selected slots whose value is 0.
  (tx.nonceKeys.filter fun key => currentNonceSeq state tx.sender key = 0).length

/-- Consume the nonce domain of a frame transaction, once, on payment approval.

No keys adds one to the account nonce, whatever it holds now.

Keys write the sequence plus one, or the single-use sequence itself, into each slot.

It fails when the nonce manager has no account, a case that EIP-8250 leaves undefined. -/
def consumeNonceSet (fork : Fork) (state : TransactionState) (tx : FrameTransaction) :
    Except StateError TransactionState := do
  -- EIP-8250, Nonce consumption: with no keys, the account nonce of the sender grows by one.
  if tx.nonceKeys.isEmpty then return ← state.incrementNonce fork tx.sender
  -- With keys, each slot gets `2^64 - 1` for the single-use sequence, else the sequence plus one.
  let consumed : Nat :=
    if tx.nonceSeq.toNat = MAX_NONCE_SEQ then MAX_NONCE_SEQ else tx.nonceSeq.toNat + 1
  tx.nonceKeys.foldlM
    (fun s key => s.setStorage NONCE_MANAGER (nonceSlot tx.sender key) (BitVec.ofNat 256 consumed))
    state

end EthLib.Execution.FrameTransactions
