module

public import EthLib.Execution.FrameTransactions.Codec
public import EthLib.Execution.Transactions.Validity

/-!
# `Transactions.FrameGas`

The intrinsic gas and the call data floor of a frame transaction.

[EIP-8141][eip-8141] defines both, and [EIP-8250][eip-8250] adds the nonce fields to them.

Both read the transaction alone, and both are execution gas.

[eip-8141]: https://github.com/ethereum/EIPs/blob/f1bcca1b56ee91fe115d2a8d8fd731fd6ca38bb3/EIPS/eip-8141.md#gas-accounting
[eip-8250]: https://github.com/ethereum/EIPs/blob/247fb3ff622b0f7b652bdfcb8d58d20170b51e89/EIPS/eip-8250.md#transaction-payload
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.FrameTransactions
open EthLib.Serialization.Rlp

/-! ## Prices -/

/-- The base price of a frame transaction: `FRAME_TX_INTRINSIC_COST` of EIP-8141. -/
def FRAME_TX_INTRINSIC_COST : Nat := 12000

/-- The price of each frame: `FRAME_TX_PER_FRAME_COST` of EIP-8141. -/
def FRAME_TX_PER_FRAME_COST : Nat := 475

/-- The price to check one signature entry, by its scheme. -/
def signatureGas : SignatureScheme → Nat
  -- EIP-8141, Transaction Signatures: 100, 2800 and 6700 gas.
  | .arbitrary => 100
  | .secp256k1 => 2800
  | .p256 => 6700

/-- The price of each nonce key: the cold read and the write of its slot.

It is `COLD_STORAGE_ACCESS + STORAGE_WRITE` of EIP-8250, that is 12100 gas. -/
def KEYED_NONCE_ACCESS_COST : Nat := COLD_STORAGE_ACCESS + STORAGE_WRITE

/-! ## The priced bytes -/

/-- The nonce fields as priced call data: the encoded keys, then the encoded sequence.

A single-use sequence with keys is signed but not priced.

It fails only when an encoding has `2^64` bytes or more. -/
def nonceCalldata (tx : FrameTransaction) : Except RlpError ByteArray := do
  -- EIP-8250, Transaction payload: the RLP of the keys, then the RLP of the sequence.
  let keys ← encode (Codec.toItem tx.nonceKeys)
  -- With keys, the single-use sequence is signed but not priced.
  if !tx.nonceKeys.isEmpty && tx.nonceSeq.toNat = MAX_NONCE_SEQ then return keys
  -- Any other sequence is priced.
  else return keys ++ (← encode (Codec.toItem tx.nonceSeq))

/-- The tokens of the signature bytes of an entry.

An entry over the canonical hash counts 4 tokens per byte.

The hash commits only to the length of those bytes, so their price reads only the length. -/
def signatureBytesTokens (s : FrameSignature) : Nat :=
  -- EIP-8141, Gas Accounting: over the canonical hash, 4 tokens per byte.
  if s.message.isNone then TX_DATA_TOKEN_STANDARD * s.signature.size
  -- Else 1 token per zero byte and 4 per other byte.
  else tokens s.signature

/-- The message of an entry as priced bytes: empty, or the 32 bytes of the digest. -/
def messageBytes (s : FrameSignature) : ByteArray :=
  match s.message with
  | none => .empty
  | some m => ⟨m.toArray⟩

/-- The tokens of the priced bytes of an entry: its signer, its message and its signature. -/
def signatureTokens (s : FrameSignature) : Nat :=
  -- EIP-8141: the tokens of the signer, of the message, then of the signature bytes.
  tokens s.signer + tokens (messageBytes s) + signatureBytesTokens s

/-- The number of priced bytes of an entry. -/
def signaturePricedSize (s : FrameSignature) : Nat :=
  s.signer.size + (messageBytes s).size + s.signature.size

/-- Whether a frame pays for a transfer: it sends value to a target other than the sender. -/
def paysTransfer (tx : FrameTransaction) (frame : Frame) : Bool :=
  -- EIP-8141: a nonzero value sent to an explicit target other than the sender.
  frame.value ≠ 0 && match frame.target with
    | some target => target ≠ tx.sender
    | none => false

/-! ## The intrinsic gas -/

/-- The intrinsic gas and the call data floor of a frame transaction, both execution gas. -/
structure FrameIntrinsicGas where
  /-- The intrinsic gas of EIP-8141, with the nonce terms of EIP-8250. -/
  execution : Nat
  /-- The call data floor of EIP-8141, with the nonce terms of EIP-8250. -/
  calldataFloor : Nat
  deriving DecidableEq, Repr

/-- The gas that a frame transaction pays whatever its bytes.

It covers the base, the frames, the signature checks, the transfers and the nonce keys. -/
def frameBaseGas (tx : FrameTransaction) : Nat :=
  -- EIP-8141, Gas Accounting: the base price, plus the price of each frame.
  FRAME_TX_INTRINSIC_COST + FRAME_TX_PER_FRAME_COST * tx.frames.length
    -- The price of each signature check.
    + (tx.signatures.map fun s => signatureGas s.scheme).sum
    -- The price of each transfer.
    + TX_VALUE_COST * (tx.frames.filter (paysTransfer tx)).length
    -- EIP-8250: the access price of each nonce key, the key of value 0 included.
    + KEYED_NONCE_ACCESS_COST * tx.nonceKeys.length

/-- The intrinsic gas and the call data floor of a frame transaction at `fork`.

It fails only when the nonce fields have no encoding. -/
def frameIntrinsicGas (fork : Fork) (tx : FrameTransaction) :
    Except RlpError FrameIntrinsicGas := do
  let nonceData ← nonceCalldata tx
  -- The tokens priced by the intrinsic gas: the frame data, the entries and the nonce fields.
  let standardTokens := (tx.frames.map fun f => tokens f.data).sum
    + (tx.signatures.map signatureTokens).sum + tokens nonceData
  -- EIP-7976: the floor counts 4 tokens for every priced byte.
  let floorTokens := TX_DATA_TOKEN_STANDARD * ((tx.frames.map fun f => f.data.size).sum
    + (tx.signatures.map signaturePricedSize).sum + nonceData.size)
  -- The intrinsic gas: the base, then 4 gas per standard token.
  return { execution := frameBaseGas tx + TX_DATA_TOKEN_STANDARD * standardTokens
           -- The call data floor: the base, then the floor price of the fork per floor token.
           calldataFloor := frameBaseGas tx + (gasSchedule fork).TX_DATA_TOKEN_FLOOR * floorTokens }

end EthLib.Execution.Transactions
