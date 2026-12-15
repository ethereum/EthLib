module

public import EthLib.Execution.FrameTransactions.Codec
public import EthLib.Execution.Transactions.Validity

/-!
# `Transactions.FrameGas`

The intrinsic gas and the call data floor of a frame transaction.

[EIP-8141][eip-8141] defines both.

The intrinsic gas prices the frame data by tokens, and the floor prices every encoded frame byte.

At the provisional fork, [EIP-8250][eip-8250] prices the nonce fields too.

Both read the transaction alone, and both are execution gas.

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#gas-accounting
[eip-8250]: https://github.com/ethereum/EIPs/blob/bdec619add117cc7d79d21a0d6551216016b4104/EIPS/eip-8250.md#transaction-payload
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

/-- The price of each nonce key: the cold read and the write of its slot.

It is `COLD_STORAGE_ACCESS + STORAGE_WRITE` of EIP-8250, that is 12100 gas. -/
def KEYED_NONCE_ACCESS_COST : Nat := COLD_STORAGE_ACCESS + STORAGE_WRITE

/-! ## The priced bytes -/

/-- The nonce fields as priced call data at `fork`: the encoded keys, then the encoded sequence.

Before the provisional fork they are not priced.

A single-use sequence with keys is signed but not priced.

It fails only when an encoding has `2^64` bytes or more. -/
def nonceCalldata (fork : Fork) (tx : FrameTransaction) : Except RlpError ByteArray := do
  -- EIP-8141, Gas Accounting: the intrinsic gas prices the frames and not the nonce fields.
  if fork < .provisional then return .empty
  -- EIP-8250, Transaction payload: the RLP of the keys, then the RLP of the sequence.
  let keys ← encode (Codec.toItem tx.nonceKeys)
  -- With keys, the single-use sequence is signed but not priced.
  if !tx.nonceKeys.isEmpty && tx.nonceSeq.toNat = MAX_NONCE_SEQ then return keys
  -- Any other sequence is priced.
  else return keys ++ (← encode (Codec.toItem tx.nonceSeq))

/-- The tokens of the data of a frame.

The proof of a proof frame counts 4 tokens per byte.

The signature hash commits only to the length of a proof, so its price reads only the length. -/
def frameDataTokens (frame : Frame) : Nat :=
  -- EIP-8141, Gas Accounting: the claim of a proof frame by its bytes, its proof as all nonzero.
  if frame.mode = .proof then
    calldataTokens (frame.data.extract 0 PROOF_CLAIM_LENGTH) +
      TX_DATA_TOKEN_STANDARD * (frame.data.size - PROOF_CLAIM_LENGTH)
  -- Else 1 token per zero byte and 4 per other byte.
  else calldataTokens frame.data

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

/-- The intrinsic gas that a frame transaction pays whatever its bytes.

It covers the base, the frames, the transfers and the nonce keys.

Before the provisional fork the static rules reject any nonce key. -/
def frameBaseGas (tx : FrameTransaction) : Nat :=
  -- EIP-8141, Gas Accounting: the base price, plus the price of each frame.
  FRAME_TX_INTRINSIC_COST + FRAME_TX_PER_FRAME_COST * tx.frames.length
    -- The price of each transfer.
    + TX_VALUE_COST * (tx.frames.filter (paysTransfer tx)).length
    -- EIP-8250: the access price of each nonce key, the key of value 0 included.
    + KEYED_NONCE_ACCESS_COST * tx.nonceKeys.length

/-- The floor gas that a frame transaction pays whatever its bytes.

It covers the base and the nonce keys, but not the frames or the transfers.

Before the provisional fork the static rules reject any nonce key. -/
def floorBaseGas (tx : FrameTransaction) : Nat :=
  -- EIP-8141, Gas Accounting: the base price alone.
  --
  -- The price of each frame and of each transfer is charged on the standard side only.
  FRAME_TX_INTRINSIC_COST
    -- EIP-8250: the access price of each nonce key, the key of value 0 included.
    + KEYED_NONCE_ACCESS_COST * tx.nonceKeys.length

/-- The number of bytes of the encoded frames: the content bytes of EIP-8141.

Each frame counts the length of its RLP, as the payload holds it, a proof included.

It fails only when a frame has no encoding. -/
def frameContentBytes : List Frame → Except RlpError Nat
  | [] => .ok 0
  -- EIP-8141, Gas Accounting: the length of the RLP of the frame, then that of the others.
  | frame :: rest => do
    let bytes ← encode frame.toItem
    return bytes.size + (← frameContentBytes rest)

/-- The intrinsic gas and the call data floor of a frame transaction at `fork`.

It fails only when a frame or the nonce fields have no encoding. -/
def frameIntrinsicGas (fork : Fork) (tx : FrameTransaction) :
    Except RlpError FrameIntrinsicGas := do
  let nonceData ← nonceCalldata fork tx
  let contentBytes ← frameContentBytes tx.frames
  -- The tokens priced by the intrinsic gas: the frame data and the nonce fields.
  let standardTokens := (tx.frames.map frameDataTokens).sum + calldataTokens nonceData
  -- EIP-7976: the floor counts 4 tokens for every priced byte.
  --
  -- From Glamsterdam that is 64 gas per byte, the floor gas per byte of EIP-8141.
  --
  -- The 4 tokens per byte reuse the gas price of a standard token, which is also 4.
  --
  -- EIP-8250 adds the nonce bytes to the floor tokens, which EIP-8141 no longer names.
  --
  -- EthLib reads that as 4 floor tokens per nonce byte, the price of every other floor byte.
  let floorTokens := TX_DATA_TOKEN_STANDARD * (contentBytes + nonceData.size)
  -- The intrinsic gas: the base, then 4 gas per standard token.
  return { execution := frameBaseGas tx + TX_DATA_TOKEN_STANDARD * standardTokens
           -- The call data floor: the base, then the floor price of the fork per floor token.
           calldataFloor := floorBaseGas tx + (gasSchedule fork).TX_DATA_TOKEN_FLOOR * floorTokens }

end EthLib.Execution.Transactions
