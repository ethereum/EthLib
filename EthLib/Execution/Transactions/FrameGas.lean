module

public import EthLib.Execution.FrameTransactions.Codec
public import EthLib.Execution.Transactions.Validity

/-!
# `Transactions.FrameGas`

The intrinsic gas and the call data floor of a frame transaction.

[EIP-8141][eip-8141] defines both.

The intrinsic gas prices the frame data by tokens, and the floor prices every encoded frame byte.

Both read the transaction alone, and both are execution gas.

[eip-8141]: https://github.com/ethereum/EIPs/blob/cd68a8f704038dd75361225044e852582f1d4ed1/EIPS/eip-8141.md#gas-accounting
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.FrameTransactions
open EthLib.Serialization.Rlp

/-! ## Prices -/

/-- The base price of a frame transaction: `FRAME_TX_INTRINSIC_COST` of EIP-8141.

It is the 12000-gas base of EIP-2780 less the 3000 gas of one ECDSA recovery.

A frame pays for recovery when it verifies a signature. -/
def FRAME_TX_INTRINSIC_COST : Nat := 9000

/-- The price of each frame: `FRAME_TX_PER_FRAME_COST` of EIP-8141. -/
def FRAME_TX_PER_FRAME_COST : Nat := 475

/-! ## The priced bytes -/

/-- The tokens of the data of a frame.

The proof of a proof frame counts 4 tokens per byte.

The signature hash commits only to the length of a proof, so its price reads only the length. -/
def frameDataTokens (frame : Frame) : Nat :=
  -- EIP-8141, Gas Accounting: the claim of a proof frame by its bytes, its proof as all nonzero.
  if frame.mode = .proof then
    calldataTokens frame.claim + TX_DATA_TOKEN_STANDARD * frame.proof.size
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
  /-- The intrinsic gas of EIP-8141. -/
  execution : Nat
  /-- The call data floor of EIP-8141. -/
  calldataFloor : Nat
  deriving DecidableEq, Repr

/-- The intrinsic gas that a frame transaction pays whatever its bytes.

It covers the base, the frames and the transfers. -/
def frameBaseGas (tx : FrameTransaction) : Nat :=
  -- EIP-8141, Gas Accounting: the base price, plus the price of each frame.
  FRAME_TX_INTRINSIC_COST + FRAME_TX_PER_FRAME_COST * tx.frames.length
    -- The price of each transfer.
    + TX_VALUE_COST * (tx.frames.filter (paysTransfer tx)).length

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

It fails only when a frame has no encoding. -/
def frameIntrinsicGas (fork : Fork) (tx : FrameTransaction) :
    Except RlpError FrameIntrinsicGas := do
  let contentBytes ← frameContentBytes tx.frames
  -- The tokens priced by the intrinsic gas: the frame data.
  let standardTokens := (tx.frames.map frameDataTokens).sum
  -- EIP-7976: the floor counts 4 tokens for every priced byte.
  --
  -- From Glamsterdam that is 64 gas per byte, the floor gas per byte of EIP-8141.
  --
  -- The 4 tokens per byte reuse the gas price of a standard token, which is also 4.
  let floorTokens := TX_DATA_TOKEN_STANDARD * contentBytes
  -- The intrinsic gas: the base, then 4 gas per standard token.
  return { execution := frameBaseGas tx + TX_DATA_TOKEN_STANDARD * standardTokens
           -- The call data floor: the base alone, then the floor price of the fork per floor token.
           calldataFloor :=
             FRAME_TX_INTRINSIC_COST + (gasSchedule fork).TX_DATA_TOKEN_FLOOR * floorTokens }

end EthLib.Execution.Transactions
