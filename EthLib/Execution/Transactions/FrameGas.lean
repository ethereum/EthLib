module

public import EthLib.Execution.Evm.ProtocolVerifiers
public import EthLib.Execution.FrameTransactions.Codec
public import EthLib.Execution.Transactions.Validity

/-!
# `Transactions.FrameGas`

The intrinsic gas and the call data floor of a frame transaction.

[EIP-8141][eip-8141] defines both.

The intrinsic gas prices the frame data by tokens, and the floor prices every encoded frame byte.

Both read the transaction alone, and both are execution gas.

[eip-8141]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#gas-accounting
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

/-- The floor price of a protocol verifier's proof byte: `PROOF_FLOOR_GAS_PER_BYTE` of EIP-8141. -/
-- EIP-8141, Floor over frames: such a verifier accepts only valid proofs of one length.
--
-- So these bytes cannot carry arbitrary data.
--
-- The lower price still bounds the bytes of a block, the other purpose of the floor.
def PROOF_FLOOR_GAS_PER_BYTE : Nat := 48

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

/-- The proof bytes that pay the lower floor price, from Hegotá. -/
def proofFloorBytes (fork : Fork) (frame : Frame) : Nat :=
  -- EIP-8141, Gas Accounting uses the explicit target, even when the sender is a verifier.
  if frame.mode = .proof ∧ frame.target.any (isProtocolVerifier fork) then
    -- The proof is the data after the claim.
    --
    -- The static rules reject a frame whose data does not hold its whole claim.
    frame.proof.size
  else 0

/-- The floor charge for the encoded frames, of which `proofBytes` pay the proof rate. -/
def frameFloorGas (fork : Fork) (contentBytes proofBytes : Nat) : Nat :=
  -- The proof bytes lie in the encoded frames, so the subtraction below never truncates.
  --
  -- EIP-7976 counts 4 tokens per byte, or 64 gas from Glamsterdam.
  txDataTokenFloor fork * (TX_DATA_TOKEN_STANDARD * (contentBytes - proofBytes))
    -- EIP-8141, Gas Accounting prices only the selected proof bytes at 48 gas each.
    + PROOF_FLOOR_GAS_PER_BYTE * proofBytes

/-- The intrinsic gas and the call data floor of a frame transaction at `fork`.

It fails only when a frame has no encoding. -/
def frameIntrinsicGas (fork : Fork) (tx : FrameTransaction) :
    Except RlpError FrameIntrinsicGas := do
  let contentBytes ← frameContentBytes tx.frames
  -- The tokens priced by the intrinsic gas: the frame data.
  let standardTokens := (tx.frames.map frameDataTokens).sum
  -- Sum the proof lengths first because the two floor rates are the same for every frame.
  let proofBytes := (tx.frames.map (proofFloorBytes fork)).sum
  -- The intrinsic gas includes the per-frame and transfer charges.
  return { execution := frameBaseGas tx + TX_DATA_TOKEN_STANDARD * standardTokens
           -- Only the transaction base enters the floor besides the price of the bytes.
           calldataFloor := FRAME_TX_INTRINSIC_COST + frameFloorGas fork contentBytes proofBytes }

end EthLib.Execution.Transactions
