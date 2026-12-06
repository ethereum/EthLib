module

public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Execution.Evm.Log
public import Std.Data.ExtTreeMap
public import EthLib.Execution.FrameTransactions.Types

/-!
# `Evm.FrameContext`

The state of a frame transaction that every call depth sees, and what its introspection reads.

[EIP-8141][eip-8141] defines `TXPARAM`, `FRAMEPARAM` and `SIGPARAM`.

[EIP-8250][eip-8250] adds four `TXPARAM` indices, `0x0D` to `0x10`.

Each read gives none where the instruction halts exceptionally.

[eip-8141]: https://github.com/ethereum/EIPs/blob/f1bcca1b56ee91fe115d2a8d8fd731fd6ca38bb3/EIPS/eip-8141.md#txparam-instruction-0xb0
[eip-8250]: https://github.com/ethereum/EIPs/blob/247fb3ff622b0f7b652bdfcb8d58d20170b51e89/EIPS/eip-8250.md#transaction-introspection
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base
open EthLib.Execution.FrameTransactions
open EthLib.Execution.Blocks (Log)

/-- The outcome of a completed frame, as its receipt and `FRAMEPARAM` report it. -/
inductive FrameStatus where
  /-- The frame reverted or halted exceptionally. -/
  | failure
  /-- The frame completed. -/
  | success
  /-- The frame never ran, since an earlier frame of its batch failed, or an assertion did. -/
  | skipped
  deriving DecidableEq, Repr

/-- The number of a status in a receipt: 0, 1 or 2. -/
def FrameStatus.code : FrameStatus → Nat
  -- EIP-8141, Receipt Encoding: the return code of the call, and the new code `0x2` for a skip.
  | .failure => 0
  | .success => 1
  | .skipped => 2

/-- The gas that a frame used, in each dimension. -/
structure FrameGasUsed where
  /-- The execution gas, before refunds. -/
  execution : Nat
  /-- The state gas that the frame holds once the later refills and rollbacks apply. -/
  state : Nat
  deriving DecidableEq, Repr

/-- The receipt of one frame: its status, its gas and its logs. -/
structure FrameReceipt where
  /-- The outcome of the frame. -/
  status : FrameStatus
  /-- The gas that the frame used. -/
  gasUsed : FrameGasUsed
  /-- The logs of the frame, in order. -/
  logs : List Log

/-- What a frame transaction fixes before its first frame runs, for every call depth. -/
structure FrameTxEnv where
  /-- The transaction. -/
  tx : FrameTransaction
  /-- The canonical signature hash. -/
  signatureHash : Hash32
  /-- The signer of each entry, or none for an arbitrary entry. -/
  resolvedSigners : List (Option Address)
  /-- The account nonce of the sender before any frame runs, which no later change updates. -/
  legacyNonce : Nat
  /-- The intrinsic gas plus every frame gas limit, the anchor of settlement. -/
  standardGasLimit : Nat
  /-- The escrow that a payment approval collects. -/
  maxCost : Nat

/-- What a frame transaction changes while its frames run, beside the state.

It is part of the substate, so a call that fails leaves it as it found it. -/
structure FrameTxState where
  /-- The account that approved payment, once one has. -/
  payer : Option Address := none
  /-- Whether the sender approved execution. -/
  senderApproved : Bool := false
  /-- For each slot whose creation charge is outstanding, the index of the frame that paid it. -/
  owners : Std.ExtTreeMap Address (Std.ExtTreeMap Bytes32 Nat) := ∅
  /-- For each earlier frame, the state gas that refills of its charges took off its receipt. -/
  refunds : Std.ExtTreeMap Nat Nat := ∅

namespace FrameTxState

/-- The frame that paid the outstanding charge of a slot, if one is recorded. -/
def owner? (st : FrameTxState) (address : Address) (key : Bytes32) : Option Nat :=
  (st.owners.getD address ∅)[key]?

/-- The record of `frame` as the frame that paid the outstanding charge of a slot. -/
def setOwner (st : FrameTxState) (address : Address) (key : Bytes32) (frame : Nat) :
    FrameTxState :=
  { st with owners := st.owners.insert address ((st.owners.getD address ∅).insert key frame) }

/-- The record of a slot with no outstanding charge. -/
def eraseOwner (st : FrameTxState) (address : Address) (key : Bytes32) : FrameTxState :=
  { st with owners := st.owners.insert address ((st.owners.getD address ∅).erase key) }

/-- The record of `amount` state gas taken off the receipt of `frame`. -/
def addRefund (st : FrameTxState) (frame amount : Nat) : FrameTxState :=
  { st with refunds := st.refunds.insert frame (st.refunds.getD frame 0 + amount) }

end FrameTxState

/-- What one frame of a frame transaction sees, fixed while the frame runs. -/
structure FrameView where
  /-- What the transaction fixes before its first frame. -/
  env : FrameTxEnv
  /-- The index of the frame, counted from 0. -/
  index : Nat
  /-- The receipts of the frames before it, in order, as they stood when it started. -/
  receipts : List FrameReceipt

/-- The frame of a view. -/
def FrameView.frame? (view : FrameView) : Option Frame :=
  view.env.tx.frames[view.index]?

/-- The commitment to the nonce keys that `TXPARAM` exposes.

It hashes the key count, then each key, each as a 32-byte big-endian word. -/
def nonceKeysHash (keys : List U256) : Hash32 :=
  -- EIP-8250, Transaction introspection: the count word, then each key word.
  Cryptography.Hash.Keccak.keccak256
    ⟨((BitVec.ofNat 256 keys.length :: keys).map fun k : U256 => (U256.toBeBytes k).toArray).foldl
      (· ++ ·) #[]⟩

namespace FrameTxEnv

/-- The value of `TXPARAM` for a parameter, or none when the parameter is undefined. -/
def txParam (view : FrameView) (pool : Nat) (param : U256) : Option U256 :=
  let env := view.env
  let tx := env.tx
  -- EIP-8141, `TXPARAM`, then the four indices of EIP-8250.
  match param.toNat with
  -- The type of a frame transaction.
  | 0x00 => some (BitVec.ofNat 256 FRAME_TX_TYPE.toNat)
  | 0x01 => some (BitVec.ofNat 256 tx.nonceSeq.toNat)
  | 0x02 => some tx.sender.toU256
  | 0x03 => some (BitVec.ofNat 256 tx.fees.maxPriorityFeePerGas)
  | 0x04 => some (BitVec.ofNat 256 tx.fees.maxFee)
  | 0x07 => some (BitVec.ofNat 256 tx.blobVersionedHashes.length)
  | 0x08 => some (U256.fromBeBytes env.signatureHash)
  | 0x09 => some (BitVec.ofNat 256 tx.frames.length)
  | 0x0A => some (BitVec.ofNat 256 view.index)
  | 0x0B => some (BitVec.ofNat 256 tx.signatures.length)
  -- The state gas left in the pool of the frame.
  | 0x0C => some (BitVec.ofNat 256 pool)
  -- EIP-8250: the account nonce of the sender before any frame ran.
  | 0x0D => some (BitVec.ofNat 256 env.legacyNonce)
  | 0x0E => some (BitVec.ofNat 256 tx.nonceKeys.length)
  | 0x0F => some (U256.fromBeBytes (nonceKeysHash tx.nonceKeys))
  -- The first key, or 0 for no keys.
  | 0x10 => match tx.nonceKeys with
    | key :: _ => some key
    | [] => some 0
  | _ => none

/-- The value of `FRAMEPARAM` for a parameter of the frame at `index`.

It is none for a frame index out of bounds or an undefined parameter.

It is none too for the status or the gas use of the frame that runs, or of a later one. -/
def frameParam (view : FrameView) (st : FrameTxState) (index param : U256) :
    Option U256 := do
  let tx := view.env.tx
  let frame ← tx.frames[index.toNat]?
  -- A receipt exists only for a frame that completed.
  let receipt := if index.toNat < view.index then view.receipts[index.toNat]? else none
  -- EIP-8141, `FRAMEPARAM`.
  match param.toNat with
  | 0x00 => some (tx.resolveTarget frame).toU256
  | 0x01 => some (BitVec.ofNat 256 frame.limits.execution.toNat)
  | 0x02 => some (BitVec.ofNat 256 frame.mode.code)
  | 0x03 => some (BitVec.ofNat 256 frame.flags.toNat)
  | 0x04 => some (BitVec.ofNat 256 frame.data.size)
  | 0x05 => receipt.map fun r => BitVec.ofNat 256 r.status.code
  -- The approval scope: bits 0 and 1 of the flags.
  | 0x06 => some (BitVec.ofNat 256 (frame.flags.toNat % 4))
  | 0x07 => some (BitVec.ofNat 256 frame.flags.atomicBatch.toNat)
  | 0x08 => some frame.value
  | 0x09 => some (BitVec.ofNat 256 frame.limits.state.toNat)
  | 0x0A => receipt.map fun r => BitVec.ofNat 256 r.gasUsed.execution
  -- The state gas of a receipt is live: later refills of its charges lower it.
  | 0x0B => receipt.map fun r =>
    BitVec.ofNat 256 (r.gasUsed.state - st.refunds.getD index.toNat 0)
  | _ => none

/-- The value of `SIGPARAM` for a parameter of the entry at `index`.

It is none for an index out of bounds or an undefined parameter.

It is none too for the signer of an arbitrary entry, or the length of a checked one. -/
def sigParam (env : FrameTxEnv) (index param : U256) : Option U256 := do
  let s ← env.tx.signatures[index.toNat]?
  -- EIP-8141, `SIGPARAM`.
  match param.toNat with
  -- The protocol gives no signer to an arbitrary entry.
  | 0x00 => return (← (← env.resolvedSigners[index.toNat]?)).toU256
  | 0x01 => some (BitVec.ofNat 256 s.scheme.code)
  -- An entry over the canonical hash reads as 0, which no explicit digest can be.
  | 0x02 => some (match s.message with | none => 0 | some m => U256.fromBeBytes m)
  -- The length of the bytes of an arbitrary entry only.
  | 0x03 => if s.scheme = .arbitrary then some (BitVec.ofNat 256 s.signature.size) else none
  | _ => none

/-- The data of the frame at `index`, or none out of bounds. -/
def frameData (env : FrameTxEnv) (index : U256) : Option ByteArray :=
  (env.tx.frames[index.toNat]?).map (·.data)

/-- The bytes of the arbitrary entry at `index`, for `SIGDATACOPY`.

It is none out of bounds or for a protocol-checked entry, whose bytes the EVM never reads. -/
def signatureData (env : FrameTxEnv) (index : U256) : Option ByteArray := do
  let s ← env.tx.signatures[index.toNat]?
  if s.scheme = .arbitrary then some s.signature else none

end FrameTxEnv

end EthLib.Execution.Evm
