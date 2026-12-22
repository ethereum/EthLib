module

public import EthLib.Execution.FrameTransactions.Errors
public import EthLib.Execution.Transactions.Envelope
public import EthLib.Execution.Transactions.FrameGas

/-!
# `Transactions.FrameValidity`

The rules that a frame transaction must pass alone, before any frame runs.

[EIP-8141][eip-8141] gives the constraints, with the rules of the leading proof frames.

The checks run in a fixed order, so a transaction that breaks several rules reports the first.

The claim of a proof frame follows [EIP-8141][claims].

[eip-8141]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#constraints
[claims]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#proof-frames
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.FrameTransactions
open EthLib.Serialization.Rlp

/-! ## The static rules -/

/-- What the static rules give: the gas, the two gas anchors and the signature hash. -/
structure FrameValidation where
  /-- The intrinsic gas and the call data floor. -/
  intrinsic : FrameIntrinsicGas
  /-- The intrinsic gas plus the frames' gas limits in both dimensions, for settlement. -/
  standardGasLimit : Nat
  /-- The larger of that sum and the floor plus the state gas limits, for inclusion. -/
  maxGas : Nat
  /-- The 40-byte signature hash. -/
  signatureHash40 : Vector UInt8 40
  deriving DecidableEq

/-- The canonical signature hash: the first 32 bytes of the 40-byte one. -/
def FrameValidation.signatureHash (v : FrameValidation) : Hash32 :=
  signatureHashPrefix v.signatureHash40

/-- Check that each versioned hash, from the one at `index` on, has the KZG version. -/
def checkBlobVersions : List Cryptography.Kzg.VersionedHash → (index : Nat) →
    Except FrameError Unit
  | [], _ => .ok ()
  | h :: rest, index => do
    -- EIP-4844: the first byte of a versioned hash is the KZG version `0x01`.
    ensure (h.bytes[0] = Cryptography.Kzg.VERSIONED_HASH_VERSION_KZG)
      (.invalidBlobVersionedHash index h)
    checkBlobVersions rest (index + 1)

/-- Whether the frame at `index` is in an atomic batch: it or the frame before has the flag. -/
def inAtomicBatch (frames : List Frame) (index : Nat) : Bool :=
  -- EIP-8141, Constraints: the frame or its predecessor carries the atomic batch flag.
  (frames[index]?.any (·.flags.atomicBatch)) ||
    (0 < index && (frames[index - 1]?.any (·.flags.atomicBatch)))

/-- Check the rules of the frame at `index`.

The flag says whether an expiry verifier frame came before.

It returns the flag after this frame. -/
def validateFrame (tx : FrameTransaction) (index : Nat) (frame : Frame)
    (seenExpiry : Bool) : Except FrameError Bool := do
  let rule := FrameError.invalidFrame index
  -- Only a sender frame sends value.
  ensure (frame.mode = .sender ∨ frame.value = 0) (rule .valueOutsideSender)
  if frame.mode = .proof then
    -- Proof frames lead the frames, so every claim holds before any other frame runs.
    ensure (index = 0 ∨ (tx.frames[index - 1]?.map (·.mode)) = some .proof)
      (rule .proofNotLeading)
    -- A proof frame sets no flag.
    ensure (frame.flags = FrameFlags.none) (rule .proofFlags)
    -- EIP-8141, Proof Frames: the claim checks come before the state gas rule.
    validateProofClaim index frame.data
    -- It reserves no state gas.
    ensure (frame.limits.state = 0) (rule .proofStateGas)
  -- A frame that may approve execution has no target or targets the sender.
  ensure (frame.flags.approveExecution → frame.target = none ∨ frame.target = some tx.sender)
    (rule .approveExecutionTarget)
  -- The atomic batch flag: not on `VERIFY`, not last, not before a `VERIFY` frame.
  if frame.flags.atomicBatch then
    ensure (frame.mode ≠ .verify) (rule .batchedVerify)
    match tx.frames[index + 1]? with
    | none => throw (rule .batchAtLastFrame)
    | some next =>
      ensure (next.mode ≠ .verify) (rule .batchBeforeVerify)
  -- No frame of an atomic batch, its last frame included, carries an approval scope.
  ensure (inAtomicBatch tx.frames index → frame.flags.hasApprovalScope = false)
    (rule .batchApprovalScope)
  -- An expiry verifier frame: a `VERIFY` frame whose target is the expiry verifier.
  if frame.mode = .verify ∧ frame.target = some EXPIRY_VERIFIER then
    ensure (¬seenExpiry) (rule .secondExpiryVerifier)
    ensure (frame.flags = .none) (rule .expiryFlags)
    ensure (frame.value = 0) (rule .expiryValue)
    ensure (frame.limits.state = 0) (rule .expiryStateGas)
    ensure (frame.data.size = EXPIRY_DATA_LENGTH) (rule (.expiryDataLength frame.data.size))
    return true
  return seenExpiry

/-- Check each frame from the one at `index` on.

The gas limits of the frames before sum to `total`. -/
def validateFrames (tx : FrameTransaction) :
    List Frame → (index total : Nat) → (seenExpiry : Bool) → Except FrameError Unit
  | [], _, _, _ => .ok ()
  | frame :: rest, index, total, seenExpiry => do
    -- Report the first sum that overflows 64 bits, since it also exceeds the total gas cap.
    let total := total + frame.limits.execution.toNat + frame.limits.state.toNat
    ensure (total < 2 ^ 64) (.invalidFrame index .totalGasOverflow)
    let seenExpiry ← validateFrame tx index frame seenExpiry
    validateFrames tx rest (index + 1) total seenExpiry

/-- The sum of the execution gas limits of the frames. -/
def executionLimits (tx : FrameTransaction) : Nat :=
  (tx.frames.map fun f => f.limits.execution.toNat).sum

/-- The sum of the state gas limits of the frames. -/
def stateLimits (tx : FrameTransaction) : Nat :=
  (tx.frames.map fun f => f.limits.state.toNat).sum

/-- Check the static rules of a frame transaction at `fork`, and derive its gas anchors.

The nonce, the fees, the blobs and the frame count come first.

Then come each frame in order, the execution gas cap and the total gas cap. -/
def validateFrameTransaction (fork : Fork) (tx : FrameTransaction) :
    Except FrameError FrameValidation := do
  -- EIP-8141, Constraints: the nonce keys are reserved and empty.
  ensure (tx.nonceKeys = []) .reservedNonceKeys
  -- The nonce is below `2^64 - 1`.
  ensure (tx.nonce.toNat < State.MAX_NONCE.toNat) .nonceOverflow
  -- Both the fee budget and the priority fee per gas must fit in 128 bits.
  ensure (tx.fees.maxFee < 2 ^ 128) (.maxFeeOverflow tx.fees.maxFee)
  ensure (tx.fees.maxPriorityFeePerGas < 2 ^ 128)
    (.priorityFeeOverflow tx.fees.maxPriorityFeePerGas)
  -- At most 6 blobs, by EIP-7594, and each versioned hash has the KZG version.
  ensure (tx.blobVersionedHashes.length ≤ MAX_BLOBS_PER_TRANSACTION)
    (.blobCountExceeded tx.blobVersionedHashes.length)
  checkBlobVersions tx.blobVersionedHashes 0
  -- One to 64 frames.
  ensure (1 ≤ tx.frames.length ∧ tx.frames.length ≤ MAX_FRAMES) (.frameCount tx.frames.length)
  -- Each frame, in order.
  validateFrames tx tx.frames 0 0 false
  let sigHash ← frameSignatureHash40 tx
  let intrinsic ← (frameIntrinsicGas fork tx).mapError .encoding
  -- EIP-8141, Constraints: the execution budget is the intrinsic gas plus the execution limits.
  let execution := intrinsic.execution + executionLimits tx
  -- The calldata floor raises that budget when it is larger.
  let maxExecution := max execution intrinsic.calldataFloor
  -- EIP-7825 caps execution gas alone.
  ensure (maxExecution ≤ TX_MAX_GAS_LIMIT) (.gasLimitExceeded maxExecution)
  -- EIP-8037 caps the total, including state gas even when the floor sets the execution budget.
  let state := stateLimits tx
  let maxGas := maxExecution + state
  ensure (maxGas ≤ TX_MAX_TOTAL_GAS_LIMIT) (.gasLimitExceeded maxGas)
  -- Settlement starts from the sum of the budgets before applying the floor.
  return { intrinsic, standardGasLimit := execution + state, maxGas, signatureHash40 := sigHash }

/-- Check a frame transaction alone, at `fork` on the chain `chainId`.

The chain comes first, as for every other kind of transaction, then the static rules.

A wrong chain fails with the error that every other kind of transaction gives. -/
def checkFrameTransaction (fork : Fork) (chainId : UInt64) (tx : FrameTransaction) :
    Except TransactionError FrameValidation := do
  -- EIP-8141: the chain of the transaction is the chain on which it is valid.
  unless tx.chainId = chainId do throw (.wrongChainId chainId.toNat tx.chainId.toNat)
  (validateFrameTransaction fork tx).mapError .frame

end EthLib.Execution.Transactions
