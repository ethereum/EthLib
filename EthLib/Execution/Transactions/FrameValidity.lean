module

public import EthLib.Execution.FrameTransactions.Errors
public import EthLib.Execution.Transactions.Envelope
public import EthLib.Execution.Transactions.FrameGas

/-!
# `Transactions.FrameValidity`

The rules that a frame transaction must pass alone, before any frame runs.

[EIP-8141][eip-8141] gives the constraints, with the rules of the leading proof frames.

At the provisional fork, [EIP-8250][eip-8250] adds the nonce key rules.

There too, [EIP-7906][eip-7906] adds the rule of the trailing `ASSERT` frames.

Before it, an `ASSERT` frame or a nonce key does not decode.

The checks run in a fixed order, so a transaction that breaks several rules reports the first.

[eip-8141]: https://github.com/ethereum/EIPs/blob/7188434ff8a816c192663fb8b150ae344ad52fa3/EIPS/eip-8141.md#constraints
[eip-8250]: https://github.com/ethereum/EIPs/blob/75fa26cc90d42dbb34e34fa69e7363ae7cc4c7e0/EIPS/eip-8250.md#transaction-payload
[eip-7906]: https://github.com/ethereum/EIPs/blob/75fa26cc90d42dbb34e34fa69e7363ae7cc4c7e0/EIPS/eip-7906.md#the-assert-frame-mode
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
  /-- The canonical signature hash. -/
  signatureHash : Hash32
  deriving DecidableEq

/-- Check that each nonce key is above the one before, from the key at `index` on. -/
def checkKeysIncreasing : List U256 → (index : Nat) → Except FrameError Unit
  | a :: b :: rest, index => do
    ensure (a.toNat < b.toNat) (.nonceKeysNotIncreasing (index + 1))
    checkKeysIncreasing (b :: rest) (index + 1)
  | _, _ => .ok ()

/-- Check that the nonce keys are at most 16 and strictly increasing. -/
def validateNonceKeys (keys : List U256) : Except FrameError Unit := do
  -- EIP-8250, Transaction payload: at most 16 keys.
  ensure (keys.length ≤ MAX_NONCE_KEYS) (.nonceKeyCount keys.length)
  -- The keys increase strictly by numeric value, so each key set has one encoding.
  checkKeysIncreasing keys 0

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

The two flags say whether an `ASSERT` frame and an expiry verifier frame came before.

It returns the two flags after this frame. -/
def validateFrame (tx : FrameTransaction) (index : Nat) (frame : Frame)
    (seenAssert seenExpiry : Bool) : Except FrameError (Bool × Bool) := do
  let rule := FrameError.invalidFrame index
  -- Only a sender frame sends value.
  ensure (frame.mode = .sender ∨ frame.value = 0) (rule .valueOutsideSender)
  if frame.mode = .proof then
    -- Proof frames lead the frames, so every claim holds before any other frame runs.
    ensure (index = 0 ∨ (tx.frames[index - 1]?.map (·.mode)) = some .proof)
      (rule .proofNotLeading)
    -- A proof frame may set the committed proof flag, and no other.
    ensure (frame.flags = { FrameFlags.none with proofCommit := frame.flags.proofCommit })
      (rule .proofFlags)
    ensure (frame.limits.state = 0) (rule .proofStateGas)
    -- Its data holds the claim `key ‖ msg`, 64 bytes, and the key is not zero.
    ensure (PROOF_CLAIM_LENGTH ≤ frame.data.size) (rule (.proofDataLength frame.data.size))
    ensure (claimWord frame.data 0 ≠ 0) (rule .proofZeroKey)
    -- A proof over the signature hash cannot commit to itself.
    ensure (frame.flags.proofCommit → claimWord frame.data 32 ≠ 0)
      (rule .proofCommitZeroMessage)
  else
    -- Any other frame sets only the approval scope and the atomic batch flag.
    ensure (frame.flags.proofCommit = false) (rule .proofFlagOutsideProof)
  -- EIP-7906: `ASSERT` frames form a trailing suffix of the frames.
  ensure (seenAssert → frame.mode = .assert) (rule .afterAssert)
  -- A frame that may approve execution has no target or targets the sender.
  ensure (frame.flags.approveExecution → frame.target = none ∨ frame.target = some tx.sender)
    (rule .approveExecutionTarget)
  -- The atomic batch flag: not on `VERIFY` or `ASSERT`, not last, not before those modes.
  if frame.flags.atomicBatch then
    ensure (frame.mode ≠ .verify) (rule .batchedVerify)
    ensure (frame.mode ≠ .assert) (rule .batchedAssert)
    match tx.frames[index + 1]? with
    | none => throw (rule .batchAtLastFrame)
    | some next =>
      ensure (next.mode ≠ .verify) (rule .batchBeforeVerify)
      ensure (next.mode ≠ .assert) (rule .batchBeforeAssert)
  -- No frame of an atomic batch, its last frame included, carries an approval scope.
  ensure (inAtomicBatch tx.frames index → frame.flags.hasApprovalScope = false)
    (rule .batchApprovalScope)
  let seenAssert' := seenAssert || frame.mode == .assert
  -- An expiry verifier frame: a `VERIFY` frame whose target is the expiry verifier.
  if frame.mode = .verify ∧ frame.target = some EXPIRY_VERIFIER then
    ensure (¬seenExpiry) (rule .secondExpiryVerifier)
    ensure (frame.flags = .none) (rule .expiryFlags)
    ensure (frame.value = 0) (rule .expiryValue)
    ensure (frame.limits.state = 0) (rule .expiryStateGas)
    ensure (frame.data.size = EXPIRY_DATA_LENGTH) (rule (.expiryDataLength frame.data.size))
    return (seenAssert', true)
  return (seenAssert', seenExpiry)

/-- Check each frame from the one at `index` on.

The gas limits of the frames before sum to `total`. -/
def validateFrames (tx : FrameTransaction) :
    List Frame → (index total : Nat) → (seenAssert seenExpiry : Bool) → Except FrameError Unit
  | [], _, _, _, _ => .ok ()
  | frame :: rest, index, total, seenAssert, seenExpiry => do
    -- EIP-8141: the running sum of both gas limits stays below `2^64`.
    let total := total + frame.limits.execution.toNat + frame.limits.state.toNat
    ensure (total < 2 ^ 64) (.invalidFrame index .totalGasOverflow)
    let (seenAssert, seenExpiry) ← validateFrame tx index frame seenAssert seenExpiry
    validateFrames tx rest (index + 1) total seenAssert seenExpiry

/-- The sum of the execution gas limits of the frames. -/
def executionLimits (tx : FrameTransaction) : Nat :=
  (tx.frames.map fun f => f.limits.execution.toNat).sum

/-- The sum of the state gas limits of the frames. -/
def stateLimits (tx : FrameTransaction) : Nat :=
  (tx.frames.map fun f => f.limits.state.toNat).sum

/-- Check the static rules of a frame transaction at `fork`, and derive its gas anchors.

The nonce, the fees, the blobs and the frame count come first.

Then come each frame in order, then the cap of EIP-7825. -/
def validateFrameTransaction (fork : Fork) (tx : FrameTransaction) :
    Except FrameError FrameValidation := do
  -- EIP-8250 and EIP-7906 extend the form of EIP-8141 at the provisional fork.
  --
  -- A block body rejects an earlier extended form when it decodes, and a network form here.
  ensure (.provisional ≤ fork ∨ tx.fork = .hegota) .formAfterFork
  -- EIP-8250, from the provisional fork: the payload has the nonce keys, an empty list included.
  --
  -- The decoder reads both forms, so the form of EIP-8141 fails here.
  ensure (fork < .provisional ∨ tx.nonceKeys?.isSome) .missingNonceKeys
  -- EIP-8141 and EIP-8250: no keys with the single-use sequence is invalid.
  ensure (¬(tx.nonceKeys = [] ∧ tx.nonceSeq.toNat = MAX_NONCE_SEQ)) .nonceOverflow
  validateNonceKeys tx.nonceKeys
  -- EIP-8141, Constraints: both fees are below `2^256`.
  ensure (tx.fees.maxFee < 2 ^ 256) (.maxFeeOverflow tx.fees.maxFee)
  ensure (tx.fees.maxPriorityFeePerGas < 2 ^ 256)
    (.priorityFeeOverflow tx.fees.maxPriorityFeePerGas)
  -- At most 6 blobs, by EIP-7594, and each versioned hash has the KZG version.
  ensure (tx.blobVersionedHashes.length ≤ MAX_BLOBS_PER_TRANSACTION)
    (.blobCountExceeded tx.blobVersionedHashes.length)
  checkBlobVersions tx.blobVersionedHashes 0
  -- One to 64 frames.
  ensure (1 ≤ tx.frames.length ∧ tx.frames.length ≤ MAX_FRAMES) (.frameCount tx.frames.length)
  -- Each frame, in order.
  validateFrames tx tx.frames 0 0 false false
  let sigHash ← (frameSignatureHash tx).mapError .encoding
  let intrinsic ← (frameIntrinsicGas fork tx).mapError .encoding
  -- The settlement anchor: the intrinsic gas plus every frame gas limit.
  let standardGasLimit := intrinsic.execution + executionLimits tx + stateLimits tx
  -- EIP-7825 bounds the execution dimension alone.
  --
  -- State gas limits are exempt.
  let capped := max (intrinsic.execution + executionLimits tx) intrinsic.calldataFloor
  ensure (capped ≤ TX_MAX_GAS_LIMIT) (.gasLimitExceeded capped)
  -- The inclusion anchor: the larger of that sum and the floor plus the state gas limits.
  return { intrinsic, standardGasLimit
           maxGas := max standardGasLimit (intrinsic.calldataFloor + stateLimits tx)
           signatureHash := sigHash }

/-- Check a frame transaction alone, at `fork` on the chain `chainId`.

The chain comes first, as for every other kind of transaction, then the static rules.

A wrong chain fails with the error that every other kind of transaction gives. -/
def checkFrameTransaction (fork : Fork) (chainId : UInt64) (tx : FrameTransaction) :
    Except TransactionError FrameValidation := do
  -- EIP-8141: the chain of the transaction is the chain on which it is valid.
  unless tx.chainId = chainId do throw (.wrongChainId chainId.toNat tx.chainId.toNat)
  (validateFrameTransaction fork tx).mapError .frame

end EthLib.Execution.Transactions
