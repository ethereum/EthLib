module

public import EthLib.Cryptography.Secp256k1.Address
public import EthLib.Cryptography.Secp256k1.Recovery
public import EthLib.Execution.Evm.Precompiles.P256Verify
public import EthLib.Execution.FrameTransactions.Errors
public import EthLib.Execution.Transactions.Envelope
public import EthLib.Execution.Transactions.FrameGas

/-!
# `Transactions.FrameValidity`

The rules that a frame transaction must pass alone, before any frame runs.

[EIP-8141][eip-8141] gives the constraints, the signature hash and the signature checks.

[EIP-8250][eip-8250] adds the nonce key rules.

[EIP-7906][eip-7906] adds the rule of the trailing `ASSERT` frames.

The checks run in a fixed order, so a transaction that breaks several rules reports the first.

[eip-8141]: https://github.com/ethereum/EIPs/blob/f1bcca1b56ee91fe115d2a8d8fd731fd6ca38bb3/EIPS/eip-8141.md#constraints
[eip-8250]: https://github.com/ethereum/EIPs/blob/247fb3ff622b0f7b652bdfcb8d58d20170b51e89/EIPS/eip-8250.md#transaction-payload
[eip-7906]: https://github.com/ethereum/EIPs/blob/25ac2920ea3a958911e380498bb7c8fbca201542/EIPS/eip-7906.md#the-assert-frame-mode
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Cryptography.Secp256k1
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.FrameTransactions
open EthLib.Serialization.Rlp

/-! ## The signature hash -/

/-- The entry as the canonical hash covers it.

An entry over the canonical hash has its signature bytes replaced by their length. -/
def elideSignature (s : FrameSignature) : FrameSignature :=
  -- EIP-8141, Signature Hash: without a message, the signature bytes give way to their length.
  --
  -- The length is an RLP integer, so its bytes are `BE(len)`.
  if s.message.isNone then { s with signature := bigEndian s.signature.size } else s

/-- The canonical signature hash of a frame transaction.

It fails only when the transaction has no RLP encoding. -/
def frameSignatureHash (tx : FrameTransaction) : Except RlpError Hash32 := do
  -- EIP-8141, Signature Hash: `keccak256(0x06 || RLP(tx))`, with each entry elided.
  let elided := { tx with signatures := tx.signatures.map elideSignature }
  return Cryptography.Hash.Keccak.keccak256 (typedBytes FRAME_TX_TYPE (← elided.encode))

/-! ## The signature checks -/

/-- The big-endian number of the 32 bytes of `bytes` from `offset` on. -/
def wordAt (bytes : ByteArray) (offset : Nat) : Nat :=
  ByteOrder.ofBE (bytes.extract offset (offset + 32)).data.toList

/-- Check one signature entry against the sender and the canonical hash.

It returns the signer that the entry resolves to, or none for an arbitrary entry. -/
def validateSignature (s : FrameSignature) (sender : Address) (sigHash : Hash32) :
    Except SignatureFault (Option Address) := do
  -- EIP-8141, Signature Validation: an empty message signs the canonical hash.
  --
  -- A 32-byte message is an explicit digest, and the digest zero is invalid.
  let message ← match s.message with
    | none => pure sigHash
    | some m => if m = Vector.replicate 32 0 then throw .zeroMessage else pure m
  -- The signer is empty, for the sender, or 20 bytes.
  --
  -- Any other length is invalid.
  unless s.signer.size = 0 ∨ s.signer.size = 20 do throw (.signerLength s.signer.size)
  let resolved : ByteArray := if s.signer.size = 0 then ⟨sender.toArray⟩ else s.signer
  match s.scheme with
  | .secp256k1 =>
    -- `v (1 byte) || r (32 bytes) || s (32 bytes)`.
    unless s.signature.size = 65 do throw (.signatureLength s.signature.size)
    -- The size check above leaves a first byte, so the error here never happens.
    let some first := s.signature.data[0]? | throw (.signatureLength s.signature.size)
    let v := first.toNat
    let r := wordAt s.signature 1
    let sv := wordAt s.signature 33
    -- `v` is the recovery id, 0 or 1, as in the typed transactions of EIP-2718.
    --
    -- `0 < r < n` and `0 < s <= n / 2`, the low `s` of EIP-2.
    unless v = 0 ∨ v = 1 do throw (.recoveryId v)
    unless 0 < r ∧ r < Fn.modulus do throw (.rOutOfRange r)
    unless 0 < sv ∧ Ecdsa.isLowS sv do throw (.sOutOfRange sv)
    -- The key that the signature recovers has the address of the signer.
    match Ecdsa.recover message r sv (if v = 0 then 0 else 1) with
    | .ok (.affine x y) =>
      let signer := address x y
      if resolved = ⟨signer.toArray⟩ then return some signer else throw .signerMismatch
    | _ => throw .noKey
  | .p256 =>
    -- `r || s || qx || qy`, 32 bytes each.
    unless s.signature.size = 128 do throw (.signatureLength s.signature.size)
    let r := wordAt s.signature 0
    let sv := wordAt s.signature 32
    -- `0 < r < n` and `0 < s <= n / 2`, for the order `n` of P-256.
    unless 0 < r ∧ r < Cryptography.Secp256r1.Fn.modulus do throw (.rOutOfRange r)
    unless 0 < sv ∧ sv ≤ Cryptography.Secp256r1.Fn.modulus / 2 do throw (.sOutOfRange sv)
    -- The signer is the last 20 bytes of `keccak256(qx || qy)`.
    let key := s.signature.extract 64 128
    let signer : Address := (Cryptography.Hash.Keccak.keccak256 key).drop 12
    unless resolved = ⟨signer.toArray⟩ do throw .signerMismatch
    -- `P256VERIFY(msg, r, s, qx, qy)`, with the checks of EIP-7951 on the key.
    if Evm.Precompiles.P256Verify.isValid (message.toList ++ s.signature.data.toList) then
      return some signer
    else throw .noKey
  | .arbitrary =>
    -- An arbitrary entry names no signer, and the protocol gives it none.
    unless s.signer.size = 0 do throw .arbitrarySigner
    return none

/-! ## The static rules -/

/-- What the static rules give: the gas, the two gas anchors, the hash and the signers. -/
structure FrameValidation where
  /-- The intrinsic gas and the call data floor. -/
  intrinsic : FrameIntrinsicGas
  /-- The intrinsic gas plus the frames' gas limits in both dimensions, for settlement. -/
  standardGasLimit : Nat
  /-- The larger of that sum and the floor plus the state gas limits, for inclusion. -/
  maxGas : Nat
  /-- The canonical signature hash. -/
  signatureHash : Hash32
  /-- The signer of each entry, or none for an arbitrary entry. -/
  resolvedSigners : List (Option Address)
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

/-- Check each signature entry from the one at `index` on, and return their signers. -/
def validateSignatures (sender : Address) (sigHash : Hash32) :
    List FrameSignature → (index : Nat) → Except FrameError (List (Option Address))
  | [], _ => .ok []
  | s :: rest, index => do
    let signer ← (validateSignature s sender sigHash).mapError (.invalidSignature index)
    return signer :: (← validateSignatures sender sigHash rest (index + 1))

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

Then come the signatures, then each frame in order, then the cap of EIP-7825. -/
def validateFrameTransaction (fork : Fork) (tx : FrameTransaction) :
    Except FrameError FrameValidation := do
  -- EIP-8250: no keys with the single-use sequence is invalid.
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
  -- Every signature entry passes its check, in order.
  let sigHash ← (frameSignatureHash tx).mapError .encoding
  let signers ← validateSignatures tx.sender sigHash tx.signatures 0
  -- Each frame, in order.
  validateFrames tx tx.frames 0 0 false false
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
           signatureHash := sigHash, resolvedSigners := signers }

/-- Check a frame transaction alone, at `fork` on the chain `chainId`.

The chain comes first, as for every other kind of transaction, then the static rules.

A wrong chain fails with the error that every other kind of transaction gives. -/
def checkFrameTransaction (fork : Fork) (chainId : UInt64) (tx : FrameTransaction) :
    Except TransactionError FrameValidation := do
  -- EIP-8141: the chain of the transaction is the chain on which it is valid.
  unless tx.chainId = chainId do throw (.wrongChainId chainId.toNat tx.chainId.toNat)
  (validateFrameTransaction fork tx).mapError .frame

end EthLib.Execution.Transactions
