module

public import EthLib.Cryptography.Kzg.Types
public import EthLib.Serialization.Rlp.Item

/-!
# `FrameTransactions.Errors`

Why a frame transaction fails: at decoding, the static rules, the nonce check or the fee check.

[EIP-8141][eip-8141] gives the rules.

The claim errors follow [EIP-8141][claims].

[eip-8141]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#constraints
[claims]: https://github.com/ethereum/EIPs/blob/e20631d9bdb1971a07c4670519237f5477c8d6cf/EIPS/eip-8141.md#proof-frames
-/

@[expose] public section

namespace EthLib.Execution.FrameTransactions

open EthLib.Serialization.Rlp (RlpError)

/-- Why bytes hold no frame transaction. -/
inductive FrameDecodeError where
  /-- The RLP is malformed, or a field has the wrong shape or size. -/
  | rlp (error : RlpError)
  /-- A frame has the mode `code`, which is not in the table of modes. -/
  | unknownMode (code : Nat)
  /-- A frame has the flags `flags`, which set a reserved bit. -/
  | reservedFlags (flags : Nat)
  deriving DecidableEq, Repr

/-- A rule that one frame of a transaction breaks. -/
inductive FrameRule where
  /-- The frames' gas limits sum to `2^64` or more, counted up to this frame. -/
  | totalGasOverflow
  /-- A frame other than a sender frame sends value. -/
  | valueOutsideSender
  /-- A frame that may approve execution targets an account other than the sender. -/
  | approveExecutionTarget
  /-- A `VERIFY` frame carries the atomic batch flag. -/
  | batchedVerify
  /-- The last frame carries the atomic batch flag. -/
  | batchAtLastFrame
  /-- A frame with the atomic batch flag precedes a `VERIFY` frame. -/
  | batchBeforeVerify
  /-- A frame of an atomic batch carries an approval scope. -/
  | batchApprovalScope
  /-- A second expiry verifier frame. -/
  | secondExpiryVerifier
  /-- An expiry verifier frame carries flags. -/
  | expiryFlags
  /-- An expiry verifier frame sends value. -/
  | expiryValue
  /-- An expiry verifier frame has a state gas limit. -/
  | expiryStateGas
  /-- The data of an expiry verifier frame has `length` bytes, not 8. -/
  | expiryDataLength (length : Nat)
  /-- A proof frame follows a frame that is not a proof frame. -/
  | proofNotLeading
  /-- A proof frame sets a flag. -/
  | proofFlags
  /-- A proof frame has a state gas limit. -/
  | proofStateGas
  /-- A claim length is outside 32 to 64, where a length byte past the data reads as 0. -/
  | proofClaimLengths (key message : Nat)
  /-- The data of a proof frame has `length` bytes, fewer than its claim. -/
  | proofDataLength (length : Nat)
  /-- The key of a proof frame is zero. -/
  | proofZeroKey
  deriving DecidableEq, Repr

/-- Why a frame transaction fails its static rules. -/
inductive FrameError where
  /-- The transaction has nonce keys, which EIP-8141 reserves empty. -/
  | reservedNonceKeys
  /-- The nonce of the transaction is `2^64 - 1`. -/
  | nonceOverflow
  /-- The maximum fee `fee` is `2^128` or more. -/
  | maxFeeOverflow (fee : Nat)
  /-- The priority fee per gas `fee` is `2^128` or more. -/
  | priorityFeeOverflow (fee : Nat)
  /-- The transaction carries `count` blobs, more than 6. -/
  | blobCountExceeded (count : Nat)
  /-- The versioned hash `hash` at `index`, counted from 0, has the wrong version. -/
  | invalidBlobVersionedHash (index : Nat) (hash : Cryptography.Kzg.VersionedHash)
  /-- The transaction has `count` frames, none or more than 64. -/
  | frameCount (count : Nat)
  /-- The transaction, as the signature hash covers it, has no RLP encoding. -/
  | encoding (error : RlpError)
  /-- The frame at `index`, counted from 0, breaks a rule. -/
  | invalidFrame (index : Nat) (rule : FrameRule)
  /-- The execution gas or the total gas `gas` exceeds its cap, of EIP-7825 or EIP-8037. -/
  | gasLimitExceeded (gas : Nat)
  deriving DecidableEq, Repr

/-- Why a frame transaction fails the stateful nonce check. -/
inductive NonceError where
  /-- The sender holds the nonce `current`, above the nonce `nonce` of the transaction. -/
  | tooLow (current nonce : Nat)
  /-- The sender holds the nonce `current`, below the nonce `nonce` of the transaction. -/
  | tooHigh (current nonce : Nat)
  deriving DecidableEq, Repr

/-- The maximum fee is below the least fee at the base fees of the block. -/
structure InsufficientMaxFee where
  /-- The maximum fee of the transaction. -/
  maxFee : Nat
  /-- The fee that the transaction needs at least. -/
  required : Nat
  deriving DecidableEq, Repr

/-- Why a frame transaction is invalid once its frames run. -/
inductive FrameInvalidity where
  /-- The claim of the proof frame at `index`, counted from 0, does not hold. -/
  | claimFailed (index : Nat)
  /-- A `VERIFY` frame failed, at `index`, counted from 0. -/
  | verifyFailed (index : Nat)
  /-- A `SENDER` frame, at `index`, runs before the sender approved execution. -/
  | senderNotApproved (index : Nat)
  /-- No frame approved payment. -/
  | noPayer
  deriving DecidableEq, Repr

end EthLib.Execution.FrameTransactions
