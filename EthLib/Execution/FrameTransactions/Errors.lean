module

public import EthLib.Cryptography.Kzg.Types
public import EthLib.Serialization.Rlp.Item

/-!
# `FrameTransactions.Errors`

Why a frame transaction fails: at decoding, the static rules, the nonce check or the fee check.

[EIP-8141][eip-8141] gives the rules, with the nonce rules of [EIP-8250][eip-8250].

[eip-8141]: https://github.com/ethereum/EIPs/blob/7188434ff8a816c192663fb8b150ae344ad52fa3/EIPS/eip-8141.md#constraints
[eip-8250]: https://github.com/ethereum/EIPs/blob/75fa26cc90d42dbb34e34fa69e7363ae7cc4c7e0/EIPS/eip-8250.md#stateful-validity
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
  /-- A frame that is not an `ASSERT` frame follows one. -/
  | afterAssert
  /-- A frame that may approve execution targets an account other than the sender. -/
  | approveExecutionTarget
  /-- A `VERIFY` frame carries the atomic batch flag. -/
  | batchedVerify
  /-- An `ASSERT` frame carries the atomic batch flag. -/
  | batchedAssert
  /-- The last frame carries the atomic batch flag. -/
  | batchAtLastFrame
  /-- A frame with the atomic batch flag precedes a `VERIFY` frame. -/
  | batchBeforeVerify
  /-- A frame with the atomic batch flag precedes an `ASSERT` frame. -/
  | batchBeforeAssert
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
  /-- A proof frame sets a flag other than the committed proof. -/
  | proofFlags
  /-- A proof frame has a state gas limit. -/
  | proofStateGas
  /-- The data of a proof frame has `length` bytes, fewer than the 64 of a claim. -/
  | proofDataLength (length : Nat)
  /-- The key of a proof frame is zero. -/
  | proofZeroKey
  /-- A proof frame commits to its proof, and its message is zero, the signature hash. -/
  | proofCommitZeroMessage
  /-- A frame other than a proof frame sets the committed proof flag. -/
  | proofFlagOutsideProof
  deriving DecidableEq, Repr

/-- Why a frame transaction fails its static rules. -/
inductive FrameError where
  /-- Before the provisional fork, the transaction has nonce keys or an `ASSERT` frame. -/
  | formAfterFork
  /-- From the provisional fork, the transaction has the nonce of EIP-8141 and no nonce keys. -/
  | missingNonceKeys
  /-- The transaction selects the account nonce at the single-use sequence `2^64 - 1`. -/
  | nonceOverflow
  /-- The transaction has `count` nonce keys, more than 16. -/
  | nonceKeyCount (count : Nat)
  /-- The nonce key at `index`, counted from 0, is not above the key before it. -/
  | nonceKeysNotIncreasing (index : Nat)
  /-- The maximum fee `fee` is `2^256` or more. -/
  | maxFeeOverflow (fee : Nat)
  /-- The priority fee per gas `fee` is `2^256` or more. -/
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
  /-- The execution gas `gas` that the cap of EIP-7825 bounds is above `2^24`. -/
  | gasLimitExceeded (gas : Nat)
  deriving DecidableEq, Repr

/-- Why a frame transaction fails the stateful nonce check. -/
inductive NonceError where
  /-- A selected domain holds `current`, above the sequence `seq` of the transaction. -/
  | tooLow (current seq : Nat)
  /-- A selected key holds `current`, not 0, under the single-use sequence. -/
  | keyUsed (current : Nat)
  /-- A selected domain holds `current`, below the sequence `seq` of the transaction. -/
  | tooHigh (current seq : Nat)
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
