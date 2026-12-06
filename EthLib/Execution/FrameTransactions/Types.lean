module

public import EthLib.Base.Address
public import EthLib.Base.Bytes
public import EthLib.Base.Hash32
public import EthLib.Base.U256
public import EthLib.Cryptography.Kzg.Types

/-!
# `FrameTransactions.Types`

The frame transaction of type `0x06`, its frames, its signature entries and its constants.

[EIP-8141][eip-8141] defines it, with the nonce fields of [EIP-8250][eip-8250].

[EIP-7906][eip-7906] adds the `ASSERT` mode.

The constants include the recent root contract of EIP-8272, which a frame of the transaction calls.

The EVM and the transaction rules both read these types, so they sit below both.

[eip-8141]: https://github.com/ethereum/EIPs/blob/f1bcca1b56ee91fe115d2a8d8fd731fd6ca38bb3/EIPS/eip-8141.md#frame-transaction
[eip-8250]: https://github.com/ethereum/EIPs/blob/247fb3ff622b0f7b652bdfcb8d58d20170b51e89/EIPS/eip-8250.md#transaction-payload
[eip-7906]: https://github.com/ethereum/EIPs/blob/25ac2920ea3a958911e380498bb7c8fbca201542/EIPS/eip-7906.md#the-assert-frame-mode
-/

@[expose] public section

namespace EthLib.Execution.FrameTransactions

open EthLib.Base

/-! ## Constants -/

/-- The type of a frame transaction: `FRAME_TX_TYPE` of EIP-8141. -/
def FRAME_TX_TYPE : UInt8 := 0x06

/-- The most frames of one frame transaction: `MAX_FRAMES` of EIP-8141. -/
def MAX_FRAMES : Nat := 64

/-- The expiry verifier contract of EIP-8141.

Its code is an ordinary contract, which the protocol does not install. -/
def EXPIRY_VERIFIER : Address :=
  toAddressMasked (BitVec.ofNat 256 0x81413f0cF12e9b6a49B1D0439E081c577D57FfFf)

/-- The length in bytes of the data of an expiry verifier frame: a 64-bit big-endian timestamp. -/
def EXPIRY_DATA_LENGTH : Nat := 8

/-- The nonce manager contract of EIP-8250, whose storage holds the keyed nonces.

Its code is an ordinary contract, which the protocol does not install. -/
def NONCE_MANAGER : Address :=
  toAddressMasked (BitVec.ofNat 256 0x8250968C12e01A19d6F667b9B2F3b3A4d0e51cB7)

/-- The most nonce keys of one frame transaction: `MAX_NONCE_KEYS` of EIP-8250. -/
def MAX_NONCE_KEYS : Nat := 16

/-- The single-use nonce sequence, `2^64 - 1`: `MAX_NONCE_SEQ` of EIP-8250.

With nonce keys, it asks that every key is unused, and it exhausts each one. -/
def MAX_NONCE_SEQ : Nat := 2 ^ 64 - 1

/-- The recent root contract of [EIP-8272][eip-8272]: `RECENT_ROOT_ADDRESS`.

Its code is an ordinary contract, which the protocol does not install.

[eip-8272]: https://github.com/ethereum/EIPs/blob/5e32ce9abb16d8a8d1a55b65fc2aa55b606b882c/EIPS/eip-8272.md#constants -/
def RECENT_ROOT_ADDRESS : Address :=
  toAddressMasked (BitVec.ofNat 256 0x8272D9679689Ea2f307140CdF9002D27dC00Ffff)

/-! ## Modes, flags and schemes -/

/-- The mode of a frame, which sets how it runs.

The numbers live only in the table of codes below.

An EIP that adds a mode adds a case and a row of that table. -/
inductive FrameMode where
  /-- Run as the entry point `0xaa`. -/
  | default
  /-- Validate the transaction, read-only except for `APPROVE`. -/
  | verify
  /-- Run as the sender, once the sender has approved execution. -/
  | sender
  /-- Check the outcome of the transaction, read-only, in the trailing frames of EIP-7906. -/
  | assert
  deriving DecidableEq, Repr

namespace FrameMode

/-- The number of a mode in the transaction. -/
def code : FrameMode → Nat
  -- EIP-8141, Mode: `DEFAULT` is 0, `VERIFY` is 1 and `SENDER` is 2.
  | .default => 0
  | .verify => 1
  | .sender => 2
  -- EIP-7906: `ASSERT` is 3.
  | .assert => 3

/-- The mode of a number, or none: no other number is a valid mode. -/
def ofCode? : Nat → Option FrameMode
  | 0 => some .default
  | 1 => some .verify
  | 2 => some .sender
  | 3 => some .assert
  | _ => none

theorem ofCode?_code (m : FrameMode) : ofCode? m.code = some m := by
  cases m <;> rfl

theorem code_of_ofCode? {n : Nat} {m : FrameMode} (h : ofCode? n = some m) : m.code = n := by
  unfold ofCode? at h
  split at h <;> first | (cases h; rfl) | cases h

end FrameMode

/-- The flags of a frame: its approval scope in bits 0 and 1, and the atomic batch in bit 2.

Bits 3 and above are reserved, so a frame that sets one does not decode. -/
structure FrameFlags where
  /-- Bit 0: the frame may approve payment. -/
  approvePayment : Bool
  /-- Bit 1: the frame may approve execution. -/
  approveExecution : Bool
  /-- Bit 2: the frame is in an atomic batch with the next frame. -/
  atomicBatch : Bool
  deriving DecidableEq, Repr

namespace FrameFlags

/-- No flag set. -/
def none : FrameFlags := ⟨false, false, false⟩

/-- The flags as a number below 8. -/
def toNat (f : FrameFlags) : Nat :=
  -- EIP-8141, Flags: bit positions count from 0 at the least significant bit.
  f.approvePayment.toNat + 2 * f.approveExecution.toNat + 4 * f.atomicBatch.toNat

/-- The flags of a number, or none when a reserved bit, 3 or above, is set. -/
def ofNat? (n : Nat) : Option FrameFlags :=
  -- EIP-8141, Flags: bits 3 and above are reserved, so the flags are below 8.
  if n < 8 then some ⟨n.testBit 0, n.testBit 1, n.testBit 2⟩ else Option.none

/-- Whether the frame carries an approval scope: bit 0 or bit 1. -/
def hasApprovalScope (f : FrameFlags) : Bool :=
  -- EIP-8141, Scope Operand: bit 0 approves payment and bit 1 approves execution.
  f.approvePayment || f.approveExecution

theorem toNat_lt (f : FrameFlags) : f.toNat < 8 := by
  rcases f with ⟨_ | _, _ | _, _ | _⟩ <;> decide

theorem ofNat?_toNat (f : FrameFlags) : ofNat? f.toNat = some f := by
  rcases f with ⟨_ | _, _ | _, _ | _⟩ <;> decide

theorem toNat_of_ofNat? {n : Nat} {f : FrameFlags} (h : ofNat? n = some f) : f.toNat = n := by
  unfold ofNat? at h
  split at h
  · cases h
    rename_i hn
    match n, hn with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
  · cases h

end FrameFlags

/-- The scheme of a signature entry, which sets how its bytes are read. -/
inductive SignatureScheme where
  /-- Bytes that the protocol does not check, which EVM code may read. -/
  | arbitrary
  /-- An ECDSA signature over secp256k1, `v ‖ r ‖ s`. -/
  | secp256k1
  /-- An ECDSA signature over P-256, `r ‖ s ‖ qx ‖ qy`. -/
  | p256
  deriving DecidableEq, Repr

namespace SignatureScheme

/-- The number of a scheme in the transaction. -/
def code : SignatureScheme → Nat
  -- EIP-8141, Transaction Signatures: 0, 1 and 2, with 3 to 255 reserved.
  | .arbitrary => 0
  | .secp256k1 => 1
  | .p256 => 2

/-- The scheme of a number, or none for a reserved number. -/
def ofCode? : Nat → Option SignatureScheme
  | 0 => some .arbitrary
  | 1 => some .secp256k1
  | 2 => some .p256
  | _ => none

theorem ofCode?_code (s : SignatureScheme) : ofCode? s.code = some s := by
  cases s <;> rfl

theorem code_of_ofCode? {n : Nat} {s : SignatureScheme} (h : ofCode? n = some s) :
    s.code = n := by
  unfold ofCode? at h
  split at h <;> first | (cases h; rfl) | cases h

end SignatureScheme

/-! ## The transaction -/

/-- The two gas budgets of a frame, one per dimension of EIP-8037.

Neither budget pays for the other dimension. -/
structure GasLimits where
  /-- The most execution gas that the frame may use. -/
  execution : UInt64
  /-- The most state gas that the frame may use. -/
  state : UInt64
  deriving DecidableEq, Repr

/-- A frame: one call that the transaction makes. -/
structure Frame where
  /-- How the frame runs. -/
  mode : FrameMode
  /-- The approval scope and the atomic batch flag. -/
  flags : FrameFlags
  /-- The account that the frame calls, or none for the sender. -/
  target : Option Address
  /-- The gas budgets of the frame. -/
  limits : GasLimits
  /-- The wei that the sender sends with the frame. -/
  value : U256
  /-- The call data of the frame. -/
  data : ByteArray
  deriving DecidableEq

/-- A signature entry, which the protocol checks before any frame runs. -/
structure FrameSignature where
  /-- How the signature bytes are read. -/
  scheme : SignatureScheme
  /-- The signer address, 20 bytes, or empty for the sender; any length decodes. -/
  signer : ByteArray
  /-- An explicit 32-byte digest, or none for the canonical signature hash. -/
  message : Option Bytes32
  /-- The signature bytes. -/
  signature : ByteArray
  deriving DecidableEq

/-- The fees of a frame transaction.

Both decode at any size, and the static rules bound them below `2^256`. -/
structure TransactionFees where
  /-- The most wei that the transaction pays for its execution, state and blob gas together. -/
  maxFee : Nat
  /-- The priority fee per unit of gas. -/
  maxPriorityFeePerGas : Nat
  deriving DecidableEq, Repr

/-- A frame transaction, the payload of type `0x06`. -/
structure FrameTransaction where
  /-- The chain of the transaction, a 64-bit number, as in the other typed transactions. -/
  chainId : UInt64
  /-- The nonce keys, in strictly increasing order; none selects the account nonce. -/
  nonceKeys : List U256
  /-- The sequence number that every selected key must hold. -/
  nonceSeq : UInt64
  /-- The account that the transaction acts for. -/
  sender : Address
  /-- The frames, in the order in which they run. -/
  frames : List Frame
  /-- The signature entries. -/
  signatures : List FrameSignature
  /-- The fees. -/
  fees : TransactionFees
  /-- The versioned hash of each blob. -/
  blobVersionedHashes : List Cryptography.Kzg.VersionedHash
  deriving DecidableEq

/-- The account that a frame runs at: its target, or the sender when it has none. -/
def FrameTransaction.resolveTarget (tx : FrameTransaction) (frame : Frame) : Address :=
  -- EIP-8141, Behavior: the target, or the sender when the frame has none.
  frame.target.getD tx.sender

end EthLib.Execution.FrameTransactions
