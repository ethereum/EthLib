module

public import EthLib.Base.Address
public import EthLib.Base.ByteOrder
public import EthLib.Base.Bytes
public import EthLib.Base.Fork
public import EthLib.Base.Hash32
public import EthLib.Base.U256
public import EthLib.Cryptography.Kzg.Types

/-!
# `FrameTransactions.Types`

The frame transaction of type `0x06`, its frames and its constants.

[EIP-8141][eip-8141] defines it at Hegotá, with a field of nonce keys that it reserves empty.

Leading `PROOF` frames carry its signatures and proofs, each one a claim that a verifier checks.

At the provisional fork, [EIP-8250][eip-8250] lets the nonce keys select keyed nonces.

There too, [EIP-7906][eip-7906] adds the `ASSERT` mode.

The constants include the recent root contract of EIP-8272, which a frame of the transaction calls.

The EVM and the transaction rules both read these types, so they sit below both.

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#frame-transaction
[eip-8250]: https://github.com/ethereum/EIPs/blob/bdec619add117cc7d79d21a0d6551216016b4104/EIPS/eip-8250.md#transaction-payload
[eip-7906]: https://github.com/ethereum/EIPs/blob/bdec619add117cc7d79d21a0d6551216016b4104/EIPS/eip-7906.md#the-assert-frame-mode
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

/-- The secp256k1 protocol verifier of EIP-8141: `SECP256K1_VERIFIER`, a provisional address. -/
def SECP256K1_VERIFIER : Address := toAddressMasked (BitVec.ofNat 256 0x81a1)

/-- The leanSPHINCS protocol verifier of EIP-8141: `LEANSPHINCS_VERIFIER`, a provisional address. -/
def LEANSPHINCS_VERIFIER : Address := toAddressMasked (BitVec.ofNat 256 0x81a3)

/-- The selector of a set-delegate frame: `SET_DELEGATE_SELECTOR` of [EIP-8141][eip-8141].

It leads the data of the frame.

It is the first four bytes of `keccak256("setDelegate(address)")`.

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#constants -/
def SET_DELEGATE_SELECTOR : ByteArray := ⟨#[0xca, 0x5e, 0xb5, 0xe1]⟩

/-- The length of the data of a set-delegate frame: `SET_DELEGATE_DATA_LENGTH` of EIP-8141.

It is the selector, then a delegate of 20 bytes. -/
def SET_DELEGATE_DATA_LENGTH : Nat := 24

/-! ## Modes and flags -/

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
  /-- Prove a claim with the verifier at the target, in the leading frames. -/
  | proof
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
  -- EIP-8141, Mode: `PROOF` is 3.
  | .proof => 3
  -- EIP-7906: `ASSERT` is 4.
  | .assert => 4

/-- The mode of a number, or none: no other number is a valid mode. -/
def ofCode? : Nat → Option FrameMode
  | 0 => some .default
  | 1 => some .verify
  | 2 => some .sender
  | 3 => some .proof
  | 4 => some .assert
  | _ => none

end FrameMode

/-- The flags of a frame:

- its approval scope in bits 0 and 1;
- the atomic batch in bit 2.

Bits 3 and above are reserved, so a frame that sets one does not decode.

Which of the three bits a frame may set depends on its mode, which the static rules check. -/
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

end FrameFlags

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
  /-- The nonce keys of EIP-8250; the static rules require them strictly increasing.

  An empty list selects the account nonce.

  EIP-8141 reserves the field and requires it empty before EIP-8250 activates. -/
  nonceKeys : List U256
  /-- The nonce of EIP-8141, or the sequence number that every selected key must hold. -/
  nonceSeq : UInt64
  /-- The account that the transaction acts for. -/
  sender : Address
  /-- The frames, in the order in which they run. -/
  frames : List Frame
  /-- The fees. -/
  fees : TransactionFees
  /-- The versioned hash of each blob. -/
  blobVersionedHashes : List Cryptography.Kzg.VersionedHash
  deriving DecidableEq

/-- The first fork that decodes a frame transaction.

An `ASSERT` frame needs the provisional fork; any other form needs Hegotá.

Nonce keys decode at Hegotá too, where the static rules reject them. -/
def FrameTransaction.fork (tx : FrameTransaction) : Fork :=
  -- EIP-7906 adds the `ASSERT` mode.
  if tx.frames.any (·.mode == .assert) then .provisional else .hegota

/-- The account that a frame runs at: its target, or the sender when it has none. -/
def FrameTransaction.resolveTarget (tx : FrameTransaction) (frame : Frame) : Address :=
  -- EIP-8141, Behavior: the target, or the sender when the frame has none.
  frame.target.getD tx.sender

/-- The big-endian word of the 32 bytes of `bytes` from `offset`, zero past its end. -/
def claimWord (bytes : ByteArray) (offset : Nat) : U256 :=
  BitVec.ofNat 256 (ByteOrder.ofBE (bytes.extract offset (offset + 32)).data.toList)

/-- The canonical 32-byte signature hash: the first 32 bytes of the 40-byte one. -/
def signatureHashPrefix (hash40 : Vector UInt8 40) : Hash32 :=
  -- EIP-8141, Signature Hash: `compute_sig_hash_40(tx)[:32]`.
  Vector.ofFn fun i => hash40[i.val]

/-! ## Claims

[EIP-8141][eip-8141] encodes a claim as `k ‖ m ‖ key ‖ msg`.

It has two length bytes, then the key of `k` bytes and the message of `m` bytes.

[eip-8141]: https://github.com/ethereum/EIPs/blob/e20631d9bdb1971a07c4670519237f5477c8d6cf/EIPS/eip-8141.md#proof-frames
-/

/-- The length `k` of the key of the claim that `data` starts with: its first byte. -/
def claimKeyLength (data : ByteArray) : Nat :=
  -- A missing byte reads as 0, a length that the static rules reject.
  (data[0]?.getD 0).toNat

/-- The length `m` of the message of the claim that `data` starts with: its second byte. -/
def claimMessageLength (data : ByteArray) : Nat :=
  (data[1]?.getD 0).toNat

/-- The bytes of the claim that `data` starts with: `2 + k + m`. -/
def claimLength (data : ByteArray) : Nat :=
  2 + claimKeyLength data + claimMessageLength data

/-- Whether the key of the claim that `data` starts with has a nonzero byte. -/
def claimKeyNonzero (data : ByteArray) : Bool :=
  (data.extract 2 (2 + claimKeyLength data)).data.any (· != 0)

/-- Whether `data` starts with a claim: both lengths 32 to 64, every byte present, a nonzero key.

It holds exactly when EIP-8141 accepts the claim before it hashes the transaction. -/
def validClaim (data : ByteArray) : Bool :=
  -- EIP-8141, Proof Frames: the key length is from 32 to 64, and so is the message length.
  decide (32 ≤ claimKeyLength data ∧ claimKeyLength data ≤ 64) &&
    decide (32 ≤ claimMessageLength data ∧ claimMessageLength data ≤ 64) &&
    -- The data holds every byte of the claim, and some byte of the key is not zero.
    decide (claimLength data ≤ data.size) && claimKeyNonzero data

/-- The claim of `data` with the signature hash in place of a zero message of 32 or 40 bytes.

The result keeps both length bytes, and `sigHash40` is the 40-byte signature hash.

A message of exactly 32 or 40 zero bytes takes the hash of that length; any other is literal.

The data must hold the whole claim, as the static rules check. -/
def resolveClaim (data sigHash40 : ByteArray) : ByteArray :=
  -- EIP-8141, Proof Frames: the message runs from `2 + k` to the end of the claim.
  let start := 2 + claimKeyLength data
  let m := claimMessageLength data
  if (m = 32 ∨ m = 40) ∧ (data.extract start (claimLength data)).data.all (· == 0) then
    data.extract 0 start ++ sigHash40.extract 0 m
  else data.extract 0 (claimLength data)

/-- The claim `0x20 ‖ 0x20 ‖ key ‖ msg` of a 32-byte key and a 32-byte message. -/
def wordClaim (key msg : U256) : ByteArray :=
  ⟨#[32, 32]⟩ ++ ⟨key.toBeBytes.toArray⟩ ++ ⟨msg.toBeBytes.toArray⟩

/-- The claim that the data of a proof frame starts with, as it encodes it. -/
def Frame.claim (frame : Frame) : ByteArray :=
  frame.data.extract 0 (claimLength frame.data)

/-- The proof of a proof frame: its data after the claim, perhaps empty. -/
def Frame.proof (frame : Frame) : ByteArray :=
  frame.data.extract (claimLength frame.data) frame.data.size

end EthLib.Execution.FrameTransactions
