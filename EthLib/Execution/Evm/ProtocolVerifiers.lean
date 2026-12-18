module

public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Cryptography.Secp256k1.Address
public import EthLib.Cryptography.Secp256k1.Recovery
public import EthLib.Execution.Evm.Environment

/-!
# `Evm.ProtocolVerifiers`

The two protocol verifiers of frame transactions, from Hegotá: secp256k1 and leanSPHINCS.

Each is a reserved address that only a proof frame evaluates, natively, with no code.

[EIP-8141][eip-8141] defines just these two, with their checks and gas, so `0x81a2` is ordinary.

Each takes a resolved claim with its two length bytes, then a proof.

The secp256k1 verifier takes a 32-byte key and a 32-byte message.

The leanSPHINCS verifier takes the 40-byte public key and a 40-byte message, then the signature.

The block environment supplies the leanSPHINCS signature check.

[eip-8141]: https://github.com/ethereum/EIPs/blob/4cebdca7c381465dfe83f761be46786e8c63489c/EIPS/eip-8141.md#protocol-verifiers
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base
open EthLib.Cryptography.Secp256k1
open EthLib.Execution.FrameTransactions

/-- The gas of the secp256k1 verifier. -/
def SECP256K1_VERIFIER_GAS : Nat := 3000

/-- The gas of the leanSPHINCS verifier. -/
def LEANSPHINCS_VERIFIER_GAS : Nat := 23500

/-- The bytes of a leanSPHINCS public key: its 20-byte `PK.seed`, then its 20-byte `PK.root`. -/
def LEANSPHINCS_PUBLIC_KEY_LENGTH : Nat := 40

/-- The bytes of the message signed by leanSPHINCS. -/
def LEANSPHINCS_MESSAGE_LENGTH : Nat := 40

/-- The bytes of a leanSPHINCS signature. -/
def LEANSPHINCS_SIGNATURE_LENGTH : Nat := 6772

/-- The bytes of the input of the leanSPHINCS verifier: both lengths, key, message, signature. -/
def LEANSPHINCS_INPUT_LENGTH : Nat :=
  2 + LEANSPHINCS_PUBLIC_KEY_LENGTH + LEANSPHINCS_MESSAGE_LENGTH + LEANSPHINCS_SIGNATURE_LENGTH

/-- The addresses of the protocol verifiers. -/
def protocolVerifierAddresses : List Address :=
  [SECP256K1_VERIFIER, LEANSPHINCS_VERIFIER]

/-- Whether an address is a protocol verifier at `fork`: one of the two, from Hegotá. -/
def isProtocolVerifier (fork : Fork) (address : Address) : Bool :=
  fork ≥ .hegota && protocolVerifierAddresses.contains address

/-- The secp256k1 verifier: whether `proof` is a signature of `msg` by the address `key`.

The proof is `v ‖ r ‖ s`, 1 and 32 and 32 bytes, and the key is the address, left-padded. -/
def secp256k1Verifier (key msg : Bytes32) (proof : ByteArray) : Bool :=
  -- The input `0x20 ‖ 0x20 ‖ key ‖ msg ‖ proof` has 131 bytes.
  if hsize : proof.size ≠ 65 then false
  else
    let v := (proof[0]'(by omega)).toNat
    let r := (claimWord proof 1).toNat
    let s := (claimWord proof 33).toNat
    -- `v` is the recovery id, 0 or 1, and `0 < r < n` and `0 < s ≤ n / 2`, the low `s` of EIP-2.
    if v ≤ 1 ∧ 0 < r ∧ r < Fn.modulus ∧ 0 < s ∧ Ecdsa.isLowS s then
      -- The key that the signature recovers has the address `key`.
      match Ecdsa.recover msg r s (if v = 0 then 0 else 1) with
      | .ok (.affine x y) => key = (address x y).toU256.toBeBytes
      | _ => false
    else false

/-- The leanSPHINCS verifier: whether `input` is a key, a message and its signature under the key.

The input is `0x28 ‖ 0x28 ‖ key ‖ msg ‖ signature`, of 40, 40 and 6772 bytes.

The block environment gives the check of the signature, on the message as it is. -/
def leanSphincsVerifier (verifiers : ProofVerifiers) (input : ByteArray) : Bool :=
  -- EIP-8141, Protocol Verifiers: 6854 bytes, and both length bytes are 40.
  decide (input.size = LEANSPHINCS_INPUT_LENGTH) &&
    input[0]? == some 40 && input[1]? == some 40 &&
    -- The key is bytes 2 to 42, the message 42 to 82, and the signature the rest.
    verifiers.leanSphincs (input.extract 2 42) (input.extract 42 82) (input.extract 82 input.size)

/-- The gas of a protocol verifier, or none for another address. -/
def protocolVerifierGas (address : Address) : Option Nat :=
  if address = SECP256K1_VERIFIER then some SECP256K1_VERIFIER_GAS
  else if address = LEANSPHINCS_VERIFIER then some LEANSPHINCS_VERIFIER_GAS
  else none

/-- The key, the message and the proof of an input of the secp256k1 verifier.

The input is `0x20 ‖ 0x20 ‖ key ‖ msg ‖ proof`: a resolved claim, then the proof.

It is none for an input of fewer than 66 bytes, or unless both length bytes are 32. -/
def secp256k1InputParts (input : ByteArray) : Option (Bytes32 × Bytes32 × ByteArray) :=
  -- EIP-8141, Protocol Verifiers: the secp256k1 verifier checks that both length bytes are 32.
  if input.size < 66 ∨ input[0]? ≠ some 32 ∨ input[1]? ≠ some 32 then none
  else some ((claimWord input 2).toBeBytes, (claimWord input 34).toBeBytes,
    input.extract 66 input.size)

/-- Whether the protocol verifier at `address` accepts `input`, the resolved claim and the proof.

It holds when `gas` covers the price of the verifier and the verifier accepts the input.

It never holds for an address that is no protocol verifier. -/
def proveProtocolInput (verifiers : ProofVerifiers) (address : Address) (input : ByteArray)
    (gas : Nat) : Bool :=
  match protocolVerifierGas address with
  | none => false
  | some cost =>
    decide (cost ≤ gas) &&
      if address = SECP256K1_VERIFIER then
        match secp256k1InputParts input with
        | some (key, msg, proof) => secp256k1Verifier key msg proof
        | none => false
      else leanSphincsVerifier verifiers input

end EthLib.Execution.Evm
