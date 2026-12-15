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

Each takes a 32-byte key, a 32-byte message and a proof, and checks one signature scheme.

A leanSPHINCS proof is a 36-byte public key followed by a 5646-byte signature.

Its claim key is the Keccak-256 hash of that public key.

The block environment supplies the leanSPHINCS signature check.

[eip-8141]: https://github.com/ethereum/EIPs/blob/2a8d5a46622e01fe04eb602965c33fdd1cc6d57f/EIPS/eip-8141.md#protocol-verifiers
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base
open EthLib.Cryptography.Secp256k1
open EthLib.Execution.FrameTransactions

/-- The gas of the secp256k1 verifier. -/
def SECP256K1_VERIFIER_GAS : Nat := 3000

/-- The gas of the leanSPHINCS verifier. -/
def LEANSPHINCS_VERIFIER_GAS : Nat := 21200

/-- The bytes of the public key carried by a leanSPHINCS proof. -/
def LEANSPHINCS_PUBLIC_KEY_LENGTH : Nat := 36

/-- The bytes of the message signed by leanSPHINCS. -/
def LEANSPHINCS_MESSAGE_LENGTH : Nat := 36

/-- The bytes of a leanSPHINCS signature. -/
def LEANSPHINCS_SIGNATURE_LENGTH : Nat := 5646

/-- The bytes of a leanSPHINCS proof: the public key, then the signature. -/
def LEANSPHINCS_PROOF_LENGTH : Nat := LEANSPHINCS_PUBLIC_KEY_LENGTH + LEANSPHINCS_SIGNATURE_LENGTH

/-- The 36 bytes that leanSPHINCS signs for a claim: its 32-byte message, then four zero bytes. -/
def leanSphincsMessage (msg : Bytes32) : ByteArray :=
  bytesOfVector msg ++ ByteArray.mk #[0, 0, 0, 0]

/-- The addresses of the protocol verifiers. -/
def protocolVerifierAddresses : List Address :=
  [SECP256K1_VERIFIER, LEANSPHINCS_VERIFIER]

/-- Whether an address is a protocol verifier at `fork`: one of the two, from Hegotá. -/
def isProtocolVerifier (fork : Fork) (address : Address) : Bool :=
  fork ≥ .hegota && protocolVerifierAddresses.contains address

/-- The secp256k1 verifier: whether `proof` is a signature of `msg` by the address `key`.

The proof is `v ‖ r ‖ s`, 1 and 32 and 32 bytes, and the key is the address, left-padded. -/
def secp256k1Verifier (key msg : Bytes32) (proof : ByteArray) : Bool :=
  -- The input `key ‖ msg ‖ proof` has 129 bytes.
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

/-- The leanSPHINCS verifier: whether `proof` is a public key and a signature of `msg` under it.

The proof is the 36-byte public key, then the 5646-byte signature.

It also checks that the claim key is the Keccak-256 hash of that public key.

The block environment gives the check of the signature, on the message and four zero bytes. -/
def leanSphincsVerifier (verifiers : ProofVerifiers) (key msg : Bytes32) (proof : ByteArray) :
    Bool :=
  let publicKey := proof.extract 0 LEANSPHINCS_PUBLIC_KEY_LENGTH
  let signature := proof.extract LEANSPHINCS_PUBLIC_KEY_LENGTH proof.size
  decide (proof.size = LEANSPHINCS_PROOF_LENGTH) &&
    (key == Cryptography.Hash.Keccak.keccak256 publicKey) &&
    verifiers.leanSphincs publicKey (leanSphincsMessage msg) signature

/-- The gas of a protocol verifier, or none for another address. -/
def protocolVerifierGas (address : Address) : Option Nat :=
  if address = SECP256K1_VERIFIER then some SECP256K1_VERIFIER_GAS
  else if address = LEANSPHINCS_VERIFIER then some LEANSPHINCS_VERIFIER_GAS
  else none

/-- Whether the protocol verifier at `address` proves the claim of `key` on `msg` with `proof`.

The claim holds when `gas` covers the price of the verifier and the proof is valid.

It never holds for an address that is no protocol verifier. -/
def proveWithProtocolVerifier (verifiers : ProofVerifiers) (address : Address)
    (key msg : Bytes32) (proof : ByteArray) (gas : Nat) : Bool :=
  match protocolVerifierGas address with
  | none => false
  | some cost =>
    decide (cost ≤ gas) &&
      if address = SECP256K1_VERIFIER then secp256k1Verifier key msg proof
      else leanSphincsVerifier verifiers key msg proof

end EthLib.Execution.Evm
