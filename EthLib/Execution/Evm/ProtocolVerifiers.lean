module

public import EthLib.Cryptography.Secp256k1.Address
public import EthLib.Cryptography.Secp256k1.Recovery
public import EthLib.Execution.Evm.Environment

/-!
# `Evm.ProtocolVerifiers`

The two protocol verifiers of frame transactions, from Hegotá: secp256k1 and leanSPHINCS.

Each is a reserved address that only a proof frame evaluates, natively, with no code.

[EIP-8141 at 2a8d5a46][eip-8141-2a8d5a46] defines just these two, so `0x81a2` is ordinary.

Each takes a 32-byte key, a 32-byte message and a proof, and checks one signature scheme.

[EIP-8141 at 4ac9c0fd][eip-8141] defines their checks and gas.

The leanSPHINCS key, proof and gas follow that revision, not the later one at 2a8d5a46.

leanSPHINCS is leanVM's scheme: the [`lean_sphincs` crate][crate] of leanVM defines it.

EIP-8141 names that crate.

No EIP specifies leanSPHINCS on its own, so EthLib takes leanVM as its source.

The verification is `Sphincs.verifyWithKeccak` of leanVM's [statement package][sphincs].

That package sits in the same repository.

The crate is the same at the commit of leanVM that the lakefile pins.

The specification cannot import that package, so the block environment supplies the check.

The bindings pass leanVM's verification to their runs of blocks and transactions.

The definitions pass it, and properties restate that.

Their JSON-RPC export passes them too.

The Engine API takes no payload from Hegotá, so it keeps the default, which rejects every proof.

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#protocol-verifiers
[eip-8141-2a8d5a46]: https://github.com/ethereum/EIPs/blob/2a8d5a46622e01fe04eb602965c33fdd1cc6d57f/EIPS/eip-8141.md#protocol-verifiers
[crate]: https://github.com/leanEthereum/leanVM/tree/f26be5b12a353776deca4bd44c5834c9bc773691/crates/lean_sphincs
[sphincs]: https://github.com/leanEthereum/leanVM/blob/7784c66c30b7dd8e06423058190a7cb4f73511ef/formal/Statement/LeanSphincs.lean#L654-L656
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base
open EthLib.Cryptography.Secp256k1
open EthLib.Execution.FrameTransactions

/-- The gas of the secp256k1 verifier. -/
def SECP256K1_VERIFIER_GAS : Nat := 3000

/-- The gas of the leanSPHINCS verifier. -/
def LEANSPHINCS_VERIFIER_GAS : Nat := 13200

/-- The bytes of a leanSPHINCS signature, the proof that its verifier takes. -/
def LEANSPHINCS_SIGNATURE_LENGTH : Nat := 7740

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

/-- The leanSPHINCS verifier: whether `proof` is a signature of `msg` under the public key `key`.

The block environment gives the check of leanVM's scheme. -/
def leanSphincsVerifier (verifiers : ProofVerifiers) (key msg : Bytes32) (proof : ByteArray) :
    Bool :=
  -- The input `key ‖ msg ‖ proof` has 7804 bytes.
  proof.size = LEANSPHINCS_SIGNATURE_LENGTH && verifiers.leanSphincs key msg proof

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
