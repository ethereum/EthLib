module

import EthLib.Base.ByteOrder
import EthLib.Base.Hex
import EthLib.Cryptography.Hash.Keccak
import Lean.Data.Json
import Spec.Schemes.LeanXmss

/-!
# Verify the leanXMSS proof of possession from the sys-asm test of EIP-8483

The same public key, message and signature go to the Python verifier.
-/

open EthLib.Base EthLib.Cryptography.Hash.Keccak

private def field (request : Lean.Json) (name : String) (n : Nat) : IO (Vector UInt8 n) := do
  let digits ← IO.ofExcept (request.getObjValAs? String name)
  let some bytes := hexBytes? digits.toList | throw (IO.userError s!"bad hex in {name}")
  if h : bytes.data.size = n then return ⟨bytes.data, h⟩
  throw (IO.userError s!"expected {n} bytes for {name}")

/-- The 40 signed bytes of EIP-8483, Add PQ registration request. -/
private def message (chain : Nat) (bls : Vector UInt8 48) (key : Vector UInt8 40) :
    Vector UInt8 40 :=
  -- POP_DOMAIN = Keccak-256 of the ASCII domain string.
  let domain := keccak256 "leanXMSS registration proof of possession v1".toUTF8
  -- Keccak-256(POP_DOMAIN || BE_256(chain) || bls || key), then eight zero bytes.
  let input := domain ++ ByteOrder.toBE 32 chain ++ bls ++ key
  keccak256 ⟨input.toArray⟩ ++ Vector.replicate 8 (0 : UInt8)

public def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected the path of proof_of_possession.json")
  let request ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let chain ← IO.ofExcept (request.getObjValAs? Nat "chain_id")
  unless chain = 31337 do throw (IO.userError "expected chain 31337")
  let bls ← field request "bls_pubkey" 48
  let key ← field request "xmss_pubkey" 40
  let signature ← field request "signature" 2264
  let signed := message chain bls key
  -- The sys-asm fixture signs at leaf 0x04030201, stored most significant byte first.
  unless (LeanXmss.Signature.mk signature).leafIndex = 0x04030201 do
    throw (IO.userError "wrong signing leaf")
  unless LeanXmss.verify ⟨key⟩ ⟨signed⟩ ⟨signature⟩ do
    throw (IO.userError "rejected the proof of possession")
  -- The key is P || root, with 20 bytes per half.
  let swapped : Vector UInt8 40 := key.extract 20 40 ++ key.extract 0 20
  if LeanXmss.verify ⟨swapped⟩ ⟨signed⟩ ⟨signature⟩ then
    throw (IO.userError "accepted the swapped key halves")
  -- Change only the order of the four leaf bytes.
  let reversed := (signature.extract 0 4).reverse ++ signature.extract 4 2264
  if LeanXmss.verify ⟨key⟩ ⟨signed⟩ ⟨reversed⟩ then
    throw (IO.userError "accepted the reversed leaf")
  -- Changing the last padding byte tests that the verifier reads the whole message.
  if LeanXmss.verify ⟨key⟩ ⟨signed.set 39 1⟩ ⟨signature⟩ then
    throw (IO.userError "accepted a change to the last message byte")
  for bytes in [key.toList, signed.toList, signature.toList] do
    IO.println (hexString bytes)
