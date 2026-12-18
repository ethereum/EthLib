module

public import Common.LeanSphincs.Bridge
public import Common.LeanXmss.Bridge
public import EthLib.Cryptography.Proofs.HashSignatures
public import EthLib.Cryptography.Proofs.Hash.Keccak.LeanVM

/-!
# leanXMSS and leanSPHINCS over EthLib's Keccak-f[1600]

Each verification as deployed runs over leanVM's Keccak-f[1600].

That permutation is EthLib's Keccak-f[1600], read and written back on leanVM's lanes.
-/

@[expose] public section

namespace EthLib.Cryptography.HashSignatures

open Hash.Keccak

/-- leanXMSS verification as deployed is its verification over EthLib's Keccak-f[1600]. -/
theorem Xmss.verify_eq_verify_keccakF (publicKey : Xmss.PublicKey) (message : Message)
    (signature : Xmss.Signature) :
    Xmss.verify publicKey message signature =
      Id.run (LeanXmss.Fields.verify (m := Id)
        (fun state => (keccakF (State.ofLeanVM state)).toLeanVM) publicKey message signature) := by
  rw [Xmss.verify, LeanXmss.verify_eq_verifyWithKeccak]
  show Id.run (LeanXmss.Fields.verify (m := Id) LeanVM.Semantics.keccakF1600 publicKey
    message signature) = _
  rw [show (LeanVM.Semantics.keccakF1600 : LeanVM.Semantics.KeccakState → Id _) =
    fun state => (keccakF (State.ofLeanVM state)).toLeanVM from funext keccakF1600_eq_toLeanVM]

/-- leanSPHINCS verification as deployed is its verification over EthLib's Keccak-f[1600]. -/
theorem Sphincs.verify_eq_verify_keccakF (publicKey : Sphincs.PublicKey) (message : Message)
    (signature : Sphincs.Signature) :
    Sphincs.verify publicKey message signature =
      Id.run (_root_.Sphincs.OverPermutation.verify (m := Id)
        (fun state => (keccakF (State.ofLeanVM state)).toLeanVM) publicKey message signature) := by
  rw [Sphincs.verify, _root_.Sphincs.verify_eq_verifyWithKeccak]
  show Id.run (_root_.Sphincs.OverPermutation.verify (m := Id) LeanVM.Semantics.keccakF1600
    publicKey message signature) = _
  rw [show (LeanVM.Semantics.keccakF1600 : LeanVM.Semantics.KeccakState → Id _) =
    fun state => (keccakF (State.ofLeanVM state)).toLeanVM from funext keccakF1600_eq_toLeanVM]

end EthLib.Cryptography.HashSignatures
