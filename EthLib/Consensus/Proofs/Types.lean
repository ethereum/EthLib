module

public import EthLib.Consensus.Types
public import EthLib.Serialization.Proofs.Ssz.Typed.Basic
public import EthLib.Serialization.Proofs.Ssz.Typed.Root

/-!
# `Consensus.Proofs.Types`

The SSZ forms of five structures around bytes keep the laws of those bytes.

They are a BLS public key, a KZG commitment, a KZG proof, a versioned hash and a leanXMSS key.

Each encodes, decodes and roots as its bytes.
-/

@[expose] public section

namespace EthLib.Consensus

open Serialization.Ssz

instance : LawfulSszType Cryptography.Bls.BLSPubkey :=
  .wrapper Cryptography.Bls.BLSPubkey.mk Cryptography.Bls.BLSPubkey.bytes
    (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType Cryptography.Kzg.VersionedHash :=
  .wrapper Cryptography.Kzg.VersionedHash.mk Cryptography.Kzg.VersionedHash.bytes
    (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType Cryptography.Kzg.KZGCommitment :=
  .wrapper Cryptography.Kzg.KZGCommitment.mk Cryptography.Kzg.KZGCommitment.bytes
    (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType Cryptography.Kzg.KZGProof :=
  .wrapper Cryptography.Kzg.KZGProof.mk Cryptography.Kzg.KZGProof.bytes
    (fun _ => rfl) (fun _ => rfl)

/-- A leanXMSS key encodes, decodes and roots as its bytes. -/
instance : LawfulSszType Cryptography.Xmss.XMSSPubkey :=
  .wrapper Cryptography.Xmss.XMSSPubkey.mk Cryptography.Xmss.XMSSPubkey.bytes
    (fun _ => rfl) (fun _ => rfl)

/-- A key, a hash, a commitment or a proof is a fixed number of bytes, so it is always sized. -/
instance : SszType.AlwaysSized Cryptography.Bls.BLSPubkey := .of_countsBounded rfl

@[inherit_doc instAlwaysSizedBLSPubkey]
instance : SszType.AlwaysSized Cryptography.Kzg.VersionedHash := .of_countsBounded rfl

@[inherit_doc instAlwaysSizedBLSPubkey]
instance : SszType.AlwaysSized Cryptography.Kzg.KZGCommitment := .of_countsBounded rfl

@[inherit_doc instAlwaysSizedBLSPubkey]
instance : SszType.AlwaysSized Cryptography.Kzg.KZGProof := .of_countsBounded rfl

/-- The SSZ values of public keys are the values of their bytes. -/
theorem map_toValue_blsPubkey (pubkeys : List Cryptography.Bls.BLSPubkey) :
    pubkeys.map SszType.toValue = (pubkeys.map (·.bytes)).map SszType.toValue := by
  rw [List.map_map]
  rfl

/-- The SSZ values of commitments are the values of their bytes. -/
theorem map_toValue_kzgCommitment (commitments : List Cryptography.Kzg.KZGCommitment) :
    commitments.map SszType.toValue = (commitments.map (·.bytes)).map SszType.toValue := by
  rw [List.map_map]
  rfl

end EthLib.Consensus
