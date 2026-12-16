module

public import EthLib.Consensus.Proofs.XmssLeaves
public import EthLib.Cryptography.Proofs.Xmss.SignatureLeaves

/-!
# Proofs: leanXMSS duties after earlier signatures with the same key

The [proof of possession][pop] in this revision of EIP-8483 uses leaf zero.

A validator can account for it and any other leaves it used before signing for its duties.

[pop]: https://github.com/ethereum/EIPs/blob/03b1c726e1f3c8a2a3ad3a9793e7253c110bb811/EIPS/eip-8483.md#reusing-leaf-0-for-proofs-of-possession
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Xmss

variable {signing : XmssSigning} {validators : Finset ValidatorIndex} {index : ValidatorIndex}
  {used : List UInt64}

/-- With room for its duties, a validator draws different leaves for them and avoids earlier leaves.

The earlier leaves are distinct and all lie below the starting counter. -/
theorem XmssSigning.Room.nodup_append_leaves (room : signing.Room validators)
    (member : index ∈ validators) (distinct : used.Nodup)
    (below : ∀ leaf ∈ used, leaf < (signing.counter index).nextLeafIndex) :
    (used ++ (signing.duties index).map (signing.leaf index)).Nodup := by
  obtain ⟨_, run⟩ := room.exists_run member
  -- The signer starts with the same counter in memory and on record.
  refine (run.nodup_append distinct ?_).1
  intro leaf hit
  exact ⟨below leaf hit, by simpa using below leaf hit⟩

/-- The leaf indices of one signature per duty are distinct and avoid the earlier leaves.

The earlier leaves are distinct and below the starting counter.

The duties are distinct and fit in the remaining leaves.

The prover must write the requested leaf into the signature. -/
theorem XmssSigning.Room.nodup_append_signature_leaves (room : signing.Room validators)
    (member : index ∈ validators) (distinct : used.Nodup)
    (below : ∀ leaf ∈ used, leaf < (signing.counter index).nextLeafIndex)
    (encodes : signing.prover.EncodesLeafOn (signing.key index))
    {preset : Preset} {fork : Base.Fork} {config : Config}
    {stateOf : XmssDuty → BeaconState preset fork} {signatureOf : XmssDuty → XMSSSignature}
    (signed : ∀ duty ∈ signing.duties index,
      duty.SignedAt config (stateOf duty) signing.prover (signing.key index)
        (signing.leaf index duty) (signatureOf duty)) :
    (used.map UInt64.toNat ++ (signing.duties index).map fun duty =>
      (signatureOf duty).toLeanVM.fields.leafIndex.val).Nodup := by
  -- Read the indices as natural numbers, as leanVM does.
  have fresh := (room.nodup_append_leaves member distinct below).map
    (f := UInt64.toNat) (fun _ _ => UInt64.toNat_inj.mp)
  rw [List.map_append, List.map_map] at fresh
  -- The signature of each listed duty carries its assigned leaf.
  have same : ((signing.duties index).map fun duty =>
      (signatureOf duty).toLeanVM.fields.leafIndex.val) =
      (signing.duties index).map (UInt64.toNat ∘ signing.leaf index) := by
    apply List.map_congr_left
    intro duty listed
    obtain ⟨root, equation⟩ := (signed duty listed).signs
    rw [equation]
    exact encodes _ _ (room.leaf_lt_keyLeaves member listed)
  rw [same]
  exact fresh

end EthLib.Consensus
