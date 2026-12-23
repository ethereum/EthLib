module

public import EthLib.Consensus.Proofs.XmssLeaves
public import EthLib.Cryptography.Proofs.Xmss.SignatureLeaves

/-!
# Proofs: leanXMSS duties after earlier signatures with the same key

A [proof of possession][pop] under EIP-8483 can use any leaf.

A validator can account for it and any other leaves it used before signing for its duties.

[pop]: https://github.com/ethereum/EIPs/blob/35150b7f2bd6bc6bb7291e2e370d09ddb7d24dc2/EIPS/eip-8483.md#reusing-a-leaf-for-proofs-of-possession
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Xmss

variable {signing : XmssSigning} {validators : Finset ValidatorIndex} {index : ValidatorIndex}
  {used : List UInt64}

/-- With room, the duties of a validator draw exactly the leaves from its counter on, one each.

They are the leaves at or above the counter and below the counter plus their number. -/
theorem XmssSigning.Room.mem_leaves_iff (room : signing.Room validators)
    (member : index ∈ validators) {leaf : UInt64} :
    leaf ∈ (signing.duties index).map (signing.leaf index) ↔
      (signing.counter index).nextLeafIndex.toNat ≤ leaf.toNat ∧
        leaf.toNat <
          (signing.counter index).nextLeafIndex.toNat + (signing.duties index).length := by
  obtain ⟨nodup, fits⟩ := room index member
  have keyLeaves : XMSS_KEY_LEAVES.toNat = 2 ^ 32 := by decide
  rw [keyLeaves] at fits
  constructor
  · rintro hit
    obtain ⟨duty, listed, rfl⟩ := List.mem_map.mp hit
    have place := List.idxOf_lt_length_of_mem listed
    -- The counter plus the place of the duty stays below `2^32`, so nothing wraps.
    simp only [XmssSigning.leaf, XmssDuty.drawnLeaf, UInt64.toNat_add, Nat.toUInt64_eq]
    rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rintro ⟨low, high⟩
    -- The duty at the place of the leaf, counted from the counter, draws it.
    have place : leaf.toNat - (signing.counter index).nextLeafIndex.toNat <
        (signing.duties index).length := by omega
    refine List.mem_map.mpr ⟨_, List.getElem_mem place, ?_⟩
    simp only [XmssSigning.leaf, XmssDuty.drawnLeaf, nodup.idxOf_getElem]
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, Nat.toUInt64_eq]
    rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- With room, a validator repeats no leaf exactly when no earlier leaf is one its duties draw.

The earlier leaves must also be distinct. -/
theorem XmssSigning.Room.nodup_append_leaves_iff (room : signing.Room validators)
    (member : index ∈ validators) :
    (used ++ (signing.duties index).map (signing.leaf index)).Nodup ↔
      used.Nodup ∧ ∀ leaf ∈ used, ¬((signing.counter index).nextLeafIndex.toNat ≤ leaf.toNat ∧
        leaf.toNat <
          (signing.counter index).nextLeafIndex.toNat + (signing.duties index).length) := by
  -- The duties alone draw distinct leaves.
  have drawn : ((signing.duties index).map (signing.leaf index)).Nodup := by
    obtain ⟨_, run⟩ := room.exists_run member
    exact run.nodup
  rw [List.nodup_append]
  constructor
  · rintro ⟨distinct, -, apart⟩
    exact ⟨distinct, fun leaf hit inside =>
      apart leaf hit leaf ((room.mem_leaves_iff member).mpr inside) rfl⟩
  · rintro ⟨distinct, outside⟩
    exact ⟨distinct, drawn, fun leaf hit other listed same =>
      outside leaf hit (same ▸ (room.mem_leaves_iff member).mp listed)⟩

/-- With room, a validator draws different leaves for its duties and avoids earlier leaves.

The earlier leaves are distinct and all lie below the starting counter. -/
theorem XmssSigning.Room.nodup_append_leaves (room : signing.Room validators)
    (member : index ∈ validators) (distinct : used.Nodup)
    (below : ∀ leaf ∈ used, leaf < (signing.counter index).nextLeafIndex) :
    (used ++ (signing.duties index).map (signing.leaf index)).Nodup :=
  (room.nodup_append_leaves_iff member).mpr ⟨distinct, fun leaf hit inside =>
    Nat.not_lt.mpr inside.1 (UInt64.lt_iff_toNat_lt.mp (below leaf hit))⟩

/-- The leaf indices of one signature per duty are distinct and avoid the earlier leaves.

The earlier leaves are distinct and below the starting counter.

The duties are distinct and fit, and the prover signs each at its leaf, as for a signed duty.

The prover must write the requested leaf into the signature. -/
theorem XmssSigning.Room.nodup_append_signature_leaves (room : signing.Room validators)
    (member : index ∈ validators) (distinct : used.Nodup)
    (below : ∀ leaf ∈ used, leaf < (signing.counter index).nextLeafIndex)
    (encodes : signing.prover.EncodesLeafOn (signing.key index))
    {signatureOf : XmssDuty → XMSSSignature}
    (signed : ∀ duty ∈ signing.duties index, ∃ message,
      signatureOf duty =
        signing.prover.sign (signing.key index) (signing.leaf index duty) message) :
    (used.map UInt64.toNat ++ (signing.duties index).map fun duty =>
      (signatureOf duty).toLeanVM.fields.leafIndex.val).Nodup := by
  obtain ⟨_, run⟩ := room.exists_run member
  -- The earlier leaves lie below the counter, both persisted and in memory.
  have under : ∀ leaf ∈ used,
      XmssSigner.Below { record := signing.counter index, memory := some (signing.counter index) }
        leaf :=
    fun leaf hit => ⟨below leaf hit, fun _ inMemory => Option.some.inj inMemory ▸ below leaf hit⟩
  -- The signature of each listed duty signs at its assigned leaf.
  have made : List.Forall₂ (fun leaf signature => ∃ message,
      signature = signing.prover.sign (signing.key index) leaf message)
      ((signing.duties index).map (signing.leaf index))
      ((signing.duties index).map signatureOf) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact signed
  have fresh := run.nodup_append_leafIndex (List.Sublist.refl _) distinct under encodes made
  rwa [List.map_map] at fresh

end EthLib.Consensus
