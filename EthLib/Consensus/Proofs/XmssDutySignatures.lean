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

/-- With room, the duties of a validator draw exactly the leaves from its counter on, one each.

They are the leaves at or above the counter and below the counter plus their number. -/
theorem XmssSigning.Room.mem_leaves_iff (room : signing.Room validators)
    (member : index ∈ validators) {leaf : UInt64} :
    leaf ∈ (signing.duties index).map (signing.leaf index) ↔
      (signing.counter index).nextLeafIndex ≤ leaf ∧
        leaf.toNat <
          (signing.counter index).nextLeafIndex.toNat + (signing.duties index).length := by
  obtain ⟨nodup, fits⟩ := room index member
  have keyLeaves : XMSS_KEY_LEAVES.toNat = 2 ^ 32 := by decide
  rw [keyLeaves] at fits
  rw [UInt64.le_iff_toNat_le]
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
      used.Nodup ∧ ∀ leaf ∈ used, ¬((signing.counter index).nextLeafIndex ≤ leaf ∧
        leaf.toNat <
          (signing.counter index).nextLeafIndex.toNat + (signing.duties index).length) := by
  -- The duties alone draw distinct leaves.
  have drawn : ((signing.duties index).map (signing.leaf index)).Nodup := by
    simpa using room.nodup_append_leaves member List.nodup_nil (by simp)
  rw [List.nodup_append]
  constructor
  · rintro ⟨distinct, -, apart⟩
    exact ⟨distinct, fun leaf hit inside =>
      apart leaf hit leaf ((room.mem_leaves_iff member).mpr inside) rfl⟩
  · rintro ⟨distinct, outside⟩
    exact ⟨distinct, drawn, fun leaf hit other listed same =>
      outside leaf hit (same ▸ (room.mem_leaves_iff member).mp listed)⟩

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
    obtain ⟨message, equation⟩ := signed duty listed
    rw [equation]
    exact encodes _ _ (room.leaf_lt_keyLeaves member listed)
  rw [same]
  exact fresh

end EthLib.Consensus
