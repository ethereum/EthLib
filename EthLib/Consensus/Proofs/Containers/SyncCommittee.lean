module

public import EthLib.Consensus.Containers.SyncCommittee
public import EthLib.Consensus.Proofs.Containers.Misc

/-!
# Proofs: the sync committee containers are lawful

Each container has distinct field names, and converts to and from its fields.

So its bytes decode back to it.

A vector or bit vector whose length comes from the preset needs that length to be positive.

The keys of the members whose bit is set are keys of the committee, in order, one for each set bit.
-/

@[expose] public section

namespace EthLib.Consensus

open Serialization.Ssz

variable {preset : Preset}

instance [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] : LawfulSszType (SyncCommittee preset) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

instance [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] : LawfulSszType (SyncAggregate preset) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType SyncCommitteeMessage :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance [NeZero (syncSubcommitteeSize preset)] :
    LawfulSszType (SyncCommitteeContribution preset) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

instance [NeZero (syncSubcommitteeSize preset)] : LawfulSszType (ContributionAndProof preset) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

instance [NeZero (syncSubcommitteeSize preset)] :
    LawfulSszType (SignedContributionAndProof preset) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType SyncAggregatorSelectionData :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

/-! ## The keys of the members whose bit is set -/

/-- Keys zipped with bits and kept on the bit are bits zipped with keys and kept on the bit. -/
private theorem map_filter_zip_eq_filterMap_zip {β : Type} : ∀ (keys : List β) (bits : List Bool),
    ((keys.zip bits).filter (·.2)).map (·.1) =
      (bits.zip keys).filterMap fun (bit, key) => if bit then some key else none
  | [], _ => by simp
  | _ :: _, [] => by simp
  | key :: keys, bit :: bits => by
    cases bit <;> simp [map_filter_zip_eq_filterMap_zip keys bits]

/-- The keys of the members whose bit is set are the bits zipped with the keys, kept on the bit.

The rule of the light client writes the list in this form, and the definition is equal to it. -/
theorem SyncCommittee.participantKeys_eq_filterMap_zip (committee : SyncCommittee preset)
    (bits : Bitvector preset.SYNC_COMMITTEE_SIZE.toNat) :
    committee.participantKeys bits =
      ((bits.bits.toList.zip committee.pubkeys.toList).filterMap
        fun (bit, key) => if bit then some key else none).toArray := by
  rw [← map_filter_zip_eq_filterMap_zip]
  apply Array.ext'
  simp only [SyncCommittee.participantKeys, Array.toList_map, Array.toList_filter,
    Array.toList_zip]
  rfl

/-- The key of a member whose bit is set is a key of the committee. -/
theorem SyncCommittee.mem_pubkeys_of_mem_participantKeys {committee : SyncCommittee preset}
    {bits : Bitvector preset.SYNC_COMMITTEE_SIZE.toNat} {key : Cryptography.Bls.BLSPubkey}
    (member : key ∈ committee.participantKeys bits) : key ∈ committee.pubkeys.toList := by
  -- The key is the first part of a pair of a member's key and its bit.
  obtain ⟨pair, kept, rfl⟩ := Array.mem_map.mp member
  have paired := (Array.of_mem_zip (Array.mem_filter.mp kept).1).1
  simpa using paired

/-- The key of a seat whose bit is set is among the keys of the members whose bit is set. -/
theorem SyncCommittee.mem_participantKeys (committee : SyncCommittee preset)
    (bits : Bitvector preset.SYNC_COMMITTEE_SIZE.toNat)
    (seat : Fin preset.SYNC_COMMITTEE_SIZE.toNat) (set : bits.bits[seat] = true) :
    committee.pubkeys[seat] ∈ committee.participantKeys bits := by
  refine Array.mem_map.mpr ⟨(committee.pubkeys[seat], bits.bits[seat]),
    Array.mem_filter.mpr ⟨?_, set⟩, rfl⟩
  exact Array.mem_iff_getElem.mpr ⟨seat, by simp, by simp⟩

/-- The keys of the members whose bit is set keep the committee order: a sublist of its keys. -/
theorem SyncCommittee.participantKeys_sublist (committee : SyncCommittee preset)
    (bits : Bitvector preset.SYNC_COMMITTEE_SIZE.toNat) :
    (committee.participantKeys bits).toList.Sublist committee.pubkeys.toList := by
  have kept := (List.filter_sublist (p := fun pair : Cryptography.Bls.BLSPubkey × Bool => pair.2)
    (l := committee.pubkeys.toList.zip bits.bits.toList)).map (·.1)
  rw [List.map_fst_zip (by simp)] at kept
  rwa [SyncCommittee.participantKeys, Array.toList_map, Array.toList_filter, Array.toList_zip]

/-- The keys of the members whose bit is set number as many as the set bits. -/
theorem SyncCommittee.size_participantKeys (committee : SyncCommittee preset)
    (bits : Bitvector preset.SYNC_COMMITTEE_SIZE.toNat) :
    (committee.participantKeys bits).size = bits.bits.toList.count true := by
  have seconds : (committee.pubkeys.toList.zip bits.bits.toList).map (·.2) = bits.bits.toList :=
    List.map_snd_zip (by simp)
  rw [SyncCommittee.participantKeys, Array.size_map, ← Array.length_toList, Array.toList_filter,
    Array.toList_zip, ← List.countP_eq_length_filter, ← seconds, List.count_eq_countP,
    List.countP_map]
  exact List.countP_congr fun pair _ => by simp

end EthLib.Consensus
