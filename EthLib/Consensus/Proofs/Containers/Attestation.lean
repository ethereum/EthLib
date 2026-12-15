module

public import EthLib.Consensus.Containers.Attestation
public import EthLib.Consensus.Proofs.Containers.Misc
public import EthLib.Serialization.Proofs.Ssz.Typed.ForkKind
public import EthLib.Serialization.Proofs.Ssz.Typed.Since
public import EthLib.Serialization.Proofs.Ssz.Type.Legality

/-!
# Proofs: the attestation containers are lawful at every fork

Each container has distinct field names at every fork, and converts to and from its fields.

So its bytes decode back to it, at every fork.

The upgrade of each container to Gloas keeps all its contents, so it loses nothing.

An indexed attestation carries to any fork whose bound fits its indices.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- Before Electra, an attestation covers at most the validators of one committee, as at Phase 0. -/
theorem maxAttesters_of_lt (before : fork < .pectra) :
    maxAttesters preset fork = preset.MAX_VALIDATORS_PER_COMMITTEE.toNat := by
  simp [maxAttesters, show ¬Fork.pectra ≤ fork from Nat.not_le.mpr before]

/-- From Electra, an attestation covers at most the validators of all committees of a slot. -/
theorem maxAttesters_of_le (after : .pectra ≤ fork) :
    maxAttesters preset fork =
      preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * (maxCommitteesPerSlot preset fork).toNat := by
  simp [maxAttesters, after]

/-- The bound on the attesters does not shrink from one fork to a later one before PQ.

Assume the preset allows at least one committee per slot. -/
theorem maxAttesters_mono {post : Fork} (later : fork ≤ post) (postBefore : post < .pq)
    (committeesPositive : 0 < preset.MAX_COMMITTEES_PER_SLOT) :
    maxAttesters preset fork ≤ maxAttesters preset post := by
  have positive : 0 < preset.MAX_COMMITTEES_PER_SLOT.toNat :=
    UInt64.lt_iff_toNat_lt.mp committeesPositive
  -- Both forks come before PQ, so they share the number of committees.
  have same : ∀ {other : Fork}, other < .pq → maxCommitteesPerSlot preset other =
      preset.MAX_COMMITTEES_PER_SLOT := fun before => by
    simp [maxCommitteesPerSlot, show ¬Fork.pq ≤ _ from Nat.not_le.mpr before]
  by_cases electra : Fork.pectra ≤ fork
  · rw [maxAttesters_of_le electra, maxAttesters_of_le (Nat.le_trans electra later),
      same postBefore, same (Nat.lt_of_le_of_lt later postBefore)]
    exact Nat.le_refl _
  · rw [maxAttesters_of_lt (Nat.lt_of_not_le electra)]
    by_cases electraPost : Fork.pectra ≤ post
    · rw [maxAttesters_of_le electraPost, same postBefore]
      exact Nat.le_mul_of_pos_right _ positive
    · rw [maxAttesters_of_lt (Nat.lt_of_not_le electraPost)]
      exact Nat.le_refl _

/-- The field names of an attestation are distinct at every fork. -/
theorem Attestation.names_nodup : (Attestation.names fork).Nodup := by
  have all : (["aggregation_bits", "data", "signature", "committee_bits"] : List String).Nodup :=
    by decide
  exact all.sublist
    (((List.Sublist.refl _).append (untilNames_sublist _)).append (sinceNames_sublist _))

-- A slot of any fork has a committee bit when both counts of the preset are positive.
instance [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    [NeZero preset.MAX_COMMITTEES_PER_SLOT_PQ.toNat] :
    NeZero (maxCommitteesPerSlot preset fork).toNat := by
  unfold maxCommitteesPerSlot
  split <;> infer_instance

-- The bit vector of committees needs at least one committee in a slot.
--
-- From Gloas the progressive layout holds every field, so it is lawful too.
instance [NeZero (maxCommitteesPerSlot preset fork).toNat] :
    LawfulSszType (Attestation preset fork) :=
  .forkContainer
    (fun gloas => by
      have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) gloas
      by_cases before : fork < .pq
      · have absent : ¬Fork.pq ≤ fork := Nat.not_le.mpr before
        exact ⟨by simp [Attestation.activeFields, absent], by simp [Attestation.activeFields,
          absent, maxActiveFields], by simp [Attestation.activeFields, SszFields.descs, electra,
          absent, before]⟩
      · have present : Fork.pq ≤ fork := Nat.le_of_not_lt before
        exact ⟨by simp [Attestation.activeFields, present], by simp [Attestation.activeFields,
          present, maxActiveFields], by simp [Attestation.activeFields, SszFields.descs, electra,
          present, before]⟩)
    ⟨by
      by_cases electra : Fork.pectra ≤ fork <;> by_cases before : fork < .pq <;>
        simp [Attestation.names, sinceNames, untilNames, SszFields.descs, electra, before],
     by simp [Attestation.names],
     Attestation.names_nodup⟩
    (fun _ => rfl) (fun _ => rfl)

/-- The fields of an indexed attestation at a fork: three, the last one changing at PQ. -/
theorem IndexedAttestation.names_eq :
    IndexedAttestation.names fork =
      ["attesting_indices", "data", if fork < .pq then "signature" else "proof"] := by
  by_cases before : fork < .pq
  · have absent : ¬Base.Fork.pq ≤ fork := Nat.not_le.mpr before
    simp [IndexedAttestation.names, untilNames, sinceNames, before, absent]
  · have present : Base.Fork.pq ≤ fork := Nat.le_of_not_lt before
    simp [IndexedAttestation.names, untilNames, sinceNames, before, present]

-- From Gloas the progressive layout holds every field, with a gap from PQ.
instance : LawfulSszType (IndexedAttestation preset fork) :=
  .forkContainer
    (fun _ => by
      by_cases before : fork < .pq
      · have absent : ¬Fork.pq ≤ fork := Nat.not_le.mpr before
        exact ⟨by simp [IndexedAttestation.activeFields, absent],
          by simp [IndexedAttestation.activeFields, absent, maxActiveFields],
          by simp [IndexedAttestation.activeFields, SszFields.descs, absent, before]⟩
      · have present : Fork.pq ≤ fork := Nat.le_of_not_lt before
        exact ⟨by simp [IndexedAttestation.activeFields, present],
          by simp [IndexedAttestation.activeFields, present, maxActiveFields],
          by simp [IndexedAttestation.activeFields, SszFields.descs, present, before]⟩)
    ⟨by
      rw [IndexedAttestation.names_eq]
      by_cases before : fork < .pq
      · have absent : ¬Fork.pq ≤ fork := Nat.not_le.mpr before
        simp [SszFields.descs, before, absent]
      · have present : Fork.pq ≤ fork := Nat.le_of_not_lt before
        simp [SszFields.descs, before, present],
     by simp [IndexedAttestation.names_eq],
     by rw [IndexedAttestation.names_eq]; split <;> decide⟩
    (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType (AttesterSlashing preset fork) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

/-- The fields of an aggregate and proof at a fork: three, the last one changing at PQ. -/
theorem AggregateAndProof.names_eq :
    AggregateAndProof.names fork =
      ["aggregator_index", "aggregate", if fork < .pq then "selection_proof" else "proof"] := by
  by_cases before : fork < .pq
  · have absent : ¬Base.Fork.pq ≤ fork := Nat.not_le.mpr before
    simp [AggregateAndProof.names, untilNames, sinceNames, before, absent]
  · have present : Base.Fork.pq ≤ fork := Nat.le_of_not_lt before
    simp [AggregateAndProof.names, untilNames, sinceNames, before, present]

-- Before PQ the selection proof is the third field, and from PQ the STARK proof.
instance [NeZero (maxCommitteesPerSlot preset fork).toNat] :
    LawfulSszType (AggregateAndProof preset fork) :=
  .container ⟨by
      rw [AggregateAndProof.names_eq]
      by_cases before : fork < .pq
      · have absent : ¬Base.Fork.pq ≤ fork := Nat.not_le.mpr before
        simp [SszFields.descs, before, absent]
      · have present : Base.Fork.pq ≤ fork := Nat.le_of_not_lt before
        simp [SszFields.descs, before, present],
     by simp [AggregateAndProof.names_eq],
     by rw [AggregateAndProof.names_eq]; split <;> decide⟩
    (fun _ => rfl) (fun _ => rfl)

instance [NeZero (maxCommitteesPerSlot preset fork).toNat] :
    LawfulSszType (SignedAggregateAndProof preset fork) :=
  .container ⟨by rw [SszFields.descs_signed_length]; rfl, by simp, by decide⟩ (fun _ => rfl)
    (fun _ => rfl)

instance : LawfulSszType (SingleAttestation fork) :=
  .container ⟨by
      by_cases before : fork < .pq
      · have absent : ¬Base.Fork.pq ≤ fork := Nat.not_le.mpr before
        simp [SszFields.descs, before, absent]
      · have present : Base.Fork.pq ≤ fork := Nat.le_of_not_lt before
        simp [SszFields.descs, before, present], by simp, by decide⟩
    (fun _ => rfl) (fun _ => rfl)

/-- The upgrade of an attestation to Gloas keeps its bits, data, signature and committee bits. -/
theorem Attestation.upgradeToGloas_spec (pre : Attestation preset .fusaka) :
    pre.upgradeToGloas.aggregationBits.bits = pre.aggregationBits.bits ∧
      pre.upgradeToGloas.data = pre.data ∧
      pre.upgradeToGloas.signature (by decide) = pre.signature (by decide) ∧
      pre.upgradeToGloas.committeeBits (by decide) = pre.committeeBits (by decide) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Two attestations with one upgrade are equal, so the upgrade loses nothing. -/
theorem Attestation.upgradeToGloas_injective :
    Function.Injective (Attestation.upgradeToGloas (preset := preset)) := by
  intro a b same
  have bits := congrArg (fun x => x.aggregationBits.bits) same
  have data := congrArg Attestation.data same
  have signature := congrArg (fun x => x.signature (by decide)) same
  have committees := congrArg (fun x => x.committeeBits (by decide)) same
  obtain ⟨⟨bitsA, boundA⟩, dataA, signatureA, committeesA⟩ := a
  obtain ⟨⟨bitsB, boundB⟩, dataB, signatureB, committeesB⟩ := b
  simp only [Attestation.upgradeToGloas] at bits data signature committees
  subst bits data
  have : signatureA = signatureB := funext fun _ => signature
  subst this
  have : committeesA = committeesB := funext fun _ => committees
  subst this
  rfl

/-- The upgrade of an indexed attestation to Gloas keeps its indices, data and signature. -/
theorem IndexedAttestation.upgradeToGloas_spec (pre : IndexedAttestation preset .fusaka) :
    pre.upgradeToGloas.attestingIndices.data = pre.attestingIndices.data ∧
      pre.upgradeToGloas.data = pre.data ∧
      pre.upgradeToGloas.signature (by decide) = pre.signature (by decide) :=
  ⟨rfl, rfl, rfl⟩

/-- Two indexed attestations with one upgrade are equal, so the upgrade loses nothing. -/
theorem IndexedAttestation.upgradeToGloas_injective :
    Function.Injective (IndexedAttestation.upgradeToGloas (preset := preset)) := by
  intro a b same
  obtain ⟨⟨indicesA, boundA⟩, dataA, signatureA, proofA⟩ := a
  obtain ⟨⟨indicesB, boundB⟩, dataB, signatureB, proofB⟩ := b
  have indices := congrArg (fun x => x.attestingIndices.data) same
  have data := congrArg (·.data) same
  have signature := congrArg (fun x => x.signature (by decide)) same
  simp only [IndexedAttestation.upgradeToGloas] at indices data signature
  subst indices data
  have : signatureA = signatureB := funext fun _ => signature
  subst this
  have : proofA = proofB := funext fun later => absurd later (by decide)
  subst this
  rfl

/-- An indexed attestation in the form of another fork, with the same indices, data and signature.

Its indices must fit the bound of the other fork.

Both forks must sit on the same side of PQ, so that they carry the same kind of signature. -/
def IndexedAttestation.atFork {post : Fork} (indexed : IndexedAttestation preset fork)
    (fits : indexed.attestingIndices.data.size ≤ maxAttesters preset post)
    (era : fork < .pq ↔ post < .pq) :
    IndexedAttestation preset post where
  attestingIndices := ⟨indexed.attestingIndices.data, withinBound_forkLimit_same fits⟩
  data := indexed.data
  signature := fun before => indexed.signature (era.mpr before)
  proof := fun pq => indexed.proof (Nat.le_of_not_lt fun before => absurd pq
    (Nat.not_le_of_lt (era.mp before)))

/-- The upgrade of an indexed attestation to Gloas is its form at Gloas. -/
theorem IndexedAttestation.upgradeToGloas_eq_atFork (pre : IndexedAttestation preset .fusaka) :
    pre.upgradeToGloas =
      pre.atFork (post := .glamsterdam) pre.attestingIndices.size_le_limit (by decide) := by
  simp only [IndexedAttestation.upgradeToGloas, IndexedAttestation.atFork]
  congr
  funext pq
  exact absurd pq (by decide)

/-- The upgrade of an attester slashing to Gloas upgrades each of its two attestations. -/
theorem AttesterSlashing.upgradeToGloas_spec (pre : AttesterSlashing preset .fusaka) :
    pre.upgradeToGloas.attestation1 = pre.attestation1.upgradeToGloas ∧
      pre.upgradeToGloas.attestation2 = pre.attestation2.upgradeToGloas :=
  ⟨rfl, rfl⟩

/-- Two attester slashings with one upgrade are equal, so the upgrade loses nothing. -/
theorem AttesterSlashing.upgradeToGloas_injective :
    Function.Injective (AttesterSlashing.upgradeToGloas (preset := preset)) := by
  intro a b same
  simp only [AttesterSlashing.upgradeToGloas, AttesterSlashing.mk.injEq] at same
  cases a
  cases b
  simp only [AttesterSlashing.mk.injEq]
  exact ⟨IndexedAttestation.upgradeToGloas_injective same.1,
    IndexedAttestation.upgradeToGloas_injective same.2⟩

end EthLib.Consensus
