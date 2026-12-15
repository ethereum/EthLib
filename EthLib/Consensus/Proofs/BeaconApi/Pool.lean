module

public import EthLib.Consensus.BeaconApi.Pool

/-!
# Proofs: the answers of the pool endpoints

The attestations answer lists an attestation of the pool exactly when it matches the filters.

Before Electra the committee filter reads the index of the data.

From Electra it reads the committee bits.

The payload attestations answer lists one exactly when it has the slot that the filter names.

Each answer keeps the order of the pool, and an absent filter keeps every object.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Lean Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-! ## Committees -/

/-- An index is a committee of the bits exactly when it is below their size and its bit is set.

It needs at most `2^64` bits, so each position below their size fits an index of 64 bits. -/
theorem mem_getCommitteeIndices_iff {n : Nat} (small : n ≤ 2 ^ 64) {bits : Bitvector n}
    {index : CommitteeIndex} :
    index ∈ getCommitteeIndices bits ↔
      ∃ below : index.toNat < n, bits.bits[index.toNat] = true := by
  unfold getCommitteeIndices
  simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists]
  constructor
  · rintro ⟨bit, position, mem, set, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?] at mem
    obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp mem
    have inside : position < n := by simpa using bound
    have read : position.toUInt64.toNat = position := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    subst set
    refine ⟨by rw [read]; exact inside, ?_⟩
    simp only [read]
    simpa using value
  · rintro ⟨below, set⟩
    refine ⟨true, index.toNat, ?_, rfl, by simp⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [below, set]

/-- From Electra, an attestation names the committees whose bits are set. -/
theorem attestationCommittees_of_electra (attestation : Attestation preset fork)
    (electra : .pectra ≤ fork) :
    attestationCommittees attestation =
      getCommitteeIndices (attestation.committeeBits electra) := by
  simp [attestationCommittees, electra]

/-- Before Electra, an attestation names the one committee of its data. -/
theorem attestationCommittees_of_lt (attestation : Attestation preset fork)
    (early : fork < .pectra) :
    attestationCommittees attestation = [attestation.data.index] := by
  have : ¬ .pectra ≤ fork := Nat.not_le_of_lt early
  simp [attestationCommittees, this]

/-! ## Attestations -/

/-- The answer lists an attestation exactly when the pool holds it and it matches each filter.

A slot filter matches the slot of its data, and a committee filter one of its committees. -/
theorem mem_selectPoolAttestations {pool : List (Attestation preset fork)} {slot : Option Slot}
    {committeeIndex : Option CommitteeIndex} {attestation : Attestation preset fork} :
    attestation ∈ selectPoolAttestations pool slot committeeIndex ↔
      attestation ∈ pool ∧ (∀ s ∈ slot, s = attestation.data.slot) ∧
        ∀ c ∈ committeeIndex, c ∈ attestationCommittees attestation := by
  cases slot <;> cases committeeIndex <;>
    simp [selectPoolAttestations, poolAttestationMatches]

/-- From Electra, a committee filter matches the attestations whose bit of the committee is set. -/
theorem mem_selectPoolAttestations_of_electra (electra : .pectra ≤ fork)
    {pool : List (Attestation preset fork)} {slot : Option Slot} {committeeIndex : CommitteeIndex}
    {attestation : Attestation preset fork} :
    attestation ∈ selectPoolAttestations pool slot (some committeeIndex) ↔
      attestation ∈ pool ∧ (∀ s ∈ slot, s = attestation.data.slot) ∧
        ∃ below : committeeIndex.toNat < (maxCommitteesPerSlot preset fork).toNat,
          (attestation.committeeBits electra).bits[committeeIndex.toNat] = true := by
  rw [mem_selectPoolAttestations, attestationCommittees_of_electra _ electra,
    ← mem_getCommitteeIndices_iff (Nat.le_of_lt (maxCommitteesPerSlot preset fork).toNat_lt)]
  simp

/-- The answer keeps the order of the pool. -/
theorem selectPoolAttestations_sublist (pool : List (Attestation preset fork))
    (slot : Option Slot) (committeeIndex : Option CommitteeIndex) :
    (selectPoolAttestations pool slot committeeIndex).Sublist pool :=
  List.filter_sublist

/-- With no filter, the answer is the whole pool. -/
theorem selectPoolAttestations_none (pool : List (Attestation preset fork)) :
    selectPoolAttestations pool none none = pool := by
  simp [selectPoolAttestations, poolAttestationMatches]

/-- The response holds the version of the fork and the JSON of the matching attestations. -/
theorem poolAttestationsResponse_eq (pool : List (Attestation preset fork)) (slot : Option Slot)
    (committeeIndex : Option CommitteeIndex) :
    poolAttestationsResponse pool slot committeeIndex =
      (poolJson (selectPoolAttestations pool slot committeeIndex)).map
        fun data => { version := fork.consensusVersion?, data } := by
  unfold poolAttestationsResponse
  cases poolJson (selectPoolAttestations pool slot committeeIndex) <;> rfl

/-! ## Payload attestations -/

/-- The answer lists a payload attestation exactly when the pool holds it at the filtered slot. -/
theorem mem_selectPoolPayloadAttestations {pool : List (PayloadAttestation preset)}
    {slot : Option Slot} {attestation : PayloadAttestation preset} :
    attestation ∈ selectPoolPayloadAttestations pool slot ↔
      attestation ∈ pool ∧ ∀ s ∈ slot, s = attestation.data.slot := by
  cases slot <;> simp [selectPoolPayloadAttestations]

/-- The payload attestations answer keeps the order of the pool. -/
theorem selectPoolPayloadAttestations_sublist (pool : List (PayloadAttestation preset))
    (slot : Option Slot) : (selectPoolPayloadAttestations pool slot).Sublist pool :=
  List.filter_sublist

/-- With no filter, the payload attestations answer is the whole pool. -/
theorem selectPoolPayloadAttestations_none (pool : List (PayloadAttestation preset)) :
    selectPoolPayloadAttestations pool none = pool := by
  simp [selectPoolPayloadAttestations]

/-- From Gloas, the response holds the version of the fork and the JSON of the matching ones. -/
theorem poolPayloadAttestationsResponse_of_gloas (gloas : .glamsterdam ≤ fork)
    (pool : List (PayloadAttestation preset)) (slot : Option Slot) :
    poolPayloadAttestationsResponse (fork := fork) pool slot =
      (poolJson (selectPoolPayloadAttestations pool slot)).map
        fun data => { version := fork.consensusVersion?, data } := by
  unfold poolPayloadAttestationsResponse
  rw [ite_eq_left_iff.mpr (fun no => absurd gloas no)]
  cases poolJson (selectPoolPayloadAttestations pool slot) <;> rfl

/-- Before Gloas, the payload attestations answer is an error with code 400. -/
theorem poolPayloadAttestationsResponse_of_lt (early : fork < .glamsterdam)
    (pool : List (PayloadAttestation preset)) (slot : Option Slot) :
    poolPayloadAttestationsResponse (fork := fork) pool slot =
      .error (beforeForkError "payload attestations" .glamsterdam) := by
  have : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
  simp [poolPayloadAttestationsResponse, this]

/-! ## The JSON of the pool -/

/-- The JSON of a pool is the array of the JSON of each object, in order, when each has one. -/
theorem poolJson_eq_ok {α : Type} [SszType α] [ApiSpelling α] {items : List α}
    {values : List Json} (written : items.mapM apiJsonOr500 = .ok values) :
    poolJson items = .ok (.arr values.toArray) := by
  simp [poolJson, written, bind, Except.bind, pure, Except.pure]

end EthLib.Consensus.BeaconApi
