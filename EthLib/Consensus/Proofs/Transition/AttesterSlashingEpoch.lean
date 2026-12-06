module

public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Proofs.Containers.Misc
public import EthLib.Consensus.Proofs.Signing
public import EthLib.Consensus.Proofs.Transition.Block
import Mathlib.Data.List.Sort

/-!
# Proofs: the target epoch of an attester slashing

An indexed attestation whose indices each name a validator is checked without error.

Besides the signed data, the target epoch only picks the fork version of the domain.

So the check returns true or false for every target epoch, with no bound.
-/
@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz SszType

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state : BeaconState preset fork}

/-- Whether the indices of an indexed attestation have the shape that its check asks.

They are nonempty and strictly increasing.

From Gloas there are at most as many as one slot can hold. -/
def indicesWellShaped (attestation : IndexedAttestation preset fork) : Bool :=
  let indices := attestation.attestingIndices.data.toList
  decide (indices ≠ [] ∧ indices.Pairwise (· < ·) ∧
    (.glamsterdam ≤ fork → indices.length ≤ maxAttesters preset fork))

/-- Strictly increasing indices are their own sorted set. -/
theorem sortedSet_eq_self {indices : List ValidatorIndex} (sorted : indices.Pairwise (· < ·)) :
    sortedSet indices = indices :=
  (sorted.eq_of_mem_iff (sortedSet_sorted _) fun _ => mem_sortedSet.symm).symm

/-- The shape check fails exactly when the check of an indexed attestation returns false early. -/
theorem indicesWellShaped_eq_false_iff {attestation : IndexedAttestation preset fork} :
    indicesWellShaped attestation = false ↔
      (attestation.attestingIndices.data.toList = [] ∨
        attestation.attestingIndices.data.toList ≠
          sortedSet attestation.attestingIndices.data.toList ∨
        (.glamsterdam ≤ fork ∧
          maxAttesters preset fork < attestation.attestingIndices.data.toList.length)) := by
  simp only [indicesWellShaped, decide_eq_false_iff_not, not_and]
  constructor
  · intro bad
    by_cases empty : attestation.attestingIndices.data.toList = []
    · exact .inl empty
    by_cases sorted : attestation.attestingIndices.data.toList.Pairwise (· < ·)
    · obtain ⟨gloas, over⟩ := Classical.not_imp.mp (bad empty sorted)
      exact .inr (.inr ⟨gloas, Nat.lt_of_not_le over⟩)
    · exact .inr (.inl fun same => sorted (same ▸ sortedSet_sorted _))
  · rintro (empty | unsorted | ⟨gloas, over⟩) nonempty sorted
    · exact absurd empty nonempty
    · exact absurd (sortedSet_eq_self sorted).symm unsorted
    · exact fun bounded => Nat.not_le_of_lt over (bounded gloas)

/-- An indexed attestation whose indices have the wrong shape is invalid, with no error. -/
theorem isValidIndexedAttestation_of_indicesWellShaped_eq_false
    {attestation : IndexedAttestation preset fork}
    (bad : indicesWellShaped attestation = false) :
    isValidIndexedAttestation config checks state attestation = .ok false := by
  unfold isValidIndexedAttestation
  rw [ite_eq_left_of_eq_true _ _ (eq_true (indicesWellShaped_eq_false_iff.mp bad))]
  rfl

/-- A key read at indices that each name a validator gives the keys of those validators, in order.
-/
theorem mapM_getValidator_of_lt {β : Type} (read : Validator → β) {indices : List ValidatorIndex}
    (inRange : ∀ index ∈ indices, index.toNat < state.validators.data.size) :
    indices.toArray.mapM
        (fun index => do return read (← liftAccessor (getValidator state index))) =
      .ok (indices.toArray.filterMap fun index =>
        state.validators.data[index.toNat]?.map read) := by
  rw [Array.mapM_eq_mapM_toList, List.filterMap_toArray]
  suffices listed : indices.mapM
      (fun index => do return read (← liftAccessor (getValidator state index))) =
        .ok (indices.filterMap fun index => state.validators.data[index.toNat]?.map read) by
    simp only [listed]
    rfl
  induction indices with
  | nil => rfl
  | cons index rest ih =>
    have lt := inRange index (List.mem_cons_self ..)
    have restOk := ih fun other member => inRange other (List.mem_cons_of_mem _ member)
    rw [List.mapM_cons, restOk]
    simp only [getValidator, Array.getElem?_eq_getElem lt, liftAccessor, Except.mapError, bind,
      Except.bind, pure, Except.pure, List.filterMap_cons, Option.map_some]

/-- An indexed attestation whose indices each name a validator is checked without error.

This holds at every fork and for every target epoch. -/
theorem isValidIndexedAttestation_total {attestation : IndexedAttestation preset fork}
    (inRange : ∀ index ∈ attestation.attestingIndices.data.toList,
      index.toNat < state.validators.data.size) :
    ∃ valid, isValidIndexedAttestation config checks state attestation = .ok valid := by
  obtain ⟨domain, domained⟩ := getDomain_total config state DOMAIN_BEACON_ATTESTER
    (some attestation.data.target.epoch)
  obtain ⟨root, rooted⟩ :=
    computeSigningRoot_total attestation.data (Serialization.Ssz.SszType.AlwaysSized.sized _) domain
  simp only [isValidIndexedAttestation]
  split
  · exact ⟨false, rfl⟩
  · rw [mapM_getValidator_of_lt Validator.pubkey inRange]
    simp only [domained, rooted, liftAccessor, liftSsz, Except.mapError, bind, Except.bind,
      pure, Except.pure]
    exact ⟨_, rfl⟩

end EthLib.Consensus
