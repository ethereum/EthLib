module

public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Proofs.Containers.Misc
public import EthLib.Consensus.Proofs.Signing
public import EthLib.Consensus.Proofs.Transition.Block
import Mathlib.Data.List.Sort

/-!
# Proofs: the target epoch of an attester slashing

An indexed attestation whose indices each name a validator is checked without error.

From PQ, with indices of the right shape, the check is the STARK check of one statement.

Besides the signed data, the target epoch only picks the fork version of the domain.

So the check returns true or false for every target epoch, with no bound.

So from PQ an attester slashing is its chain of checks, each validity a STARK check.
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
  · split
    · rw [mapM_getValidator_of_lt Validator.pubkey inRange]
      simp only [domained, rooted, liftAccessor, liftSsz, Except.mapError, bind, Except.bind,
        pure, Except.pure]
      exact ⟨_, rfl⟩
    · rw [mapM_getValidator_of_lt Validator.xmssPubkey inRange]
      simp only [domained, rooted, liftAccessor, liftSsz, Except.mapError, bind, Except.bind,
        pure, Except.pure]
      exact ⟨_, rfl⟩

/-- From PQ, an indexed attestation with valid indices is the STARK check of one statement.

The statement holds the leanXMSS keys at the indices, in order, and the signing root of the data.

The domain of that root is the domain of attesters at the fork version of the target epoch.

Besides the signed data, the target epoch only picks that fork version, and needs no bound.

The range hypothesis drops no index from the keys. -/
theorem isValidIndexedAttestation_of_pq_le_eq (pq : .pq ≤ fork)
    {attestation : IndexedAttestation preset fork} {domain : Domain} {root : Root}
    (shaped : indicesWellShaped attestation = true)
    (inRange : ∀ index ∈ attestation.attestingIndices.data.toList,
      index.toNat < state.validators.data.size)
    (domained : computeDomain config DOMAIN_BEACON_ATTESTER
      (state.forkVersions.versionAt attestation.data.target.epoch)
      state.genesisValidatorsRoot = .ok domain)
    (rooted : computeSigningRoot attestation.data domain = .ok root) :
    isValidIndexedAttestation config checks state attestation =
      .ok (checks.xmss.verifyAggregates
        #[{ pubkeys := attestation.attestingIndices.data.toList.toArray.filterMap
              fun index => state.validators.data[index.toNat]?.map (·.xmssPubkey)
            message := root }]
        ⟨(attestation.proof pq).data⟩) := by
  simp only [indicesWellShaped, decide_eq_true_eq] at shaped
  obtain ⟨nonempty, sorted, bounded⟩ := shaped
  have glamsterdam : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have passes : ¬ (attestation.attestingIndices.data.toList = [] ∨
      attestation.attestingIndices.data.toList ≠
        sortedSet attestation.attestingIndices.data.toList ∨
      (.glamsterdam ≤ fork ∧
        maxAttesters preset fork < attestation.attestingIndices.data.toList.length)) := by
    rintro (empty | unsorted | ⟨-, over⟩)
    · exact nonempty empty
    · exact unsorted (sortedSet_eq_self sorted).symm
    · exact Nat.not_le_of_lt over (bounded glamsterdam)
  have notBefore : ¬fork < .pq := Nat.not_lt.mpr pq
  have attesterDomain : getDomain config state DOMAIN_BEACON_ATTESTER
      (some attestation.data.target.epoch) = .ok domain := by
    simp only [getDomain, Option.getD_some, domained, Except.mapError]
  unfold isValidIndexedAttestation
  rw [ite_eq_right_of_eq_false _ _ (eq_false passes),
    dite_eq_right_of_eq_false (eq_false notBefore),
    mapM_getValidator_of_lt Validator.xmssPubkey inRange]
  simp only [attesterDomain, rooted, liftAccessor, liftSsz, Except.mapError, bind, Except.bind,
    pure, Except.pure]

/-- From PQ, an indexed attestation with valid indices is checked with no error, at every epoch.

Its answer is the STARK check of the leanXMSS keys at its indices, on the signing root of its data.

The domain of that root is that of attesters at the fork version of the target epoch.

This holds for every target epoch, up to `2^64 - 1`. -/
theorem isValidIndexedAttestation_of_pq_le (pq : .pq ≤ fork)
    {attestation : IndexedAttestation preset fork}
    (shaped : indicesWellShaped attestation = true)
    (inRange : ∀ index ∈ attestation.attestingIndices.data.toList,
      index.toNat < state.validators.data.size) :
    ∃ domain root,
      computeDomain config DOMAIN_BEACON_ATTESTER
          (state.forkVersions.versionAt attestation.data.target.epoch)
          state.genesisValidatorsRoot = .ok domain ∧
        computeSigningRoot attestation.data domain = .ok root ∧
        isValidIndexedAttestation config checks state attestation =
          .ok (checks.xmss.verifyAggregates
            #[{ pubkeys := attestation.attestingIndices.data.toList.toArray.filterMap
                  fun index => state.validators.data[index.toNat]?.map (·.xmssPubkey)
                message := root }]
            ⟨(attestation.proof pq).data⟩) := by
  obtain ⟨domain, domained⟩ := computeDomain_total config DOMAIN_BEACON_ATTESTER
    (state.forkVersions.versionAt attestation.data.target.epoch) state.genesisValidatorsRoot
  obtain ⟨root, rooted⟩ :=
    computeSigningRoot_total attestation.data (Serialization.Ssz.SszType.AlwaysSized.sized _) domain
  exact ⟨domain, root, domained, rooted,
    isValidIndexedAttestation_of_pq_le_eq pq shaped inRange domained rooted⟩

/-- From PQ, an attester slashing with valid indices is its chain of checks.

Each validity is the STARK check of one statement, on the signing root of the data.

Inside those checks a target epoch only picks the fork version of the domain, and raises no error.

The target epochs still decide whether the two data are slashable together. -/
theorem processAttesterSlashing_of_pq_le (pq : .pq ≤ fork)
    {slashing : AttesterSlashing preset fork} {domain1 domain2 : Domain} {root1 root2 : Root}
    (shaped1 : indicesWellShaped slashing.attestation1 = true)
    (shaped2 : indicesWellShaped slashing.attestation2 = true)
    (inRange1 : ∀ index ∈ slashing.attestation1.attestingIndices.data.toList,
      index.toNat < state.validators.data.size)
    (inRange2 : ∀ index ∈ slashing.attestation2.attestingIndices.data.toList,
      index.toNat < state.validators.data.size)
    (domained1 : computeDomain config DOMAIN_BEACON_ATTESTER
      (state.forkVersions.versionAt slashing.attestation1.data.target.epoch)
      state.genesisValidatorsRoot = .ok domain1)
    (rooted1 : computeSigningRoot slashing.attestation1.data domain1 = .ok root1)
    (domained2 : computeDomain config DOMAIN_BEACON_ATTESTER
      (state.forkVersions.versionAt slashing.attestation2.data.target.epoch)
      state.genesisValidatorsRoot = .ok domain2)
    (rooted2 : computeSigningRoot slashing.attestation2.data domain2 = .ok root2) :
    processAttesterSlashing config checks state slashing = (do
      let data1 := slashing.attestation1.data
      let data2 := slashing.attestation2.data
      ensure (isSlashableAttestationData data1 data2 = true)
        (.notSlashableData data1.source.epoch data1.target.epoch data2.source.epoch
          data2.target.epoch)
      ensure (checks.xmss.verifyAggregates
          #[{ pubkeys := slashing.attestation1.attestingIndices.data.toList.toArray.filterMap
                fun index => state.validators.data[index.toNat]?.map (·.xmssPubkey)
              message := root1 }]
          ⟨(slashing.attestation1.proof pq).data⟩ = true)
        (.invalidIndexedAttestation 1)
      ensure (checks.xmss.verifyAggregates
          #[{ pubkeys := slashing.attestation2.attestingIndices.data.toList.toArray.filterMap
                fun index => state.validators.data[index.toNat]?.map (·.xmssPubkey)
              message := root2 }]
          ⟨(slashing.attestation2.proof pq).data⟩ = true)
        (.invalidIndexedAttestation 2)
      let candidates := slashingIndices slashing
      let (after, slashedAny) ← candidates.foldlM (slashIfSlashable config) (state, false)
      ensure (slashedAny = true) (.noneSlashed candidates.length)
      return after) := by
  unfold processAttesterSlashing
  rw [isValidIndexedAttestation_of_pq_le_eq pq shaped1 inRange1 domained1 rooted1,
    isValidIndexedAttestation_of_pq_le_eq pq shaped2 inRange2 domained2 rooted2]
  rfl

end EthLib.Consensus
