module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Charges
public import EthLib.Consensus.Proofs.Churn
public import EthLib.Consensus.Proofs.DirectSafety.Drift
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.SlashedPersistence
import Batteries.Data.UInt

/-!
# Voting support at the epoch boundary

The boundary stake is bounded by the effective balances of validators exiting in that epoch.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Reference weights of the one inherited cohort, including the initial boundary. -/
def inheritedCohort (x : ForkedBeaconState preset) (epoch : Nat) : Nat :=
  -- The boundary support is the unslashed cohort that exits at the current epoch.
  (x.state.validators.data.toList.filter fun v =>
    v.activationEpoch.toNat < epoch && v.exitEpoch.toNat == epoch).foldl
      (fun n v => n + v.effectiveBalance.toNat) 0

/-- Previous-only voting support consists exactly of the cohort exiting at the current epoch. -/
theorem previous_only_iff_exit {fork : Fork} (state : BeaconState preset fork) (v : Validator) :
    (isActiveValidator v (getPreviousEpoch state) = true ∧
      isActiveValidator v (getCurrentEpoch state) = false) ↔
    v.activationEpoch.toNat < (getCurrentEpoch state).toNat ∧
      v.exitEpoch.toNat = (getCurrentEpoch state).toNat := by
  simp only [isActiveValidator, Bool.and_eq_true, Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt, getPreviousEpoch_toNat]
  omega

/-- A key slashed at the start of a run is slashed at its end: slashing persists forward.

The run must not cross into PQ, whose upgrade rewrites the key of every validator. -/
theorem slashedAt_forward {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) {key : Cryptography.Bls.BLSPubkey}
    (slashed : SlashedAt x.state key) (within : y.fork < .pq ∨ .pq ≤ x.fork) :
    SlashedAt y.state key := by
  obtain ⟨v, member, keyEq, flag⟩ := slashed
  obtain ⟨i, found⟩ := Array.getElem?_of_mem (by simpa using member)
  obtain ⟨w, wFound, wFlag⟩ := tail.slashedPersistence i v found flag
  obtain ⟨u, uFound, uKey⟩ := validators_getElem?_of_validatorKeys_prefix
      (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps within).1 found
  have same : u = w := Option.some.inj (uFound.symm.trans wFound)
  exact ⟨w, by simpa using Array.mem_of_getElem? wFound, same ▸ uKey.trans keyEq, wFlag⟩

/-- Within the registry limit, a key of an epoch is the key of a validator active at that epoch. -/
theorem mem_keysAt_epoch_of_within {fork : Fork} {state : BeaconState preset fork}
    (within : state.RegistryWithinLimit) (epoch : Epoch) (key : Cryptography.Bls.BLSPubkey) :
    key ∈ keysAt state (getActiveValidatorIndices state epoch) ↔
      ∃ (i : Nat) (v : Validator), state.validators.data[i]? = some v ∧ v.pubkey = key ∧
        isActiveValidator v epoch = true := by
  simp only [keysAt, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨index, active, read⟩
    obtain ⟨v, found, active⟩ := (mem_getActiveValidatorIndices within).mp active
    exact ⟨index.toNat, v, found, by simpa [found] using read, active⟩
  · rintro ⟨i, v, found, same, active⟩
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    have numeric := toNat_toUInt64_of_lt within inside
    refine ⟨i.toUInt64, (mem_getActiveValidatorIndices within).mpr
      ⟨v, by simpa [numeric] using found, active⟩, ?_⟩
    simp [numeric, found, same]

/-- A key of an epoch is the key of a validator active at that epoch. -/
theorem mem_keysAt_epoch {fork : Fork} {state : BeaconState preset fork}
    (early : fork < .glamsterdam) (epoch : Epoch) (key : Cryptography.Bls.BLSPubkey) :
    key ∈ keysAt state (getActiveValidatorIndices state epoch) ↔
      ∃ (i : Nat) (v : Validator), state.validators.data[i]? = some v ∧ v.pubkey = key ∧
        isActiveValidator v epoch = true :=
  mem_keysAt_epoch_of_within (state.validators.bound early) epoch key

/-- Distinct registry keys identify the boundary support with this epoch's exiting cohort.

The boundary support is unslashed, so the exiting validator is unslashed too. -/
theorem mem_boundary_iff {fork : Fork} (state : BeaconState preset fork)
    (early : fork < .glamsterdam) (unique : PubkeysDistinct state)
    (key : Cryptography.Bls.BLSPubkey) :
    key ∈ recentKeys state \ activeKeys state ↔
      (∃ (i : Nat) (v : Validator), state.validators.data[i]? = some v ∧ v.pubkey = key ∧
        v.activationEpoch.toNat < (getCurrentEpoch state).toNat ∧
        v.exitEpoch.toNat = (getCurrentEpoch state).toNat) ∧ ¬ SlashedAt state key := by
  classical
  have sameValidator {i j : Nat} {v w : Validator}
      (one : state.validators.data[i]? = some v)
      (two : state.validators.data[j]? = some w)
      (keys : v.pubkey = w.pubkey) : v = w := by
    obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp one
    obtain ⟨hj, rfl⟩ := Array.getElem?_eq_some_iff.mp two
    have same : i = j := unique.eq_of_getElem_eq
      (by simpa [validatorKeys] using hi) (by simpa [validatorKeys] using hj)
      (by simpa [validatorKeys] using keys)
    subst j
    rfl
  have member := mem_keysAt_epoch (state := state) early
  simp only [Finset.mem_sdiff, recentKeys, Finset.mem_filter, Finset.mem_union, activeKeys]
  constructor
  · rintro ⟨⟨current | previous, unslashed⟩, absent⟩
    · exact False.elim (absent current)
    · obtain ⟨i, v, found, same, active⟩ := (member _ key).mp previous
      have inactive : isActiveValidator v (getCurrentEpoch state) = false := by
        cases h : isActiveValidator v (getCurrentEpoch state) with
        | false => rfl
        | true => exact False.elim (absent ((member _ key).mpr ⟨i, v, found, same, h⟩))
      exact ⟨⟨i, v, found, same, (previous_only_iff_exit state v).mp ⟨active, inactive⟩⟩,
        unslashed⟩
  · rintro ⟨⟨i, v, found, same, cohort⟩, unslashed⟩
    obtain ⟨previous, inactive⟩ := (previous_only_iff_exit state v).mpr cohort
    refine ⟨⟨Or.inr ((member _ key).mpr ⟨i, v, found, same, previous⟩), unslashed⟩, ?_⟩
    intro active
    obtain ⟨j, w, other, keySame, active⟩ := (member _ key).mp active
    have equal := sameValidator found other (same.trans keySame.symm)
    rw [← equal, inactive] at active
    cases active

/-- Boundary weight is at most the effective stake of the cohort exiting at this epoch.

The boundary support is unslashed, so slashed members of the cohort are not counted. -/
theorem boundaryStake_le_cohort (y : ForkedBeaconState preset)
    (early : y.fork < .glamsterdam) (unique : PubkeysDistinct y.state) :
    boundaryStake y ≤ inheritedCohort y (getCurrentEpoch y.state).toNat := by
  classical
  let cohort := y.state.validators.data.toList.filter fun v =>
    v.activationEpoch.toNat < (getCurrentEpoch y.state).toNat &&
      v.exitEpoch.toNat == (getCurrentEpoch y.state).toNat
  have selected : recentKeys y.state \ activeKeys y.state ⊆
      (cohort.map (·.pubkey)).toFinset := by
    intro key member
    obtain ⟨⟨i, v, found, same, active, exited⟩, _⟩ :=
      (mem_boundary_iff y.state early unique key).mp member
    simp only [cohort, List.mem_toFinset, List.mem_map, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨v, ⟨by simpa using Array.mem_of_getElem? found, active, exited⟩, same⟩
  have distinct : (cohort.map (·.pubkey)).Nodup :=
    unique.sublist ((List.filter_sublist).map _)
  have weights : (cohort.map fun v => effectiveWeight y.state v.pubkey).sum =
      (cohort.map fun v => v.effectiveBalance.toNat).sum := by
    congr 1
    apply List.map_congr_left
    intro v member
    exact effectiveWeight_of_member unique (List.mem_filter.mp member).1
  unfold boundaryStake Models.stake
  refine (Finset.sum_le_sum_of_subset_of_nonneg selected (fun _ _ _ => Nat.zero_le _)).trans ?_
  rw [List.sum_toFinset _ distinct, List.map_map]
  change (cohort.map fun v => effectiveWeight y.state v.pubkey).sum ≤ _
  rw [weights, List.sum_eq_foldl, List.foldl_map]
  exact Nat.le_refl _

end EthLib.Consensus.DirectSafety
