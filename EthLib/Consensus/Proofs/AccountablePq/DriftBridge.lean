module

public import EthLib.Consensus.Proofs.AccountablePq.IndexDrift

/-!
# Drift by index and drift by key agree while keys are kept

From `x` to `y` the keys of the registry of `x` stay a prefix, and the keys at `y` are distinct.

Then the drift by index of a reference set of indices of `x` is the drift by key of their keys.

So weighing the drift by index changes nothing before PQ, whose upgrade rewrites the keys.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls

variable {preset : Preset}

/-- With distinct keys, the key of the validator at an index is slashed when the validator is. -/
private theorem slashedAt_pubkey_iff {fork : Fork} {s : BeaconState preset fork}
    (unique : PubkeysDistinct s) {i : Nat} {v : Validator}
    (found : s.validators.data[i]? = some v) :
    SlashedAt s v.pubkey ↔ v.slashed = true := by
  constructor
  · rintro ⟨u, inside, key, slashed⟩
    have same : u = v :=
      List.inj_on_of_nodup_map unique inside
        (Array.mem_toList_iff.mpr (Array.mem_of_getElem? found)) key
    rwa [same] at slashed
  · intro slashed
    exact ⟨v, Array.mem_toList_iff.mpr (Array.mem_of_getElem? found), rfl, slashed⟩

/-- The validator at an index is slashed exactly when its flag is set. -/
private theorem slashedIndex_iff {fork : Fork} {s : BeaconState preset fork} {i : ValidatorIndex}
    {v : Validator} (found : s.validators.data[i.toNat]? = some v) :
    SlashedIndex s i ↔ v.slashed = true := by
  unfold SlashedIndex
  rw [found]
  simp

/-- The image of a set difference, when no member of the first set shares an image with the
second. -/
private theorem image_sdiff_of_inj {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β)
    (A B : Finset α) (inj : ∀ i ∈ A, ∀ j ∈ B, f i = f j → i = j) :
    A.image f \ B.image f = (A \ B).image f := by
  ext k
  simp only [Finset.mem_sdiff, Finset.mem_image, not_exists, not_and]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, none⟩
    exact ⟨i, ⟨hi, fun hb => none i hb rfl⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hb⟩, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, fun j hj same => hb (inj i hi j hj same.symm ▸ hj)⟩

/-- The recent indices lie inside the registry. -/
private theorem recentIndices_inside {fork : Fork} {s : BeaconState preset fork}
    {i : ValidatorIndex} (member : i ∈ recentIndices s) : i.toNat < s.validators.data.size := by
  classical
  rcases Finset.mem_union.mp (Finset.mem_filter.mp member).1 with h | h <;>
    exact lt_size_of_mem_getActiveValidatorIndices (List.mem_toFinset.mp h)

/-- With distinct keys, the position of a key inside the registry is unique. -/
private theorem keyAt_inj {fork : Fork} {s : BeaconState preset fork} (unique : PubkeysDistinct s)
    {i j : ValidatorIndex} (small : i.toNat < s.validators.data.size)
    (otherSmall : j.toNat < s.validators.data.size) (same : keyAt s i.toNat = keyAt s j.toNat) :
    i = j := by
  have found : s.validators.data[j.toNat]? = some s.validators.data[j.toNat] := by
    simp [otherSmall]
  exact UInt64.toNat_inj.mp ((index_eq_of_keyAt (List.prefix_refl _) unique small found
    (by simpa [keyAt, small, otherSmall] using same.symm)).symm)

/-- With distinct keys, the weight of the key at an index is the weight of the index. -/
private theorem effectiveWeight_keyAt {fork : Fork} {s : BeaconState preset fork}
    (unique : PubkeysDistinct s) {i : ValidatorIndex} (small : i.toNat < s.validators.data.size) :
    effectiveWeight s (keyAt s i.toNat) = indexWeight s i := by
  have found : s.validators.data[i.toNat]? = some s.validators.data[i.toNat] := by simp [small]
  have key : keyAt s i.toNat = s.validators.data[i.toNat].pubkey := by simp [keyAt, found]
  rw [key, effectiveWeight_of_member unique
    (Array.mem_toList_iff.mpr (Array.mem_of_getElem? found))]
  simp [indexWeight, found]

/-- A key kept from a smaller registry is the key at the same position of the larger one. -/
private theorem keyAt_eq_of_prefix {post : Fork} {fork : Fork} {s : BeaconState preset fork}
    {t : BeaconState preset post} (kept : validatorKeys s <+: validatorKeys t) {i : Nat}
    (small : i < s.validators.data.size) : keyAt s i = keyAt t i := by
  have found : s.validators.data[i]? = some s.validators.data[i] := by simp [small]
  obtain ⟨current, currentFound, same⟩ := validators_getElem?_of_validatorKeys_prefix kept found
  simp [keyAt, found, currentFound, same]

/-- A support through an injective map on a predicate reads the support of the preimage. -/
private theorem supported_image_apply {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β)
    (P : α → Prop) (inj : ∀ i j, P i → P j → f i = f j → i = j) (R : Finset α)
    (inside : ∀ i ∈ R, P i) {i : α} (hi : P i) (w : β → Nat) (v : α → Nat)
    (agree : ∀ j ∈ R, w (f j) = v j) :
    Models.supported (R.image f) w (f i) = Models.supported R v i := by
  unfold Models.supported
  by_cases member : i ∈ R
  · simp [member, Finset.mem_image_of_mem f member, agree i member]
  · have out : f i ∉ R.image f := by
      intro hit
      obtain ⟨j, hj, same⟩ := Finset.mem_image.mp hit
      exact member (inj j i (inside j hj) hi same ▸ hj)
    simp [member, out]

/-- With distinct keys, the recent keys are the keys of the recent indices. -/
theorem recentKeys_eq_image {fork : Fork} {s : BeaconState preset fork}
    (unique : PubkeysDistinct s) :
    recentKeys s = (recentIndices s).image fun i => keyAt s i.toNat := by
  classical
  ext key
  simp only [recentKeys, recentIndices, activeKeys, keysAt, Finset.mem_filter, Finset.mem_union,
    Finset.mem_image, List.mem_toFinset, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨hit | hit, unslashed⟩
    · obtain ⟨i, active, v, found, rfl⟩ := hit
      refine ⟨i, ⟨Or.inl active, ?_⟩, by simp [keyAt, found]⟩
      rw [slashedIndex_iff found]
      exact fun h => unslashed ((slashedAt_pubkey_iff unique found).mpr h)
    · obtain ⟨i, active, v, found, rfl⟩ := hit
      refine ⟨i, ⟨Or.inr active, ?_⟩, by simp [keyAt, found]⟩
      rw [slashedIndex_iff found]
      exact fun h => unslashed ((slashedAt_pubkey_iff unique found).mpr h)
  · rintro ⟨i, ⟨hit, unslashed⟩, rfl⟩
    have small : i.toNat < s.validators.data.size := by
      rcases hit with h | h
      · exact lt_size_of_mem_getActiveValidatorIndices h
      · exact lt_size_of_mem_getActiveValidatorIndices h
    have found : s.validators.data[i.toNat]? = some s.validators.data[i.toNat] := by simp [small]
    have key : keyAt s i.toNat = s.validators.data[i.toNat].pubkey := by simp [keyAt, found]
    have fresh : ¬ SlashedAt s (keyAt s i.toNat) := by
      rw [key, slashedAt_pubkey_iff unique found]
      exact fun h => unslashed ((slashedIndex_iff found).mpr h)
    refine ⟨?_, fresh⟩
    rcases hit with h | h
    · exact Or.inl ⟨i, h, _, found, key.symm⟩
    · exact Or.inr ⟨i, h, _, found, key.symm⟩

/-- With distinct keys, the boundary stake by key is the boundary stake by index. -/
theorem boundaryStake_eq_indexBoundaryStake {y : ForkedBeaconState preset}
    (unique : PubkeysDistinct y.state) :
    boundaryStake y = indexBoundaryStake y := by
  classical
  have active : activeKeys y.state =
      (getActiveValidatorIndices y.state (getCurrentEpoch y.state)).toFinset.image
        fun i => keyAt y.state i.toNat := by
    unfold activeKeys
    rw [keysAt_eq_image, registryIndices_active]
  unfold boundaryStake indexBoundaryStake
  rw [recentKeys_eq_image unique, active, image_sdiff_of_inj]
  · exact stake_image_keyAt unique _ fun i member =>
      recentIndices_inside (Finset.mem_sdiff.mp member).1
  · intro i hi j hj same
    have small := recentIndices_inside hi
    have otherSmall := lt_size_of_mem_getActiveValidatorIndices (List.mem_toFinset.mp hj)
    have found : y.state.validators.data[j.toNat]? =
        some y.state.validators.data[j.toNat] := by simp [otherSmall]
    exact UInt64.toNat_inj.mp ((index_eq_of_keyAt (List.prefix_refl _) unique small found
      (by simpa [keyAt, small, otherSmall] using same.symm)).symm)

open Classical in
/-- The loss term by key is the loss term by index. -/
private theorem loss_eq {x y : ForkedBeaconState preset} (unique : PubkeysDistinct y.state)
    (reference : Finset ValidatorIndex)
    (insideY : ∀ i ∈ reference, i.toNat < y.state.validators.data.size)
    (weightX : ∀ i ∈ reference,
      effectiveWeight x.state (keyAt y.state i.toNat) = indexWeight x.state i) :
    ∑ k ∈ (reference.image fun i => keyAt y.state i.toNat).filter (¬ SlashedAt y.state ·),
        (effectiveWeight x.state k -
          Models.supported (recentKeys y.state) (effectiveWeight y.state) k) =
      ∑ i ∈ reference.filter (¬ SlashedIndex y.state ·),
        (indexWeight x.state i -
          Models.supported (recentIndices y.state) (indexWeight y.state) i) := by
  have inj : ∀ i j : ValidatorIndex, i.toNat < y.state.validators.data.size →
      j.toNat < y.state.validators.data.size →
      keyAt y.state i.toNat = keyAt y.state j.toNat → i = j :=
    fun i j small otherSmall same => keyAt_inj unique small otherSmall same
  have same : reference.filter (fun i => ¬ SlashedAt y.state (keyAt y.state i.toNat)) =
      reference.filter (¬ SlashedIndex y.state ·) := by
    refine Finset.filter_congr fun i member => ?_
    have small := insideY i member
    have found : y.state.validators.data[i.toNat]? = some y.state.validators.data[i.toNat] := by
      simp [small]
    have key : keyAt y.state i.toNat = y.state.validators.data[i.toNat].pubkey := by
      simp [keyAt, found]
    rw [key, slashedAt_pubkey_iff unique found, slashedIndex_iff found]
  rw [Finset.filter_image, same, Finset.sum_image fun i member j other eq =>
    inj i j (insideY i (Finset.mem_filter.mp member).1)
      (insideY j (Finset.mem_filter.mp other).1) eq]
  refine Finset.sum_congr rfl fun i member => ?_
  have small := insideY i (Finset.mem_filter.mp member).1
  rw [weightX i (Finset.mem_filter.mp member).1, recentKeys_eq_image unique]
  have agree : ∀ j ∈ recentIndices y.state,
      effectiveWeight y.state (keyAt y.state j.toNat) = indexWeight y.state j :=
    fun j member => effectiveWeight_keyAt unique (recentIndices_inside member)
  rw [supported_image_apply (fun i => keyAt y.state i.toNat)
    (fun i : ValidatorIndex => i.toNat < y.state.validators.data.size) inj _
    (fun i member => recentIndices_inside member) small _ _ agree]

open Classical in
/-- The gain term by key is the gain term by index. -/
private theorem gain_eq {x y : ForkedBeaconState preset} (unique : PubkeysDistinct y.state)
    (reference : Finset ValidatorIndex)
    (insideY : ∀ i ∈ reference, i.toNat < y.state.validators.data.size)
    (weightX : ∀ i ∈ reference,
      effectiveWeight x.state (keyAt y.state i.toNat) = indexWeight x.state i) :
    ∑ k ∈ recentKeys y.state, (effectiveWeight y.state k -
        Models.supported (reference.image fun i => keyAt y.state i.toNat)
          (effectiveWeight x.state) k) =
      ∑ i ∈ recentIndices y.state, (indexWeight y.state i -
        Models.supported reference (indexWeight x.state) i) := by
  have inj : ∀ i j : ValidatorIndex, i.toNat < y.state.validators.data.size →
      j.toNat < y.state.validators.data.size →
      keyAt y.state i.toNat = keyAt y.state j.toNat → i = j :=
    fun i j small otherSmall same => keyAt_inj unique small otherSmall same
  rw [recentKeys_eq_image unique, Finset.sum_image fun i member j other eq =>
    inj i j (recentIndices_inside member) (recentIndices_inside other) eq]
  refine Finset.sum_congr rfl fun i member => ?_
  have small := recentIndices_inside member
  rw [effectiveWeight_keyAt unique small,
    supported_image_apply (fun i => keyAt y.state i.toNat)
      (fun i : ValidatorIndex => i.toNat < y.state.validators.data.size) inj reference insideY
      small _ _ weightX]

/-- The drift by index of a reference set of indices of `x` is the drift by key of their keys.

The keys of `x` are a prefix of the keys of `y`, and the keys of `y` are distinct. -/
theorem indexDriftOn_eq_stateDriftOn {x y : ForkedBeaconState preset}
    (kept : validatorKeys x.state <+: validatorKeys y.state) (unique : PubkeysDistinct y.state)
    (reference : Finset ValidatorIndex)
    (inside : ∀ i ∈ reference, i.toNat < x.state.validators.data.size) :
    indexDriftOn reference x y =
      stateDriftOn (reference.image fun i => keyAt x.state i.toNat) x y := by
  have grow : x.state.validators.data.size ≤ y.state.validators.data.size := by
    simpa [validatorKeys] using kept.length_le
  have insideY : ∀ i ∈ reference, i.toNat < y.state.validators.data.size :=
    fun i member => Nat.lt_of_lt_of_le (inside i member) grow
  have uniqueX : PubkeysDistinct x.state := List.Nodup.sublist kept.sublist unique
  have weightX : ∀ i ∈ reference,
      effectiveWeight x.state (keyAt y.state i.toNat) = indexWeight x.state i := fun i member => by
    rw [← keyAt_eq_of_prefix kept (inside i member),
      effectiveWeight_keyAt uniqueX (inside i member)]
  have image : (reference.image fun i => keyAt x.state i.toNat) =
      reference.image fun i => keyAt y.state i.toNat :=
    Finset.image_congr fun i member => keyAt_eq_of_prefix kept (inside i member)
  unfold stateDriftOn indexDriftOn
  rw [image, boundaryStake_eq_indexBoundaryStake unique, loss_eq unique reference insideY weightX,
    gain_eq unique reference insideY weightX]

end EthLib.Consensus.DirectSafety
