module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.BlockFold

/-!
# The rise budget of a guarded window

The effective balances active and unslashed at `y` rise over `x` by at most the gain budget at `x`.

The budget is read at `x` alone, and it counts the activations of the window.

An index absent from the registry of `x` counts its whole effective balance at `y`.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori Apriori.Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The rise of the effective balance from `x` to `y` of each index active and unslashed at `y`.

An index absent from the registry of `x` rises from zero.

A fall counts zero, so a fall at one index does not offset a rise at another. -/
def riseCorrection (x y : ForkedBeaconState preset) : Nat :=
  ∑ i ∈ Finset.range y.state.validators.data.size,
    if isActiveAt y.state (getCurrentEpoch y.state) i &&
        (y.state.validators.data[i]?).any (!·.slashed) then
      effectiveAt y i - effectiveAt x i
    else 0

/-- A counted index holds a recent key, not previous-only at `x`, whose term bounds its rise. -/
private theorem counted_key {g x y : ForkedBeaconState preset}
    -- A run from `g` to `x`, and a tail from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The run starts at a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    (within : PqUncrossed x.fork y.fork) (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    {i : Nat}
    -- The index `i` holds a validator active at the current epoch of `y` and unslashed there.
    (counted : (isActiveAt y.state (getCurrentEpoch y.state) i &&
        (y.state.validators.data[i]?).any (!·.slashed)) = true) :
    -- The index holds a validator `v` at `y`.
    ∃ v, y.state.validators.data[i]? = some v ∧
      -- Its key is recent at `y`, and not active at the previous epoch of `x` alone.
      v.pubkey ∈ recentKeys y.state \ previousOnly x ∧
      -- The rise is at most the weight of the key at `y`, less its active unslashed weight at `x`.
      effectiveAt y i - effectiveAt x i ≤ effectiveWeight y.state v.pubkey -
          Models.supported (unslashedKeys x.state) (effectiveWeight x.state) v.pubkey := by
  classical
  have xUnique := shared.pubkeysDistinct_of_keys genesis keys
  have yUnique := (shared.append tail).pubkeysDistinct_of_keys genesis
    (shared.not_legacyKeyCollision_append tail keys within)
  have xIndexable := (run_justified_separated shared genesis).1.registryIndexable
  have yIndexable := (run_justified_separated (shared.append tail) genesis).1.registryIndexable
  simp only [Bool.and_eq_true] at counted
  obtain ⟨activeY, fresh⟩ := counted
  obtain ⟨v, foundY, activeV⟩ := isActiveAt_eq_true_iff.mp activeY
  have vFresh : v.slashed = false := by simpa [foundY] using fresh
  have memberY : v ∈ y.state.validators.data.toList :=
    Array.mem_toList_iff.mpr (Array.mem_of_getElem? foundY)
  -- The run keeps the key of each position, so the key of `v` sits at `x` only at `i`.
  have position {j : Nat} {u : Validator} (found : x.state.validators.data[j]? = some u)
      (key : u.pubkey = v.pubkey) : j = i := by
    obtain ⟨w, foundW, same⟩ := validators_getElem?_of_validatorKeys_prefix
      (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps within).1 found
    exact yUnique.index_eq foundW foundY (same.trans key)
  have activeKeyY : v.pubkey ∈ activeKeys y.state :=
    (mem_keysAt_epoch_of_indexable yIndexable _ _).mpr ⟨i, v, foundY, rfl, activeV⟩
  refine ⟨v, foundY, ?_, ?_⟩
  · simp only [Finset.mem_sdiff, recentKeys, Finset.mem_filter, Finset.mem_union, previousOnly,
      not_and, not_not]
    refine ⟨⟨Or.inl activeKeyY, not_slashedAt yUnique memberY vFresh⟩, fun previous => ?_⟩
    by_contra current
    obtain ⟨j, u, found, key, activeP⟩ := (mem_keysAt_epoch_of_indexable xIndexable _ _).mp previous
    obtain rfl := position found key
    -- A key active at the previous epoch of `x` and not at its current one has exited by then.
    have inactive : isActiveValidator u (getCurrentEpoch x.state) = false := by
      cases flag : isActiveValidator u (getCurrentEpoch x.state)
      · rfl
      · exact absurd ((mem_keysAt_epoch_of_indexable xIndexable _ _).mpr
          ⟨j, u, found, key, flag⟩) current
    obtain ⟨later, foundL, life⟩ := (tail.registryLifecycle within).validators j u found
    obtain rfl : later = v := Option.some.inj (foundL.symm.trans foundY)
    have previousLe := UInt64.le_iff_toNat_le.mp (getPreviousEpoch_le x.state)
    have epochLe := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_false_iff,
      decide_eq_false_iff_not, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
      Nat.not_le, Nat.not_lt] at activeP inactive activeV
    have bound := later.exitEpoch.toNat_lt
    -- An exit epoch kept to `y` is passed there; a far exit epoch cannot be passed at all.
    by_cases far : u.exitEpoch = FAR_FUTURE_EPOCH
    · have farNat : u.exitEpoch.toNat = 2 ^ 64 - 1 := by rw [far]; rfl
      omega
    · have same := congrArg UInt64.toNat (life.exitEpoch far)
      omega
  · by_cases unslashedX : v.pubkey ∈ unslashedKeys x.state
    · obtain ⟨activeKeyX, notSlashed⟩ := Finset.mem_filter.mp unslashedX
      obtain ⟨j, u, found, key, -⟩ := (mem_keysAt_epoch_of_indexable xIndexable _ _).mp activeKeyX
      obtain rfl := position found key
      have memberX : u ∈ x.state.validators.data.toList :=
        Array.mem_toList_iff.mpr (Array.mem_of_getElem? found)
      simp only [Models.supported, unslashedX, ↓reduceIte]
      rw [effectiveWeight_of_member yUnique memberY, ← key,
        effectiveWeight_of_member xUnique memberX]
      simp [effectiveAt, found, foundY]
    · -- A key outside the unslashed keys of `x` gains its whole effective balance at `y`.
      simp only [Models.supported, unslashedX, ↓reduceIte, Nat.sub_zero]
      rw [effectiveWeight_of_member yUnique memberY]
      simp [effectiveAt, foundY]

/-- On a supported branch, the rise of the stake active and unslashed at `y` fits the budget. -/
theorem riseCorrection_le_gainBudget {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) (high : Nat)
    (supported : Supported shared tail high) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) :
    riseCorrection x y ≤ gainBudget (config := config) x high := by
  classical
  refine le_trans ?_ (gainWithoutPreviousOnly_le_gainBudget shared tail high supported twoSlots)
  have beforePq : y.fork < .pq := Nat.lt_trans supported.2.2.2.2.1 (by decide)
  have unique := (shared.append tail).pubkeysDistinct supported.1 beforePq
  let key (i : Nat) : Cryptography.Bls.BLSPubkey :=
    ((y.state.validators.data[i]?).map (·.pubkey)).getD default
  let counted := (Finset.range y.state.validators.data.size).filter fun i =>
    (isActiveAt y.state (getCurrentEpoch y.state) i &&
      (y.state.validators.data[i]?).any (!·.slashed)) = true
  have facts (i : Nat) (member : i ∈ counted) := counted_key shared tail supported.1
    (.inl beforePq) (shared.not_legacyKeyCollision_of_lt_pq
      (Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) beforePq))
    (Finset.mem_filter.mp member).2
  unfold riseCorrection gainWithoutPreviousOnly
  rw [← Finset.sum_filter]
  -- Each counted index is bounded by the term of the key it holds at `y`.
  have keyed (i : Nat) (member : i ∈ counted) : ∃ v, y.state.validators.data[i]? = some v ∧
      key i = v.pubkey ∧ v.pubkey ∈ recentKeys y.state \ previousOnly x ∧
      effectiveAt y i - effectiveAt x i ≤ effectiveWeight y.state v.pubkey -
          Models.supported (unslashedKeys x.state) (effectiveWeight x.state) v.pubkey := by
    obtain ⟨v, found, rest⟩ := facts i member
    exact ⟨v, found, by simp only [key, found, Option.map_some, Option.getD_some], rest⟩
  calc _ ≤ ∑ i ∈ counted, (effectiveWeight y.state (key i) -
        Models.supported (unslashedKeys x.state) (effectiveWeight x.state) (key i)) :=
        Finset.sum_le_sum fun i member => by
          obtain ⟨v, _, same, _, term⟩ := keyed i member
          rw [same]
          exact term
    _ = ∑ k ∈ counted.image key, (effectiveWeight y.state k -
        Models.supported (unslashedKeys x.state) (effectiveWeight x.state) k) := by
      -- Distinct keys at `y` make the index-to-key map injective on the counted indices.
      rw [Finset.sum_image]
      intro i hi j hj same
      obtain ⟨v, foundV, keyV, -⟩ := keyed i hi
      obtain ⟨w, foundW, keyW, -⟩ := keyed j hj
      exact unique.index_eq foundV foundW (keyV.symm.trans (same.trans keyW))
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset fun k member => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨v, -, same, recent, -⟩ := keyed i hi
      exact same ▸ recent

/-- Under the guard, the rise of the stake active and unslashed at `y` fits the budget. -/
theorem riseCorrection_le_gainBudget_of_guard {g x y : ForkedBeaconState preset}
    -- A run from `g` to `x`, and a tail from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The run ends before Gloas.
    (early : y.fork < .glamsterdam)
    -- The current epoch of `y` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The guard of the branch through `high + 1`, without Gloas, holds at `x`.
    (guard : aprioriGuardAt config x high)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) :
    -- The rise of the stake active and unslashed at `y` is at most the gain budget at `high`.
    riseCorrection x y ≤ gainBudget (config := config) x high :=
  riseCorrection_le_gainBudget shared tail high
    ⟨genesis, parameters, caps, aligned, early, endEpoch, guard⟩ twoSlots

end EthLib.Consensus.DirectSafety
