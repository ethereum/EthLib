module

public import EthLib.Consensus.Proofs.DirectSafety.AprioriFork
public import EthLib.Consensus.Proofs.DirectSafety.ChurnBounds
public import EthLib.Consensus.Proofs.Transition.FfgSlackActive
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.Committees

/-!
# Proofs: the drift bounds the change of the weights of a checkpoint along a chain

Along a chain, the drift of direct safety bounds the change of the sets and weights, at every fork.

The change is that of the slack links of the FFG refinement, outside the slack itself.

For slashed validators, the correction counts each loss twice and each gain once.

The model with weights is Gasper §8.6, [arXiv 2003.03052v3](https://arxiv.org/abs/2003.03052v3).
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Models Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The unslashed validators active at the current epoch of a state, by index. -/
def unslashedSetAt {fork : Fork} (state : BeaconState preset fork) :
    Finset ValidatorIndex :=
  (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset.filter fun i =>
    (state.validators.data[i.toNat]?).map (·.slashed) = some false

/-- The validators of a set that a state records as slashed. -/
def slashedIn {fork : Fork} (state : BeaconState preset fork)
    (S : Finset ValidatorIndex) : Finset ValidatorIndex :=
  S.filter fun i => (state.validators.data[i.toNat]?).map (·.slashed) = some true

/-- The change from reference `x` to set `V` weighed at `y`, on the indices slashed at `y`. -/
def slashedChange (x y : ForkedBeaconState preset) (V : Finset ValidatorIndex) : Nat :=
  -- Twice the loss of each slashed reference validator; outside `V` it loses its whole weight.
  2 * stake (fun i => balanceAt x.state i.toNat -
      supported V (fun j => balanceAt y.state j.toNat) i)
    (slashedIn y.state (unslashedSetAt x.state)) +
  -- The gain of each slashed validator of `V`; new or already slashed indices start at zero.
  stake (fun i => balanceAt y.state i.toNat -
      supported (unslashedSetAt x.state) (fun j => balanceAt x.state j.toNat) i)
    (slashedIn y.state V)

/-- The change plus three times the smaller weight of slashed indices in both sets is the charge. -/
theorem slashedChange_add_three_mul_stake_eq (x y : ForkedBeaconState preset)
    (V : Finset ValidatorIndex) :
    -- Each index in both sets keeps the smaller of its two weights.
    slashedChange x y V +
        3 * stake (fun i => min (balanceAt x.state i.toNat) (balanceAt y.state i.toNat))
          (slashedIn y.state (unslashedSetAt x.state ∩ V)) =
      -- The full charge counts the reference twice and the checkpoint once.
      2 * stake (fun i => balanceAt x.state i.toNat) (slashedIn y.state (unslashedSetAt x.state)) +
        stake (fun i => balanceAt y.state i.toNat) (slashedIn y.state V) := by
  -- In each direction the difference and the common weight add to the original weight.
  have split (A B : Finset ValidatorIndex) (f g : ValidatorIndex → Nat) :
      stake (fun i => f i - supported B g i) (slashedIn y.state A) +
        stake (fun i => min (f i) (g i)) (slashedIn y.state (A ∩ B)) =
      stake f (slashedIn y.state A) := by
    have inter : slashedIn y.state (A ∩ B) = slashedIn y.state A ∩ B := by
      ext
      simp [slashedIn, and_assoc, and_comm, and_left_comm]
    rw [inter, ← stake_supported]
    unfold stake
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ B <;> simp [supported, h]
  let f := fun i : ValidatorIndex => balanceAt x.state i.toNat
  let g := fun i : ValidatorIndex => balanceAt y.state i.toNat
  have loss := split (unslashedSetAt x.state) V f g
  have gain := split V (unslashedSetAt x.state) g f
  simp only [Finset.inter_comm V, min_comm (g _)] at gain
  unfold slashedChange
  dsimp only [f, g] at loss gain
  omega

/-- The change of slashed validators is at most the charge for their whole balances. -/
theorem slashedChange_le (x y : ForkedBeaconState preset) (V : Finset ValidatorIndex) :
    slashedChange x y V ≤
      2 * stake (fun i => balanceAt x.state i.toNat) (slashedIn y.state (unslashedSetAt x.state)) +
        stake (fun i => balanceAt y.state i.toNat) (slashedIn y.state V) :=
  (Nat.le_add_right _ _).trans_eq (slashedChange_add_three_mul_stake_eq x y V)

section Bridge

variable {x y : ForkedBeaconState preset}
  (steps : Relation.ReflTransGen (ChainStep config checks) x y)
  (unique : PubkeysDistinct y.state) (indexable : y.state.RegistryIndexable)
include steps unique indexable

/-- The keys of `x` are a prefix of those of `y`, distinct, and each position fits 64 bits. -/
private theorem prefix_distinct_indexable :
    validatorKeys x.state <+: validatorKeys y.state ∧ PubkeysDistinct x.state ∧
      x.state.RegistryIndexable := by
  have kept := (validatorKeys_prefix_and_distinct_of_chainSteps steps).1
  exact ⟨kept, unique.sublist kept.sublist,
    Nat.le_trans (by simpa [validatorKeys] using kept.length_le) indexable⟩

/-- The reference weight of an index at `y` is the reference weight of its key. -/
private theorem supported_unslashedSetAt {i : ValidatorIndex} {vy : Validator}
    (atY : y.state.validators.data[i.toNat]? = some vy) :
    supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat) i =
      supported (unslashedKeys x.state) (effectiveWeight x.state) vy.pubkey := by
  classical
  obtain ⟨kept, uniqueX, indexableX⟩ := prefix_distinct_indexable steps unique indexable
  by_cases member : i ∈ unslashedSetAt x.state
  · obtain ⟨active, unslashed⟩ := Finset.mem_filter.mp member
    obtain ⟨vx, atX, activeX⟩ :=
      (mem_getActiveValidatorIndices_of_indexable indexableX).mp (List.mem_toFinset.mp active)
    obtain ⟨u, atYi, same⟩ := validators_getElem?_of_validatorKeys_prefix kept atX
    have equal : u = vy := Option.some.inj (atYi.symm.trans atY)
    subst equal
    rw [atX] at unslashed
    have flag : vx.slashed = false := by simpa using unslashed
    have keyIn : vx.pubkey ∈ unslashedKeys x.state := by
      refine Finset.mem_filter.mpr ⟨(mem_keysAt_epoch_iff indexableX uniqueX atX _).mpr activeX,
        fun slashed => ?_⟩
      exact not_slashedAt uniqueX (by simpa using Array.mem_of_getElem? atX) flag slashed
    rw [same]
    simp only [supported, member, keyIn, ↓reduceIte, balanceAt, atX, Option.map_some,
      Option.getD_some]
    exact (effectiveWeight_of_member uniqueX (by simpa using Array.mem_of_getElem? atX)).symm
  · have keyOut : vy.pubkey ∉ unslashedKeys x.state := by
      intro keyIn
      obtain ⟨active, unslashed⟩ := Finset.mem_filter.mp keyIn
      obtain ⟨j, u, atX, key, activeX⟩ :=
        (mem_keysAt_epoch_of_indexable indexableX _ _).mp active
      have same := index_eq_of_validatorKeys_prefix
        (validatorKeys_prefix_and_distinct_of_chainSteps steps).1 unique atX atY key
      subst same
      have flag : u.slashed = false := by
        cases h : u.slashed with
        | false => rfl
        | true =>
          exact absurd ⟨u, by simpa using Array.mem_of_getElem? atX, rfl, h⟩ (key ▸ unslashed)
      exact member (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
        ((mem_getActiveValidatorIndices_of_indexable indexableX).mpr ⟨u, atX, activeX⟩),
        by simp [atX, flag]⟩)
    simp [supported, member, keyOut]

/-- The gains of the keys and of the slashed validators bound the gains of the set. -/
private theorem gain_le {epoch : Epoch}
    -- The epoch is the current or the previous epoch of `y`.
    (recent : epoch = getCurrentEpoch y.state ∨ epoch = getPreviousEpoch y.state) :
    -- Each validator of the set gains its balance at `y` over its reference weight at `x`.
    ∑ i ∈ (getActiveValidatorIndices y.state epoch).toFinset,
        (balanceAt y.state i.toNat -
          supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat) i) ≤
      -- The sum is at most the gains of the keys over the unslashed reference stake.
      referenceGain x y +
        -- For slashed validators, add only the gain over the supported reference weight.
        stake (fun i => balanceAt y.state i.toNat -
            supported (unslashedSetAt x.state) (fun j => balanceAt x.state j.toNat) i)
          (slashedIn y.state (getActiveValidatorIndices y.state epoch).toFinset) := by
  classical
  let V := (getActiveValidatorIndices y.state epoch).toFinset
  let key : ValidatorIndex → BLSPubkey := fun i => keyAt y.state i.toNat
  -- Each index of the set names a validator of `y` active at the epoch.
  have named : ∀ i ∈ V, ∃ vy, y.state.validators.data[i.toNat]? = some vy ∧
      isActiveValidator vy epoch = true := fun i member =>
    (mem_getActiveValidatorIndices_of_indexable indexable).mp (List.mem_toFinset.mp member)
  rw [← Finset.sum_filter_add_sum_filter_not V
    (fun i => (y.state.validators.data[i.toNat]?).map (·.slashed) = some true), Nat.add_comm]
  refine Nat.add_le_add_right ?_ _
  -- Outside slashed validators, the gain of an index is the gain of its key.
  have point : ∀ i ∈ V.filter
      (fun i => ¬(y.state.validators.data[i.toNat]?).map (·.slashed) = some true),
      balanceAt y.state i.toNat -
          supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat) i =
        effectiveWeight y.state (key i) -
          supported (unslashedKeys x.state) (effectiveWeight x.state) (key i) := by
    intro i member
    obtain ⟨vy, atY, -⟩ := named i (Finset.mem_filter.mp member).1
    have keyEq : key i = vy.pubkey := by simp [key, keyAt, atY]
    rw [keyEq, supported_unslashedSetAt steps unique indexable atY,
      effectiveWeight_of_member unique (by simpa using Array.mem_of_getElem? atY)]
    simp [balanceAt, atY]
  rw [Finset.sum_congr rfl point,
    ← Finset.sum_image (g := key) (f := fun k => effectiveWeight y.state k -
      supported (unslashedKeys x.state) (effectiveWeight x.state) k) fun i one j two same => by
    obtain ⟨vi, atI, -⟩ := named i (Finset.mem_filter.mp one).1
    obtain ⟨vj, atJ, -⟩ := named j (Finset.mem_filter.mp two).1
    exact UInt64.toNat_inj.mp (index_eq_of_keyAt_eq unique atI atJ same)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k member => ?_) fun _ _ _ => Nat.zero_le _
  obtain ⟨i, inside, rfl⟩ := Finset.mem_image.mp member
  obtain ⟨inV, unslashed⟩ := Finset.mem_filter.mp inside
  obtain ⟨vy, atY, active⟩ := named i inV
  have keyEq : key i = vy.pubkey := by simp [key, keyAt, atY]
  have flag : vy.slashed = false := by simpa [atY] using unslashed
  rw [keyEq]
  refine Finset.mem_filter.mpr ⟨?_, fun slashed => ?_⟩
  · rcases recent with rfl | rfl
    · exact Finset.mem_union_left _ ((mem_keysAt_epoch_iff indexable unique atY _).mpr active)
    · exact Finset.mem_union_right _ ((mem_keysAt_epoch_iff indexable unique atY _).mpr active)
  · exact not_slashedAt unique (by simpa using Array.mem_of_getElem? atY) flag slashed

/-- The losses on keys, boundary stake and losses on slashed indices bound reference losses. -/
private theorem loss_le {epoch : Epoch}
    -- The epoch is the current or the previous epoch of `y`.
    (recent : epoch = getCurrentEpoch y.state ∨ epoch = getPreviousEpoch y.state)
    -- The epoch is at least the current epoch of `x`.
    (after : getCurrentEpoch x.state ≤ epoch) :
    -- The losses are against the set of an epoch of `y`, weighed by the balances at `y`.
    ∑ i ∈ unslashedSetAt x.state,
        (balanceAt x.state i.toNat -
          supported (getActiveValidatorIndices y.state epoch).toFinset
            (fun i => balanceAt y.state i.toNat) i) ≤
      -- The sum is at most the losses of the keys of the unslashed reference stake.
      referenceLoss x y +
        -- A validator that left the set, yet recent and unslashed at `y`, is in the boundary stake.
        boundaryStake y +
        -- For slashed validators, add only the loss against the supported checkpoint weight.
        stake (fun i => balanceAt x.state i.toNat -
            supported (getActiveValidatorIndices y.state epoch).toFinset
              (fun j => balanceAt y.state j.toNat) i)
          (slashedIn y.state (unslashedSetAt x.state)) := by
  classical
  obtain ⟨kept, uniqueX, indexableX⟩ := prefix_distinct_indexable steps unique indexable
  let V₀ := unslashedSetAt x.state
  let key : ValidatorIndex → BLSPubkey := fun i => keyAt y.state i.toNat
  -- Each index of the reference names a validator of `x`, unslashed and active there.
  --
  -- The same position of `y` holds its key, active at the epoch of `x`.
  have named : ∀ i ∈ V₀, ∃ vx vy, x.state.validators.data[i.toNat]? = some vx ∧
      vx.slashed = false ∧ y.state.validators.data[i.toNat]? = some vy ∧
      vy.pubkey = vx.pubkey ∧ isActiveValidator vy (getCurrentEpoch x.state) = true := by
    intro i member
    obtain ⟨active, unslashed⟩ := Finset.mem_filter.mp member
    obtain ⟨vx, atX, -⟩ :=
      (mem_getActiveValidatorIndices_of_indexable indexableX).mp (List.mem_toFinset.mp active)
    obtain ⟨vy, atY, same⟩ := validators_getElem?_of_validatorKeys_prefix kept atX
    have fixed := getActiveValidatorIndices_eq_of_chainSteps .refl steps
      (getCurrentEpoch_le_activityFixedEpoch x.state)
    rw [fixed] at active
    obtain ⟨u, atYu, activeY⟩ :=
      (mem_getActiveValidatorIndices_of_indexable indexable).mp (List.mem_toFinset.mp active)
    have equal : u = vy := Option.some.inj (atYu.symm.trans atY)
    subst equal
    exact ⟨vx, u, atX, by simpa [atX] using unslashed, atY, same, activeY⟩
  rw [← Finset.sum_filter_add_sum_filter_not V₀
    (fun i => (y.state.validators.data[i.toNat]?).map (·.slashed) = some true), Nat.add_comm]
  refine Nat.add_le_add_right ?_ _
  let boundary := recentKeys y.state \ activeKeys y.state
  -- Outside slashed validators, the loss of an index is the loss of its key and its boundary stake.
  have point : ∀ i ∈ V₀.filter
      (fun i => ¬(y.state.validators.data[i.toNat]?).map (·.slashed) = some true),
      balanceAt x.state i.toNat -
          supported (getActiveValidatorIndices y.state epoch).toFinset
            (fun i => balanceAt y.state i.toNat) i ≤
        (effectiveWeight x.state (key i) -
          supported (recentKeys y.state) (effectiveWeight y.state) (key i)) +
        supported boundary (effectiveWeight y.state) (key i) := by
    intro i member
    obtain ⟨inside, unslashed⟩ := Finset.mem_filter.mp member
    obtain ⟨vx, vy, atX, -, atY, same, activeX⟩ := named i inside
    have flag : vy.slashed = false := by simpa [atY] using unslashed
    have keyEq : key i = vy.pubkey := by simp [key, keyAt, atY]
    have notSlashed : ¬SlashedAt y.state vy.pubkey :=
      not_slashedAt unique (by simpa using Array.mem_of_getElem? atY) flag
    have inV : i ∈ (getActiveValidatorIndices y.state epoch).toFinset ↔
        isActiveValidator vy epoch = true := by
      rw [List.mem_toFinset, mem_getActiveValidatorIndices_of_indexable indexable]
      simp [atY]
    have current := mem_keysAt_epoch_iff indexable unique atY (getCurrentEpoch y.state)
    have previous := mem_keysAt_epoch_iff indexable unique atY (getPreviousEpoch y.state)
    have inRecent : vy.pubkey ∈ recentKeys y.state ↔
        isActiveValidator vy (getCurrentEpoch y.state) = true ∨
          isActiveValidator vy (getPreviousEpoch y.state) = true := by
      simp only [recentKeys, Finset.mem_filter, Finset.mem_union, activeKeys, current, previous]
      exact and_iff_left notSlashed
    have inBoundary : vy.pubkey ∈ boundary ↔
        (isActiveValidator vy (getCurrentEpoch y.state) = true ∨
          isActiveValidator vy (getPreviousEpoch y.state) = true) ∧
        ¬isActiveValidator vy (getCurrentEpoch y.state) = true := by
      simp only [boundary, Finset.mem_sdiff, inRecent, activeKeys, current]
    have weightX : effectiveWeight x.state vy.pubkey = vx.effectiveBalance.toNat := by
      rw [same]
      exact effectiveWeight_of_member uniqueX (by simpa using Array.mem_of_getElem? atX)
    have weightY : effectiveWeight y.state vy.pubkey = vy.effectiveBalance.toNat :=
      effectiveWeight_of_member unique (by simpa using Array.mem_of_getElem? atY)
    have epochs := getPreviousEpoch_toNat y.state
    rw [keyEq]
    simp only [supported, balanceAt, atX, atY, Option.map_some, Option.getD_some, weightX,
      weightY]
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt] at inV inRecent inBoundary activeX
    rw [UInt64.le_iff_toNat_le] at after
    rcases recent with rfl | rfl <;> split_ifs <;> simp_all <;> omega
  have injective : Set.InjOn key (V₀.filter
      (fun i => ¬(y.state.validators.data[i.toNat]?).map (·.slashed) = some true)) :=
    fun i one j two same => by
      obtain ⟨-, vi, -, -, atI, -⟩ := named i (Finset.mem_filter.mp one).1
      obtain ⟨-, vj, -, -, atJ, -⟩ := named j (Finset.mem_filter.mp two).1
      exact UInt64.toNat_inj.mp (index_eq_of_keyAt_eq unique atI atJ same)
  refine (Finset.sum_le_sum point).trans ?_
  rw [Finset.sum_add_distrib,
    ← Finset.sum_image (g := key) (f := fun k => effectiveWeight x.state k -
      supported (recentKeys y.state) (effectiveWeight y.state) k) injective,
    ← Finset.sum_image (g := key) (f := fun k => supported boundary (effectiveWeight y.state) k)
      injective]
  refine Nat.add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg (fun k member => ?_) fun _ _ _ => Nat.zero_le _) ?_
  · obtain ⟨i, inside, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨inV₀, unslashed⟩ := Finset.mem_filter.mp inside
    obtain ⟨vx, vy, atX, flagX, atY, same, -⟩ := named i inV₀
    obtain ⟨active, -⟩ := Finset.mem_filter.mp inV₀
    obtain ⟨u, atXu, activeX⟩ :=
      (mem_getActiveValidatorIndices_of_indexable indexableX).mp (List.mem_toFinset.mp active)
    have equal : u = vx := Option.some.inj (atXu.symm.trans atX)
    subst equal
    have flag : vy.slashed = false := by simpa [atY] using unslashed
    have keyEq : key i = vy.pubkey := by simp [key, keyAt, atY]
    rw [keyEq, same]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨(mem_keysAt_epoch_iff indexableX uniqueX atX _).mpr activeX, fun slashed => ?_⟩,
      fun slashed => ?_⟩
    · exact not_slashedAt uniqueX (by simpa using Array.mem_of_getElem? atX) flagX slashed
    · exact not_slashedAt unique (by simpa using Array.mem_of_getElem? atY) flag
        (by rw [same]; exact slashed)
  · -- The boundary stake of the keys is at most the whole boundary stake.
    simp only [supported]
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun k member => (Finset.mem_filter.mp member).2)
      fun _ _ _ => Nat.zero_le _

/-- The drift and the change on slashed validators bound the change of a recent set. -/
theorem change_le_stateDrift_add_slashedChange {epoch : Epoch}
    -- The epoch is the current or the previous epoch of `y`.
    (recent : epoch = getCurrentEpoch y.state ∨ epoch = getPreviousEpoch y.state)
    -- The epoch is at least the current epoch of `x`.
    (after : getCurrentEpoch x.state ≤ epoch) :
    -- The reference weight of `x` on the joining validators, 0 as it lies on the unslashed set.
    stake (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
        ((getActiveValidatorIndices y.state epoch).toFinset \ unslashedSetAt x.state) +
      -- Twice the reference weight of `x` on the unslashed validators of `x` that leave the set.
      2 * stake (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
        (unslashedSetAt x.state \ (getActiveValidatorIndices y.state epoch).toFinset) +
      -- The change on the set from the reference weight of `x` to the balances at `y`.
      weightChange (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
        (fun i => balanceAt y.state i.toNat) (getActiveValidatorIndices y.state epoch).toFinset ≤
      -- Add the change on slashed indices to the drift on unslashed keys.
      stateDrift x y + slashedChange x y (getActiveValidatorIndices y.state epoch).toFinset := by
  rw [stake_add_weightChange_supported]
  have gain := gain_le steps unique indexable recent
  have loss := loss_le steps unique indexable recent after
  unfold stateDrift slashedChange
  omega

/-- The change from the unslashed set of `x` to the set of an epoch of `y` is at most the drift. -/
theorem change_le_stateDrift {epoch : Epoch}
    -- The epoch is the current or the previous epoch of `y`.
    (recent : epoch = getCurrentEpoch y.state ∨ epoch = getPreviousEpoch y.state)
    -- The epoch is at least the current epoch of `x`.
    (after : getCurrentEpoch x.state ≤ epoch) :
    -- The reference weight of `x` on the joining validators, 0 as it lies on the unslashed set.
    stake (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
        ((getActiveValidatorIndices y.state epoch).toFinset \ unslashedSetAt x.state) +
      -- Twice the reference weight of `x` on the unslashed validators of `x` that leave the set.
      2 * stake (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
        (unslashedSetAt x.state \ (getActiveValidatorIndices y.state epoch).toFinset) +
      -- The change on the set from the reference weight of `x` to the balances at `y`.
      weightChange (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
        (fun i => balanceAt y.state i.toNat) (getActiveValidatorIndices y.state epoch).toFinset ≤
      -- The sum is at most the drift from `x` to `y`.
      stateDrift x y +
        -- Twice the reference stake slashed at `y` stays open.
        2 * stake (fun i => balanceAt x.state i.toNat)
          (slashedIn y.state (unslashedSetAt x.state)) +
        -- The stake of the set slashed at `y` stays open.
        stake (fun i => balanceAt y.state i.toNat)
          (slashedIn y.state (getActiveValidatorIndices y.state epoch).toFinset) := by
  have bound := change_le_stateDrift_add_slashedChange steps unique indexable recent after
  have le := slashedChange_le x y (getActiveValidatorIndices y.state epoch).toFinset
  omega

end Bridge

/-- At every fork, the window drift and the slashed change bound the change of a set at a step. -/
theorem change_le_forkDrift_add_slashedChange_of_chainSteps
    {forked after last : ForkedBeaconState preset}
    -- A step of the chain leads from the state to `after`.
    (step : ChainStep config checks forked after)
    -- Steps of the chain lead on from `after` to `last`.
    (toLast : Relation.ReflTransGen (ChainStep config checks) after last) {epoch : Epoch}
    -- The epoch is the current or the previous epoch of the state.
    (recent : epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state)
    -- A run reaches `x` from `g`.
    {g x : ForkedBeaconState preset} (shared : Run config checks g x)
    -- A branch continues that run from `x` to the state.
    (tail : Run config checks x forked)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The preset meets the parameters.
    (parameters : Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Assume that from Gloas the registry at the state has at most `2^40` keys.
    (room : .glamsterdam ≤ forked.fork → forked.state.validators.data.size ≤ 2 ^ 40)
    -- Assume the current epoch of the state is at most `high + 1`.
    {high : Nat} (window : (getCurrentEpoch forked.state).toNat ≤ high + 1)
    -- Assume the guard of the window up to `high + 1` holds at `x`, at every fork.
    (guard : Apriori.forkGuardAt config x high)
    -- Assume the epoch is at least the current epoch of `x`.
    (later : (getCurrentEpoch x.state).toNat ≤ epoch.toNat) :
    -- The joiners of the set weigh zero under the reference weight: a join counts as a gain.
    stake (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
        (activeSetAt last.state epoch.toNat \ unslashedSetAt x.state) +
      -- Twice the reference weight of `x` on the unslashed validators of `x` that leave the set.
      2 * stake (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
        (unslashedSetAt x.state \ activeSetAt last.state epoch.toNat) +
      -- The change on that set from the reference weight of `x` to the balances of the state.
      weightChange (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
        (fun i => balanceAt forked.state i.toNat) (activeSetAt last.state epoch.toNat) ≤
    -- The sum is at most the a priori drift of the window from `x`, at every fork.
    Apriori.forkDrift (config := config) x high +
      -- The correction reads the slashed indices at the state of the weight.
      slashedChange x forked (activeSetAt last.state epoch.toNat) := by
  -- The epoch is at most the current one, so the chain keeps its activity without seed lookahead.
  have previous := getPreviousEpoch_toNat forked.state
  have atMost : epoch ≤ getCurrentEpoch forked.state := by
    rw [UInt64.le_iff_toNat_le]
    rcases recent with h | h
    · rw [h]
    · rw [h]
      omega
  have same : activeSetAt last.state epoch.toNat = activeSetAt forked.state epoch.toNat :=
    (activeSetAt_eq_of_chainSteps .refl (.head step toLast)
      (UInt64.le_trans atMost (getCurrentEpoch_le_activityFixedEpoch forked.state))).symm
  have unique := (shared.append tail).pubkeysDistinct genesis
  have indexable :=
    (Run.invariant (Genesis.invariant genesis) (shared.append tail)).registryIndexable
  have bound := change_le_stateDrift_add_slashedChange tail.chainSteps unique indexable
    recent (UInt64.le_iff_toNat_le.mpr later)
  have drift := stateDrift_le_forkDrift shared tail genesis parameters caps aligned twoSlots room
    window guard
  change _ + 2 * _ + _ ≤ _ at bound
  rw [same, activeSetAt_toNat]
  omega

/-- At every fork, the weight of a state changes from `x` by at most the drift and slashed terms. -/
theorem change_le_forkDrift_of_chainSteps {forked after last : ForkedBeaconState preset}
    -- A step of the chain leads from the state to `after`.
    (step : ChainStep config checks forked after)
    -- Steps of the chain lead on from `after` to `last`.
    (toLast : Relation.ReflTransGen (ChainStep config checks) after last) {epoch : Epoch}
    -- The epoch is the current or the previous epoch of the state.
    (recent : epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state)
    -- A run reaches `x` from `g`.
    {g x : ForkedBeaconState preset} (shared : Run config checks g x)
    -- A branch continues that run from `x` to the state.
    (tail : Run config checks x forked)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The preset meets the parameters.
    (parameters : Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Assume that from Gloas the registry at the state has at most `2^40` keys.
    (room : .glamsterdam ≤ forked.fork → forked.state.validators.data.size ≤ 2 ^ 40)
    -- Assume the current epoch of the state is at most `high + 1`.
    {high : Nat} (window : (getCurrentEpoch forked.state).toNat ≤ high + 1)
    -- Assume the guard of the window up to `high + 1` holds at `x`, at every fork.
    (guard : Apriori.forkGuardAt config x high)
    -- Assume the epoch is at least the current epoch of `x`.
    (later : (getCurrentEpoch x.state).toNat ≤ epoch.toNat) :
    -- The joiners of the set weigh zero under the reference weight: a join counts as a gain.
    stake (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
        (activeSetAt last.state epoch.toNat \ unslashedSetAt x.state) +
      -- Twice the reference weight of `x` on the unslashed validators of `x` that leave the set.
      2 * stake (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
        (unslashedSetAt x.state \ activeSetAt last.state epoch.toNat) +
      -- The change on that set from the reference weight of `x` to the balances of the state.
      weightChange (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
        (fun i => balanceAt forked.state i.toNat) (activeSetAt last.state epoch.toNat) ≤
    -- The sum is at most the a priori drift of the window from `x`, at every fork.
    Apriori.forkDrift (config := config) x high +
      -- Twice the stake of the reference that the state records as slashed stays open.
      2 * stake (fun i => balanceAt x.state i.toNat)
        (slashedIn forked.state (unslashedSetAt x.state)) +
      -- So does the stake, under the weight of the state, of the set's validators slashed there.
      stake (fun i => balanceAt forked.state i.toNat)
        (slashedIn forked.state (activeSetAt last.state epoch.toNat)) := by
  have bound := change_le_forkDrift_add_slashedChange_of_chainSteps step toLast recent shared
    tail genesis parameters caps aligned twoSlots room window guard later
  have le := slashedChange_le x forked (activeSetAt last.state epoch.toNat)
  omega

/-- The set and each weight of a checkpoint along a chain change from `x` by at most the drift. -/
theorem change_le_forkDrift_of_mem_justifyingBalances {β : Type*} {block : Root → β}
    {first last : ForkedBeaconState preset} {c : Models.Ffg.Checkpoint β}
    {weights : ValidatorIndex → ℕ}
    -- The weight is the effective balances of a state whose epoch step may justify the checkpoint.
    (member : weights ∈ justifyingBalances config checks block first last c) :
    -- Steps of the chain lead from `first` to a state that membership picks.
    ∃ forked, Relation.ReflTransGen (ChainStep config checks) first forked ∧
      -- The weight is the effective balances of that state.
      weights = (fun i => balanceAt forked.state i.toNat) ∧ ∃ epoch : Epoch,
        -- The epoch is the current or the previous epoch of that state.
        (epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) ∧
        -- The checkpoint is at that epoch.
        c.epoch = epoch.toNat ∧
      -- Take any run from `g` to `x`; the state it continues to is fixed by membership.
      ∀ {g x : ForkedBeaconState preset} (_shared : Run config checks g x)
        -- A branch continues that run from `x` to that state.
        (_tail : Run config checks x forked)
        -- The state `g` is a genesis state built from deposits.
        (_genesis : Genesis config checks g)
        -- The preset meets the parameters.
        (_parameters : Parameters preset)
        -- The effective-balance caps of the preset are in order.
        (_caps : CapOrder preset)
        -- Each largest effective balance of the preset is a whole number of increments.
        (_aligned : MaxEffectiveBalancesAligned preset)
        -- An epoch has at least two slots.
        (_twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
        -- Assume that from Gloas the registry at that state has at most `2^40` keys.
        (_room : .glamsterdam ≤ forked.fork → forked.state.validators.data.size ≤ 2 ^ 40)
        -- Assume the current epoch of that state is at most `high + 1`.
        {high : Nat} (_window : (getCurrentEpoch forked.state).toNat ≤ high + 1)
        -- Assume the guard of the window up to `high + 1` holds at `x`, at every fork.
        (_guard : Apriori.forkGuardAt config x high)
        -- Assume the epoch of the checkpoint is at least the current epoch of `x`.
        (_after : (getCurrentEpoch x.state).toNat ≤ c.epoch),
        -- The joiners of the set weigh zero under the reference weight: a join counts as a gain.
        stake (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
            (activeSetAt last.state c.epoch \ unslashedSetAt x.state) +
          -- Twice the reference weight of `x` on its unslashed validators that leave that set.
          2 * stake (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
            (unslashedSetAt x.state \ activeSetAt last.state c.epoch) +
          -- The change on that active set from the reference weight of `x` to the weight.
          weightChange (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
            weights (activeSetAt last.state c.epoch) ≤
        -- The sum is at most the a priori drift of the window from `x`, at every fork.
        Apriori.forkDrift (config := config) x high +
          -- Twice the stake of the reference that that state records as slashed stays open.
          2 * stake (fun i => balanceAt x.state i.toNat)
            (slashedIn forked.state (unslashedSetAt x.state)) +
          -- So does the stake, under the weight, of the active set's validators slashed there.
          stake weights (slashedIn forked.state (activeSetAt last.state c.epoch)) := by
  obtain ⟨forked, after, toForked, step, -, toLast, -, rfl, epoch, recent, epochEq⟩ :=
    exists_state_of_mem_justifyingBalances member
  refine ⟨forked, toForked, rfl, epoch, recent, epochEq, ?_⟩
  intro g x shared tail genesis parameters caps aligned twoSlots room high window guard later
  rw [epochEq] at later ⊢
  exact change_le_forkDrift_of_chainSteps step toLast recent shared tail genesis parameters caps
    aligned twoSlots room window guard later

end EthLib.Consensus.DirectSafety
