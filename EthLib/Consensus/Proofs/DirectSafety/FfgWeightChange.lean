module

public import EthLib.Consensus.Proofs.DirectSafety.AprioriFork
public import EthLib.Consensus.Proofs.DirectSafety.ChurnBounds
public import EthLib.Consensus.Proofs.Transition.FfgSlackActive
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.Committees

/-!
# Proofs: the drift bounds the change of the weights of a checkpoint along a chain

`change_le_stateDrift` bounds the change from the unslashed active set of `x` to a set of `y`.

The set is the active set of an epoch of the later state `y`.

The weights are the effective balances of each state.

Joins count once and leaves twice, and so do gains and losses of weight.

The bound is the drift of direct safety from `x` to `y`, which reads keys.

Two terms for the validators that `y` records as slashed stay open.

`change_le_forkDrift_of_mem_justifyingBalances` applies it to each weight of a checkpoint.

The checkpoint lies along a chain, and the bound is the a priori drift of the window at every fork.

That is the change term of the accountable safety theorem with slack links.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Models Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

open scoped Classical in
/-- The unslashed validators active at the current epoch of a state, by index. -/
noncomputable def unslashedSetAt {fork : Fork} (state : BeaconState preset fork) :
    Finset ValidatorIndex :=
  (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset.filter fun i =>
    (state.validators.data[i.toNat]?).map (·.slashed) = some false

open scoped Classical in
/-- The validators of a set that a state records as slashed. -/
noncomputable def slashedIn {fork : Fork} (state : BeaconState preset fork)
    (S : Finset ValidatorIndex) : Finset ValidatorIndex :=
  S.filter fun i => (state.validators.data[i.toNat]?).map (·.slashed) = some true


section Bridge

variable {x y : ForkedBeaconState preset}
  (steps : Relation.ReflTransGen (ChainStep config checks) x y)
  (unique : PubkeysDistinct y.state) (indexable : y.state.RegistryIndexable)
include steps unique indexable

omit indexable in
/-- A position of the registry at `x` that holds the key of a position at `y` is that position. -/
private theorem index_eq_of_key {i j : Nat} {vx vy : Validator}
    (atX : x.state.validators.data[i]? = some vx) (atY : y.state.validators.data[j]? = some vy)
    (key : vx.pubkey = vy.pubkey) : i = j := by
  obtain ⟨u, atYi, same⟩ := validators_getElem?_of_validatorKeys_prefix
    (validatorKeys_prefix_and_distinct_of_chainSteps steps).1 atX
  exact unique.index_eq atYi atY (same.trans key)

/-- The keys of `x` are a prefix of those of `y`, distinct, and each position fits 64 bits. -/
private theorem start_facts :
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
  obtain ⟨kept, uniqueX, indexableX⟩ := start_facts steps unique indexable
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
      have same := index_eq_of_key steps unique atX atY key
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

/-- The gains of the set of an epoch of `y` are the gains of its keys, outside slashed validators.

The epoch is the current or the previous epoch of `y`. -/
private theorem gain_le {epoch : Epoch}
    (recent : epoch = getCurrentEpoch y.state ∨ epoch = getPreviousEpoch y.state) :
    ∑ i ∈ (getActiveValidatorIndices y.state epoch).toFinset,
        (balanceAt y.state i.toNat -
          supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat) i) ≤
      referenceGain x y +
        stake (fun i => balanceAt y.state i.toNat)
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
  refine Nat.add_le_add ?_ (Finset.sum_le_sum fun i _ => Nat.sub_le _ _)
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
    have keys : vi.pubkey = vj.pubkey := by simpa [key, keyAt, atI, atJ] using same
    exact UInt64.toNat_inj.mp (unique.index_eq atI atJ keys)]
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

/-- The losses of the unslashed set of `x` against the set of an epoch of `y` are those of its keys.

A validator that left the set and is still recent and unslashed at `y` is in its boundary stake.

The epoch is the current or the previous epoch of `y`, and at least the current epoch of `x`. -/
private theorem loss_le {epoch : Epoch}
    (recent : epoch = getCurrentEpoch y.state ∨ epoch = getPreviousEpoch y.state)
    (after : getCurrentEpoch x.state ≤ epoch) :
    ∑ i ∈ unslashedSetAt x.state,
        (balanceAt x.state i.toNat -
          supported (getActiveValidatorIndices y.state epoch).toFinset
            (fun i => balanceAt y.state i.toNat) i) ≤
      referenceLoss x y + boundaryStake y +
        stake (fun i => balanceAt x.state i.toNat)
          (slashedIn y.state (unslashedSetAt x.state)) := by
  classical
  obtain ⟨kept, uniqueX, indexableX⟩ := start_facts steps unique indexable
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
  refine Nat.add_le_add ?_ (Finset.sum_le_sum fun i _ => Nat.sub_le _ _)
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
      have keys : vi.pubkey = vj.pubkey := by simpa [key, keyAt, atI, atJ] using same
      exact UInt64.toNat_inj.mp (unique.index_eq atI atJ keys)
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

/-- The change from the unslashed set of `x` to the set of an epoch of `y` is at most the drift.

Twice the reference stake slashed at `y`, and the stake of the set slashed at `y`, stay open.

The epoch is the current or the previous epoch of `y`, and at least the current epoch of `x`. -/
theorem change_le_stateDrift {epoch : Epoch}
    (recent : epoch = getCurrentEpoch y.state ∨ epoch = getPreviousEpoch y.state)
    (after : getCurrentEpoch x.state ≤ epoch) :
    stake (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
        ((getActiveValidatorIndices y.state epoch).toFinset \ unslashedSetAt x.state) +
      2 * stake (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
        (unslashedSetAt x.state \ (getActiveValidatorIndices y.state epoch).toFinset) +
      weightChange (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
        (fun i => balanceAt y.state i.toNat) (getActiveValidatorIndices y.state epoch).toFinset ≤
      stateDrift x y +
        2 * stake (fun i => balanceAt x.state i.toNat)
          (slashedIn y.state (unslashedSetAt x.state)) +
        stake (fun i => balanceAt y.state i.toNat)
          (slashedIn y.state (getActiveValidatorIndices y.state epoch).toFinset) := by
  rw [stake_add_weightChange_supported]
  have gain := gain_le steps unique indexable recent
  have loss := loss_le steps unique indexable recent after
  unfold stateDrift
  omega

end Bridge

/-- Each weight of a checkpoint along a chain changes from that of `x` by at most the drift.

The change starts from the unslashed set of `x`, and the drift is the a priori one at every fork.

The weight is the effective balances of a state whose epoch step may justify the checkpoint.

A branch from `x` to that state, after a run from genesis, bounds the change by its window.

Twice the stake of the unslashed set of `x` that the state records as slashed stays open.

So does the stake under the weight of the validators of the set that it records as slashed. -/
theorem change_le_forkDrift_of_mem_justifyingBalances {β : Type*} {block : Root → β}
    {first last : ForkedBeaconState preset} {c : Models.Ffg.Checkpoint β}
    {weights : ValidatorIndex → ℕ}
    (member : weights ∈ justifyingBalances config checks block first last c) :
    ∃ forked, Relation.ReflTransGen (ChainStep config checks) first forked ∧
      weights = (fun i => balanceAt forked.state i.toNat) ∧
      ∀ {g x : ForkedBeaconState preset} (_shared : Run config checks g x)
        (_tail : Run config checks x forked) (_genesis : Genesis config checks g)
        (_parameters : Parameters preset) (_caps : CapOrder preset)
        (_aligned : MaxEffectiveBalancesAligned preset)
        (_twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
        (_room : .glamsterdam ≤ forked.fork → forked.state.validators.data.size ≤ 2 ^ 40)
        {high : Nat} (_window : (getCurrentEpoch forked.state).toNat ≤ high + 1)
        (_guard : Apriori.forkGuardAt config x high)
        (_after : (getCurrentEpoch x.state).toNat ≤ c.epoch),
        stake (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
            (activeSetAt last.state c.epoch \ unslashedSetAt x.state) +
          2 * stake (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
            (unslashedSetAt x.state \ activeSetAt last.state c.epoch) +
          weightChange (supported (unslashedSetAt x.state) (fun i => balanceAt x.state i.toNat))
            weights (activeSetAt last.state c.epoch) ≤
        Apriori.forkDrift (config := config) x high +
          2 * stake (fun i => balanceAt x.state i.toNat)
            (slashedIn forked.state (unslashedSetAt x.state)) +
          stake weights (slashedIn forked.state (activeSetAt last.state c.epoch)) := by
  -- The weight is that of a state on a run, whose next step ends an epoch.
  obtain ⟨forked, after, toForked, step, -, -, toLast, current, root, -, rfl, rfl⟩ := member
  refine ⟨forked, toForked, rfl, ?_⟩
  intro g x shared tail genesis parameters caps aligned twoSlots room high window guard later
  obtain ⟨epoch, recent, chosen⟩ : ∃ epoch : Epoch,
      (epoch = getCurrentEpoch forked.state ∨ epoch = getPreviousEpoch forked.state) ∧
        (if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state) =
          epoch :=
    ⟨_, by cases current <;> simp, rfl⟩
  dsimp only at later ⊢
  rw [chosen] at later ⊢
  -- The chain from the weight's state keeps the activity of its epoch.
  --
  -- The epoch is at most the current one, so no seed lookahead is needed.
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
  have bound := change_le_stateDrift tail.chainSteps unique indexable recent
    (UInt64.le_iff_toNat_le.mpr later)
  have drift := stateDrift_le_forkDrift shared tail genesis parameters caps aligned twoSlots room
    window guard
  change _ + 2 * _ + _ ≤ _ at bound
  rw [same, activeSetAt_toNat]
  omega

end EthLib.Consensus.DirectSafety
