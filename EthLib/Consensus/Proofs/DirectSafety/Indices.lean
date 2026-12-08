module

public import EthLib.Consensus.Proofs.DirectSafety.Safety
import EthLib.Consensus.Proofs.DepositPubkey
import EthLib.Consensus.Proofs.Transition.ChainRoots

/-!
# Validators named by their index in the registry of the shared prefix

Two runs share a prefix that ends at their last common state.

Each branch appends its own validators after that state.

So an index past its registry can name a different validator on each branch.

Suppose the PQ upgrade lies in the shared prefix.

Then an index inside that registry names one validator on both branches.

This holds since no other step rewrites the keys of an earlier entry.

The PQ upgrade rewrites the key of each validator from the registrations of its own chain.

So from PQ a key is no stable name across the branches, and an index of that registry is.

With distinct BLS keys, a set of indices of the registry weighs what the set of their keys weighs.

A key accountable from an epoch where the runs are settled names an accountable index.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- With the PQ upgrade in the shared prefix, a tail keeps the leanXMSS key of each validator.

The validators are those of `x`, and the runs start at a genesis built from deposits. -/
theorem PqInSharedPrefix.xmssPubkey_eq {g x a : ForkedBeaconState preset}
    (upgraded : PqInSharedPrefix x) (shared : Run config checks g x) (tail : Run config checks x a)
    (genesis : Genesis config checks g) {i : Nat} {old : Validator}
    (found : x.state.validators.data[i]? = some old) :
    ∃ current, a.state.validators.data[i]? = some current ∧
      current.xmssPubkey = old.xmssPubkey := by
  -- A tail keeps the BLS keys of `x` as a prefix.
  have kept := (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps (.inr upgraded)).1
  obtain ⟨current, later, key⟩ := validators_getElem?_of_validatorKeys_prefix kept found
  -- Both states are at PQ or later, so each BLS key field is the request form of the key.
  have pqA : .pq ≤ a.fork := Nat.le_trans upgraded (fork_le_of_chainSteps tail.chainSteps)
  have oldKeys := reachable_keysOfFork shared genesis old (Array.mem_of_getElem? found)
  have currentKeys := reachable_keysOfFork (shared.append tail) genesis current
    (Array.mem_of_getElem? later)
  unfold Validator.KeysAt at oldKeys currentKeys
  have pqX : .pq ≤ x.fork := upgraded
  simp only [pqX, pqA, ↓reduceIte] at oldKeys currentKeys
  exact ⟨current, later, requestPubkey_injective (currentKeys.symm.trans (key.trans oldKeys))⟩

/-- A slashing of a block of the step names the validator at index `i`.

It is a proposer slashing of its proposer, or an attester slashing in which it is an attester. -/
def _root_.EthLib.Consensus.Step.SlashingEvidenceAt {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (i : ValidatorIndex) : Prop :=
  match step with
  | .slot _ => False
  | .block _ signed _ _ =>
    (∃ sl ∈ signed.message.body.proposerSlashings.data.toList,
      sl.signedHeader1.message.proposerIndex = i) ∨
    ∃ sl ∈ signed.message.body.attesterSlashings.data.toList, i ∈ slashingIndices sl

/-- A block of the run carries a slashing that names the validator at index `i`. -/
def _root_.EthLib.Consensus.Run.SlashingEvidenceAt {g a : ForkedBeaconState preset}
    (run : Run config checks g a) (i : ValidatorIndex) : Prop :=
  ∃ x y, ∃ step : Step config checks x y, run.Contains step ∧ step.SlashingEvidenceAt i

/-- The two runs together cast two votes by the validator at index `i` whose data the slashing rule
matches.

Each vote may come from either run. -/
def SlashableAt {g a b : ForkedBeaconState preset} (left : Run config checks g a)
    (right : Run config checks g b) (i : ValidatorIndex) : Prop :=
  ∃ d₁ d₂, ((i, d₁) ∈ left.votes ∨ (i, d₁) ∈ right.votes) ∧
    ((i, d₂) ∈ left.votes ∨ (i, d₂) ∈ right.votes) ∧ isSlashableAttestationData d₁ d₂ = true

/-- An index of the registry of `x` is accountable on the two tails.

The runs cast two of its votes whose data the slashing rule matches, or a block of a tail slashes it.

An index past the registry of `x` is never accountable.

It can name a different validator on each branch.

This follows the standard argument of Casper FFG.

That argument measures one third of the stake against the validators of the common ancestor. -/
def AccountableAt {g x a b : ForkedBeaconState preset} (shared : Run config checks g x)
    (left : Run config checks x a) (right : Run config checks x b) (i : ValidatorIndex) : Prop :=
  i.toNat < x.state.validators.data.size ∧
    (SlashableAt (shared.append left) (shared.append right) i ∨
      left.SlashingEvidenceAt i ∨ right.SlashingEvidenceAt i)

/-- The indices of the unslashed validators active at the current epoch of the state. -/
noncomputable def unslashedIndices {fork : Fork} (s : BeaconState preset fork) :
    Finset ValidatorIndex := by
  classical
  exact (getActiveValidatorIndices s (getCurrentEpoch s)).toFinset.filter fun i =>
    ∃ v, s.validators.data[i.toNat]? = some v ∧ v.slashed = false

/-- The unslashed indices active at `x` that are accountable on the two tails. -/
noncomputable def accountableIndices {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) : Finset ValidatorIndex := by
  classical
  exact (unslashedIndices x.state).filter (AccountableAt shared left right)

/-- A position holding the key of a smaller registry at index `i` is `i`.

The keys of the smaller registry are a prefix of those of the larger one, which are distinct. -/
theorem index_eq_of_keyAt {post : Fork} {fork : Fork} {s : BeaconState preset fork}
    {t : BeaconState preset post} (kept : validatorKeys s <+: validatorKeys t)
    (unique : PubkeysDistinct t) {i j : Nat} (inside : i < s.validators.data.size) {w : Validator}
    (found : t.validators.data[j]? = some w) (key : w.pubkey = keyAt s i) : j = i := by
  obtain ⟨current, currentFound, same⟩ :=
    validators_getElem?_of_validatorKeys_prefix kept (i := i) (old := s.validators.data[i])
      (by simp [inside])
  refine unique.index_eq found currentFound ?_
  rw [key, same]
  simp [keyAt, inside]

/-- A step of a run keeps the keys before it as a prefix of the keys at the end of the run.

The run must not cross into PQ, whose upgrade rewrites the key of every validator. -/
theorem validatorKeys_prefix_of_contains {g a u v : ForkedBeaconState preset}
    (run : Run config checks g a) (within : PqUncrossed g.fork a.fork)
    {step : Step config checks u v} (member : run.Contains step) :
    validatorKeys u.state <+: validatorKeys a.state := by
  obtain ⟨pre, post, -⟩ := run.contains_split step member
  have rest := ((Run.nil.snoc step).append post).chainSteps
  exact (validatorKeys_prefix_and_distinct_of_chainSteps rest
    (within_pq_split (fork_le_of_chainSteps pre.chainSteps) (fork_le_of_chainSteps rest)
      within).2).1

/-- The keys at the start of a run are a prefix of the keys before each of its steps.

The run must not cross into PQ, whose upgrade rewrites the key of every validator. -/
theorem validatorKeys_prefix_of_contains_start {x a u v : ForkedBeaconState preset}
    (run : Run config checks x a) (within : PqUncrossed x.fork a.fork)
    {step : Step config checks u v} (member : run.Contains step) :
    validatorKeys x.state <+: validatorKeys u.state := by
  obtain ⟨pre, post, -⟩ := run.contains_split step member
  exact (validatorKeys_prefix_and_distinct_of_chainSteps pre.chainSteps
    (within_pq_split (fork_le_of_chainSteps pre.chainSteps)
      (fork_le_of_chainSteps ((Run.nil.snoc step).append post).chainSteps) within).1).1

/-- A slashing of a tail that names the key at index `i` of `x` names index `i`.

The keys at the end of the tail are distinct.

The tail must not cross into PQ, whose upgrade rewrites the key of every validator. -/
theorem slashingEvidenceAt_of_keyAt {x a : ForkedBeaconState preset}
    (tail : Run config checks x a) (within : PqUncrossed x.fork a.fork)
    (unique : PubkeysDistinct a.state) {i : ValidatorIndex}
    (inside : i.toNat < x.state.validators.data.size)
    (evidence : tail.SlashingEvidence (keyAt x.state i.toNat)) : tail.SlashingEvidenceAt i := by
  obtain ⟨u, v, step, member, evidence⟩ := evidence
  have startKept := validatorKeys_prefix_of_contains_start tail within member
  -- The keys before the step are distinct, as a prefix of the distinct keys at the end.
  have distinct : PubkeysDistinct u.state :=
    unique.sublist (validatorKeys_prefix_of_contains tail within member).sublist
  have named : ∀ j : ValidatorIndex, ∀ w : Validator,
      u.state.validators.data[j.toNat]? = some w → w.pubkey = keyAt x.state i.toNat → j = i :=
    fun j w found key => UInt64.toNat_inj.mp (index_eq_of_keyAt startKept distinct inside found key)
  refine ⟨u, v, step, member, ?_⟩
  cases step with
  | slot _ => exact evidence.elim
  | block _ signed _ _ =>
    rcases evidence with ⟨sl, listed, w, found, key⟩ | ⟨sl, listed, j, attester, w, found, key⟩
    · exact .inl ⟨sl, listed, named _ w found key⟩
    · exact .inr ⟨sl, listed, named j w found key ▸ attester⟩

/-- With distinct keys, the unslashed active keys are the keys of the unslashed active indices. -/
theorem unslashedKeys_eq_image {fork : Fork} {s : BeaconState preset fork}
    (unique : PubkeysDistinct s) :
    unslashedKeys s = (unslashedIndices s).image fun i => keyAt s i.toNat := by
  classical
  ext key
  simp only [unslashedKeys, unslashedIndices, activeKeys, keysAt, Finset.mem_filter,
    Finset.mem_image, List.mem_toFinset, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨i, active, v, found, rfl⟩, unslashed⟩
    refine ⟨i, ⟨active, v, found, ?_⟩, by simp [keyAt, found]⟩
    cases slashed : v.slashed
    · rfl
    · exact absurd ⟨v, Array.mem_toList_iff.mpr (Array.mem_of_getElem? found), rfl, slashed⟩
        unslashed
  · rintro ⟨i, ⟨active, v, found, unslashed⟩, rfl⟩
    have key : keyAt s i.toNat = v.pubkey := by simp [keyAt, found]
    refine ⟨⟨i, active, v, found, key.symm⟩, ?_⟩
    rw [key]
    exact not_slashedAt unique (Array.mem_toList_iff.mpr (Array.mem_of_getElem? found)) unslashed

/-- The effective balance of the validator at the index, in Gwei, or zero past the registry. -/
def indexWeight {fork : Fork} (s : BeaconState preset fork) (i : ValidatorIndex) : Nat :=
  ((s.validators.data[i.toNat]?).map (·.effectiveBalance.toNat)).getD 0

/-- With distinct keys, a set of indices of the registry weighs what the set of their keys weighs.

The weight of a key is that of its validator, which is the one at the index. -/
theorem stake_image_keyAt {fork : Fork} {s : BeaconState preset fork}
    (unique : PubkeysDistinct s) (indices : Finset ValidatorIndex)
    (inside : ∀ i ∈ indices, i.toNat < s.validators.data.size) :
    Models.stake (effectiveWeight s) (indices.image fun i => keyAt s i.toNat) =
      Models.stake (indexWeight s) indices := by
  classical
  unfold Models.stake
  rw [Finset.sum_image fun i member j other same => ?_]
  · refine Finset.sum_congr rfl fun i member => ?_
    have small := inside i member
    have found : s.validators.data[i.toNat]? = some s.validators.data[i.toNat] := by simp [small]
    have key : keyAt s i.toNat = s.validators.data[i.toNat].pubkey := by simp [keyAt, found]
    rw [key, effectiveWeight_of_member unique
      (Array.mem_toList_iff.mpr (Array.mem_of_getElem? found))]
    simp [indexWeight, found]
  · have small := inside i member
    have otherSmall := inside j other
    have found : s.validators.data[j.toNat]? = some s.validators.data[j.toNat] := by
      simp [otherSmall]
    exact (UInt64.toNat_inj.mp
      (index_eq_of_keyAt (List.prefix_refl _) unique small found
        (by simpa [keyAt, small, otherSmall] using same.symm))).symm

/-- With distinct keys, the unslashed active keys weigh what their indices weigh. -/
theorem stake_unslashedKeys {fork : Fork} {s : BeaconState preset fork}
    (unique : PubkeysDistinct s) :
    Models.stake (effectiveWeight s) (unslashedKeys s) =
      Models.stake (indexWeight s) (unslashedIndices s) := by
  classical
  rw [unslashedKeys_eq_image unique]
  refine stake_image_keyAt unique _ fun i member => ?_
  obtain ⟨-, v, found, -⟩ := Finset.mem_filter.mp member
  exact (Array.getElem?_eq_some_iff.mp found).1

/-- A vote accepted under the key at index `i` of `x` is a vote by index `i`.

The keys at the end of the run extend those of `x` and are distinct.

Each step that casts a vote for the data must not cross into PQ before the end of the run. -/
theorem votes_of_accepted_keyAt {g x a : ForkedBeaconState preset} (run : Run config checks g a)
    (kept : validatorKeys x.state <+: validatorKeys a.state) (unique : PubkeysDistinct a.state)
    {i : ValidatorIndex} (inside : i.toNat < x.state.validators.data.size)
    {data : AttestationData}
    (within : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step → ∀ j, (j, data) ∈ step.votes → PqUncrossed u.fork a.fork)
    (accepted : run.Accepted (keyAt x.state i.toNat) data) : (i, data) ∈ run.votes := by
  obtain ⟨u, v, step, member, j, w, vote, found, key⟩ := accepted
  -- The voter at `j` keeps its key to the end of the run.
  obtain ⟨-, post, -⟩ := run.contains_split step member
  have stepKept := (validatorKeys_prefix_and_distinct_of_chainSteps
    ((Run.nil.snoc step).append post).chainSteps (within step member j vote)).1
  obtain ⟨current, currentFound, same⟩ :=
    validators_getElem?_of_validatorKeys_prefix stepKept found
  -- So it holds the key of `i` at the end of the run, which only `i` holds there.
  have : j = i :=
    UInt64.toNat_inj.mp (index_eq_of_keyAt kept unique inside currentFound (same.trans key))
  subst this
  exact ⟨u, v, step, member, vote⟩

/-- An index of `x` whose key at `x` is accountable from a settled epoch is accountable.

Neither tail crosses into PQ, and no two keys of the prefix derive one legacy key.

The end of the prefix is no later than the first slot of the epoch. -/
theorem accountableAt_of_accountableFrom {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (uncrossedA : PqUncrossed x.fork a.fork) (uncrossedB : PqUncrossed x.fork b.fork)
    (keys : ¬ LegacyKeyCollision shared.legacyKeys) {epoch : Nat}
    (starts : x.state.slot.toNat ≤ epoch * preset.SLOTS_PER_EPOCH.toNat) {i : ValidatorIndex}
    (inside : i.toNat < x.state.validators.data.size)
    (accountable : AccountableFrom shared left right epoch (keyAt x.state i.toNat)) :
    AccountableAt shared left right i := by
  have uniqueA := (shared.append left).pubkeysDistinct_of_keys genesis
    (shared.not_legacyKeyCollision_append left keys uncrossedA)
  have uniqueB := (shared.append right).pubkeysDistinct_of_keys genesis
    (shared.not_legacyKeyCollision_append right keys uncrossedB)
  have keptA := (validatorKeys_prefix_and_distinct_of_chainSteps left.chainSteps uncrossedA).1
  have keptB := (validatorKeys_prefix_and_distinct_of_chainSteps right.chainSteps uncrossedB).1
  have settledA : PqSettledFrom (shared.append left) epoch :=
    PqSettledFrom.of_append shared left uncrossedA starts
  have settledB : PqSettledFrom (shared.append right) epoch :=
    PqSettledFrom.of_append shared right uncrossedB starts
  -- A vote that targets the epoch or later is cast where the run is settled.
  have either : ∀ data, epoch ≤ data.target.epoch.toNat →
      AcceptedEither (shared.append left) (shared.append right) (keyAt x.state i.toNat) data →
        (i, data) ∈ (shared.append left).votes ∨ (i, data) ∈ (shared.append right).votes :=
    fun data late => Or.imp
      (votes_of_accepted_keyAt _ keptA uniqueA inside fun _ member _ cast =>
        settledA.uncrossed_of_vote parameters.lookahead member cast late)
      (votes_of_accepted_keyAt _ keptB uniqueB inside fun _ member _ cast =>
        settledB.uncrossed_of_vote parameters.lookahead member cast late)
  refine ⟨inside, ?_⟩
  rcases accountable with ⟨d₁, d₂, one, two, slashable, late₁, late₂⟩ | evidence | evidence
  · exact .inl ⟨d₁, d₂, either d₁ late₁ one, either d₂ late₂ two, slashable⟩
  · exact .inr (.inl (slashingEvidenceAt_of_keyAt left uncrossedA uniqueA inside evidence))
  · exact .inr (.inr (slashingEvidenceAt_of_keyAt right uncrossedB uniqueB inside evidence))

open Classical in
/-- Unslashed keys of `x` accountable from a settled epoch weigh at most the accountable indices.

The hypotheses are those of the transfer of one index. -/
theorem stake_accountableFrom_le_accountableIndices {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis config checks g)
    (uncrossedA : PqUncrossed x.fork a.fork) (uncrossedB : PqUncrossed x.fork b.fork)
    (keys : ¬ LegacyKeyCollision shared.legacyKeys) {epoch : Nat}
    (starts : x.state.slot.toNat ≤ epoch * preset.SLOTS_PER_EPOCH.toNat) :
    Models.stake (effectiveWeight x.state)
        ((unslashedKeys x.state).filter (AccountableFrom shared left right epoch)) ≤
      Models.stake (indexWeight x.state) (accountableIndices shared left right) := by
  classical
  have unique := shared.pubkeysDistinct_of_keys genesis keys
  have inside : ∀ i ∈ unslashedIndices x.state, i.toNat < x.state.validators.data.size :=
    fun i member => by
      obtain ⟨-, v, found, -⟩ := Finset.mem_filter.mp member
      exact (Array.getElem?_eq_some_iff.mp found).1
  rw [unslashedKeys_eq_image unique, Finset.filter_image,
    stake_image_keyAt unique _ fun i member => inside i (Finset.mem_filter.mp member).1]
  refine Models.stake_mono fun i member => ?_
  obtain ⟨unslashed, accountable⟩ := Finset.mem_filter.mp member
  exact Finset.mem_filter.mpr ⟨unslashed, accountableAt_of_accountableFrom shared left right
    parameters genesis uncrossedA uncrossedB keys starts (inside i unslashed) accountable⟩

end EthLib.Consensus.DirectSafety
