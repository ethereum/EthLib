module

public import EthLib.Consensus.Proofs.DirectSafety.Safety
import EthLib.Consensus.Proofs.DepositPubkey
import EthLib.Consensus.Proofs.Transition.ChainRoots

/-!
# Validators named by their index in the registry of the shared prefix

Two runs share a prefix that ends at their last common state.

Each branch appends its own validators after that state, so an index past its registry can name a
different validator on each branch.

An index inside that registry names one validator on both branches when the PQ upgrade lies in
the shared prefix, since no other step rewrites the keys of an earlier entry.

The PQ upgrade rewrites the key of each validator from the registrations of its own chain, so from
PQ a key is no stable name across the branches, and an index of that registry is.

With distinct BLS keys, the accountable keys are the keys of the accountable indices.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The PQ upgrade lies in the shared prefix: its last common state is at PQ or later.

The upgrade writes the leanXMSS key of each validator from its registration on its own chain.

If the branches split before PQ, each writes these keys from its own registrations.

One index can then hold a different leanXMSS key on each branch, so its identity depends on the
branch.

This is a hypothesis about the two branches, not a fact that is proved. -/
def PqInSharedPrefix (x : ForkedBeaconState preset) : Prop :=
  .pq ≤ x.fork

/-- With the PQ upgrade in the shared prefix, every step of a tail starts at PQ or later. -/
theorem PqInSharedPrefix.le_fork {x a u v : ForkedBeaconState preset}
    (upgraded : PqInSharedPrefix x) (tail : Run config checks x a)
    {step : Step config checks u v} (member : tail.Contains step) : .pq ≤ u.fork := by
  obtain ⟨pre, -, -⟩ := tail.contains_split step member
  exact Nat.le_trans upgraded (fork_le_of_chainSteps pre.chainSteps)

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

/-- The two runs together cast two votes by the validator at index `i` that a slashing punishes.

Each vote may come from either run. -/
def SlashableAt {g a b : ForkedBeaconState preset} (left : Run config checks g a)
    (right : Run config checks g b) (i : ValidatorIndex) : Prop :=
  ∃ d₁ d₂, ((i, d₁) ∈ left.votes ∨ (i, d₁) ∈ right.votes) ∧
    ((i, d₂) ∈ left.votes ∨ (i, d₂) ∈ right.votes) ∧ isSlashableAttestationData d₁ d₂ = true

/-- An index of the registry of `x` is accountable on the two tails.

The runs cast two of its votes that a slashing punishes, or a block of a tail slashes it.

An index past the registry of `x` is never accountable, since it can name a different validator
on each branch.

This follows the standard argument of Casper FFG, which measures one third of the stake against
the validators of the common ancestor. -/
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
    (run : Run config checks g a) (within : a.fork < .pq ∨ .pq ≤ g.fork)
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
    (run : Run config checks x a) (within : a.fork < .pq ∨ .pq ≤ x.fork)
    {step : Step config checks u v} (member : run.Contains step) :
    validatorKeys x.state <+: validatorKeys u.state := by
  obtain ⟨pre, post, -⟩ := run.contains_split step member
  exact (validatorKeys_prefix_and_distinct_of_chainSteps pre.chainSteps
    (within_pq_split (fork_le_of_chainSteps pre.chainSteps)
      (fork_le_of_chainSteps ((Run.nil.snoc step).append post).chainSteps) within).1).1

/-- A key at index `i` of a registry stays at index `i` of every registry that extends its keys. -/
theorem keyAt_of_prefix {post : Fork} {fork : Fork} {s : BeaconState preset fork}
    {t : BeaconState preset post} (kept : validatorKeys s <+: validatorKeys t) {i : Nat}
    (inside : i < s.validators.data.size) :
    i < t.validators.data.size ∧ keyAt t i = keyAt s i := by
  obtain ⟨current, currentFound, same⟩ :=
    validators_getElem?_of_validatorKeys_prefix kept (i := i) (old := s.validators.data[i])
      (by simp [inside])
  obtain ⟨small, -⟩ := Array.getElem?_eq_some_iff.mp currentFound
  exact ⟨small, by simp [keyAt, currentFound, same, inside]⟩

/-- A vote of a run from `x` by an index of `x` is a vote accepted under its key at `x`.

The run may start before `x`: it ends at a state whose keys extend those of `x`.

The run ends before PQ, whose upgrade rewrites the key under which a vote was accepted. -/
theorem accepted_keyAt_of_votes {g x a : ForkedBeaconState preset} (run : Run config checks g a)
    (kept : validatorKeys x.state <+: validatorKeys a.state) (early : a.fork < .pq)
    {i : ValidatorIndex} (inside : i.toNat < x.state.validators.data.size) {data : AttestationData}
    (voted : (i, data) ∈ run.votes) : run.Accepted (keyAt x.state i.toNat) data := by
  obtain ⟨later, same⟩ := keyAt_of_prefix kept inside
  have found : a.state.validators.data[i.toNat]? = some a.state.validators.data[i.toNat] := by
    simp [later]
  have accepted := selected_vote_key run i data _ found voted early
  rwa [show a.state.validators.data[i.toNat].pubkey = keyAt x.state i.toNat by
    rw [← same]; simp [keyAt, later]] at accepted

/-- A vote accepted under the key at index `i` of `x` is a vote by index `i`.

The keys at the end of the run extend those of `x` and are distinct.

The run must not cross into PQ, whose upgrade rewrites the key of every validator. -/
theorem votes_of_accepted_keyAt {g x a : ForkedBeaconState preset} (run : Run config checks g a)
    (within : a.fork < .pq ∨ .pq ≤ g.fork)
    (kept : validatorKeys x.state <+: validatorKeys a.state) (unique : PubkeysDistinct a.state)
    {i : ValidatorIndex} (inside : i.toNat < x.state.validators.data.size)
    {data : AttestationData} (accepted : run.Accepted (keyAt x.state i.toNat) data) :
    (i, data) ∈ run.votes := by
  obtain ⟨u, v, step, member, j, w, vote, found, key⟩ := accepted
  -- The voter at `j` keeps its key at the end of the run.
  obtain ⟨current, currentFound, same⟩ :=
    validators_getElem?_of_validatorKeys_prefix
      (validatorKeys_prefix_of_contains run within member) found
  -- So it holds the key of `i` at the end of the run, which only `i` holds there.
  have equal : j.toNat = i.toNat :=
    index_eq_of_keyAt kept unique inside currentFound (same.trans key)
  have : j = i := UInt64.toNat_inj.mp equal
  subst this
  exact ⟨u, v, step, member, vote⟩

/-- A slashing of a tail that names an index of `x` names its key at `x`.

The tail must not cross into PQ, whose upgrade rewrites the key of every validator. -/
theorem slashingEvidence_keyAt_of_at {x a : ForkedBeaconState preset}
    (tail : Run config checks x a) (within : a.fork < .pq ∨ .pq ≤ x.fork) {i : ValidatorIndex}
    (inside : i.toNat < x.state.validators.data.size) (evidence : tail.SlashingEvidenceAt i) :
    tail.SlashingEvidence (keyAt x.state i.toNat) := by
  obtain ⟨u, v, step, member, evidence⟩ := evidence
  obtain ⟨later, same⟩ :=
    keyAt_of_prefix (validatorKeys_prefix_of_contains_start tail within member) inside
  have found : u.state.validators.data[i.toNat]? = some u.state.validators.data[i.toNat] := by
    simp [later]
  have key : u.state.validators.data[i.toNat].pubkey = keyAt x.state i.toNat := by
    rw [← same]; simp [keyAt, later]
  refine ⟨u, v, step, member, ?_⟩
  cases step with
  | slot _ => exact evidence.elim
  | block _ signed _ _ =>
    rcases evidence with ⟨sl, listed, proposer⟩ | ⟨sl, listed, attester⟩
    · exact .inl ⟨sl, listed, _, proposer ▸ found, key⟩
    · exact .inr ⟨sl, listed, i, attester, _, found, key⟩

/-- A slashing of a tail that names the key at index `i` of `x` names index `i`.

The keys at the end of the tail are distinct.

The tail must not cross into PQ, whose upgrade rewrites the key of every validator. -/
theorem slashingEvidenceAt_of_keyAt {x a : ForkedBeaconState preset}
    (tail : Run config checks x a) (within : a.fork < .pq ∨ .pq ≤ x.fork)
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

/-- An index of `x` is accountable exactly when its key at `x` is accountable.

The keys of `x` are distinct.

Both tails end before PQ, whose upgrade rewrites the key under which a vote was accepted. -/
theorem accountableAt_iff {g x a b : ForkedBeaconState preset} (shared : Run config checks g x)
    (left : Run config checks x a) (right : Run config checks x b)
    (earlyA : a.fork < .pq) (earlyB : b.fork < .pq)
    (unique : PubkeysDistinct x.state) {i : ValidatorIndex}
    (inside : i.toNat < x.state.validators.data.size) :
    AccountableAt shared left right i ↔ Accountable shared left right (keyAt x.state i.toNat) := by
  obtain ⟨keptA, distinctA⟩ :=
    validatorKeys_prefix_and_distinct_of_chainSteps left.chainSteps (.inl earlyA)
  obtain ⟨keptB, distinctB⟩ :=
    validatorKeys_prefix_and_distinct_of_chainSteps right.chainSteps (.inl earlyB)
  have uniqueA := distinctA unique
  have uniqueB := distinctB unique
  -- A vote of either run by `i` is a vote accepted under its key, and back.
  have either : ∀ data, ((i, data) ∈ (shared.append left).votes ∨
      (i, data) ∈ (shared.append right).votes) ↔
        AcceptedEither (shared.append left) (shared.append right) (keyAt x.state i.toNat) data :=
    fun data => or_congr
      ⟨accepted_keyAt_of_votes _ keptA earlyA inside,
        votes_of_accepted_keyAt _ (.inl earlyA) keptA uniqueA inside⟩
      ⟨accepted_keyAt_of_votes _ keptB earlyB inside,
        votes_of_accepted_keyAt _ (.inl earlyB) keptB uniqueB inside⟩
  unfold AccountableAt Accountable Slashable SlashableAt
  simp only [inside, true_and, either]
  exact or_congr_right (or_congr
    ⟨slashingEvidence_keyAt_of_at left (.inl earlyA) inside,
      slashingEvidenceAt_of_keyAt left (.inl earlyA) uniqueA inside⟩
    ⟨slashingEvidence_keyAt_of_at right (.inl earlyB) inside,
      slashingEvidenceAt_of_keyAt right (.inl earlyB) uniqueB inside⟩)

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

/-- With distinct keys at `x`, the accountable keys are the keys of the accountable indices.

Each accountable index of `x` gives its key at `x`, and each accountable key comes from one.

Both tails end before PQ, whose upgrade rewrites the key under which a vote was accepted. -/
theorem accountableKeys_eq_image {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (earlyA : a.fork < .pq) (earlyB : b.fork < .pq) (unique : PubkeysDistinct x.state) :
    accountableKeys shared left right =
      (accountableIndices shared left right).image fun i => keyAt x.state i.toNat := by
  classical
  unfold accountableKeys accountableIndices
  rw [unslashedKeys_eq_image unique, Finset.filter_image]
  congr 1
  refine Finset.filter_congr fun i member => ?_
  obtain ⟨-, v, found, -⟩ := Finset.mem_filter.mp member
  exact (accountableAt_iff shared left right earlyA earlyB unique
    (Array.getElem?_eq_some_iff.mp found).1).symm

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

/-- With distinct keys at `x`, the accountable keys weigh what their indices weigh there.

Both tails end before PQ, whose upgrade rewrites the key under which a vote was accepted. -/
theorem stake_accountableKeys {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (earlyA : a.fork < .pq) (earlyB : b.fork < .pq) (unique : PubkeysDistinct x.state) :
    Models.stake (effectiveWeight x.state) (accountableKeys shared left right) =
      Models.stake (indexWeight x.state) (accountableIndices shared left right) := by
  classical
  rw [accountableKeys_eq_image shared left right earlyA earlyB unique]
  refine stake_image_keyAt unique _ fun i member => ?_
  exact (Finset.mem_filter.mp member).2.1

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

end EthLib.Consensus.DirectSafety
