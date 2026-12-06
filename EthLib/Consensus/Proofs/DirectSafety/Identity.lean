module

public import EthLib.Consensus.Proofs.DirectSafety.Attestations
public import EthLib.Consensus.Proofs.Models.Stake
public import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Validator identities and weights

Keys, not branch-local indices, identify the validators in the conclusion.

The reference registry counts each key once; this is proved from genesis, not assumed silently.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The keys of the validators at the given indices, where the registry has them. -/
noncomputable def keysAt {fork : Fork} (state : BeaconState preset fork)
    (indices : List ValidatorIndex) : Finset BLSPubkey := by
  classical
  exact (indices.filterMap fun i => (state.validators.data[i.toNat]?).map (·.pubkey)).toFinset

/-- The keys of the validators active at the current epoch of the state. -/
noncomputable def activeKeys {fork : Fork} (state : BeaconState preset fork) : Finset BLSPubkey :=
  keysAt state (getActiveValidatorIndices state (getCurrentEpoch state))

/-- The effective balance of the first validator with the key, in Gwei, or zero. -/
def effectiveWeight {fork : Fork} (state : BeaconState preset fork) (key : BLSPubkey) : Nat :=
  ((state.validators.data.toList.find? fun v => v.pubkey == key).map
    (·.effectiveBalance.toNat)).getD 0

/-- A vote of the run at an index is accepted under the key that the last state has there.

The index is read in the registry of the run itself, before the block of the vote.

Each step that casts the vote must be on the side of PQ of the last state.

The upgrade to PQ rewrites the key of every validator. -/
theorem vote_key_of_uncrossed {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (i : ValidatorIndex) (data : AttestationData)
    (v : Validator) (found : a.state.validators.data[i.toNat]? = some v)
    (voted : (i, data) ∈ run.votes)
    (within : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step → (i, data) ∈ step.votes → PqUncrossed u.fork a.fork) :
    run.Accepted v.pubkey data := by
  obtain ⟨before, after, step, member, vote⟩ := voted
  have uncrossed := within step member vote
  have atStart : ∃ old, before.state.validators.data[i.toNat]? = some old := by
    cases step with
    | slot ok => exact False.elim vote
    | block engine signed due ok =>
      rename_i fork before after
      obtain ⟨attestation, _, _, indices, computed, inIndices⟩ := vote
      have small := lt_size_of_mem_getActiveValidatorIndices
        (mem_getActiveValidatorIndices_of_getAttestingIndices computed inIndices)
      exact ⟨before.validators.data[i.toNat], by simp [small]⟩
  obtain ⟨old, oldFound⟩ := atStart
  -- The keys of the state before the step are a prefix of the keys at the end of the run.
  obtain ⟨_, post, -⟩ := run.contains_split step member
  obtain ⟨current, currentFound, same⟩ := validators_getElem?_of_validatorKeys_prefix
    (validatorKeys_prefix_and_distinct_of_chainSteps
      ((Run.nil.snoc step).append post).chainSteps uncrossed).1 oldFound
  have equal : current = v := Option.some.inj (currentFound.symm.trans found)
  exact ⟨before, after, step, member, i, old, vote, oldFound, by simpa [equal] using same.symm⟩

/-- A vote of the run at an index is accepted under the key that the last state has there.

The index is read in the registry of the run itself, before the block of the vote.

The run must end before PQ, whose upgrade rewrites the key of every validator. -/
theorem selected_vote_key {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (i : ValidatorIndex) (data : AttestationData)
    (v : Validator) (found : a.state.validators.data[i.toNat]? = some v)
    (voted : (i, data) ∈ run.votes) (early : a.fork < .pq) : run.Accepted v.pubkey data :=
  vote_key_of_uncrossed run i data v found voted fun _ _ _ => .inl early

/-- With distinct registry keys, the weight of a member's key is its effective balance. -/
theorem effectiveWeight_of_member {fork : Fork} {state : BeaconState preset fork}
    (unique : PubkeysDistinct state) {v : Validator} (member : v ∈ state.validators.data.toList) :
    effectiveWeight state v.pubkey = v.effectiveBalance.toNat := by
  have lookup (vs : List Validator) (distinct : (vs.map (·.pubkey)).Nodup)
      (v : Validator) (member : v ∈ vs) :
      vs.find? (fun w => w.pubkey == v.pubkey) = some v := by
    induction vs with
    | nil => simp at member
    | cons w ws ih =>
      simp only [List.map_cons, List.nodup_cons] at distinct
      rcases List.mem_cons.mp member with rfl | member
      · simp
      · have different : w.pubkey ≠ v.pubkey := by
          intro same
          exact distinct.1 (List.mem_map.mpr ⟨v, member, same.symm⟩)
        simp [different, ih distinct.2 member]
  simp [effectiveWeight, lookup _ unique v member]

/-- A sum over the keys at some indices is a sum over the indices, each weighing its key.

The keys of the registry must be distinct, and the indices inside it. -/
theorem keys_sum {fork : Fork} (state : BeaconState preset fork)
    (indices : List ValidatorIndex) (unique : PubkeysDistinct state)
    (inside : ∀ i ∈ indices, i.toNat < state.validators.data.size) (weight : BLSPubkey → Nat) :
    ∑ k ∈ keysAt state indices, weight k =
      ∑ i ∈ indices.toFinset,
        ((state.validators.data[i.toNat]?).map (fun v => weight v.pubkey)).getD 0 := by
  classical
  let key (i : ValidatorIndex) (hi : i ∈ indices.toFinset) : BLSPubkey :=
    (state.validators.data[i.toNat]'(inside i (List.mem_toFinset.mp hi))).pubkey
  -- Distinct registry keys make the index-to-key map a bijection on the selected set.
  symm
  apply Finset.sum_bij key
  · intro i hi
    simp only [keysAt, List.mem_toFinset, List.mem_filterMap]
    exact ⟨i, List.mem_toFinset.mp hi, by simp [key, inside i (List.mem_toFinset.mp hi)]⟩
  · intro i hi j hj same
    apply UInt64.toNat_inj.mp
    apply unique.eq_of_getElem_eq
      (by simpa [validatorKeys] using inside i (List.mem_toFinset.mp hi))
      (by simpa [validatorKeys] using inside j (List.mem_toFinset.mp hj))
    simpa [validatorKeys, key] using same
  · intro k hk
    simp only [keysAt, List.mem_toFinset, List.mem_filterMap] at hk
    obtain ⟨i, hi, found⟩ := hk
    exact ⟨i, List.mem_toFinset.mpr hi, by
      simpa [key, Array.getElem?_eq_getElem, inside i hi] using found⟩
  · intro i hi
    simp [key, inside i (List.mem_toFinset.mp hi)]

/-- The stake of the keys at some indices is the sum of the effective balances at those indices.

The keys of the registry must be distinct, and the indices inside it. -/
theorem keys_weight {fork : Fork} (state : BeaconState preset fork)
    (indices : List ValidatorIndex) (unique : PubkeysDistinct state)
    (inside : ∀ i ∈ indices, i.toNat < state.validators.data.size) :
    Models.stake (effectiveWeight state) (keysAt state indices) =
      ∑ i ∈ indices.toFinset,
        ((state.validators.data[i.toNat]?).map (·.effectiveBalance.toNat)).getD 0 := by
  unfold Models.stake
  rw [keys_sum state indices unique inside]
  apply Finset.sum_congr rfl
  intro i hi
  have member : state.validators.data[i.toNat]'(inside i (List.mem_toFinset.mp hi)) ∈
      state.validators.data.toList := by
    simp
  simp [inside i (List.mem_toFinset.mp hi), effectiveWeight_of_member unique member]

end EthLib.Consensus.DirectSafety
