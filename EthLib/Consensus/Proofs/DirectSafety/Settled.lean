module

public import EthLib.Consensus.Proofs.DirectSafety.Identity
public import EthLib.Consensus.Proofs.DirectSafety.Hashes
public import EthLib.Consensus.Proofs.Transition.ValidatorKeysPq

/-!
# Keys of the votes of runs that reach PQ

The upgrade to PQ rewrites the key of every validator.

So a key names one validator only on one side of the upgrade.

From some epoch on, the steps of a run may all be on the side of PQ of its last state.

Then each vote for a target from that epoch on is read under the key of the last state.

Along a run from genesis the keys stay distinct, unless two keys derive one legacy key.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The slot and the fork along a run -/

/-- A run that does not move the slot on stays in one fork.

Each slot step moves the slot on by one, and a block keeps the slot and the fork. -/
theorem _root_.EthLib.Consensus.Run.fork_eq_of_slot_le {u x : ForkedBeaconState preset}
    (run : Run config checks u x) (late : x.state.slot.toNat ≤ u.state.slot.toNat) :
    u.fork = x.fork := by
  induction run with
  | nil => rfl
  | @snoc middle last pre step ih =>
    have before := pre.slot_le
    cases step with
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      have next := advanceSlot_slot advancedOk
      have kept := congrArg UInt64.toNat (processUpgrades_slot upgraded)
      dsimp only at kept
      omega
    | block engine signed due ok =>
      have blockOk := applySignedBlock_steps ok
      obtain ⟨blockRun, rfl⟩ := blockOk
      have same := congrArg UInt64.toNat (frame_processBlock blockRun.processedOk).slot
      simp only [ApplySignedBlockRun.result] at late
      exact ih (by dsimp only at same late ⊢; omega)

/-- A vote that a step casts targets an epoch no later than the epoch of the state before it.

The block checks that the target is its current or its previous epoch.

It needs more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes. -/
theorem _root_.EthLib.Consensus.Step.vote_epoch_le {u w : ForkedBeaconState preset}
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {step : Step config checks u w} {vote : ValidatorIndex × AttestationData}
    (cast : vote ∈ step.votes) :
    vote.2.target.epoch.toNat ≤ (getCurrentEpoch u.state).toNat := by
  cases step with
  | slot ok => exact False.elim cast
  | block engine signed due applied =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
    obtain ⟨attestation, included, dataEq, -⟩ := cast
    obtain ⟨-, -, epoch, -⟩ :=
      processBlock_attestation_checked lookahead blockRun.processedOk included
    rw [dataEq]
    rcases epoch with previousEq | currentEq
    · simp only [previousEq, getPreviousEpoch_toNat]
      omega
    · rw [currentEq]

/-! ## Runs whose steps settle on one side of PQ -/

/-- From the first slot of `epoch` on, each step of the run is on the side of PQ of its end.

A run that ends before PQ meets it at every epoch.

So does a run whose upgrade to PQ comes before that slot. -/
def PqSettledFrom {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (epoch : Nat) : Prop :=
  ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w), run.Contains step →
    epoch * preset.SLOTS_PER_EPOCH.toNat ≤ u.state.slot.toNat → PqUncrossed u.fork a.fork

/-- A run that ends before PQ is settled from every epoch. -/
theorem PqSettledFrom.of_lt_pq {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (early : a.fork < .pq) (epoch : Nat) : PqSettledFrom run epoch :=
  fun _ _ _ => .inl early

/-- A run settled from an epoch is settled from each later epoch. -/
theorem PqSettledFrom.mono {g a : ForkedBeaconState preset} {run : Run config checks g a}
    {epoch later : Nat} (settled : PqSettledFrom run epoch) (le : epoch ≤ later) :
    PqSettledFrom run later :=
  fun step member late => settled step member (Nat.le_trans (Nat.mul_le_mul_right _ le) late)

/-- A step of a settled run that casts a vote from the settled epoch is on the PQ side of the end.

It needs more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes. -/
theorem PqSettledFrom.uncrossed_of_vote {g a u w : ForkedBeaconState preset}
    {run : Run config checks g a}
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {epoch : Nat} (settled : PqSettledFrom run epoch) {step : Step config checks u w}
    (member : run.Contains step) {vote : ValidatorIndex × AttestationData}
    (cast : vote ∈ step.votes) (late : epoch ≤ vote.2.target.epoch.toNat) :
    PqUncrossed u.fork a.fork := by
  apply settled step member
  -- The step runs in an epoch no earlier than the target, so from its first slot on.
  have bound := Step.vote_epoch_le lookahead cast
  rw [getCurrentEpoch_toNat] at bound
  rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
  · simp [zero]
  · exact (Nat.le_div_iff_mul_le positive).mp (Nat.le_trans late bound)

/-- A shared prefix and a tail that does not cross into PQ settle from an epoch after the prefix.

The end of the prefix must be no later than the first slot of that epoch.

A step of the prefix from that slot on runs at the slot of its end, so in its fork. -/
theorem PqSettledFrom.of_append {g x a : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x a)
    (within : PqUncrossed x.fork a.fork) {epoch : Nat}
    (starts : x.state.slot.toNat ≤ epoch * preset.SLOTS_PER_EPOCH.toNat) :
    PqSettledFrom (shared.append tail) epoch := by
  intro u w step member late
  rcases within with early | upgraded
  · exact .inl early
  rcases (shared.contains_append tail step).mp member with inShared | inTail
  · -- The step starts no earlier than the end of the prefix, so at its slot and in its fork.
    obtain ⟨-, post, -⟩ := shared.contains_split step inShared
    have same := ((Run.nil.snoc step).append post).fork_eq_of_slot_le (by omega)
    exact .inr (same ▸ upgraded)
  · obtain ⟨pre, -, -⟩ := tail.contains_split step inTail
    exact .inr (Nat.le_trans upgraded (fork_le_of_chainSteps pre.chainSteps))

/-- A vote of a settled run is accepted under the key that the last state has at its index.

Its target must be from the epoch on which the run is settled.

It needs more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes. -/
theorem settled_vote_key {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {epoch : Nat} (settled : PqSettledFrom run epoch)
    (i : ValidatorIndex) (data : AttestationData)
    (v : Validator) (found : a.state.validators.data[i.toNat]? = some v)
    (voted : (i, data) ∈ run.votes) (late : epoch ≤ data.target.epoch.toNat) :
    run.Accepted v.pubkey data :=
  vote_key_of_uncrossed run i data v found voted fun _ member cast =>
    settled.uncrossed_of_vote lookahead member cast late

/-! ## The PQ upgrade in the shared prefix -/

/-- The PQ upgrade lies in the shared prefix: its last common state is at PQ or later.

The upgrade writes the leanXMSS key of each validator from its registration on its own chain.

If the branches split before PQ, each writes these keys from its own registrations.

One index can then hold a different leanXMSS key on each branch.

So its identity depends on the branch.

This is a hypothesis about the two branches, not a fact that is proved. -/
def PqInSharedPrefix (x : ForkedBeaconState preset) : Prop :=
  .pq ≤ x.fork

/-- With the PQ upgrade in the shared prefix, every step of a tail starts at PQ or later. -/
theorem PqInSharedPrefix.le_fork {x a u v : ForkedBeaconState preset}
    (upgraded : PqInSharedPrefix x) (tail : Run config checks x a)
    {step : Step config checks u v} (member : tail.Contains step) : .pq ≤ u.fork := by
  obtain ⟨pre, -, -⟩ := tail.contains_split step member
  exact Nat.le_trans upgraded (fork_le_of_chainSteps pre.chainSteps)

/-- A tail that reaches PQ only with the PQ upgrade in the shared prefix does not cross into PQ. -/
theorem PqInSharedPrefix.pqUncrossed {x a : ForkedBeaconState preset}
    (upgraded : .pq ≤ a.fork → PqInSharedPrefix x) : PqUncrossed x.fork a.fork :=
  (Classical.em (a.fork < .pq)).imp id fun late => upgraded (Nat.le_of_not_lt late)

/-- Two runs that end before PQ meet the hypothesis on the PQ upgrade, since neither reaches PQ. -/
theorem pqInSharedPrefix_of_lt_pq {x a b : ForkedBeaconState preset} (beforeA : a.fork < .pq)
    (beforeB : b.fork < .pq) : .pq ≤ a.fork ∨ .pq ≤ b.fork → PqInSharedPrefix x := by
  rintro (later | later)
  · exact absurd later (Nat.not_le.mpr beforeA)
  · exact absurd later (Nat.not_le.mpr beforeB)

/-! ## The legacy keys of a run -/

/-- The legacy keys of two appended runs are those of the first, then those of the second. -/
theorem _root_.EthLib.Consensus.Run.legacyKeys_append {g x a : ForkedBeaconState preset}
    (pre : Run config checks g x) (tail : Run config checks x a) :
    (pre.append tail).legacyKeys = pre.legacyKeys ++ tail.legacyKeys := by
  induction tail with
  | nil => simp [Run.append, Run.legacyKeys]
  | snoc tail step ih => simp [Run.append, Run.legacyKeys, ih]

/-- A run that starts at PQ derives no legacy key. -/
theorem _root_.EthLib.Consensus.Run.legacyKeys_eq_nil_of_pq_le
    {first last : ForkedBeaconState preset} (run : Run config checks first last)
    (late : .pq ≤ first.fork) : run.legacyKeys = [] := by
  induction run with
  | nil => rfl
  | snoc pre step ih =>
    have middle : ¬ _ < Fork.pq := Nat.not_lt_of_le
      (Nat.le_trans late (fork_le_of_chainSteps pre.chainSteps))
    cases step <;> simp [Run.legacyKeys, Step.legacyKeys, ih, middle]

/-- A run that does not cross into PQ derives no legacy key. -/
theorem _root_.EthLib.Consensus.Run.legacyKeys_eq_nil_of_uncrossed
    {first last : ForkedBeaconState preset} (run : Run config checks first last)
    (within : PqUncrossed first.fork last.fork) : run.legacyKeys = [] :=
  within.elim run.legacyKeys_eq_nil run.legacyKeys_eq_nil_of_pq_le

/-- A run that ends before PQ has no collision among its legacy keys. -/
theorem _root_.EthLib.Consensus.Run.not_legacyKeyCollision_of_lt_pq
    {first last : ForkedBeaconState preset} (run : Run config checks first last)
    (early : last.fork < .pq) : ¬ LegacyKeyCollision run.legacyKeys := by
  rw [run.legacyKeys_eq_nil early]
  rintro ⟨_, member, -⟩
  cases member

/-- A run has no collision among its legacy keys if it has none whenever it ends at PQ or later. -/
theorem _root_.EthLib.Consensus.Run.not_legacyKeyCollision_of_pq_le
    {first last : ForkedBeaconState preset} (run : Run config checks first last)
    (keys : .pq ≤ last.fork → ¬ LegacyKeyCollision run.legacyKeys) :
    ¬ LegacyKeyCollision run.legacyKeys :=
  (Nat.lt_or_ge _ _).elim run.not_legacyKeyCollision_of_lt_pq keys

/-- A collision among the legacy keys of a prefix is one among those of the whole run. -/
theorem _root_.EthLib.Consensus.Run.not_legacyKeyCollision_prefix
    {g x a : ForkedBeaconState preset} (pre : Run config checks g x) (tail : Run config checks x a)
    (keys : ¬ LegacyKeyCollision (pre.append tail).legacyKeys) :
    ¬ LegacyKeyCollision pre.legacyKeys := fun collision =>
  keys (collision.mono (by rw [Run.legacyKeys_append]; exact List.subset_append_left _ _))

/-- A tail that does not cross into PQ adds no legacy key to the shared prefix. -/
theorem _root_.EthLib.Consensus.Run.not_legacyKeyCollision_append
    {g x a : ForkedBeaconState preset} (shared : Run config checks g x)
    (tail : Run config checks x a) (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    (within : PqUncrossed x.fork a.fork) :
    ¬ LegacyKeyCollision (shared.append tail).legacyKeys := by
  rw [Run.legacyKeys_append, tail.legacyKeys_eq_nil_of_uncrossed within, List.append_nil]
  exact keys

/-- The keys of the registry at the end of a run from genesis are distinct.

It assumes that no two different keys of the run derive one legacy key at the upgrade to PQ.

Such a pair would be a collision of SHAKE256 at 36 bytes. -/
theorem _root_.EthLib.Consensus.Run.pubkeysDistinct_of_keys {g a : ForkedBeaconState preset}
    (run : Run config checks g a) (genesis : Genesis config checks g)
    (keys : ¬ LegacyKeyCollision run.legacyKeys) : PubkeysDistinct a.state :=
  (run.pubkeysDistinct_or_legacyKeyCollision genesis).resolve_right keys

end EthLib.Consensus.DirectSafety
