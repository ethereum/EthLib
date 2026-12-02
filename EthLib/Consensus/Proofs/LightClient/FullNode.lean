module

public import EthLib.Consensus.LightClient.FullNode
public import EthLib.Consensus.LightClient.Upgrade
public import EthLib.Consensus.Proofs.LightClient.Sync
public import EthLib.Serialization.Proofs.Ssz.Typed.Gindex
import Std.Data.TreeMap.Lemmas

/-!
# Proofs: the light client data of a full node, and its upgrades

A light client accepts each branch that a full node builds, also after an upgrade.

The module also states the slots of a bootstrap and of an update, and the participants of an update.

It also shows that no counted update of a period ranks above the one that a full node serves.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

/-- Nodes that are the bytes of 32-byte vectors convert back to those vectors. -/
theorem mapM_toChunk_map_toArray :
    ∀ chunks : List Bytes32, (chunks.map fun node => ⟨node.toArray⟩).mapM toChunk = .ok chunks
  | [] => rfl
  | chunk :: rest => by
    have read : toChunk ⟨chunk.toArray⟩ = .ok chunk := toChunk_ok_iff.mpr rfl
    simp [List.mapM_cons, read, mapM_toChunk_map_toArray rest, bind, Except.bind, pure,
      Except.pure]

/-- A branch that a full node builds for a node of a value proves that node.

The node is read at a generalized index of at least two, and the root is the root of the value.

The check of a normalized branch accepts the branch at that index and against that root. -/
theorem computeMerkleProof_isValidNormalizedMerkleBranch {α : Type} [SszType α]
    [LawfulSszType α] (value : α) {gindex : Nat} (named : 2 ≤ gindex) {leaf : Bytes32}
    (read : nodeRoot (SszType.desc α) (SszType.toValue value) gindex = .ok ⟨leaf.toArray⟩) :
    ∃ root branch, SszType.hashTreeRoot value = .ok root ∧
      computeMerkleProof value gindex = .ok branch ∧
      isValidNormalizedMerkleBranch leaf branch gindex root = .ok true := by
  obtain ⟨root, branch, rooted, built, valid⟩ :=
    SszType.buildProof_isValidMerkleBranch value named read
  refine ⟨root, branch, rooted, ?_, ?_⟩
  · simp only [computeMerkleProof, built, bind, Except.bind]
    exact mapM_toChunk_map_toArray branch
  · exact isValidNormalizedMerkleBranch_of_isValidMerkleBranch named valid

/-- Zero nodes in front of a branch leave the check of a normalized branch unchanged.

An upgrade puts such nodes in front of a branch.

The check of a normalized branch reads those nodes as the zero front, so it gives the same verdict.

This holds when the branch already reaches the depth of the index that the check reads. -/
theorem isValidNormalizedMerkleBranch_normalize {leaf root : Bytes32} {branch : List Bytes32}
    {gindex target : Nat} (deep : Nat.log2 gindex ≤ branch.length) :
    isValidNormalizedMerkleBranch leaf (normalizeMerkleBranch branch target) gindex root =
      isValidNormalizedMerkleBranch leaf branch gindex root := by
  unfold isValidNormalizedMerkleBranch normalizeMerkleBranch
  by_cases zero : gindex < 1
  · simp [gindexDepth, zero, bind, Except.bind]
  · simp only [gindexDepth, zero, ↓reduceIte, bind, Except.bind]
    cases getSubtreeIndex gindex with
    | error => rfl
    | ok index =>
      -- The added zeros join the front, and the rest of the branch stays the same.
      have zeroed : ∀ node ∈ List.replicate (Nat.log2 target - branch.length) ZERO_HASH,
          node = ZERO_HASH := fun _ member => List.eq_of_mem_replicate member
      generalize List.replicate (Nat.log2 target - branch.length) ZERO_HASH = zeros at zeroed
      have extra : (zeros ++ branch).length - Nat.log2 gindex =
          zeros.length + (branch.length - Nat.log2 gindex) := by
        simp only [List.length_append]
        omega
      rw [extra, List.take_length_add_append, List.drop_length_add_append, List.all_append]
      have front : (zeros.all fun node => node == Vector.replicate 32 0) = true :=
        List.all_eq_true.mpr fun node member => by simp [zeroed node member, ZERO_HASH]
      rw [front, Bool.true_and]

variable {preset : Preset} {fork : Fork}

/-- A bootstrap exists only for a state at the slot of its latest block header. -/
theorem createLightClientBootstrap_stateAtBlock {config : Config} {state : BeaconState preset fork}
    {block : SignedBeaconBlock preset fork} {bootstrap : LightClientBootstrap preset fork}
    (created : createLightClientBootstrap config state block = .ok bootstrap) :
    state.slot = state.latestBlockHeader.slot := by
  unfold createLightClientBootstrap at created
  simp only [bind_ok_iff] at created
  obtain ⟨_, -, _, -, _, atBlock, -⟩ := created
  exact Base.ensure_ok_iff.mp atBlock

/-- An update has the slot of its block as its signature slot.

Its aggregate has at least the minimum number of participants of the sync committee. -/
theorem createLightClientUpdate_signature {config : Config} {signatureFork finalizedFork : Fork}
    {state : BeaconState preset signatureFork} {block : SignedBeaconBlock preset signatureFork}
    {attestedState : BeaconState preset fork} {attestedBlock : SignedBeaconBlock preset fork}
    {finalizedBlock : Option (SignedBeaconBlock preset finalizedFork)}
    {finalizedEarlier : finalizedFork ≤ fork} {update : LightClientUpdate preset fork}
    (created : createLightClientUpdate config state block attestedState attestedBlock
      finalizedBlock finalizedEarlier = .ok update) :
    update.signatureSlot = block.message.slot ∧
      preset.MIN_SYNC_COMMITTEE_PARTICIPANTS.toNat ≤ update.syncAggregate.participants := by
  unfold createLightClientUpdate at created
  simp only [bind_ok_iff] at created
  obtain ⟨_, -, ⟨signatureAltair⟩, -, _, -, _, few, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -,
    _, -, _, -, _, -, tail⟩ := created
  have enough := Base.ensure_ok_iff.mp few
  -- Every path to a result ends in an update with the slot of the block and the aggregate of it.
  suffices h : update.signatureSlot = block.message.slot ∧
      update.syncAggregate = block.message.body.syncAggregate signatureAltair by
    exact ⟨h.1, h.2 ▸ enough⟩
  split at tail
  all_goals simp only [bind, Except.bind, pure, Except.pure] at tail
  -- A failing step cannot return an update, and each succeeding step leaves the next one.
  all_goals repeat' (first
    | contradiction
    | split at tail
    | simp only [bind, Except.bind, pure, Except.pure] at tail)
  all_goals (simp only [Except.ok.injEq] at tail; subst tail; exact ⟨rfl, rfl⟩)

/-! ### The best update of each period -/

section BestUpdates

variable {preset : Preset} {fork : Fork}

/-- The best updates are some of the updates read, each in its period, ranked first among them.

Each considered update read has a best update in its period. -/
private def BestOf (best : Std.TreeMap UInt64 (LightClientUpdate preset fork))
    (seen : List (LightClientUpdate preset fork)) : Prop :=
  (∀ period update, best[period]? = some update →
    update ∈ seen ∧ update.isConsidered = true ∧
      computeSyncCommitteePeriodAtSlot preset update.attestedHeader.beacon.slot = period ∧
      ∀ other ∈ seen, other.isConsidered = true →
        computeSyncCommitteePeriodAtSlot preset other.attestedHeader.beacon.slot = period →
          isBetterUpdate other update = false) ∧
  ∀ other ∈ seen, other.isConsidered = true →
    (best[computeSyncCommitteePeriodAtSlot preset other.attestedHeader.beacon.slot]?).isSome

/-- No update is read yet, and no period has a best update. -/
private theorem bestOf_empty : BestOf (preset := preset) (fork := fork) ∅ [] := by
  simp [BestOf]

/-- Reading one more update keeps the best updates the best of what was read. -/
private theorem bestOf_record {best : Std.TreeMap UInt64 (LightClientUpdate preset fork)}
    {seen : List (LightClientUpdate preset fork)} (inv : BestOf best seen)
    (update : LightClientUpdate preset fork) :
    BestOf (recordBestUpdate best update) (seen ++ [update]) := by
  obtain ⟨chosen, complete⟩ := inv
  unfold recordBestUpdate
  by_cases considered : update.isConsidered = true
  · simp only [considered, ↓reduceIte]
    by_cases ranks : (best[computeSyncCommitteePeriodAtSlot preset
        update.attestedHeader.beacon.slot]?).all (isBetterUpdate update ·) = true
    · -- The update becomes the best of its period.
      simp only [ranks, ↓reduceIte]
      refine ⟨fun period best' found => ?_, fun other mem otherConsidered => ?_⟩
      · rw [Std.TreeMap.getElem?_insert] at found
        split at found
        · rename_i same
          have same := Std.LawfulEqOrd.compare_eq_iff_eq.mp same
          cases found
          refine ⟨by simp, considered, same, fun other mem otherConsidered otherPeriod => ?_⟩
          rcases List.mem_append.mp mem with mem | mem
          · -- An earlier update ranks below the old best, which ranks below the update.
            obtain ⟨old, oldFound⟩ := Option.isSome_iff_exists.mp
              (complete other mem otherConsidered)
            rw [otherPeriod, ← same] at oldFound
            have above : isBetterUpdate update old = true := by
              simpa [oldFound] using ranks
            have below := (chosen _ old oldFound).2.2.2 other mem otherConsidered
              (otherPeriod.trans same.symm)
            apply Bool.eq_false_iff.mpr
            intro better
            simp [isBetterUpdate_trans better above] at below
          · simp only [List.mem_singleton] at mem
            subst mem
            exact isBetterUpdate_self _
        · rename_i different
          obtain ⟨mem, chosenConsidered, period_eq, ranked⟩ := chosen period best' found
          refine ⟨List.mem_append_left _ mem, chosenConsidered, period_eq,
            fun other mem otherConsidered otherPeriod => ?_⟩
          rcases List.mem_append.mp mem with mem | mem
          · exact ranked other mem otherConsidered otherPeriod
          · simp only [List.mem_singleton] at mem
            subst mem
            exact absurd (Std.LawfulEqOrd.compare_eq_iff_eq.mpr otherPeriod) different
      · rw [Std.TreeMap.getElem?_insert]
        split
        · simp
        · rcases List.mem_append.mp mem with mem | mem
          · exact complete other mem otherConsidered
          · simp only [List.mem_singleton] at mem
            subst mem
            exact absurd Std.ReflOrd.compare_self ‹_›
    · -- The old best of the period stays.
      simp only [ranks, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨old, oldFound⟩ : ∃ old, best[computeSyncCommitteePeriodAtSlot preset
          update.attestedHeader.beacon.slot]? = some old := by
        cases h : best[computeSyncCommitteePeriodAtSlot preset
          update.attestedHeader.beacon.slot]? with
        | none => simp [h] at ranks
        | some old => exact ⟨old, rfl⟩
      have below : isBetterUpdate update old = false := by
        simpa [oldFound] using ranks
      refine ⟨fun period best' found => ?_, fun other mem otherConsidered => ?_⟩
      · obtain ⟨mem, chosenConsidered, period_eq, ranked⟩ := chosen period best' found
        refine ⟨List.mem_append_left _ mem, chosenConsidered, period_eq,
          fun other mem otherConsidered otherPeriod => ?_⟩
        rcases List.mem_append.mp mem with mem | mem
        · exact ranked other mem otherConsidered otherPeriod
        · simp only [List.mem_singleton] at mem
          subst mem
          rw [otherPeriod, found] at oldFound
          cases oldFound
          exact below
      · rcases List.mem_append.mp mem with mem | mem
        · exact complete other mem otherConsidered
        · simp only [List.mem_singleton] at mem
          subst mem
          simp [oldFound]
  · -- An update that is not considered changes nothing.
    simp only [considered, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun period best' found => ?_, fun other mem otherConsidered => ?_⟩
    · obtain ⟨mem, chosenConsidered, period_eq, ranked⟩ := chosen period best' found
      refine ⟨List.mem_append_left _ mem, chosenConsidered, period_eq,
        fun other mem otherConsidered otherPeriod => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact ranked other mem otherConsidered otherPeriod
      · simp only [List.mem_singleton] at mem
        subst mem
        exact absurd otherConsidered considered
    · rcases List.mem_append.mp mem with mem | mem
      · exact complete other mem otherConsidered
      · simp only [List.mem_singleton] at mem
        subst mem
        exact absurd otherConsidered considered

/-- Reading the candidates in order keeps the best updates the best of what was read. -/
private theorem bestOf_foldl (candidates : List (LightClientUpdate preset fork)) :
    ∀ (best : Std.TreeMap UInt64 (LightClientUpdate preset fork)) seen, BestOf best seen →
      BestOf (candidates.foldl recordBestUpdate best) (seen ++ candidates) := by
  induction candidates with
  | nil => simp
  | cons update rest ih =>
    intro best seen inv
    simpa using ih _ _ (bestOf_record inv update)

/-- The best updates are the best of all the candidates. -/
private theorem bestOf_bestUpdatesByPeriod (candidates : List (LightClientUpdate preset fork)) :
    BestOf (bestUpdatesByPeriod candidates) candidates := by
  simpa [bestUpdatesByPeriod] using bestOf_foldl candidates ∅ [] bestOf_empty

/-- The best update of a period is one of the candidates. -/
theorem bestUpdatesByPeriod_mem {candidates : List (LightClientUpdate preset fork)}
    {period : UInt64} {update : LightClientUpdate preset fork}
    (found : (bestUpdatesByPeriod candidates)[period]? = some update) : update ∈ candidates :=
  ((bestOf_bestUpdatesByPeriod candidates).1 period update found).1

/-- The best update of a period has its attested and its signature slots in that period. -/
theorem bestUpdatesByPeriod_period {candidates : List (LightClientUpdate preset fork)}
    {period : UInt64} {update : LightClientUpdate preset fork}
    (found : (bestUpdatesByPeriod candidates)[period]? = some update) :
    computeSyncCommitteePeriodAtSlot preset update.attestedHeader.beacon.slot = period ∧
      computeSyncCommitteePeriodAtSlot preset update.signatureSlot = period := by
  obtain ⟨-, considered, attested, -⟩ := (bestOf_bestUpdatesByPeriod candidates).1 period update
    found
  refine ⟨attested, ?_⟩
  -- A considered update has its two slots in one period.
  rw [← attested]
  exact (beq_iff_eq.mp considered).symm

/-- No considered candidate of a period ranks above the best update of that period. -/
theorem bestUpdatesByPeriod_not_better {candidates : List (LightClientUpdate preset fork)}
    {period : UInt64} {update : LightClientUpdate preset fork}
    (found : (bestUpdatesByPeriod candidates)[period]? = some update)
    {other : LightClientUpdate preset fork} (mem : other ∈ candidates)
    (considered : other.isConsidered = true)
    (otherPeriod : computeSyncCommitteePeriodAtSlot preset other.attestedHeader.beacon.slot =
      period) :
    isBetterUpdate other update = false :=
  ((bestOf_bestUpdatesByPeriod candidates).1 period update found).2.2.2 other mem considered
    otherPeriod

/-- Each period of a considered candidate has a best update.

So the theorems on the best update of a period are not vacuous. -/
theorem bestUpdatesByPeriod_isSome {candidates : List (LightClientUpdate preset fork)}
    {other : LightClientUpdate preset fork} (mem : other ∈ candidates)
    (considered : other.isConsidered = true) :
    ((bestUpdatesByPeriod candidates)[
      computeSyncCommitteePeriodAtSlot preset other.attestedHeader.beacon.slot]?).isSome :=
  (bestOf_bestUpdatesByPeriod candidates).2 other mem considered

end BestUpdates

end EthLib.Consensus
