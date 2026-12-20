module

public import EthLib.Consensus.BeaconApi.LightClient
public import EthLib.Consensus.Proofs.LightClient.Upgrade
import Std.Data.TreeMap.Lemmas

/-!
# Proofs: the best update of each sync committee period

An upgrade keeps the rank of an update, so updates of two forks rank as their fields say.

When the selection succeeds, each period holds a counted candidate of highest rank.

Of those that tie, it holds the one that comes first in the input.

So it keeps its own fork, and passes the fork check of the network when every candidate does.

When the logs bloom of the preset is not empty, the best updates exist for any candidates.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset}

/-! ## An upgrade keeps the rank -/

/-- A branch with zero nodes in front is all zero exactly when the branch is. -/
theorem normalizeMerkleBranchVector_eq_replicate_iff {depth gindex : Nat}
    {branch : Vector Bytes32 depth}
    (deeper : depth ≤ Nat.log2 gindex) :
    normalizeMerkleBranchVector branch gindex deeper = Vector.replicate _ ZERO_HASH ↔
      branch = Vector.replicate _ ZERO_HASH := by
  rw [← Vector.toList_inj, ← Vector.toList_inj]
  simp only [normalizeMerkleBranchVector, normalizeMerkleBranch, Vector.toList_mk,
    Vector.toList_replicate, List.append_eq_replicate_iff, List.length_replicate,
    Vector.length_toList]
  constructor
  · intro ⟨_, _, rest⟩
    exact rest
  · intro rest
    exact ⟨by omega, by simp, rest⟩

/-- The test that a branch is all zero gives the same answer with zero nodes in front. -/
theorem normalizeMerkleBranchVector_beq_replicate {depth gindex : Nat}
    {branch : Vector Bytes32 depth}
    (deeper : depth ≤ Nat.log2 gindex) :
    (normalizeMerkleBranchVector branch gindex deeper == Vector.replicate _ ZERO_HASH) =
      (branch == Vector.replicate _ ZERO_HASH) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact normalizeMerkleBranchVector_eq_replicate_iff deeper

/-- An upgraded update keeps its rank. -/
theorem LightClientUpdate.updateRank_upgrade {config : Config} {pre post : Fork}
    {later : pre ≤ post} {update : LightClientUpdate preset pre}
    {upgraded : LightClientUpdate preset post}
    (computed : update.upgrade config post later = .ok upgraded) :
    updateRank upgraded = updateRank update := by
  unfold LightClientUpdate.upgrade at computed
  obtain ⟨attested, attestedOk, rest⟩ := Base.bind_ok_iff.mp computed
  obtain ⟨finalized, finalizedOk, rest⟩ := Base.bind_ok_iff.mp rest
  cases rest
  have attestedBeacon := LightClientHeader.upgrade_beacon attestedOk
  have finalizedBeacon := LightClientHeader.upgrade_beacon finalizedOk
  simp only [updateRank, LightClientUpdate.isSyncCommitteeUpdate,
    LightClientUpdate.isFinalityUpdate, attestedBeacon, finalizedBeacon, bne,
    normalizeMerkleBranchVector_beq_replicate]

/-- The ranking of two updates of any forks is the order of their ranks. -/
theorem isBetterAnyUpdate_eq {config : Config} {newUpdate oldUpdate : AnyLightClientUpdate preset}
    {better : Bool} (ranked : isBetterAnyUpdate config newUpdate oldUpdate = .ok better) :
    better = decide (updateRank oldUpdate.2 < updateRank newUpdate.2) := by
  unfold isBetterAnyUpdate at ranked
  split at ranked
  · obtain ⟨upgraded, upgradedOk, rest⟩ := Base.bind_ok_iff.mp ranked
    cases rest
    rw [Bool.eq_iff_iff, isBetterUpdate_eq_rank_lt, LightClientUpdate.updateRank_upgrade upgradedOk,
      decide_eq_true_iff]
  · obtain ⟨upgraded, upgradedOk, rest⟩ := Base.bind_ok_iff.mp ranked
    cases rest
    rw [Bool.eq_iff_iff, isBetterUpdate_eq_rank_lt, LightClientUpdate.updateRank_upgrade upgradedOk,
      decide_eq_true_iff]

/-! ## The upgrades that cannot fail -/

/-- A header upgrade that stays on one side of Gloas succeeds. -/
theorem LightClientHeader.upgrade_ok_of_side {config : Config} {pre post : Fork}
    (later : pre ≤ post) (side : Fork.glamsterdam ≤ pre ∨ post < .glamsterdam)
    (header : LightClientHeader preset pre) :
    ∃ upgraded, header.upgrade config post later = .ok upgraded := by
  unfold LightClientHeader.upgrade
  split
  · exact ⟨_, rfl⟩
  · rename_i early
    have postEarly : ¬ Fork.glamsterdam ≤ post := by
      rcases side with gloas | before
      · exact absurd gloas early
      · exact Nat.not_le_of_lt before
    simp only [postEarly, ↓reduceDIte]
    exact ⟨_, rfl⟩

/-- An update upgrade succeeds when the upgrade of each of its headers does. -/
theorem LightClientUpdate.upgrade_ok_of_headers {config : Config} {pre post : Fork}
    {later : pre ≤ post}
    (headers : ∀ header : LightClientHeader preset pre,
      ∃ upgraded, header.upgrade config post later = .ok upgraded)
    (update : LightClientUpdate preset pre) :
    ∃ upgraded, update.upgrade config post later = .ok upgraded := by
  obtain ⟨attested, attestedOk⟩ := headers update.attestedHeader
  obtain ⟨finalized, finalizedOk⟩ := headers update.finalizedHeader
  unfold LightClientUpdate.upgrade
  rw [attestedOk, finalizedOk]
  exact ⟨_, rfl⟩

/-- An update upgrade that stays on one side of Gloas succeeds. -/
theorem LightClientUpdate.upgrade_ok_of_side {config : Config} {pre post : Fork}
    (later : pre ≤ post) (side : Fork.glamsterdam ≤ pre ∨ post < .glamsterdam)
    (update : LightClientUpdate preset pre) :
    ∃ upgraded, update.upgrade config post later = .ok upgraded :=
  LightClientUpdate.upgrade_ok_of_headers (LightClientHeader.upgrade_ok_of_side later side) update

/-- A header upgrade to a later fork succeeds when the logs bloom of the preset is not empty. -/
theorem LightClientHeader.upgrade_ok [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    {config : Config} {pre post : Fork} (later : pre ≤ post)
    (header : LightClientHeader preset pre) :
    ∃ upgraded, header.upgrade config post later = .ok upgraded := by
  by_cases side : Fork.glamsterdam ≤ pre ∨ post < .glamsterdam
  · exact LightClientHeader.upgrade_ok_of_side later side header
  -- Across Gloas the header goes to Electra first, then to Gloas.
  obtain ⟨early, postGloas⟩ : ¬ Fork.glamsterdam ≤ pre ∧ Fork.glamsterdam ≤ post := by
    simp only [not_or] at side
    exact ⟨side.1, Nat.le_of_not_lt side.2⟩
  unfold LightClientHeader.upgrade
  simp only [early, postGloas, ↓reduceDIte]
  exact LightClientHeader.toGloas_ok postGloas _

/-- An update upgrade to a later fork succeeds when the logs bloom of the preset is not empty. -/
theorem LightClientUpdate.upgrade_ok [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    {config : Config} {pre post : Fork} (later : pre ≤ post)
    (update : LightClientUpdate preset pre) :
    ∃ upgraded, update.upgrade config post later = .ok upgraded :=
  LightClientUpdate.upgrade_ok_of_headers (LightClientHeader.upgrade_ok later) update

/-- Two updates compare when the upgrade of the update of the earlier fork succeeds. -/
theorem isBetterAnyUpdate_ok_of_upgrade {config : Config}
    {newUpdate oldUpdate : AnyLightClientUpdate preset}
    (newer : ∀ later : newUpdate.1 ≤ oldUpdate.1,
      ∃ upgraded, newUpdate.2.upgrade config oldUpdate.1 later = .ok upgraded)
    (older : ∀ later : oldUpdate.1 ≤ newUpdate.1,
      ∃ upgraded, oldUpdate.2.upgrade config newUpdate.1 later = .ok upgraded) :
    ∃ better, isBetterAnyUpdate config newUpdate oldUpdate = .ok better := by
  unfold isBetterAnyUpdate
  split
  · rename_i later
    obtain ⟨upgraded, upgradedOk⟩ := newer later
    rw [upgradedOk]
    exact ⟨_, rfl⟩
  · rename_i later
    obtain ⟨upgraded, upgradedOk⟩ := older (Nat.le_of_lt (Nat.lt_of_not_le later))
    rw [upgradedOk]
    exact ⟨_, rfl⟩

/-- Two updates on one side of Gloas always compare. -/
theorem isBetterAnyUpdate_ok_of_side {config : Config}
    {newUpdate oldUpdate : AnyLightClientUpdate preset}
    (side : (Fork.glamsterdam ≤ newUpdate.1 ∧ Fork.glamsterdam ≤ oldUpdate.1) ∨
      (newUpdate.1 < .glamsterdam ∧ oldUpdate.1 < .glamsterdam)) :
    ∃ better, isBetterAnyUpdate config newUpdate oldUpdate = .ok better :=
  isBetterAnyUpdate_ok_of_upgrade
    (fun later => LightClientUpdate.upgrade_ok_of_side later (side.imp And.left And.right) _)
    (fun later => LightClientUpdate.upgrade_ok_of_side later (side.imp And.right And.left) _)

/-- Any two updates compare when the logs bloom of the preset is not empty. -/
theorem isBetterAnyUpdate_ok [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] {config : Config}
    (newUpdate oldUpdate : AnyLightClientUpdate preset) :
    ∃ better, isBetterAnyUpdate config newUpdate oldUpdate = .ok better :=
  isBetterAnyUpdate_ok_of_upgrade (fun later => LightClientUpdate.upgrade_ok later _)
    (fun later => LightClientUpdate.upgrade_ok later _)

/-- Two updates of one fork compare as that fork ranks them. -/
theorem isBetterAnyUpdate_same {config : Config} {fork : Fork}
    (newUpdate oldUpdate : LightClientUpdate preset fork) :
    isBetterAnyUpdate config ⟨fork, newUpdate⟩ ⟨fork, oldUpdate⟩ =
      .ok (isBetterUpdate newUpdate oldUpdate) := by
  have side : (Fork.glamsterdam ≤ fork ∧ Fork.glamsterdam ≤ fork) ∨
      (fork < .glamsterdam ∧ fork < .glamsterdam) := by
    by_cases gloas : Fork.glamsterdam ≤ fork
    · exact .inl ⟨gloas, gloas⟩
    · exact .inr ⟨Nat.lt_of_not_le gloas, Nat.lt_of_not_le gloas⟩
  obtain ⟨better, ranked⟩ := isBetterAnyUpdate_ok_of_side (config := config)
    (newUpdate := ⟨fork, newUpdate⟩) (oldUpdate := ⟨fork, oldUpdate⟩) side
  rw [ranked, isBetterAnyUpdate_eq ranked]
  congr 1
  exact (Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff, isBetterUpdate_eq_rank_lt])).symm

/-! ## The best update of each period -/

/-- The period of an update: the sync committee period of the slot of its attested header. -/
abbrev AnyLightClientUpdate.period (update : AnyLightClientUpdate preset) : UInt64 :=
  computeSyncCommitteePeriodAtSlot preset update.2.attestedHeader.beacon.slot

/-- The step that records an update among the best updates, case by case. -/
theorem recordBestUpdate_eq (config : Config)
    -- The best update of each period so far.
    (best : Std.TreeMap UInt64 (AnyLightClientUpdate preset))
    -- The update to record.
    (update : AnyLightClientUpdate preset) :
    -- The step gives the map below.
    recordBestUpdate config best update =
      -- An update counts only if its attested and signature slots share a period.
      if update.2.isConsidered then
        -- A counted update goes to the period of its attested slot.
        match best[update.period]? with
        -- It fills that period if it is empty.
        | none => .ok (best.insert update.period update)
        | some old =>
          match isBetterAnyUpdate config update old with
          -- A failed comparison returns its error.
          | .error e => .error e
          | .ok _ =>
            -- After a successful comparison, it replaces an update there of strictly lower rank.
            if updateRank old.2 < updateRank update.2 then .ok (best.insert update.period update)
            -- Every other case leaves the map as it is.
            else .ok best
      else .ok best := by
  simp only [recordBestUpdate]
  split
  · cases best[update.period]? with
    | none => rfl
    | some old =>
      dsimp only
      -- A successful comparison orders the original ranks even if one update was upgraded.
      cases ranked : isBetterAnyUpdate config update old with
      | error => rfl
      | ok better =>
        rw [isBetterAnyUpdate_eq ranked]
        simp [bind, Except.bind, pure, Except.pure]
  · rfl

/-- A successful step leaves every other period unchanged. -/
theorem getElem?_recordBestUpdate_of_ne {config : Config}
    {best next : Std.TreeMap UInt64 (AnyLightClientUpdate preset)}
    {update : AnyLightClientUpdate preset} {period : UInt64}
    (recorded : recordBestUpdate config best update = .ok next)
    (different : update.period ≠ period) :
    next[period]? = best[period]? := by
  rw [recordBestUpdate_eq] at recorded
  -- Each successful branch keeps the map or inserts at the attested period.
  repeat' split at recorded
  all_goals cases recorded
  all_goals simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq,
    different, ↓reduceIte]

/-- The first counted candidate of highest rank in a period, with its position in the input. -/
private def FirstBest (period : UInt64) (update : AnyLightClientUpdate preset)
    (seen : List (AnyLightClientUpdate preset)) : Prop :=
  update.2.isConsidered = true ∧ update.period = period ∧
    ∃ before after, seen = before ++ [update] ++ after ∧
      (∀ other ∈ before, other.2.isConsidered = true → other.period = period →
        updateRank other.2 < updateRank update.2) ∧
      ∀ other ∈ after, other.2.isConsidered = true → other.period = period →
        updateRank other.2 ≤ updateRank update.2

/-- The chosen update ranks at least as high as every counted candidate of the period. -/
private theorem FirstBest.rank_le {period : UInt64} {update other : AnyLightClientUpdate preset}
    {seen : List (AnyLightClientUpdate preset)} (first : FirstBest period update seen)
    (mem : other ∈ seen) (counted : other.2.isConsidered = true) (same : other.period = period) :
    updateRank other.2 ≤ updateRank update.2 := by
  obtain ⟨-, -, before, after, rfl, earlier, later⟩ := first
  simp only [List.mem_append, List.mem_singleton] at mem
  rcases mem with (mem | rfl) | mem
  · exact List.le_of_lt (earlier other mem counted same)
  · exact List.le_refl _
  · exact later other mem counted same

/-- A new candidate that does not rank above the chosen update joins the candidates after it. -/
private theorem FirstBest.append {period : UInt64} {update last : AnyLightClientUpdate preset}
    {seen : List (AnyLightClientUpdate preset)} (first : FirstBest period update seen)
    (keep : last.2.isConsidered = true → last.period = period →
      updateRank last.2 ≤ updateRank update.2) :
    FirstBest period update (seen ++ [last]) := by
  obtain ⟨counted, same, before, after, rfl, earlier, later⟩ := first
  refine ⟨counted, same, before, after ++ [last], List.append_assoc .., earlier, ?_⟩
  intro other mem
  simp only [List.mem_append, List.mem_singleton] at mem
  rcases mem with mem | rfl
  · exact later other mem
  · exact keep

/-- Each period keeps the first counted update of highest rank among the updates read.

Each counted update read has a best update in its period. -/
private def BestOf (best : Std.TreeMap UInt64 (AnyLightClientUpdate preset))
    (seen : List (AnyLightClientUpdate preset)) : Prop :=
  (∀ period update, best[period]? = some update → FirstBest period update seen) ∧
  ∀ other ∈ seen, other.2.isConsidered = true → (best[other.period]?).isSome

/-- No update is read yet, and no period has a best update. -/
private theorem bestOf_empty : BestOf (preset := preset) ∅ [] := by
  simp [BestOf]

/-- Reading one more update keeps the best updates the best of what was read. -/
private theorem bestOf_record {config : Config}
    {best next : Std.TreeMap UInt64 (AnyLightClientUpdate preset)}
    {seen : List (AnyLightClientUpdate preset)} (inv : BestOf best seen)
    {update : AnyLightClientUpdate preset}
    (recorded : recordBestUpdate config best update = .ok next) :
    BestOf next (seen ++ [update]) := by
  obtain ⟨chosen, complete⟩ := inv
  -- The map stays the same if the update does not count, ranks lower or ties.
  have keep (stays : update.2.isConsidered = true →
      ∃ old, best[update.period]? = some old ∧ ¬ updateRank old.2 < updateRank update.2) :
      BestOf best (seen ++ [update]) := by
    refine ⟨fun period best' found => ?_, fun other mem otherConsidered => ?_⟩
    · apply (chosen period best' found).append
      intro counted same
      obtain ⟨old, oldFound, notAbove⟩ := stays counted
      rw [same, found] at oldFound
      cases oldFound
      exact List.not_lt.mp notAbove
    · rcases List.mem_append.mp mem with mem | mem
      · exact complete other mem otherConsidered
      · simp only [List.mem_singleton] at mem
        subst mem
        obtain ⟨old, oldFound, -⟩ := stays otherConsidered
        simp [oldFound]
  -- A counted update that ranks above the best of its period, if any, becomes that best.
  have replace (considered : update.2.isConsidered = true)
      (above : ∀ old, best[update.period]? = some old → updateRank old.2 < updateRank update.2) :
      BestOf (best.insert update.period update) (seen ++ [update]) := by
    refine ⟨fun period best' found => ?_, fun other mem otherConsidered => ?_⟩
    · rw [Std.TreeMap.getElem?_insert] at found
      split at found
      · rename_i same
        have same := Std.LawfulEqOrd.compare_eq_iff_eq.mp same
        cases found
        -- Every earlier counted update of this period ranks at most as high as the old best.
        refine ⟨considered, same, seen, [], by simp, ?_, by simp⟩
        intro other mem otherConsidered otherPeriod
        obtain ⟨old, oldFound⟩ := Option.isSome_iff_exists.mp (complete other mem otherConsidered)
        rw [otherPeriod, ← same] at oldFound
        have below := (chosen _ old oldFound).rank_le mem otherConsidered
          (otherPeriod.trans same.symm)
        exact List.lt_of_le_of_lt below (above old oldFound)
      · rename_i different
        exact (chosen period best' found).append fun _ same =>
          absurd (Std.LawfulEqOrd.compare_eq_iff_eq.mpr same) different
    · rw [Std.TreeMap.getElem?_insert]
      split
      · simp
      · rcases List.mem_append.mp mem with mem | mem
        · exact complete other mem otherConsidered
        · simp only [List.mem_singleton] at mem
          subst mem
          exact absurd Std.ReflOrd.compare_self ‹_›
  rw [recordBestUpdate_eq] at recorded
  split at recorded
  · rename_i considered
    split at recorded
    · rename_i empty
      cases recorded
      exact replace considered fun old found => by simp [empty] at found
    · rename_i old found
      split at recorded
      · contradiction
      · split at recorded
        · rename_i better
          cases recorded
          refine replace considered fun old' found' => ?_
          rw [found] at found'
          cases found'
          exact better
        · rename_i stays
          cases recorded
          exact keep fun _ => ⟨old, found, stays⟩
  · rename_i considered
    cases recorded
    exact keep fun yes => absurd yes considered

/-- Reading the candidates in order keeps the best updates the best of what was read. -/
private theorem bestOf_foldlM {config : Config} (candidates : List (AnyLightClientUpdate preset)) :
    ∀ (best next : Std.TreeMap UInt64 (AnyLightClientUpdate preset)) seen, BestOf best seen →
      candidates.foldlM (recordBestUpdate config) best = .ok next →
        BestOf next (seen ++ candidates) := by
  induction candidates with
  | nil =>
    intro best next seen inv read
    cases read
    simpa using inv
  | cons update rest ih =>
    intro best next seen inv read
    rw [List.foldlM_cons] at read
    obtain ⟨mid, recorded, read⟩ := Base.bind_ok_iff.mp read
    simpa using ih mid next _ (bestOf_record inv recorded) read

/-- The best updates are the best of all the candidates. -/
private theorem bestOf_bestUpdatesByPeriod {config : Config}
    {candidates : List (AnyLightClientUpdate preset)}
    {best : Std.TreeMap UInt64 (AnyLightClientUpdate preset)}
    (ok : bestUpdatesByPeriod config candidates = .ok best) : BestOf best candidates := by
  simpa using bestOf_foldlM candidates ∅ best [] bestOf_empty ok

variable {config : Config} {candidates : List (AnyLightClientUpdate preset)}
  {best : Std.TreeMap UInt64 (AnyLightClientUpdate preset)} {period : UInt64}
  {update : AnyLightClientUpdate preset}

/-- On success, each period keeps the first counted candidate of highest rank, in its own fork. -/
theorem bestUpdatesByPeriod_first
    -- The best updates of the candidates, by period, are `best`.
    (ok : bestUpdatesByPeriod config candidates = .ok best)
    -- The best update of the period `period` is `update`.
    (found : best[period]? = some update) :
    -- The update counts: its attested and signature slots share a period.
    update.2.isConsidered = true ∧
      -- Its period is `period`.
      update.period = period ∧
      -- It is a candidate, after those in `before` and before those in `after`.
      ∃ before after, candidates = before ++ [update] ++ after ∧
        -- Each counted candidate of the period before it ranks strictly lower.
        (∀ other ∈ before, other.2.isConsidered = true → other.period = period →
          updateRank other.2 < updateRank update.2) ∧
        -- Each counted candidate of the period after it ranks at most as high.
        ∀ other ∈ after, other.2.isConsidered = true → other.period = period →
          updateRank other.2 ≤ updateRank update.2 :=
  (bestOf_bestUpdatesByPeriod ok).1 period update found

/-- The best update of a period is one of the candidates, in its own fork. -/
theorem bestUpdatesByPeriod_mem (ok : bestUpdatesByPeriod config candidates = .ok best)
    (found : best[period]? = some update) : update ∈ candidates := by
  obtain ⟨-, -, before, after, rfl, -⟩ := bestUpdatesByPeriod_first ok found
  simp

/-- The best update of a period has its attested and its signature slots in that period. -/
theorem bestUpdatesByPeriod_period (ok : bestUpdatesByPeriod config candidates = .ok best)
    (found : best[period]? = some update) :
    computeSyncCommitteePeriodAtSlot preset update.2.attestedHeader.beacon.slot = period ∧
      computeSyncCommitteePeriodAtSlot preset update.2.signatureSlot = period := by
  obtain ⟨considered, attested, -⟩ := bestUpdatesByPeriod_first ok found
  refine ⟨attested, ?_⟩
  -- A considered update has its two slots in one period.
  rw [← attested]
  exact (beq_iff_eq.mp considered).symm

/-- No considered candidate of a period has a higher rank than the best update of that period.

The rank is the same in every fork, so this holds whether or not the two compare. -/
theorem bestUpdatesByPeriod_not_better (ok : bestUpdatesByPeriod config candidates = .ok best)
    (found : best[period]? = some update) {other : AnyLightClientUpdate preset}
    (mem : other ∈ candidates) (considered : other.2.isConsidered = true)
    (otherPeriod : computeSyncCommitteePeriodAtSlot preset other.2.attestedHeader.beacon.slot =
      period) :
    ¬ updateRank update.2 < updateRank other.2 :=
  List.not_lt.mpr <| ((bestOf_bestUpdatesByPeriod ok).1 period update found).rank_le
    mem considered otherPeriod

/-- A counted candidate ranking at least as high as the best update of its period has its rank. -/
theorem bestUpdatesByPeriod_rank_eq_of_not_lt
    -- The best updates of the candidates, by period, are `best`.
    (ok : bestUpdatesByPeriod config candidates = .ok best)
    -- The best update of the period `period` is `update`.
    (found : best[period]? = some update) {other : AnyLightClientUpdate preset}
    -- The update `other` is a candidate.
    (mem : other ∈ candidates)
    -- It counts: its attested and signature slots share a period.
    (considered : other.2.isConsidered = true)
    -- Its attested slot is in the period `period`.
    (otherPeriod : computeSyncCommitteePeriodAtSlot preset other.2.attestedHeader.beacon.slot =
      period)
    -- The candidate does not rank below the best update.
    (notLower : ¬ updateRank other.2 < updateRank update.2) :
    -- The candidate has the rank of the best update.
    updateRank other.2 = updateRank update.2 :=
  -- Neither ranks above the other, so the two ranks are equal.
  List.le_antisymm
    (List.not_lt.mp (bestUpdatesByPeriod_not_better ok found mem considered otherPeriod))
    (List.not_lt.mp notLower)

/-- A counted candidate ranking no lower than the best update of its period shares its slots. -/
theorem bestUpdatesByPeriod_slots_eq_of_not_lt
    -- The best updates of the candidates, by period, are `best`.
    (ok : bestUpdatesByPeriod config candidates = .ok best)
    -- The best update of the period `period` is `update`.
    (found : best[period]? = some update) {other : AnyLightClientUpdate preset}
    -- The update `other` is a candidate.
    (mem : other ∈ candidates)
    -- It counts: its attested and signature slots share a period.
    (considered : other.2.isConsidered = true)
    -- Its attested slot is in the period `period`.
    (otherPeriod : computeSyncCommitteePeriodAtSlot preset other.2.attestedHeader.beacon.slot =
      period)
    -- The candidate does not rank below the best update.
    (notLower : ¬ updateRank other.2 < updateRank update.2) :
    -- The candidate and the best update have the same attested slot.
    other.2.attestedHeader.beacon.slot = update.2.attestedHeader.beacon.slot ∧
      -- They have the same signature slot.
      other.2.signatureSlot = update.2.signatureSlot :=
  LightClientUpdate.slots_eq_of_updateRank_eq
    (bestUpdatesByPeriod_rank_eq_of_not_lt ok found mem considered otherPeriod notLower)

/-- No considered candidate of a period ranks above the best update of that period. -/
theorem bestUpdatesByPeriod_not_isBetterAnyUpdate
    (ok : bestUpdatesByPeriod config candidates = .ok best)
    (found : best[period]? = some update) {other : AnyLightClientUpdate preset}
    (mem : other ∈ candidates) (considered : other.2.isConsidered = true)
    (otherPeriod : computeSyncCommitteePeriodAtSlot preset other.2.attestedHeader.beacon.slot =
      period) :
    isBetterAnyUpdate config other update ≠ .ok true := by
  intro ranked
  exact bestUpdatesByPeriod_not_better ok found mem considered otherPeriod
    (of_decide_eq_true (isBetterAnyUpdate_eq ranked).symm)

/-- A considered candidate of the fork of the best update of its period does not rank above it. -/
theorem bestUpdatesByPeriod_not_isBetterUpdate {fork : Fork}
    -- Two updates of one fork.
    {chosen other : LightClientUpdate preset fork}
    -- The best updates of the candidates, by period, are `best`.
    (ok : bestUpdatesByPeriod config candidates = .ok best)
    -- The best update of the period `period` is `chosen`, at the fork `fork`.
    (found : best[period]? = some ⟨fork, chosen⟩)
    -- The update `other`, at the same fork, is a candidate.
    (mem : ⟨fork, other⟩ ∈ candidates)
    -- It counts: its attested and signature slots share a period.
    (considered : other.isConsidered = true)
    -- Its attested slot is in the period `period`.
    (otherPeriod : computeSyncCommitteePeriodAtSlot preset other.attestedHeader.beacon.slot =
      period) :
    -- It is not better than `chosen`.
    isBetterUpdate other chosen = false := by
  have below := bestUpdatesByPeriod_not_better ok found mem considered otherPeriod
  rw [Bool.eq_false_iff]
  intro better
  exact below ((isBetterUpdate_eq_rank_lt other chosen).mp better)

/-- Each period of a considered candidate has a best update.

With the existence of the best updates, the theorems on a best update are not vacuous. -/
theorem bestUpdatesByPeriod_isSome (ok : bestUpdatesByPeriod config candidates = .ok best)
    {other : AnyLightClientUpdate preset} (mem : other ∈ candidates)
    (considered : other.2.isConsidered = true) :
    (best[computeSyncCommitteePeriodAtSlot preset other.2.attestedHeader.beacon.slot]?).isSome :=
  (bestOf_bestUpdatesByPeriod ok).2 other mem considered

/-- The best update of a period passes the fork check of the network when every candidate does.

It is a corollary of the membership above: the update kept is a candidate, not its upgrade. -/
theorem bestUpdatesByPeriod_checkUpdateFork
    (ok : bestUpdatesByPeriod config candidates = .ok best) (found : best[period]? = some update)
    (forks : ∀ candidate ∈ candidates, BeaconApi.checkUpdateFork config candidate.2 = .ok ()) :
    BeaconApi.checkUpdateFork config update.2 = .ok () :=
  forks update (bestUpdatesByPeriod_mem ok found)

/-- Reading candidates that compare with each other and with the best updates always succeeds. -/
private theorem foldlM_ok {S : AnyLightClientUpdate preset → Prop}
    (comparable : ∀ a b, S a → S b → ∃ better, isBetterAnyUpdate config a b = .ok better)
    (read : List (AnyLightClientUpdate preset))
    (start : Std.TreeMap UInt64 (AnyLightClientUpdate preset))
    (all : ∀ candidate ∈ read, S candidate) (kept : ∀ (p : UInt64) u, start[p]? = some u → S u) :
    ∃ next, read.foldlM (recordBestUpdate config) start = .ok next := by
  induction read generalizing start with
  | nil => exact ⟨start, rfl⟩
  | cons update rest ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at all
    -- Inserting the update keeps every best update in `S`.
    have inserted : ∀ (p : UInt64) u, (start.insert update.period update)[p]? = some u → S u := by
      intro p u found
      rw [Std.TreeMap.getElem?_insert] at found
      split at found
      · cases found
        exact all.1
      · exact kept p u found
    -- One step succeeds, and leaves its best updates in `S`.
    obtain ⟨mid, recorded, midKept⟩ : ∃ mid, recordBestUpdate config start update = .ok mid ∧
        ∀ (p : UInt64) u, mid[p]? = some u → S u := by
      unfold recordBestUpdate
      by_cases considered : update.2.isConsidered = true
      · simp only [considered, ↓reduceIte]
        split
        · exact ⟨_, rfl, inserted⟩
        · rename_i old found
          obtain ⟨better, ranked⟩ := comparable update old all.1 (kept _ old found)
          rw [ranked]
          cases better
          · exact ⟨start, rfl, kept⟩
          · exact ⟨_, rfl, inserted⟩
      · simp only [considered, Bool.false_eq_true, ↓reduceIte]
        exact ⟨start, rfl, kept⟩
    obtain ⟨next, read⟩ := ih mid all.2 midKept
    exact ⟨next, by rw [List.foldlM_cons, recorded]; exact read⟩

/-- The best updates exist when no two candidates lie on the two sides of Gloas.

So candidates of one fork, or of the forks before Gloas, always give the best updates. -/
theorem bestUpdatesByPeriod_ok_of_side
    (side : (∀ candidate ∈ candidates, Fork.glamsterdam ≤ candidate.1) ∨
      (∀ candidate ∈ candidates, candidate.1 < .glamsterdam)) :
    ∃ best, bestUpdatesByPeriod config candidates = .ok best := by
  rcases side with gloas | before
  · exact foldlM_ok (S := fun u => Fork.glamsterdam ≤ u.1)
      (fun _ _ a b => isBetterAnyUpdate_ok_of_side (.inl ⟨a, b⟩)) candidates ∅ gloas
      (by simp)
  · exact foldlM_ok (S := fun u => u.1 < Fork.glamsterdam)
      (fun _ _ a b => isBetterAnyUpdate_ok_of_side (.inr ⟨a, b⟩)) candidates ∅ before
      (by simp)

/-- The best updates exist for any candidates when the logs bloom of the preset is not empty.

The candidates may lie on both sides of Gloas. -/
theorem bestUpdatesByPeriod_ok [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] :
    ∃ best, bestUpdatesByPeriod config candidates = .ok best :=
  foldlM_ok (S := fun _ => True) (fun a b _ _ => isBetterAnyUpdate_ok a b) candidates ∅
    (fun _ _ => trivial) (fun _ _ _ => trivial)

/-- Whether a candidate counts toward the best update of `period`. -/
private def countsFor (period : UInt64) (u : AnyLightClientUpdate preset) : Prop :=
  u.2.isConsidered = true ∧ u.period = period

/-- Whether `u` is the first highest-ranked counted candidate of `period` in `updates`. -/
private def winsPeriod (period : UInt64) (updates : List (AnyLightClientUpdate preset))
    (u : AnyLightClientUpdate preset) : Prop :=
  countsFor period u ∧ ∃ front suffix, updates = front ++ u :: suffix ∧
    (∀ v ∈ front, countsFor period v → updateRank v.2 < updateRank u.2) ∧
    (∀ v ∈ suffix, countsFor period v → updateRank v.2 ≤ updateRank u.2)

private theorem winsPeriod_of_getElem? {xs : List (AnyLightClientUpdate preset)}
    {m : Std.TreeMap UInt64 (AnyLightClientUpdate preset)} {period : UInt64}
    {u : AnyLightClientUpdate preset}
    (ok : bestUpdatesByPeriod config xs = .ok m) (found : m[period]? = some u) :
    winsPeriod period xs u := by
  obtain ⟨considered, hp, before, after, lists, lower, atMost⟩ :=
    bestUpdatesByPeriod_first ok found
  exact ⟨⟨considered, hp⟩, before, after, by simpa using lists,
    fun v hv hc => lower v hv hc.1 hc.2, fun v hv hc => atMost v hv hc.1 hc.2⟩

private theorem getElem?_eq_none_of_not_countsFor {xs : List (AnyLightClientUpdate preset)}
    {m : Std.TreeMap UInt64 (AnyLightClientUpdate preset)} {period : UInt64}
    (ok : bestUpdatesByPeriod config xs = .ok m)
    (empty : ∀ u ∈ xs, ¬ countsFor period u) : m[period]? = none := by
  cases found : m[period]? with
  | none => rfl
  | some u =>
    exact (empty u (bestUpdatesByPeriod_mem ok found)
      (winsPeriod_of_getElem? ok found).1).elim

private theorem not_countsFor_of_getElem?_eq_none {xs : List (AnyLightClientUpdate preset)}
    {m : Std.TreeMap UInt64 (AnyLightClientUpdate preset)} {period : UInt64}
    (ok : bestUpdatesByPeriod config xs = .ok m) (empty : m[period]? = none) :
    ∀ u ∈ xs, ¬ countsFor period u := by
  intro u hu hc
  have found := bestUpdatesByPeriod_isSome ok hu hc.1
  change m[u.period]?.isSome = true at found
  rw [hc.2, empty] at found
  cases found

private theorem winsPeriod_max {period : UInt64} {xs : List (AnyLightClientUpdate preset)}
    {u : AnyLightClientUpdate preset} (wins : winsPeriod period xs u) :
    ∀ v ∈ xs, countsFor period v → updateRank v.2 ≤ updateRank u.2 := by
  obtain ⟨_, before, after, rfl, earlier, later⟩ := wins
  intro v hv hc
  rcases List.mem_append.mp hv with h | h
  · exact List.le_of_lt (earlier v h hc)
  · rcases List.mem_cons.mp h with rfl | tail
    · exact List.le_refl _
    · exact later v tail hc

private theorem mem_before_of_getElem? {xs before after : List (AnyLightClientUpdate preset)}
    {u v : AnyLightClientUpdate preset} {i : Nat}
    (list : xs = before ++ u :: after) (bound : i < before.length)
    (found : xs[i]? = some v) : v ∈ before := by
  rw [list, List.getElem?_append_left bound] at found
  exact List.mem_of_getElem? found

private theorem winsPeriod_unique {period : UInt64} {xs : List (AnyLightClientUpdate preset)}
    {a b : AnyLightClientUpdate preset}
    (wa : winsPeriod period xs a) (wb : winsPeriod period xs b) : a = b := by
  have aLe := winsPeriod_max wa
  have bLe := winsPeriod_max wb
  obtain ⟨qa, left, tail, hLeft, strictA, _⟩ := wa
  obtain ⟨qb, right, rest, hRight, strictB, _⟩ := wb
  have au : xs[left.length]? = some a := by simp [hLeft]
  have bu : xs[right.length]? = some b := by simp [hRight]
  rcases Nat.lt_trichotomy left.length right.length with h | h | h
  · exact (List.not_lt.mpr (aLe b (by simp [hRight]) qb)
      (strictB a (mem_before_of_getElem? hRight h au) qa)).elim
  · rw [h, bu] at au
    exact (Option.some.inj au).symm
  · exact (List.not_lt.mpr (bLe a (by simp [hLeft]) qa)
      (strictA b (mem_before_of_getElem? hLeft h bu) qb)).elim

private theorem getElem?_of_winsPeriod {xs : List (AnyLightClientUpdate preset)}
    {m : Std.TreeMap UInt64 (AnyLightClientUpdate preset)} {period : UInt64}
    {u : AnyLightClientUpdate preset}
    (ok : bestUpdatesByPeriod config xs = .ok m) (w : winsPeriod period xs u) :
    m[period]? = some u := by
  cases found : m[period]? with
  | none =>
    obtain ⟨hc, before, after, list, _, _⟩ := w
    exact (not_countsFor_of_getElem?_eq_none ok found u (by simp [list]) hc).elim
  | some v => exact congrArg some (winsPeriod_unique (winsPeriod_of_getElem? ok found) w)

private theorem winsPeriod_append_left {period : UInt64}
    {xs ys : List (AnyLightClientUpdate preset)} {u : AnyLightClientUpdate preset}
    (chosen : winsPeriod period xs u)
    (others : ∀ v ∈ ys, countsFor period v → updateRank v.2 ≤ updateRank u.2) :
    winsPeriod period (xs ++ ys) u := by
  obtain ⟨hc, before, after, rfl, earlier, later⟩ := chosen
  refine ⟨hc, before, after ++ ys, by simp, earlier, ?_⟩
  intro v hv q
  rcases List.mem_append.mp hv with h | h
  · exact later _ h q
  · exact others _ h q

private theorem winsPeriod_append_right {period : UInt64}
    {xs ys : List (AnyLightClientUpdate preset)} {u : AnyLightClientUpdate preset}
    (chosen : winsPeriod period ys u)
    (others : ∀ v ∈ xs, countsFor period v → updateRank v.2 < updateRank u.2) :
    winsPeriod period (xs ++ ys) u := by
  obtain ⟨hc, before, after, rfl, earlier, later⟩ := chosen
  refine ⟨hc, xs ++ before, after, by simp, ?_, later⟩
  intro v hv q
  rcases List.mem_append.mp hv with h | h
  · exact others _ h q
  · exact earlier _ h q

/-- Joining two batches of updates picks, in each period, the better of the two batch winners.

On a rank tie, the winner from the earlier batch stays. -/
theorem getElem?_bestUpdatesByPeriod_append
    -- Two batches of candidate updates and their per-period winners.
    {left right : List (AnyLightClientUpdate preset)}
    {a b merged : Std.TreeMap UInt64 (AnyLightClientUpdate preset)}
    -- The first batch gives the winner map `a`.
    (hleft : bestUpdatesByPeriod config left = .ok a)
    -- The second batch gives the winner map `b`.
    (hright : bestUpdatesByPeriod config right = .ok b)
    -- The joined batch gives the winner map `merged`.
    (hmerged : bestUpdatesByPeriod config (left ++ right) = .ok merged)
    -- Any sync committee period.
    (period : UInt64) :
    -- The joined winner is the better of the two batch winners, keeping the earlier on a tie.
    merged[period]? =
      match a[period]?, b[period]? with
      | some x, some y => some (if updateRank x.2 < updateRank y.2 then y else x)
      | some x, none => some x
      | none, some y => some y
      | none, none => none := by
  cases ha : a[period]? with
  | none =>
    cases hb : b[period]? with
    | none =>
      apply getElem?_eq_none_of_not_countsFor hmerged
      intro u hu
      rcases List.mem_append.mp hu with h | h
      · exact not_countsFor_of_getElem?_eq_none hleft ha _ h
      · exact not_countsFor_of_getElem?_eq_none hright hb _ h
    | some y =>
      exact getElem?_of_winsPeriod hmerged (winsPeriod_append_right
        (winsPeriod_of_getElem? hright hb)
        (fun u hu h => (not_countsFor_of_getElem?_eq_none hleft ha u hu h).elim))
  | some x =>
    cases hb : b[period]? with
    | none =>
      exact getElem?_of_winsPeriod hmerged (winsPeriod_append_left
        (winsPeriod_of_getElem? hleft ha)
        (fun u hu h => (not_countsFor_of_getElem?_eq_none hright hb u hu h).elim))
    | some y =>
      have wx := winsPeriod_of_getElem? hleft ha
      have wy := winsPeriod_of_getElem? hright hb
      dsimp only
      by_cases better : updateRank x.2 < updateRank y.2
      · rw [ite_eq_left better]
        exact getElem?_of_winsPeriod hmerged (winsPeriod_append_right wy (fun u hu h =>
          List.lt_of_le_of_lt (winsPeriod_max wx u hu h) better))
      · rw [ite_eq_right better]
        exact getElem?_of_winsPeriod hmerged (winsPeriod_append_left wx (fun u hu h =>
          List.le_trans (winsPeriod_max wy u hu h) (List.not_lt.mp better)))

end EthLib.Consensus
