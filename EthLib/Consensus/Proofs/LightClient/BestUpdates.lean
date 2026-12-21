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

/-- Candidates that do not rank above the chosen update join the candidates after it. -/
private theorem FirstBest.append_of_rank_le {period : UInt64} {update : AnyLightClientUpdate preset}
    {seen more : List (AnyLightClientUpdate preset)} (first : FirstBest period update seen)
    (keep : ∀ other ∈ more, other.2.isConsidered = true → other.period = period →
      updateRank other.2 ≤ updateRank update.2) :
    FirstBest period update (seen ++ more) := by
  obtain ⟨counted, same, before, after, rfl, earlier, later⟩ := first
  refine ⟨counted, same, before, after ++ more, by simp, earlier, ?_⟩
  intro other mem
  rcases List.mem_append.mp mem with mem | mem
  · exact later other mem
  · exact keep other mem

/-- A new candidate that does not rank above the chosen update joins the candidates after it. -/
private theorem FirstBest.append {period : UInt64} {update last : AnyLightClientUpdate preset}
    {seen : List (AnyLightClientUpdate preset)} (first : FirstBest period update seen)
    (keep : last.2.isConsidered = true → last.period = period →
      updateRank last.2 ≤ updateRank update.2) :
    FirstBest period update (seen ++ [last]) :=
  first.append_of_rank_le fun other mem => by
    rw [List.mem_singleton.mp mem]
    exact keep

/-- Candidates that rank below the chosen update join the candidates before it. -/
private theorem FirstBest.prepend_of_rank_lt {period : UInt64}
    {update : AnyLightClientUpdate preset} {front seen : List (AnyLightClientUpdate preset)}
    (first : FirstBest period update seen)
    (below : ∀ other ∈ front, other.2.isConsidered = true → other.period = period →
      updateRank other.2 < updateRank update.2) :
    FirstBest period update (front ++ seen) := by
  obtain ⟨counted, same, before, after, rfl, earlier, later⟩ := first
  refine ⟨counted, same, front ++ before, after, by simp, ?_, later⟩
  intro other mem
  rcases List.mem_append.mp mem with mem | mem
  · exact below other mem
  · exact earlier other mem

/-- A period has at most one first counted candidate of highest rank. -/
private theorem FirstBest.unique {period : UInt64} {one two : AnyLightClientUpdate preset}
    {seen : List (AnyLightClientUpdate preset)} (firstOne : FirstBest period one seen)
    (firstTwo : FirstBest period two seen) : one = two := by
  have oneAbove := fun {other} => firstOne.rank_le (other := other)
  have twoAbove := fun {other} => firstTwo.rank_le (other := other)
  obtain ⟨oneCounted, oneSame, oneBefore, oneAfter, oneList, oneLower, -⟩ := firstOne
  obtain ⟨twoCounted, twoSame, twoBefore, twoAfter, twoList, twoLower, -⟩ := firstTwo
  have oneMem : one ∈ seen := by simp [oneList]
  have twoMem : two ∈ seen := by simp [twoList]
  have oneAt : seen[oneBefore.length]? = some one := by simp [oneList]
  have twoAt : seen[twoBefore.length]? = some two := by simp [twoList]
  -- The one read first would rank strictly below the other, yet at least as high.
  rcases Nat.lt_trichotomy oneBefore.length twoBefore.length with lt | eq | gt
  · rw [twoList, List.append_assoc, List.getElem?_append_left lt] at oneAt
    exact absurd (twoLower one (List.mem_of_getElem? oneAt) oneCounted oneSame)
      (List.not_lt.mpr (oneAbove twoMem twoCounted twoSame))
  · rw [eq, twoAt] at oneAt
    exact (Option.some.inj oneAt).symm
  · rw [oneList, List.append_assoc, List.getElem?_append_left gt] at twoAt
    exact absurd (oneLower two (List.mem_of_getElem? twoAt) twoCounted twoSame)
      (List.not_lt.mpr (twoAbove oneMem oneCounted oneSame))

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

/-- On success, a period has no best update exactly when no counted candidate falls in it. -/
theorem getElem?_bestUpdatesByPeriod_eq_none_iff
    -- The best updates of the candidates, by period, are `best`.
    (ok : bestUpdatesByPeriod config candidates = .ok best) :
    -- The period has no best update exactly when no counted candidate has its period.
    best[period]? = none ↔
      ∀ other ∈ candidates, other.2.isConsidered = true → other.period ≠ period := by
  constructor
  · intro empty other mem considered same
    have filled := bestUpdatesByPeriod_isSome ok mem considered
    change (best[other.period]?).isSome = true at filled
    rw [same, empty] at filled
    cases filled
  · intro none
    cases found : best[period]? with
    | none => rfl
    | some chosen =>
      obtain ⟨considered, same, -⟩ := bestUpdatesByPeriod_first ok found
      exact (none chosen (bestUpdatesByPeriod_mem ok found) considered same).elim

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

/-! ## Joining two batches of candidates -/

/-- On success, a first counted candidate of highest rank in a period is its best update. -/
private theorem getElem?_of_firstBest (ok : bestUpdatesByPeriod config candidates = .ok best)
    (first : FirstBest period update candidates) : best[period]? = some update := by
  have mem : update ∈ candidates := by
    obtain ⟨-, -, before, after, rfl, -⟩ := first
    simp
  have filled := bestUpdatesByPeriod_isSome ok mem first.1
  change (best[update.period]?).isSome = true at filled
  rw [first.2.1] at filled
  obtain ⟨chosen, found⟩ := Option.isSome_iff_exists.mp filled
  rw [found, ((bestOf_bestUpdatesByPeriod ok).1 period chosen found).unique first]

/-- On success, joining two batches keeps, in each period, the better of their best updates.

On a rank tie, the best update of the first batch stays. -/
theorem getElem?_bestUpdatesByPeriod_append
    -- Two batches of candidates, the second read after the first.
    {left right : List (AnyLightClientUpdate preset)}
    {leftBest rightBest merged : Std.TreeMap UInt64 (AnyLightClientUpdate preset)}
    -- The best updates of the first batch alone are `leftBest`; the joined run implies it succeeds.
    (leftOk : bestUpdatesByPeriod config left = .ok leftBest)
    -- The best updates of the second batch alone are `rightBest`.
    (rightOk : bestUpdatesByPeriod config right = .ok rightBest)
    -- The best updates of the joined batch are `merged`.
    (mergedOk : bestUpdatesByPeriod config (left ++ right) = .ok merged)
    -- Any sync committee period.
    (period : UInt64) :
    -- None in either batch gives none; one stays; of two, the second wins on a higher rank only.
    merged[period]? =
      Option.merge (fun leftWinner rightWinner =>
          if updateRank leftWinner.2 < updateRank rightWinner.2 then rightWinner else leftWinner)
        leftBest[period]? rightBest[period]? := by
  have leftNone := (getElem?_bestUpdatesByPeriod_eq_none_iff (period := period) leftOk).mp
  have rightNone := (getElem?_bestUpdatesByPeriod_eq_none_iff (period := period) rightOk).mp
  cases leftFound : leftBest[period]? with
  | none =>
    cases rightFound : rightBest[period]? with
    | none =>
      refine (getElem?_bestUpdatesByPeriod_eq_none_iff mergedOk).mpr fun other mem => ?_
      rcases List.mem_append.mp mem with mem | mem
      · exact leftNone leftFound other mem
      · exact rightNone rightFound other mem
    | some rightWinner =>
      -- No counted candidate of the first batch falls in the period.
      exact getElem?_of_firstBest mergedOk
        (((bestOf_bestUpdatesByPeriod rightOk).1 period _ rightFound).prepend_of_rank_lt
          fun other mem considered same =>
            (leftNone leftFound other mem considered same).elim)
  | some leftWinner =>
    have leftFirst := (bestOf_bestUpdatesByPeriod leftOk).1 period _ leftFound
    cases rightFound : rightBest[period]? with
    | none =>
      -- No counted candidate of the second batch falls in the period.
      exact getElem?_of_firstBest mergedOk (leftFirst.append_of_rank_le
        fun other mem considered same =>
          (rightNone rightFound other mem considered same).elim)
    | some rightWinner =>
      have rightFirst := (bestOf_bestUpdatesByPeriod rightOk).1 period _ rightFound
      simp only [Option.merge]
      by_cases better : updateRank leftWinner.2 < updateRank rightWinner.2
      · -- The second winner ranks above every counted candidate of the first batch.
        rw [ite_eq_left better]
        exact getElem?_of_firstBest mergedOk (rightFirst.prepend_of_rank_lt
          fun other mem considered same =>
            List.lt_of_le_of_lt (leftFirst.rank_le mem considered same) better)
      · -- The first winner ranks at least as high as every counted candidate of the second.
        rw [ite_eq_right better]
        exact getElem?_of_firstBest mergedOk (leftFirst.append_of_rank_le
          fun other mem considered same =>
            List.le_trans (rightFirst.rank_le mem considered same) (List.not_lt.mp better))

/-- Two candidate lists with the same members have a best update for the same periods. -/
theorem bestUpdatesByPeriod_isSome_eq_of_mem_iff {config : Config}
    {one two : List (AnyLightClientUpdate preset)}
    {best₁ best₂ : Std.TreeMap UInt64 (AnyLightClientUpdate preset)}
    -- Both lists contain the same candidate updates.
    (same : ∀ candidate, candidate ∈ one ↔ candidate ∈ two)
    -- Selection succeeds on the first list.
    (ok₁ : bestUpdatesByPeriod config one = .ok best₁)
    -- Selection succeeds on the second list.
    (ok₂ : bestUpdatesByPeriod config two = .ok best₂)
    -- Let `period` be any sync committee period.
    (period : UInt64) :
    -- Both selections produce a best update for `period`, or neither does.
    (best₁[period]?).isSome = (best₂[period]?).isSome := by
  have half : ∀ {a b : List (AnyLightClientUpdate preset)}
      {bestA bestB : Std.TreeMap UInt64 (AnyLightClientUpdate preset)},
      (∀ candidate, candidate ∈ a → candidate ∈ b) →
      bestUpdatesByPeriod config a = .ok bestA → bestUpdatesByPeriod config b = .ok bestB →
      (bestA[period]?).isSome = true → (bestB[period]?).isSome = true := by
    intro a b bestA bestB sub okA okB present
    obtain ⟨kept, found⟩ := Option.isSome_iff_exists.mp present
    obtain ⟨counted, -⟩ := bestUpdatesByPeriod_first okA found
    obtain ⟨atPeriod, -⟩ := bestUpdatesByPeriod_period okA found
    have other := bestUpdatesByPeriod_isSome okB (sub kept (bestUpdatesByPeriod_mem okA found))
      counted
    rwa [atPeriod] at other
  exact Bool.eq_iff_iff.mpr ⟨half (fun c => (same c).mp) ok₁ ok₂,
    half (fun c => (same c).mpr) ok₂ ok₁⟩

/-- Two candidate lists with the same members pick best updates with the same two slots. -/
theorem bestUpdatesByPeriod_slots_eq_of_mem_iff {config : Config}
    {one two : List (AnyLightClientUpdate preset)}
    {best₁ best₂ : Std.TreeMap UInt64 (AnyLightClientUpdate preset)} {period : UInt64}
    {kept₁ kept₂ : AnyLightClientUpdate preset}
    -- Both lists contain the same candidate updates.
    (same : ∀ candidate, candidate ∈ one ↔ candidate ∈ two)
    -- Selection succeeds on the first list.
    (ok₁ : bestUpdatesByPeriod config one = .ok best₁)
    -- Selection succeeds on the second list.
    (ok₂ : bestUpdatesByPeriod config two = .ok best₂)
    -- The first selection keeps `kept₁` for `period`.
    (found₁ : best₁[period]? = some kept₁)
    -- The second selection keeps `kept₂` for `period`.
    (found₂ : best₂[period]? = some kept₂) :
    -- Both best updates have the same attested slot.
    kept₁.2.attestedHeader.beacon.slot = kept₂.2.attestedHeader.beacon.slot ∧
      -- Both best updates have the same signature slot.
      kept₁.2.signatureSlot = kept₂.2.signatureSlot := by
  obtain ⟨counted₁, -⟩ := bestUpdatesByPeriod_first ok₁ found₁
  obtain ⟨counted₂, -⟩ := bestUpdatesByPeriod_first ok₂ found₂
  obtain ⟨period₁, -⟩ := bestUpdatesByPeriod_period ok₁ found₁
  obtain ⟨period₂, -⟩ := bestUpdatesByPeriod_period ok₂ found₂
  have notLower := bestUpdatesByPeriod_not_better ok₁ found₁
    ((same kept₂).mpr (bestUpdatesByPeriod_mem ok₂ found₂)) counted₂ period₂
  exact bestUpdatesByPeriod_slots_eq_of_not_lt ok₂ found₂
    ((same kept₁).mp (bestUpdatesByPeriod_mem ok₁ found₁)) counted₁ period₁ notLower

end EthLib.Consensus
