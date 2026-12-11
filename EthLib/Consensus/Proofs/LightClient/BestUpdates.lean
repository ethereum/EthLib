module

public import EthLib.Consensus.BeaconApi.LightClient
public import EthLib.Consensus.Proofs.LightClient.Upgrade
import Std.Data.TreeMap.Lemmas

/-!
# Proofs: the best update of each sync committee period

An upgrade keeps the rank of an update, so updates of two forks rank as their fields say.

No counted update of a period ranks above the one that a full node serves, and it is a candidate.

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

/-- The best updates are some of the updates read, each in its period, ranked first among them.

Each considered update read has a best update in its period. -/
private def BestOf (best : Std.TreeMap UInt64 (AnyLightClientUpdate preset))
    (seen : List (AnyLightClientUpdate preset)) : Prop :=
  (∀ period update, best[period]? = some update →
    update ∈ seen ∧ update.2.isConsidered = true ∧ update.period = period ∧
      ∀ other ∈ seen, other.2.isConsidered = true → other.period = period →
        ¬ updateRank update.2 < updateRank other.2) ∧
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
  -- An update that is not counted, or that stays below the best, leaves the map as it is.
  have keep (stays : update.2.isConsidered = true →
      ∃ old, best[update.period]? = some old ∧ ¬ updateRank old.2 < updateRank update.2) :
      BestOf best (seen ++ [update]) := by
    refine ⟨fun period best' found => ?_, fun other mem otherConsidered => ?_⟩
    · obtain ⟨mem, chosenConsidered, period_eq, ranked⟩ := chosen period best' found
      refine ⟨List.mem_append_left _ mem, chosenConsidered, period_eq,
        fun other mem otherConsidered otherPeriod => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact ranked other mem otherConsidered otherPeriod
      · simp only [List.mem_singleton] at mem
        subst mem
        obtain ⟨old, oldFound, notAbove⟩ := stays otherConsidered
        rw [otherPeriod, found] at oldFound
        cases oldFound
        exact notAbove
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
        refine ⟨by simp, considered, same, fun other mem otherConsidered otherPeriod => ?_⟩
        rcases List.mem_append.mp mem with mem | mem
        · -- An earlier update ranks no higher than the old best, which ranks below the update.
          obtain ⟨old, oldFound⟩ := Option.isSome_iff_exists.mp
            (complete other mem otherConsidered)
          rw [otherPeriod, ← same] at oldFound
          have below := (chosen _ old oldFound).2.2.2 other mem otherConsidered
            (otherPeriod.trans same.symm)
          intro higher
          exact below (List.lt_trans (above old oldFound) higher)
        · simp only [List.mem_singleton] at mem
          subst mem
          exact List.lt_irrefl _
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
  unfold recordBestUpdate at recorded
  by_cases considered : update.2.isConsidered = true
  · simp only [considered, ↓reduceIte] at recorded
    split at recorded
    · rename_i empty
      cases recorded
      exact replace considered fun old found => by simp [empty] at found
    · rename_i old found
      obtain ⟨better, ranked, rest⟩ := Base.bind_ok_iff.mp recorded
      have rank := isBetterAnyUpdate_eq ranked
      cases better
      · cases rest
        exact keep fun _ => ⟨old, found, fun lt => by simp [lt] at rank⟩
      · cases rest
        refine replace considered fun old' found' => ?_
        rw [found] at found'
        cases found'
        exact of_decide_eq_true rank.symm
  · simp only [considered, Bool.false_eq_true, ↓reduceIte] at recorded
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

/-- The best update of a period is one of the candidates, in its own fork. -/
theorem bestUpdatesByPeriod_mem (ok : bestUpdatesByPeriod config candidates = .ok best)
    (found : best[period]? = some update) : update ∈ candidates :=
  ((bestOf_bestUpdatesByPeriod ok).1 period update found).1

/-- The best update of a period has its attested and its signature slots in that period. -/
theorem bestUpdatesByPeriod_period (ok : bestUpdatesByPeriod config candidates = .ok best)
    (found : best[period]? = some update) :
    computeSyncCommitteePeriodAtSlot preset update.2.attestedHeader.beacon.slot = period ∧
      computeSyncCommitteePeriodAtSlot preset update.2.signatureSlot = period := by
  obtain ⟨-, considered, attested, -⟩ := (bestOf_bestUpdatesByPeriod ok).1 period update found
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
  ((bestOf_bestUpdatesByPeriod ok).1 period update found).2.2.2 other mem considered otherPeriod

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
    {chosen other : LightClientUpdate preset fork}
    (ok : bestUpdatesByPeriod config candidates = .ok best)
    (found : best[period]? = some ⟨fork, chosen⟩) (mem : ⟨fork, other⟩ ∈ candidates)
    (considered : other.isConsidered = true)
    (otherPeriod : computeSyncCommitteePeriodAtSlot preset other.attestedHeader.beacon.slot =
      period) :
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

end EthLib.Consensus
