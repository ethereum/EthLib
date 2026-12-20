module

public import EthLib.Consensus.ForkDigest
public import EthLib.Consensus.Proofs.ForkSchedule
public import EthLib.Consensus.Proofs.Signing
public import Mathlib.Data.List.Find

/-!
# Proofs: the fork that a fork digest names

The fork digest can change only at a short list of epochs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

namespace Config

variable {config : Config}

/-- Removing repeats from a sorted list keeps its members and makes it strictly increasing. -/
private theorem eraseDups_of_sorted : ∀ (epochs : List Epoch), epochs.Pairwise (· ≤ ·) →
    (∀ epoch, epoch ∈ epochs.eraseDups ↔ epoch ∈ epochs) ∧
      epochs.eraseDups.Pairwise (· < ·) ∧ epochs.eraseDups.length ≤ epochs.length
  | [], _ => by simp
  | first :: rest, sorted => by
    have later := eraseDups_of_sorted (rest.filter fun epoch => !epoch == first)
      ((List.pairwise_cons.mp sorted).2.filter _)
    rw [List.eraseDups_cons]
    refine ⟨fun epoch => ?_, ?_, ?_⟩
    · by_cases same : epoch = first <;> simp [later.1, same]
    · refine List.pairwise_cons.mpr ⟨fun epoch member => ?_, later.2.1⟩
      have kept := (later.1 epoch).mp member
      simp only [List.mem_filter] at kept
      have := (List.pairwise_cons.mp sorted).1 epoch kept.1
      grind
    · have := List.length_filter_le (fun epoch => !epoch == first) rest
      simp only [List.length_cons]
      omega
termination_by epochs => epochs.length
decreasing_by have := List.length_filter_le (fun epoch => !epoch == first) rest; simp_all; omega

/-- The epochs that the list sorts, before it removes repeats. -/
private abbrev candidates (config : Config) : List Epoch :=
  0 :: [config.ALTAIR_FORK_EPOCH, config.BELLATRIX_FORK_EPOCH, config.CAPELLA_FORK_EPOCH,
    config.DENEB_FORK_EPOCH, config.ELECTRA_FORK_EPOCH, config.FULU_FORK_EPOCH,
    config.GLOAS_FORK_EPOCH] ++
      (config.BLOB_SCHEDULE.map (·.EPOCH)).filter (config.FULU_FORK_EPOCH ≤ ·)

/-- The list has the candidates as members, increases strictly, and is no longer than them. -/
private theorem digestEpochs_spec :
    (∀ epoch, epoch ∈ config.digestEpochs ↔ epoch ∈ candidates config) ∧
      config.digestEpochs.Pairwise (· < ·) ∧
      config.digestEpochs.length ≤ (candidates config).length := by
  have sorted := List.pairwise_mergeSort (le := fun a b : Epoch => decide (a ≤ b))
    (fun a b c ab bc => by simp_all [UInt64.le_iff_toNat_le]; omega)
    (fun a b => by simp [UInt64.le_iff_toNat_le]; omega) (candidates config)
  have := eraseDups_of_sorted _ (by simpa using sorted)
  simpa [digestEpochs] using this

/-- The fold of the latest start returns the seed or a member.

It is at or before the epoch when the seed is.

It is at least the seed, and at least each member at or before the epoch. -/
private theorem foldl_latest (epoch : Epoch) : ∀ (epochs : List Epoch) (seed : Epoch),
    let result := epochs.foldl (fun start next => if next ≤ epoch then max start next else start)
      seed
    (result = seed ∨ result ∈ epochs) ∧ (seed ≤ epoch → result ≤ epoch) ∧ seed ≤ result ∧
      ∀ start ∈ epochs, start ≤ epoch → start ≤ result
  | [], seed => by simp
  | next :: rest, seed => by
    have step : ((if next ≤ epoch then max seed next else seed) = seed ∨
        (if next ≤ epoch then max seed next else seed) = next) ∧
        (seed ≤ epoch → (if next ≤ epoch then max seed next else seed) ≤ epoch) ∧
        seed ≤ (if next ≤ epoch then max seed next else seed) ∧
        (next ≤ epoch → next ≤ (if next ≤ epoch then max seed next else seed)) := by
      by_cases started : next ≤ epoch <;> by_cases grows : seed ≤ next <;>
        simp only [UInt64.max_def, started, grows, ↓reduceIte, true_or, or_true, true_and,
          and_true, UInt64.le_refl, imp_self]
      all_goals simp_all [UInt64.le_iff_toNat_le]
      omega
    obtain ⟨mem, le, ge, latest⟩ := foldl_latest epoch rest
      (if next ≤ epoch then max seed next else seed)
    simp only [List.foldl_cons, List.mem_cons]
    generalize (if next ≤ epoch then max seed next else seed) = middle at *
    generalize List.foldl _ middle rest = result at *
    grind

/-- Epoch 0 is in the list. -/
theorem zero_mem_digestEpochs : (0 : Epoch) ∈ config.digestEpochs := by
  simp [digestEpochs_spec.1]

/-- The first epoch of each consensus fork from Altair to Gloas is in the list. -/
theorem forkEpochs_mem_digestEpochs :
    -- The first epoch of Altair is in the list.
    config.ALTAIR_FORK_EPOCH ∈ config.digestEpochs ∧
      -- The first epoch of Bellatrix is in the list.
      config.BELLATRIX_FORK_EPOCH ∈ config.digestEpochs ∧
      -- The first epoch of Capella is in the list.
      config.CAPELLA_FORK_EPOCH ∈ config.digestEpochs ∧
      -- The first epoch of Deneb is in the list.
      config.DENEB_FORK_EPOCH ∈ config.digestEpochs ∧
      -- The first epoch of Electra is in the list.
      config.ELECTRA_FORK_EPOCH ∈ config.digestEpochs ∧
      -- The first epoch of Fulu is in the list.
      config.FULU_FORK_EPOCH ∈ config.digestEpochs ∧
      -- The first epoch of Gloas is in the list.
      config.GLOAS_FORK_EPOCH ∈ config.digestEpochs := by
  simp [digestEpochs_spec.1]

/-- The first epoch of each blob schedule entry from the first epoch of Fulu is in the list. -/
theorem blobEpoch_mem_digestEpochs {entry : BlobScheduleEntry}
    (member : entry ∈ config.BLOB_SCHEDULE) (fulu : config.FULU_FORK_EPOCH ≤ entry.EPOCH) :
    entry.EPOCH ∈ config.digestEpochs := by
  rw [digestEpochs_spec.1]
  exact List.mem_append_right _
    (List.mem_filter.mpr ⟨List.mem_map_of_mem member, by simpa using fulu⟩)

/-- The list is strictly increasing. -/
theorem digestEpochs_sorted : config.digestEpochs.Pairwise (· < ·) := by
  exact digestEpochs_spec.2.1

/-- The list has at most nine epochs, plus one for each entry of the blob schedule. -/
theorem length_digestEpochs_le : config.digestEpochs.length ≤ 9 + config.BLOB_SCHEDULE.length := by
  have := (digestEpochs_spec (config := config)).2.2
  simp at this
  have := List.length_filter_le (config.FULU_FORK_EPOCH ≤ ·) (config.BLOB_SCHEDULE.map (·.EPOCH))
  simp at this
  omega

/-- The latest epoch of the list at or before an epoch is in the list. -/
theorem digestStart_mem (epoch : Epoch) : config.digestStart epoch ∈ config.digestEpochs := by
  rcases (foldl_latest epoch config.digestEpochs 0).1 with zero | member
  · rw [digestStart, zero]
    exact zero_mem_digestEpochs
  · exact member

/-- The latest epoch of the list at or before an epoch is at or before it. -/
theorem digestStart_le (epoch : Epoch) : config.digestStart epoch ≤ epoch := by
  exact (foldl_latest epoch config.digestEpochs 0).2.1 UInt64.zero_le

/-- Each epoch of the list at or before an epoch is at or before its latest such epoch. -/
theorem le_digestStart {start epoch : Epoch} (member : start ∈ config.digestEpochs)
    (before : start ≤ epoch) : start ≤ config.digestStart epoch := by
  exact (foldl_latest epoch config.digestEpochs 0).2.2.2 start member before

/-- Two epochs on the same side of every epoch of the list have the same fork. -/
theorem consensusForkAtEpoch_eq_of_sameSide {first second : Epoch}
    (sameSide : ∀ start ∈ config.digestEpochs, start ≤ first ↔ start ≤ second) :
    config.consensusForkAtEpoch first = config.consensusForkAtEpoch second := by
  obtain ⟨altair, bellatrix, capella, deneb, electra, fulu, gloas⟩ :=
    forkEpochs_mem_digestEpochs (config := config)
  simp only [consensusForkAtEpoch, sameSide _ altair, sameSide _ bellatrix, sameSide _ capella,
    sameSide _ deneb, sameSide _ electra, sameSide _ fulu, sameSide _ gloas]

/-- The list starts with epoch 0. -/
private theorem digestEpochs_eq_zero_cons : ∃ rest, config.digestEpochs = 0 :: rest := by
  have sorted := digestEpochs_sorted (config := config)
  have zero := zero_mem_digestEpochs (config := config)
  cases listed : config.digestEpochs with
  | nil => simp [listed] at zero
  | cons head rest =>
    rw [listed] at sorted zero
    rcases List.mem_cons.mp zero with same | later
    · exact ⟨rest, by rw [same]⟩
    · have := (List.pairwise_cons.mp sorted).1 0 later
      simp [UInt64.lt_iff_toNat_lt] at this

/-- The latest epoch of the list at or before an epoch is on its side of every epoch of the list. -/
private theorem sameSide_digestStart (epoch : Epoch) :
    ∀ start ∈ config.digestEpochs, start ≤ config.digestStart epoch ↔ start ≤ epoch :=
  fun _ member => ⟨fun before => UInt64.le_trans before (digestStart_le epoch),
    le_digestStart member⟩

/-- The fork at an epoch is the fork at the latest epoch of the list at or before it. -/
theorem consensusForkAtEpoch_digestStart (epoch : Epoch) :
    config.consensusForkAtEpoch (config.digestStart epoch) = config.consensusForkAtEpoch epoch := by
  exact consensusForkAtEpoch_eq_of_sameSide (sameSide_digestStart epoch)

end Config

variable {config : Config} {genesisValidatorsRoot : Root}

/-- From Fulu, two epochs on the same side of every epoch of the list have the same blob limit. -/
private theorem getBlobParameters_eq_of_sameSide {first second : Epoch}
    (sameSide : ∀ start ∈ config.digestEpochs, start ≤ first ↔ start ≤ second)
    (fulu : config.FULU_FORK_EPOCH ≤ first) :
    config.getBlobParameters first = config.getBlobParameters second := by
  have fuluMember := (Config.forkEpochs_mem_digestEpochs (config := config)).2.2.2.2.2.1
  have fulu' := (sameSide _ fuluMember).mp fulu
  unfold Config.getBlobParameters latestStarted
  rw [List.find?_congr fun entry member => ?_]
  by_cases early : entry.EPOCH < config.FULU_FORK_EPOCH
  · simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at *
    simp only [decide_eq_decide]
    omega
  · have late := Config.blobEpoch_mem_digestEpochs (List.mem_mergeSort.mp member)
      (by simpa [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] using early)
    simpa using sameSide _ late

/-- Two epochs on the same side of every epoch of the list have the same fork digest. -/
theorem computeForkDigest_eq_of_sameSide {first second : Epoch}
    (sameSide : ∀ start ∈ config.digestEpochs, start ≤ first ↔ start ≤ second) :
    computeForkDigest config genesisValidatorsRoot first =
      computeForkDigest config genesisValidatorsRoot second := by
  have fulu := sameSide _ (Config.forkEpochs_mem_digestEpochs (config := config)).2.2.2.2.2.1
  unfold computeForkDigest Config.computeForkVersion
  rw [Config.consensusForkAtEpoch_eq_of_sameSide sameSide]
  by_cases early : first < config.FULU_FORK_EPOCH
  · have early' : second < config.FULU_FORK_EPOCH := by
      simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at *
      omega
    simp only [early, early', ↓reduceIte]
  · have late' : ¬second < config.FULU_FORK_EPOCH := by
      simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at *
      omega
    rw [getBlobParameters_eq_of_sameSide sameSide
      (by simpa [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] using early)]
    simp only [early, late', ↓reduceIte]

/-- The fork digest at an epoch is the one at the latest epoch of the list at or before it.

So the digest of every epoch is the digest of an epoch of the list. -/
theorem computeForkDigest_digestStart (epoch : Epoch) :
    computeForkDigest config genesisValidatorsRoot (config.digestStart epoch) =
      computeForkDigest config genesisValidatorsRoot epoch := by
  exact computeForkDigest_eq_of_sameSide (Config.sameSide_digestStart epoch)

/-- An epoch that the search finds is in the list, and it has the digest. -/
theorem firstEpochOfDigest_sound {digest : ForkDigest} {start : Epoch}
    (found : firstEpochOfDigest config genesisValidatorsRoot digest = some start) :
    start ∈ config.digestEpochs ∧
      computeForkDigest config genesisValidatorsRoot start = .ok digest := by
  refine ⟨List.mem_of_find?_eq_some found, ?_⟩
  have matched := List.find?_some found
  split at matched
  · next computed => simpa [computed] using matched
  · contradiction

/-- The search finds an epoch for the digest of every epoch. -/
theorem firstEpochOfDigest_isSome {epoch : Epoch} {digest : ForkDigest}
    (computed : computeForkDigest config genesisValidatorsRoot epoch = .ok digest) :
    (firstEpochOfDigest config genesisValidatorsRoot digest).isSome := by
  refine List.find?_isSome.mpr ⟨config.digestStart epoch, Config.digestStart_mem epoch, ?_⟩
  simp [computeForkDigest_digestStart, computed]

/-- The search finds an epoch at or before every epoch that has the digest. -/
theorem firstEpochOfDigest_le {epoch start : Epoch} {digest : ForkDigest}
    (computed : computeForkDigest config genesisValidatorsRoot epoch = .ok digest)
    (found : firstEpochOfDigest config genesisValidatorsRoot digest = some start) :
    start ≤ epoch := by
  obtain ⟨-, before, after, split, skipped⟩ := List.find?_eq_some_iff_append.mp found
  -- The latest epoch of the list at or before the epoch has the digest too.
  have member := Config.digestStart_mem (config := config) epoch
  have sorted := Config.digestEpochs_sorted (config := config)
  rw [split] at member sorted
  rcases List.mem_append.mp member with early | late
  -- The search skips no epoch with the digest.
  · have := skipped _ early
    simp [computeForkDigest_digestStart, computed] at this
  · rcases List.mem_cons.mp late with same | later
    · rw [← same]
      exact Config.digestStart_le epoch
    -- An epoch after the one found is larger, since the list is sorted.
    · have lt := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 _ later
      have le := Config.digestStart_le (config := config) epoch
      rw [UInt64.lt_iff_toNat_lt] at lt
      rw [UInt64.le_iff_toNat_le] at le ⊢
      omega

/-- The search returns the least listed epoch whose fork digest matches the given digest. -/
theorem firstEpochOfDigest_eq_some_iff {digest : ForkDigest} {start : Epoch} :
    -- The search finds `start`.
    firstEpochOfDigest config genesisValidatorsRoot digest = some start ↔
      -- The epoch `start` is listed.
      start ∈ config.digestEpochs ∧
      -- Its computed digest is `digest`.
      computeForkDigest config genesisValidatorsRoot start = .ok digest ∧
      -- No earlier listed epoch computes `digest`.
      ∀ earlier ∈ config.digestEpochs, earlier < start →
        computeForkDigest config genesisValidatorsRoot earlier ≠ .ok digest := by
  constructor
  · intro found
    obtain ⟨member, computed⟩ := firstEpochOfDigest_sound found
    refine ⟨member, computed, fun earlier earlierMem lt earlierComputed => ?_⟩
    have le := firstEpochOfDigest_le earlierComputed found
    rw [UInt64.lt_iff_toNat_lt] at lt
    rw [UInt64.le_iff_toNat_le] at le
    omega
  · rintro ⟨member, computed, least⟩
    obtain ⟨foundEpoch, found⟩ := Option.isSome_iff_exists.mp (firstEpochOfDigest_isSome computed)
    obtain ⟨foundMem, foundComputed⟩ := firstEpochOfDigest_sound found
    have le := firstEpochOfDigest_le computed found
    have same : foundEpoch = start := by
      by_cases eq : foundEpoch = start
      · exact eq
      · exfalso
        have lt : foundEpoch < start := by
          rw [UInt64.lt_iff_toNat_lt]
          rw [UInt64.le_iff_toNat_le] at le
          have neNat : foundEpoch.toNat ≠ start.toNat := fun h => eq (UInt64.toNat_inj.mp h)
          omega
        exact least foundEpoch foundMem lt foundComputed
    simpa [same] using found

/-- The search reads back an epoch's fork iff the least listed epoch with its digest has it. -/
theorem firstEpochOfDigest_recovers_iff {epoch : Epoch} {digest : ForkDigest}
    -- The digest is computed at `epoch`.
    (computed : computeForkDigest config genesisValidatorsRoot epoch = .ok digest) :
    -- The search reads back the fork of `epoch`.
    (firstEpochOfDigest config genesisValidatorsRoot digest).map config.consensusForkAtEpoch =
        some (config.consensusForkAtEpoch epoch) ↔
      -- The least listed epoch computing `digest` has the same fork as `epoch`.
      ∃ start ∈ config.digestEpochs,
        computeForkDigest config genesisValidatorsRoot start = .ok digest ∧
        (∀ earlier ∈ config.digestEpochs, earlier < start →
          computeForkDigest config genesisValidatorsRoot earlier ≠ .ok digest) ∧
        config.consensusForkAtEpoch start = config.consensusForkAtEpoch epoch := by
  constructor
  · intro recovers
    obtain ⟨start, found⟩ := Option.isSome_iff_exists.mp (firstEpochOfDigest_isSome computed)
    obtain ⟨member, startComputed, least⟩ := firstEpochOfDigest_eq_some_iff.mp found
    rw [found, Option.map_some, Option.some.injEq] at recovers
    exact ⟨start, member, startComputed, least, recovers⟩
  · rintro ⟨start, member, startComputed, least, sameFork⟩
    have found : firstEpochOfDigest config genesisValidatorsRoot digest = some start :=
      firstEpochOfDigest_eq_some_iff.mpr ⟨member, startComputed, least⟩
    rw [found, Option.map_some, sameFork]

/-- On a chain that passes the check, the search reads back the fork of a computed digest. -/
theorem firstEpochOfDigest_recovers {epoch : Epoch} {digest : ForkDigest}
    -- A finite check passes: the search reads the right fork from the digest of each listed epoch.
    (identify : digestsIdentify config genesisValidatorsRoot = true)
    -- The digest is computed at an epoch `epoch`, which need not be one of the list.
    (computed : computeForkDigest config genesisValidatorsRoot epoch = .ok digest) :
    -- The search finds an epoch whose fork is the fork at `epoch`.
    (firstEpochOfDigest config genesisValidatorsRoot digest).map config.consensusForkAtEpoch =
      some (config.consensusForkAtEpoch epoch) := by
  have checked := List.all_eq_true.mp identify _ (Config.digestStart_mem epoch)
  rw [computeForkDigest_digestStart, computed] at checked
  rw [← Config.consensusForkAtEpoch_digestStart epoch]
  simpa using checked

/-- The check passes iff the search reads back the fork of every epoch from its digest. -/
theorem digestsIdentify_eq_true_iff :
    -- The finite check passes.
    digestsIdentify config genesisValidatorsRoot = true ↔
      -- Every epoch's digest reads back its fork.
      ∀ epoch digest,
        computeForkDigest config genesisValidatorsRoot epoch = .ok digest →
        (firstEpochOfDigest config genesisValidatorsRoot digest).map config.consensusForkAtEpoch =
          some (config.consensusForkAtEpoch epoch) := by
  constructor
  · intro identify epoch digest computed
    exact firstEpochOfDigest_recovers identify computed
  · intro recovers
    refine List.all_eq_true.mpr fun epoch _ => ?_
    obtain ⟨digest, computed⟩ := computeForkDigest_total config genesisValidatorsRoot epoch
    simp [computed, recovers epoch digest computed]

/-- The check fails iff a listed epoch collides with an earlier least epoch of another fork. -/
theorem digestsIdentify_eq_false_iff :
    -- The finite check fails.
    digestsIdentify config genesisValidatorsRoot = false ↔
      -- Some listed epoch collides with an earlier least listed epoch of another fork.
      ∃ epoch ∈ config.digestEpochs, ∃ digest,
        computeForkDigest config genesisValidatorsRoot epoch = .ok digest ∧
        ∃ start ∈ config.digestEpochs,
          start < epoch ∧
          computeForkDigest config genesisValidatorsRoot start = .ok digest ∧
          (∀ earlier ∈ config.digestEpochs, earlier < start →
            computeForkDigest config genesisValidatorsRoot earlier ≠ .ok digest) ∧
          config.consensusForkAtEpoch start ≠ config.consensusForkAtEpoch epoch := by
  constructor
  · intro failed
    obtain ⟨epoch, member, bad⟩ := List.all_eq_false.mp failed
    obtain ⟨digest, computed⟩ := computeForkDigest_total config genesisValidatorsRoot epoch
    obtain ⟨start, found⟩ := Option.isSome_iff_exists.mp (firstEpochOfDigest_isSome computed)
    obtain ⟨startMem, startComputed, least⟩ := firstEpochOfDigest_eq_some_iff.mp found
    have le := firstEpochOfDigest_le computed found
    have diffFork : config.consensusForkAtEpoch start ≠ config.consensusForkAtEpoch epoch := by
      simp only [computed, found, Option.map_some, beq_iff_eq, Option.some.injEq] at bad
      exact bad
    have lt : start < epoch := by
      rw [UInt64.lt_iff_toNat_lt]
      rw [UInt64.le_iff_toNat_le] at le
      have neNat : start.toNat ≠ epoch.toNat := fun h =>
        diffFork (congrArg config.consensusForkAtEpoch (UInt64.toNat_inj.mp h))
      omega
    exact ⟨epoch, member, digest, computed, start, startMem, lt, startComputed, least, diffFork⟩
  · rintro ⟨epoch, member, digest, computed, start, startMem, _, startComputed, least, diffFork⟩
    have found : firstEpochOfDigest config genesisValidatorsRoot digest = some start :=
      firstEpochOfDigest_eq_some_iff.mpr ⟨startMem, startComputed, least⟩
    refine List.all_eq_false.mpr ⟨epoch, member, ?_⟩
    simp [computed, found, diffFork]

/-- The search finds an epoch below the far future one for the digest of such an epoch. -/
theorem firstEpochOfDigest_ne_farFuture {epoch start : Epoch} {digest : ForkDigest}
    (computed : computeForkDigest config genesisValidatorsRoot epoch = .ok digest)
    (scheduled : epoch ≠ FAR_FUTURE_EPOCH)
    (found : firstEpochOfDigest config genesisValidatorsRoot digest = some start) :
    start ≠ FAR_FUTURE_EPOCH := by
  -- The epoch found is at or before the epoch, which is below the largest epoch.
  rintro rfl
  have le := firstEpochOfDigest_le computed found
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have below : epoch.toNat < 2 ^ 64 := epoch.toNat_lt_size
  rw [UInt64.le_iff_toNat_le, far] at le
  apply scheduled
  apply UInt64.toNat_inj.mp
  rw [far]
  omega

/-- Mainnet, with Altair given the version of genesis.

Phase 0 and Altair then share a digest. -/
def sharedVersionConfig : Config :=
  { Config.mainnet with ALTAIR_FORK_VERSION := Config.mainnet.GENESIS_FORK_VERSION }

/-- With Altair given the version of genesis, Altair's first epoch has the digest of epoch 0. -/
theorem computeForkDigest_sharedVersion_altair :
    computeForkDigest sharedVersionConfig genesisValidatorsRoot
        sharedVersionConfig.ALTAIR_FORK_EPOCH =
      computeForkDigest sharedVersionConfig genesisValidatorsRoot 0 := by
  have version : sharedVersionConfig.computeForkVersion sharedVersionConfig.ALTAIR_FORK_EPOCH =
      sharedVersionConfig.computeForkVersion 0 := by
    decide
  have altair : sharedVersionConfig.ALTAIR_FORK_EPOCH < sharedVersionConfig.FULU_FORK_EPOCH := by
    decide
  have zero : (0 : Epoch) < sharedVersionConfig.FULU_FORK_EPOCH := by decide
  unfold computeForkDigest
  rw [version]
  simp only [altair, zero, ↓reduceIte]

/-- With Altair given the version of genesis, the search reads Phase 0 from the digest of Altair.

So the theorem that reads back the fork needs the check of the configuration. -/
theorem firstEpochOfDigest_sharedVersion_altair {digest : ForkDigest}
    (computed : computeForkDigest sharedVersionConfig genesisValidatorsRoot
      sharedVersionConfig.ALTAIR_FORK_EPOCH = .ok digest) :
    (firstEpochOfDigest sharedVersionConfig genesisValidatorsRoot digest).map
        sharedVersionConfig.consensusForkAtEpoch = some .phase0 ∧
      sharedVersionConfig.consensusForkAtEpoch sharedVersionConfig.ALTAIR_FORK_EPOCH = .altair := by
  have zero : computeForkDigest sharedVersionConfig genesisValidatorsRoot 0 = .ok digest := by
    rw [← computeForkDigest_sharedVersion_altair, computed]
  obtain ⟨rest, list⟩ := Config.digestEpochs_eq_zero_cons (config := sharedVersionConfig)
  have found : firstEpochOfDigest sharedVersionConfig genesisValidatorsRoot digest = some 0 := by
    simp [firstEpochOfDigest, list, zero]
  rw [found]
  exact ⟨by decide, by decide⟩

/-- With Altair given the version of genesis, the check fails.

This holds whatever the genesis validators root. -/
theorem digestsIdentify_sharedVersion :
    digestsIdentify sharedVersionConfig genesisValidatorsRoot = false := by
  obtain ⟨digest, computed⟩ := computeForkDigest_total sharedVersionConfig genesisValidatorsRoot
    sharedVersionConfig.ALTAIR_FORK_EPOCH
  obtain ⟨phase0, altair⟩ := firstEpochOfDigest_sharedVersion_altair computed
  refine List.all_eq_false.mpr ⟨_, Config.forkEpochs_mem_digestEpochs.1, ?_⟩
  simp [computed, phase0, altair]

end EthLib.Consensus
