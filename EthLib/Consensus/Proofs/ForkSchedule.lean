module

public import EthLib.Base.Proofs.Fork
public import EthLib.Consensus.ForkSchedule
public import Mathlib.Data.List.Nodup

/-!
# Proofs: the fork at an epoch

From Phase 0, a fork and its consensus fork come at or after the same consensus forks.

So BPO1 to BPO5 have the version of Fulu, and only a consensus fork has a next fork.

The fork at an epoch is the latest consensus fork that has started by then.

So it never moves back as the epoch grows, whatever the order of the configured epochs.

The forks of the mainnet, minimal, Sepolia and Hoodi configurations start in timeline order.

The two checks accept exactly the blob and gas limit schedules that meet the rules of their forks.
-/

@[expose] public section

/-! ## The consensus fork in force at a fork -/

namespace EthLib.Base.Fork

/-- The consensus forks are those that are their own consensus fork. -/
theorem consensus_eq_self_iff (f : Fork) :
    f.consensus = f ↔
      f ∈ [phase0, altair, bellatrix, shapella, dencun, pectra, fusaka, glamsterdam, hegota,
        pq] := by
  cases f <;> decide

/-- The consensus fork in force at a fork is a consensus fork. -/
theorem consensus_consensus (f : Fork) : f.consensus.consensus = f.consensus := by
  cases f <;> decide

/-- From Phase 0, the consensus fork in force at a fork comes at or before it. -/
theorem consensus_le {f : Fork} (started : phase0 ≤ f) : f.consensus ≤ f := by
  revert started
  cases f <;> decide

/-- The consensus fork in force is Fusaka exactly from Fusaka to BPO5. -/
theorem consensus_eq_fusaka_iff (f : Fork) :
    f.consensus = fusaka ↔ fusaka ≤ f ∧ f < glamsterdam := by
  cases f <;> decide

/-- From Phase 0, a fork and its consensus fork come at or after the same consensus forks. -/
theorem le_consensus_iff {f g : Fork} (started : phase0 ≤ f) (consensus : g.consensus = g) :
    g ≤ f.consensus ↔ g ≤ f := by
  -- So a rule that branches on consensus forks alone answers at a fork as at its consensus fork.
  revert started consensus
  cases f <;> cases g <;> decide

end EthLib.Base.Fork

namespace EthLib.Consensus

open Base

/-- The latest started entry of a list.

When an entry has started by the epoch, the result is a latest such entry.

Otherwise there is none. -/
theorem latestStarted_spec {α : Type} (first : α → Epoch) (entries : List α) (epoch : Epoch) :
    (∃ entry, latestStarted first entries epoch = some entry ∧ entry ∈ entries ∧
        first entry ≤ epoch ∧ ∀ other ∈ entries, first other ≤ epoch → first other ≤ first entry) ∨
      (latestStarted first entries epoch = none ∧ ∀ other ∈ entries, epoch < first other) := by
  let order := fun a b : α => decide (first b ≤ first a)
  have sorted : (entries.mergeSort order).Pairwise (fun a b => order a b) :=
    List.pairwise_mergeSort
      (fun a b c ab bc => by simp_all [order, UInt64.le_iff_toNat_le]; omega)
      (fun a b => by simp [order, UInt64.le_iff_toNat_le]; omega) _
  unfold latestStarted
  cases found : (entries.mergeSort order).find? (fun x => decide (first x ≤ epoch)) with
  | some entry =>
    obtain ⟨started, before, after, split, missed⟩ := List.find?_eq_some_iff_append.mp found
    have member : entry ∈ entries := by
      have : entry ∈ entries.mergeSort order := by
        rw [split]
        simp
      exact List.mem_mergeSort.mp this
    refine .inl ⟨entry, rfl, member, by simpa using started, fun other mem otherStarted => ?_⟩
    have inSorted : other ∈ entries.mergeSort order := List.mem_mergeSort.mpr mem
    rw [split] at inSorted sorted
    rcases List.mem_append.mp inSorted with early | late
    · have := missed other early
      simp_all
    · rcases List.mem_cons.mp late with same | rest
      · exact same ▸ UInt64.le_refl _
      · have := (List.pairwise_append.mp sorted).2.1
        simpa [order] using (List.pairwise_cons.mp this).1 other rest
  | none =>
    refine .inr ⟨rfl, fun other mem => ?_⟩
    have := List.find?_eq_none.mp found other (List.mem_mergeSort.mpr mem)
    simpa using this

/-- When the entries have distinct first epochs, their order does not change the latest started. -/
theorem latestStarted_perm {α : Type} {first : α → Epoch} {entries others : List α}
    (perm : entries.Perm others) (distinct : (entries.map first).Nodup) (epoch : Epoch) :
    latestStarted first entries epoch = latestStarted first others epoch := by
  rcases latestStarted_spec first entries epoch with
    ⟨entry, found, member, entryStarted, latest⟩ | ⟨found, early⟩ <;>
  rcases latestStarted_spec first others epoch with
    ⟨entry', found', member', entryStarted', latest'⟩ | ⟨found', early'⟩
  · rw [found, found']
    have mem' : entry' ∈ entries := perm.mem_iff.mpr member'
    have mem : entry ∈ others := perm.mem_iff.mp member
    -- Both are latest among the same entries, so they share a first epoch, hence are equal.
    have same : entry = entry' :=
      List.inj_on_of_nodup_map distinct member mem'
        (UInt64.le_antisymm (latest' entry mem entryStarted) (latest entry' mem' entryStarted'))
    rw [same]
  · exact absurd entryStarted (UInt64.not_le.mpr (early' entry (perm.mem_iff.mp member)))
  · exact absurd entryStarted' (UInt64.not_le.mpr (early entry' (perm.mem_iff.mpr member')))
  · rw [found, found']

namespace Config

variable {config : Config}

/-- Every consensus fork has a first epoch in a configuration. -/
theorem activationEpoch_consensus_isSome (fork : Fork) :
    (config.activationEpoch fork.consensus).isSome := by
  cases fork <;> rfl

/-- The fork at an epoch is a consensus fork that has started by that epoch. -/
theorem activationEpoch_consensusForkAtEpoch (epoch : Epoch) :
    ∃ first, config.activationEpoch (config.consensusForkAtEpoch epoch) = some first
      ∧ first ≤ epoch := by
  unfold consensusForkAtEpoch
  repeat' split
  all_goals simp_all [activationEpoch, UInt64.le_iff_toNat_le]

/-- Every consensus fork that has started by an epoch is at or before the fork at that epoch. -/
theorem le_consensusForkAtEpoch {fork : Fork} {first epoch : Epoch}
    (scheduled : config.activationEpoch fork = some first) (started : first ≤ epoch) :
    fork ≤ config.consensusForkAtEpoch epoch := by
  cases fork <;> simp only [activationEpoch, reduceCtorEq, Option.some.injEq] at scheduled <;>
    subst scheduled <;> unfold consensusForkAtEpoch
  all_goals
    repeat' split
  all_goals decide

/-- The fork at an epoch never moves back as the epoch grows. -/
theorem consensusForkAtEpoch_mono {earlier later : Epoch} (le : earlier ≤ later) :
    config.consensusForkAtEpoch earlier ≤ config.consensusForkAtEpoch later := by
  obtain ⟨first, scheduled, started⟩ := activationEpoch_consensusForkAtEpoch
    (config := config) earlier
  exact le_consensusForkAtEpoch scheduled (UInt64.le_trans started le)

/-! ## Configurations whose forks start in order -/

/-- The consensus forks of a configuration start in the order of the timeline.

Forks may share a first epoch. -/
def ForkEpochsOrdered (config : Config) : Prop :=
  config.ALTAIR_FORK_EPOCH ≤ config.BELLATRIX_FORK_EPOCH ∧
    config.BELLATRIX_FORK_EPOCH ≤ config.CAPELLA_FORK_EPOCH ∧
    config.CAPELLA_FORK_EPOCH ≤ config.DENEB_FORK_EPOCH ∧
    config.DENEB_FORK_EPOCH ≤ config.ELECTRA_FORK_EPOCH ∧
    config.ELECTRA_FORK_EPOCH ≤ config.FULU_FORK_EPOCH ∧
    config.FULU_FORK_EPOCH ≤ config.GLOAS_FORK_EPOCH ∧
    config.GLOAS_FORK_EPOCH ≤ config.HEZE_FORK_EPOCH ∧
    config.HEZE_FORK_EPOCH ≤ config.PQ_FORK_EPOCH

instance (config : Config) : Decidable config.ForkEpochsOrdered := by
  unfold ForkEpochsOrdered
  infer_instance

/-- The forks of the mainnet configuration start in order. -/
theorem forkEpochsOrdered_mainnet : mainnet.ForkEpochsOrdered := by decide

/-- The forks of the minimal configuration start in order. -/
theorem forkEpochsOrdered_minimal : minimal.ForkEpochsOrdered := by decide

/-- The forks of the Sepolia configuration start in order. -/
theorem forkEpochsOrdered_sepolia : sepolia.ForkEpochsOrdered := by decide

/-- The forks of the Hoodi configuration start in order. -/
theorem forkEpochsOrdered_hoodi : hoodi.ForkEpochsOrdered := by decide

/-- When the forks start in order, a later consensus fork never starts earlier. -/
theorem activationEpoch_le_of_le (ordered : config.ForkEpochsOrdered) {earlier later : Fork}
    {start finish : Epoch} (first : config.activationEpoch earlier = some start)
    (second : config.activationEpoch later = some finish) (le : earlier ≤ later) :
    start ≤ finish := by
  obtain ⟨ab, bc, cd, de, ef, fg, gh, hi⟩ := ordered
  simp only [UInt64.le_iff_toNat_le] at ab bc cd de ef fg gh hi ⊢
  cases earlier <;> simp only [activationEpoch, reduceCtorEq, Option.some.injEq] at first <;>
    subst first <;>
    cases later <;> simp only [activationEpoch, reduceCtorEq, Option.some.injEq] at second <;>
    subst second <;>
    first
      | exact absurd le (by decide)
      | (simp only [UInt64.toNat_zero]; omega)
      | omega

/-- The next consensus fork is later, and starts at the epoch it comes with. -/
theorem nextConsensusFork_activationEpoch {fork next : Fork} {first : Epoch}
    (scheduled : config.nextConsensusFork fork = some (next, first)) :
    fork < next ∧ config.activationEpoch next = some first := by
  cases fork <;>
    simp only [nextConsensusFork, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at scheduled <;>
    obtain ⟨rfl, rfl⟩ := scheduled <;> exact ⟨by decide, rfl⟩

/-- A consensus fork before another one has a next consensus fork, at or before the other. -/
theorem exists_nextConsensusFork_le {fork later : Fork} {start finish : Epoch}
    (current : config.activationEpoch fork = some start)
    (target : config.activationEpoch later = some finish) (lt : fork < later) :
    ∃ next first, config.nextConsensusFork fork = some (next, first) ∧ next ≤ later := by
  cases fork <;> simp only [activationEpoch, reduceCtorEq] at current <;>
    cases later <;> simp only [activationEpoch, reduceCtorEq] at target <;>
    first
      | exact absurd lt (by decide)
      | exact ⟨_, _, rfl, by decide⟩

/-- The fork at an epoch is never one of BPO1 to BPO5, which change only the blob schedule. -/
theorem consensusForkAtEpoch_ne_bpo (epoch : Epoch) :
    config.consensusForkAtEpoch epoch ∉ [Fork.bpo1, .bpo2, .bpo3, .bpo4, .bpo5] := by
  obtain ⟨first, scheduled, -⟩ := activationEpoch_consensusForkAtEpoch (config := config) epoch
  intro bpo
  simp only [List.mem_cons, List.not_mem_nil, or_false] at bpo
  rcases bpo with bpo | bpo | bpo | bpo | bpo <;> simp [bpo, activationEpoch] at scheduled

/-- The blob limit at an epoch.

When an entry has started by the epoch, the limit is that of a latest such entry.

Otherwise the limit of Electra holds. -/
theorem getBlobParameters_spec (epoch : Epoch) :
    -- Either an entry of the blob schedule has started by the epoch.
    (∃ entry ∈ config.BLOB_SCHEDULE, entry.EPOCH ≤ epoch ∧
        -- The parameters are then the first epoch and the blob limit of that entry.
        config.getBlobParameters epoch =
          { epoch := entry.EPOCH, maxBlobsPerBlock := entry.MAX_BLOBS_PER_BLOCK } ∧
        -- No entry that has started by the epoch starts after that entry.
        ∀ other ∈ config.BLOB_SCHEDULE, other.EPOCH ≤ epoch → other.EPOCH ≤ entry.EPOCH) ∨
      -- Or every entry of the blob schedule starts after the epoch.
      ((∀ other ∈ config.BLOB_SCHEDULE, epoch < other.EPOCH) ∧
        -- The parameters are then the first epoch and the blob limit of Electra.
        config.getBlobParameters epoch =
          { epoch := config.ELECTRA_FORK_EPOCH
            maxBlobsPerBlock := config.MAX_BLOBS_PER_BLOCK_ELECTRA }) := by
  unfold getBlobParameters
  rcases latestStarted_spec (·.EPOCH) config.BLOB_SCHEDULE epoch with
    ⟨entry, found, member, started, latest⟩ | ⟨found, early⟩ <;> rw [found]
  · exact .inl ⟨entry, member, started, rfl, latest⟩
  · exact .inr ⟨early, rfl⟩

/-- The largest blob limit is one of the limits, and at least each of them. -/
theorem largestBlobLimit_spec :
    (config.largestBlobLimit = config.MAX_BLOBS_PER_BLOCK_ELECTRA ∨
        ∃ entry ∈ config.BLOB_SCHEDULE, config.largestBlobLimit = entry.MAX_BLOBS_PER_BLOCK) ∧
      config.MAX_BLOBS_PER_BLOCK_ELECTRA ≤ config.largestBlobLimit ∧
      ∀ entry ∈ config.BLOB_SCHEDULE, entry.MAX_BLOBS_PER_BLOCK ≤ config.largestBlobLimit := by
  unfold largestBlobLimit
  generalize config.MAX_BLOBS_PER_BLOCK_ELECTRA = start
  generalize config.BLOB_SCHEDULE = entries
  induction entries generalizing start with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨found, above, bounded⟩ := ih (max start head.MAX_BLOBS_PER_BLOCK)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
    -- One step keeps the larger of the two limits.
    have step : max start head.MAX_BLOBS_PER_BLOCK = start ∨
        max start head.MAX_BLOBS_PER_BLOCK = head.MAX_BLOBS_PER_BLOCK := by
      rw [UInt64.max_def]
      split <;> simp
    refine ⟨?_, UInt64.le_trans Std.left_le_max above, UInt64.le_trans Std.right_le_max above,
      bounded⟩
    rcases found with same | ⟨entry, member, same⟩
    · rcases step with kept | taken
      · exact .inl (same.trans kept)
      · exact .inr (.inl (same.trans taken))
    · exact .inr (.inr ⟨entry, member, same⟩)

/-- The blob limit at each epoch is at most the largest blob limit. -/
theorem getBlobParameters_le_largestBlobLimit (epoch : Epoch) :
    (config.getBlobParameters epoch).maxBlobsPerBlock ≤ config.largestBlobLimit := by
  obtain ⟨-, electra, entries⟩ := largestBlobLimit_spec (config := config)
  rcases getBlobParameters_spec epoch with ⟨entry, member, -, found, -⟩ | ⟨-, found⟩ <;>
    rw [found]
  · exact entries entry member
  · exact electra

/-- The rules that a valid blob schedule meets, and no others.

No two entries share a first epoch.

Each entry starts at or after the first epoch of Fulu.

Its limit is at most the largest number of blob commitments in a block. -/
theorem blobScheduleValid_iff (preset : Preset) :
    config.blobScheduleValid preset = true ↔
      (config.BLOB_SCHEDULE.map (·.EPOCH)).Nodup ∧
        ∀ entry ∈ config.BLOB_SCHEDULE, config.FULU_FORK_EPOCH ≤ entry.EPOCH ∧
          entry.MAX_BLOBS_PER_BLOCK ≤ preset.MAX_BLOB_COMMITMENTS_PER_BLOCK := by
  simp [blobScheduleValid, List.all_eq_true]

/-- With the same Electra epoch and limit, reordering distinct epochs keeps the blob parameters. -/
theorem getBlobParameters_perm {other : Config}
    (perm : config.BLOB_SCHEDULE.Perm other.BLOB_SCHEDULE)
    (electra : other.ELECTRA_FORK_EPOCH = config.ELECTRA_FORK_EPOCH)
    (limit : other.MAX_BLOBS_PER_BLOCK_ELECTRA = config.MAX_BLOBS_PER_BLOCK_ELECTRA)
    (distinct : (config.BLOB_SCHEDULE.map (·.EPOCH)).Nodup) (epoch : Epoch) :
    config.getBlobParameters epoch = other.getBlobParameters epoch := by
  unfold getBlobParameters
  rw [latestStarted_perm perm distinct, electra, limit]

/-- With a valid blob schedule, the limit of a started entry is at most the commitment bound.

That bound is the largest number of blob commitments in a block.

So a block within the limit of the blob schedule also fits its list of commitments. -/
theorem getBlobParameters_le_of_blobScheduleValid {preset : Preset}
    (valid : config.blobScheduleValid preset = true) {epoch : Epoch}
    (started : ∃ entry ∈ config.BLOB_SCHEDULE, entry.EPOCH ≤ epoch) :
    (config.getBlobParameters epoch).maxBlobsPerBlock ≤ preset.MAX_BLOB_COMMITMENTS_PER_BLOCK := by
  obtain ⟨-, bounded⟩ := (blobScheduleValid_iff preset).mp valid
  rcases getBlobParameters_spec (config := config) epoch with
    ⟨entry, member, -, found, -⟩ | ⟨early, -⟩
  · rw [found]
    exact (bounded entry member).2
  · obtain ⟨entry, member, before⟩ := started
    exact absurd before (UInt64.not_le.mpr (early entry member))

/-- Two entries with one first epoch make the blob limit depend on their order.

So the rule that the epochs are distinct is needed for the order to be free. -/
theorem getBlobParameters_sharedEpoch :
    -- With the entry of limit 1 listed first, the blob limit at epoch 5 is 1.
    { config with BLOB_SCHEDULE :=
        [{ EPOCH := 5, MAX_BLOBS_PER_BLOCK := 1 },
         { EPOCH := 5, MAX_BLOBS_PER_BLOCK := 2 }] }.getBlobParameters 5 =
          { epoch := 5, maxBlobsPerBlock := 1 } ∧
      -- With the entry of limit 2 listed first, the blob limit at epoch 5 is 2.
      { config with BLOB_SCHEDULE :=
          [{ EPOCH := 5, MAX_BLOBS_PER_BLOCK := 2 },
           { EPOCH := 5, MAX_BLOBS_PER_BLOCK := 1 }] }.getBlobParameters 5 =
            { epoch := 5, maxBlobsPerBlock := 2 } := by
  -- Both lists are already sorted by descending epoch, so the stable sort keeps them.
  simp only [getBlobParameters, latestStarted]
  rw [List.mergeSort_of_pairwise (by decide), List.mergeSort_of_pairwise (by decide)]
  simp

/-- The fork at an epoch is Gloas from the first epoch of Gloas, before those of Heze and PQ. -/
theorem consensusForkAtEpoch_eq_glamsterdam_iff (epoch : Epoch) :
    config.consensusForkAtEpoch epoch = .glamsterdam ↔
      config.GLOAS_FORK_EPOCH ≤ epoch ∧ epoch < config.HEZE_FORK_EPOCH ∧
        epoch < config.PQ_FORK_EPOCH := by
  unfold consensusForkAtEpoch
  repeat' split
  all_goals simp_all [UInt64.not_le]

/-- No epoch below another epoch is the largest epoch. -/
private theorem not_farFuture_le_of_lt {epoch bound : Epoch} (before : epoch < bound) :
    ¬FAR_FUTURE_EPOCH ≤ epoch := by
  intro far
  have := bound.toNat_lt
  rw [UInt64.le_iff_toNat_le] at far
  rw [UInt64.lt_iff_toNat_lt] at before
  have : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  omega

/-- The fork at an epoch is Heze from the first epoch of Heze up to, not including, that of PQ. -/
theorem consensusForkAtEpoch_eq_hegota_iff (epoch : Epoch) :
    config.consensusForkAtEpoch epoch = .hegota ↔
      config.HEZE_FORK_EPOCH ≤ epoch ∧ epoch < config.PQ_FORK_EPOCH := by
  unfold consensusForkAtEpoch
  repeat' split
  all_goals simp_all [UInt64.not_le]

/-- The fork at an epoch is PQ exactly from the first epoch of PQ. -/
theorem forkAtEpoch_eq_pq_iff (epoch : Epoch) :
    config.consensusForkAtEpoch epoch = .pq ↔ config.PQ_FORK_EPOCH ≤ epoch := by
  unfold consensusForkAtEpoch
  repeat' split
  all_goals simp_all

/-- The configuration with the upgrade to PQ at the far future epoch, and every other field kept. -/
def withoutPq (config : Config) : Config :=
  { config with PQ_FORK_EPOCH := FAR_FUTURE_EPOCH }

/-- Before the first epoch of PQ, the fork is the one of a configuration where PQ never starts.

So adding PQ changes no fork before it. -/
theorem forkAtEpoch_of_lt_pq {epoch : Epoch} (before : epoch < config.PQ_FORK_EPOCH) :
    config.consensusForkAtEpoch epoch = config.withoutPq.consensusForkAtEpoch epoch := by
  -- No epoch is below the first epoch of PQ and at the largest epoch.
  have never := not_farFuture_le_of_lt before
  unfold withoutPq
  simp only [consensusForkAtEpoch, UInt64.not_le.mpr before, never, ite_false]

/-- Before the first epoch of Heze, the fork is the one of a configuration where Heze never starts.

So adding Heze changes no fork before it. -/
theorem consensusForkAtEpoch_of_lt_heze {epoch : Epoch} (before : epoch < config.HEZE_FORK_EPOCH) :
    config.consensusForkAtEpoch epoch =
      { config with HEZE_FORK_EPOCH := FAR_FUTURE_EPOCH }.consensusForkAtEpoch epoch := by
  -- No epoch is below the first epoch of Heze and at the largest epoch.
  have never := not_farFuture_le_of_lt before
  simp only [consensusForkAtEpoch, UInt64.not_le.mpr before, never, ite_false]

/-- The version of Heze is the one the configuration names. -/
theorem forkVersion_hegota : config.forkVersion .hegota = config.HEZE_FORK_VERSION := rfl

/-- A fork before Heze does not read the version of Heze. -/
theorem forkVersion_of_lt_hegota {fork : Fork} (before : fork < .hegota) (version : Version) :
    config.forkVersion fork = { config with HEZE_FORK_VERSION := version }.forkVersion fork := by
  cases fork <;> first | rfl | exact absurd before (by decide)

/-- The version of PQ is the one the configuration names. -/
theorem forkVersion_pq : config.forkVersion .pq = config.PQ_FORK_VERSION := rfl

/-- A fork before PQ does not read the version of PQ. -/
theorem forkVersion_of_lt_pq {fork : Fork} (before : fork < .pq) (version : Version) :
    config.forkVersion fork = { config with PQ_FORK_VERSION := version }.forkVersion fork := by
  cases fork <;> first | rfl | exact absurd before (by decide)

/-- The version of a fork is that of the consensus fork in force at it. -/
theorem forkVersion_consensus (fork : Fork) :
    config.forkVersion fork.consensus = config.forkVersion fork := by
  simp only [forkVersion, Fork.consensus_consensus]

/-- Only a consensus fork has a next fork, so BPO1 to BPO5 are no step of the fork schedule. -/
theorem consensus_of_nextConsensusFork {fork next : Fork} {first : Epoch}
    (scheduled : config.nextConsensusFork fork = some (next, first)) : fork.consensus = fork := by
  cases fork <;> first | rfl | simp [nextConsensusFork] at scheduled

/-- A fork has a first epoch in a configuration exactly when it is a consensus fork. -/
theorem activationEpoch_isSome_iff (fork : Fork) :
    (config.activationEpoch fork).isSome ↔ fork.consensus = fork := by
  cases fork <;> simp only [activationEpoch, Option.isSome_some, Option.isSome_none] <;> decide

/-- The fork at an epoch is a consensus fork. -/
theorem consensusForkAtEpoch_consensus (epoch : Epoch) :
    (config.consensusForkAtEpoch epoch).consensus = config.consensusForkAtEpoch epoch := by
  obtain ⟨first, scheduled, -⟩ := activationEpoch_consensusForkAtEpoch (config := config) epoch
  exact (activationEpoch_isSome_iff _).mp (by rw [scheduled]; rfl)

/-- The gas limit that the gas limit schedule recommends at an epoch.

When an entry has started by the epoch, it is the limit of a latest such entry.

Otherwise the gas limit schedule recommends nothing. -/
theorem getScheduledGasLimit_spec (epoch : Epoch) :
    (∃ entry ∈ config.GAS_LIMIT_SCHEDULE,
        entry.EPOCH ≤ epoch ∧ config.getScheduledGasLimit epoch = some entry.GAS_LIMIT ∧
        ∀ other ∈ config.GAS_LIMIT_SCHEDULE, other.EPOCH ≤ epoch → other.EPOCH ≤ entry.EPOCH) ∨
      ((∀ other ∈ config.GAS_LIMIT_SCHEDULE, epoch < other.EPOCH) ∧
        config.getScheduledGasLimit epoch = none) := by
  unfold getScheduledGasLimit
  rcases latestStarted_spec (·.EPOCH) config.GAS_LIMIT_SCHEDULE epoch with
    ⟨entry, found, member, started, latest⟩ | ⟨found, early⟩
  · exact .inl ⟨entry, member, started, by simp [found], latest⟩
  · exact .inr ⟨early, by simp [found]⟩

/-- An empty gas limit schedule recommends nothing. -/
theorem getScheduledGasLimit_nil (empty : config.GAS_LIMIT_SCHEDULE = []) (epoch : Epoch) :
    config.getScheduledGasLimit epoch = none := by
  rcases getScheduledGasLimit_spec (config := config) epoch with
    ⟨entry, member, -⟩ | ⟨-, found⟩
  · simp [empty] at member
  · exact found

/-- When every entry starts at or after Gloas, the gas limit schedule recommends nothing before it.

So the check of the first epoch of Gloas that EIP-8261 adds changes nothing. -/
theorem getScheduledGasLimit_before_gloas
    (after : ∀ entry ∈ config.GAS_LIMIT_SCHEDULE, config.GLOAS_FORK_EPOCH ≤ entry.EPOCH)
    {epoch : Epoch} (before : epoch < config.GLOAS_FORK_EPOCH) :
    config.getScheduledGasLimit epoch = none := by
  rcases getScheduledGasLimit_spec (config := config) epoch with
    ⟨entry, member, started, -⟩ | ⟨-, found⟩
  · have := after entry member
    simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at before started this
    omega
  · exact found

/-- When the entries have distinct epochs, their order does not change the recommendation. -/
theorem getScheduledGasLimit_perm {other : Config}
    (perm : config.GAS_LIMIT_SCHEDULE.Perm other.GAS_LIMIT_SCHEDULE)
    (distinct : (config.GAS_LIMIT_SCHEDULE.map (·.EPOCH)).Nodup) (epoch : Epoch) :
    config.getScheduledGasLimit epoch = other.getScheduledGasLimit epoch := by
  unfold getScheduledGasLimit
  rw [latestStarted_perm perm distinct]

/-- The rules that a valid gas limit schedule meets, and no others.

No two entries share a first epoch, and each entry starts at or after the first epoch of Gloas. -/
theorem gasLimitScheduleValid_iff :
    config.gasLimitScheduleValid = true ↔
      (config.GAS_LIMIT_SCHEDULE.map (·.EPOCH)).Nodup ∧
        ∀ entry ∈ config.GAS_LIMIT_SCHEDULE, config.GLOAS_FORK_EPOCH ≤ entry.EPOCH := by
  simp [gasLimitScheduleValid, List.all_eq_true]

/-- The blob schedule of the mainnet configuration meets the rules of Fulu. -/
theorem blobScheduleValid_mainnet : mainnet.blobScheduleValid .mainnet = true := by decide

/-- The blob schedule of the minimal configuration meets the rules of Fulu. -/
theorem blobScheduleValid_minimal : minimal.blobScheduleValid .minimal = true := by decide

/-- The gas limit schedule of the mainnet configuration meets the rules of Gloas. -/
theorem gasLimitScheduleValid_mainnet : mainnet.gasLimitScheduleValid = true := by decide

/-- The gas limit schedule of the minimal configuration meets the rules of Gloas. -/
theorem gasLimitScheduleValid_minimal : minimal.gasLimitScheduleValid = true := by decide

/-- The blob schedule of the Sepolia configuration meets the rules of Fulu. -/
theorem blobScheduleValid_sepolia : sepolia.blobScheduleValid .mainnet = true := by decide

/-- The gas limit schedule of the Sepolia configuration meets the rules of Gloas. -/
theorem gasLimitScheduleValid_sepolia : sepolia.gasLimitScheduleValid = true := by decide

/-- The blob schedule of the Hoodi configuration meets the rules of Fulu. -/
theorem blobScheduleValid_hoodi : hoodi.blobScheduleValid .mainnet = true := by decide

/-- The gas limit schedule of the Hoodi configuration meets the rules of Gloas. -/
theorem gasLimitScheduleValid_hoodi : hoodi.gasLimitScheduleValid = true := by decide

end Config

end EthLib.Consensus
