module

public import EthLib.Consensus.Proofs.LightClient.Execution
public import EthLib.Serialization.Proofs.Ssz.BranchRandomOracle

/-!
# Proofs: two execution headers or block hashes of one body root in the random oracle model

An adversary wins with two different execution headers whose branches climb to one body root.

Each branch climbs from node 25, as the light client check does from Capella to Fulu.

The Capella light client sync protocol sets node 25, §Constants.

At a fork from Deneb, a slot from Deneb climbs from the whole header.

An earlier slot from Capella climbs from the header cut to the fields of Capella, also at node 25.

No theorem covers a pair with one header of each kind.

Every hash of the experiment is an oracle call.

From Gloas, two valid headers at one index, with one body root and different block hashes, win.

They win the branch experiment, run with SHA-256 as the node hash.

Source: Bellare and Rogaway, "Random Oracles are Practical", CCS 1993, section 2, "Oracles".

<https://cseweb.ucsd.edu/~mihir/papers/ro.pdf>
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Serialization.Ssz.RandomOracle
open OracleComp OracleSpec ENNReal
open Cryptography.Merkle.RandomOracle (Collision experimentWith experimentWith_queryBound
  prEvent_experimentWith_le)

variable {preset : Preset} {fork : Fork}

/-- What the adversary outputs: one body root, and two execution headers with a branch each. -/
structure ExecutionClaim (preset : Preset) (fork : Fork) where
  /-- The body root that both branches must reach. -/
  root : Root
  /-- The first execution payload header. -/
  first : ExecutionPayloadHeader preset fork
  /-- The nodes of the branch of the first header, from its root up. -/
  firstBranch : List Bytes32
  /-- The second execution payload header. -/
  second : ExecutionPayloadHeader preset fork
  /-- The nodes of the branch of the second header, from its root up. -/
  secondBranch : List Bytes32

/-- What the execution experiment reports: the claim, the roots of both headers and the climbs.

The climbs are absent when a root cannot be read as one node. -/
structure ExecutionOutcome (preset : Preset) (fork : Fork) where
  /-- The body root, the two headers and their branches. -/
  claim : ExecutionClaim preset fork
  /-- The two headers as values, with their roots under the oracle. -/
  roots : Outcome
  /-- The index, the two leaves, the climbed nodes and their roots. -/
  climbs : Option BranchOutcome

/-- The extraction for execution headers.

It roots both headers as the whole-value experiment does, then climbs both branches. -/
def extractExecution (claim : ExecutionClaim preset fork) :
    OracleComp HashOracle (ExecutionOutcome preset fork) := do
  -- Each root is computed with the oracle, and every hash input of both is queried again.
  let roots ← extract (SszType.desc (ExecutionPayloadHeader preset fork))
    (SszType.toValue claim.first) (SszType.toValue claim.second)
  let climbs ← (match roots.firstRoot >>= toChunk, roots.secondRoot >>= toChunk with
    | .ok firstLeaf, .ok secondLeaf => do
      -- Node 25 is at depth 4 and has index 9 among the nodes of its depth.
      --
      -- Capella light client sync protocol, §Constants.
      let climbs ← extractBranches queryHash (Nat.log2 EXECUTION_PAYLOAD_GINDEX)
        { index := EXECUTION_PAYLOAD_GINDEX % 2 ^ Nat.log2 EXECUTION_PAYLOAD_GINDEX
          firstLeaf
          firstBranch := claim.firstBranch
          secondLeaf
          secondBranch := claim.secondBranch }
      pure (some climbs)
    | _, _ => pure none)
  return { claim, roots, climbs }

/-- The adversary wins: two different execution headers whose branches climb to the body root.

Each branch has one node per level below node 25. -/
def ExecutionWins (outcome : ExecutionOutcome preset fork) : Prop :=
  outcome.claim.first ≠ outcome.claim.second ∧
    outcome.claim.firstBranch.length = Nat.log2 EXECUTION_PAYLOAD_GINDEX ∧
    outcome.claim.secondBranch.length = Nat.log2 EXECUTION_PAYLOAD_GINDEX ∧
    ∃ climbs, outcome.climbs = some climbs ∧
      climbs.firstRoot = .ok outcome.claim.root ∧ climbs.secondRoot = .ok outcome.claim.root

/-- A replayed winning execution extraction exposes a collision of the cache.

Two different leaves that climb to one body root give the collision of the two climbs.

One leaf for two different headers gives the collision of the whole-value experiment. -/
theorem collision_of_extractExecution [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    {cache : HashOracle.QueryCache} {claim : ExecutionClaim preset fork}
    {outcome : ExecutionOutcome preset fork}
    (hrun : simulateQ cache.toPartialImpl (extractExecution claim) = some outcome)
    (hwins : ExecutionWins outcome) : Collision cache := by
  simp only [extractExecution, simulateQ_bind] at hrun
  obtain ⟨roots, hroots, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨climbs, hclimbs, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  simp only [simulateQ_pure] at hrun
  cases hrun
  obtain ⟨differ, firstLong, secondLong, climbed, present, firstClimbed, secondClimbed⟩ := hwins
  dsimp only at differ firstLong secondLong present firstClimbed secondClimbed
  subst present
  split at hclimbs
  · rename_i firstLeaf secondLeaf hfirstLeaf hsecondLeaf
    simp only [simulateQ_bind, simulateQ_pure] at hclimbs
    obtain ⟨_, hbranches, hclimbs⟩ := Option.bind_eq_some_iff.mp hclimbs
    cases hclimbs
    -- The climbs start from the two leaves that the extraction read.
    obtain ⟨f, hf⟩ := cache.exists_agreesWithFn
    have hout := cache.evalWithAnswerFn_eq_of_agreesWithFn hf _ hbranches
    simp only [extractBranches, evalWithAnswerFn_bind, evalWithAnswerFn_climbBranchM,
      evalWithAnswerFn_pure] at hout
    subst hout
    by_cases sameLeaf : firstLeaf = secondLeaf
    · -- One leaf roots both headers, so the whole-value experiment wins.
      subst sameLeaf
      -- The extraction of the values reports the two headers it was given.
      have reported := cache.evalWithAnswerFn_eq_of_agreesWithFn hf _ hroots
      rw [evalWithAnswerFn_extract] at reported
      subst reported
      refine collision_of_extract hroots ⟨LawfulSszType.wellFormed, ?_, ?_, ?_, ?_, ?_,
        ⟨firstLeaf.toArray⟩, eq_ok_of_bind_toChunk hfirstLeaf,
        eq_ok_of_bind_toChunk hsecondLeaf⟩
      · exact LawfulSszType.fits _
      · exact LawfulSszType.fits _
      · exact ExecutionPayloadHeader.commitmentSized _
      · exact ExecutionPayloadHeader.commitmentSized _
      · -- Two different headers are two different values.
        intro same
        have read := congrArg (SszType.ofValue (α := ExecutionPayloadHeader preset fork)) same
        rw [LawfulSszType.ofValue_toValue, LawfulSszType.ofValue_toValue] at read
        exact differ (Except.ok.inj read)
    · -- Two different leaves climb to one body root, so the climbs collide.
      exact collision_of_extractBranches hbranches ⟨sameLeaf, firstLong, secondLong, _,
        firstClimbed, secondClimbed⟩
  · simp only [simulateQ_pure] at hclimbs
    cases hclimbs

/-- An upper bound on the hashes that the root of an execution payload header takes at a fork.

The type has a count at every fork, so the default of 0 is never read. -/
def headerHashBound (preset : Preset) (fork : Fork) : Nat :=
  (SszType.desc (ExecutionPayloadHeader preset fork)).hashBound.getD 0

/-- The type of an execution payload header has a count of hashes at every fork.

No field of the header is a progressive list. -/
theorem hashBound_executionPayloadHeader :
    (SszType.desc (ExecutionPayloadHeader preset fork)).hashBound =
      some (headerHashBound preset fork) :=
  (Option.getD_of_ne_none (Option.ne_none_iff_isSome.mpr (by cases fork <;> rfl)) 0).symm

/-- At mainnet, the root of an execution payload header before Deneb takes at most 23 hashes.

The 14 field roots, 15 from Capella, pad to 16 leaves, which take 15 hashes.

The logs bloom of 256 bytes takes 7, and the extra data 1 for its length.

The Bellatrix and Capella beacon chain specifications give the fields, §ExecutionPayloadHeader.

The Bellatrix one sets the logs bloom, §Presets, Execution. -/
private theorem headerHashBound_mainnet_of_lt_dencun (beforeDeneb : fork < .dencun) :
    headerHashBound .mainnet fork = 23 := by
  cases fork <;> first | decide +kernel | exact absurd beforeDeneb (by decide)

/-- At mainnet, the root of an execution payload header from Deneb takes at most 39 hashes.

The 17 field roots pad to 32 leaves, which take 31 hashes.

The logs bloom of 256 bytes takes 7, and the extra data 1 for its length.

The Deneb beacon chain specification gives the fields, §ExecutionPayloadHeader.

The Bellatrix one sets the logs bloom, §Presets, Execution. -/
private theorem headerHashBound_mainnet_of_dencun_le (deneb : .dencun ≤ fork) :
    headerHashBound .mainnet fork = 39 := by
  cases fork <;> first | decide +kernel | exact absurd deneb (by decide)

/-- The extraction makes at most four times the count of the header type in calls, plus 8.

The four counts cover the two roots and their rehashes, and the 8 calls the climbed nodes. -/
theorem extractExecution_queryBound (claim : ExecutionClaim preset fork) :
    IsQueryBoundP (extractExecution claim) (fun _ => True)
      (4 * headerHashBound preset fork + 8) := by
  unfold extractExecution
  refine (isQueryBoundP_bind (extract_queryBound hashBound_executionPayloadHeader _ _) fun _ _ =>
    isQueryBoundP_bind (n := 2 * Nat.log2 EXECUTION_PAYLOAD_GINDEX) (m := 0) ?_
      fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp [EXECUTION_PAYLOAD_GINDEX])
  split
  · exact (isQueryBoundP_bind (extractBranches_queryBound _ _) fun _ _ =>
      isQueryBoundP_pure _ _ 0).mono (by omega)
  · exact isQueryBoundP_pure _ _ _

/-- An adversary that outputs two execution headers wins with probability at most `Q^2 / N`.

`Q` bounds the oracle calls of the whole experiment, repeats included, and `N` counts the digests.

The oracle cache starts empty, and the adversary's private sampling is not counted. -/
theorem prEvent_executionWins_le [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    (adversary : OracleComp (unifSpec + HashOracle) (ExecutionClaim preset fork)) {Q : Nat}
    (hQ : IsQueryBoundP (experimentWith extractExecution adversary)
      (fun t => t.isRight = true) Q) :
    Pr{let z ← (simulateQ HashOracle.romImpl (experimentWith extractExecution adversary)).run ∅}[
      ExecutionWins z.1] ≤ Q * ((Q : ℝ≥0∞) / Nat.card Hash32) :=
  -- Each win exposes two different queried inputs with one answer, so the birthday bound applies.
  prEvent_experimentWith_le extractExecution ExecutionWins collision_of_extractExecution
    adversary hQ

/-- The same bound for an adversary of `q` oracle calls and 32 uniform bytes per answer.

A win has probability at most `(q + 4 * n + 8)^2 / 2^256`, with `n` the count of the header type. -/
theorem prEvent_executionWins_le_of_adversary [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    (adversary : OracleComp (unifSpec + HashOracle) (ExecutionClaim preset fork)) {q : Nat}
    (hq : IsQueryBoundP adversary (fun t => t.isRight = true) q) :
    Pr{let z ← (simulateQ HashOracle.romImpl (experimentWith extractExecution adversary)).run ∅}[
      ExecutionWins z.1] ≤ (q + 4 * headerHashBound preset fork + 8 : Nat) *
        (((q + 4 * headerHashBound preset fork + 8 : Nat) : ℝ≥0∞) / 2 ^ 256) := by
  have bound := prEvent_executionWins_le (Q := q + 4 * headerHashBound preset fork + 8) adversary
    ((experimentWith_queryBound hq extractExecution_queryBound).mono (by omega))
  rw [Cryptography.Merkle.RandomOracle.card_bytes32, Nat.cast_pow, Nat.cast_ofNat] at bound
  exact bound

/-- At mainnet before Deneb, a win has probability at most `(q + 100)^2 / 2^256`.

A header root then takes at most 23 hashes, and the adversary makes at most `q` calls. -/
theorem prEvent_executionWins_le_mainnet_of_lt_dencun
    -- The fork of the headers is before Deneb.
    (beforeDeneb : fork < .dencun)
    -- An adversary that outputs a claim of two execution headers, as at mainnet.
    (adversary : OracleComp (unifSpec + HashOracle) (ExecutionClaim .mainnet fork)) {q : Nat}
    -- The adversary makes at most `q` oracle calls, its private sampling aside.
    (hq : IsQueryBoundP adversary (fun t => t.isRight = true) q) :
    -- The cache of the oracle starts empty, and each answer is 32 uniform bytes.
    Pr{let z ← (simulateQ HashOracle.romImpl (experimentWith extractExecution adversary)).run ∅}[
      -- A win has probability at most `(q + 100)^2 / 2^256`.
      ExecutionWins z.1] ≤ (q + 100 : Nat) * (((q + 100 : Nat) : ℝ≥0∞) / 2 ^ 256) := by
  have bound := prEvent_executionWins_le_of_adversary adversary hq
  rw [headerHashBound_mainnet_of_lt_dencun beforeDeneb] at bound
  exact bound

/-- At mainnet from Deneb, a win has probability at most `(q + 164)^2 / 2^256`.

A header root then takes at most 39 hashes, and the adversary makes at most `q` calls. -/
theorem prEvent_executionWins_le_mainnet_of_dencun_le
    -- The fork of the headers is Deneb or later.
    (deneb : .dencun ≤ fork)
    -- An adversary that outputs a claim of two execution headers, as at mainnet.
    (adversary : OracleComp (unifSpec + HashOracle) (ExecutionClaim .mainnet fork)) {q : Nat}
    -- The adversary makes at most `q` oracle calls, its private sampling aside.
    (hq : IsQueryBoundP adversary (fun t => t.isRight = true) q) :
    -- The cache of the oracle starts empty, and each answer is 32 uniform bytes.
    Pr{let z ← (simulateQ HashOracle.romImpl (experimentWith extractExecution adversary)).run ∅}[
      -- A win has probability at most `(q + 164)^2 / 2^256`.
      ExecutionWins z.1] ≤ (q + 164 : Nat) * (((q + 164 : Nat) : ℝ≥0∞) / 2 ^ 256) := by
  have bound := prEvent_executionWins_le_of_adversary adversary hq
  rw [headerHashBound_mainnet_of_dencun_le deneb] at bound
  exact bound

/-- With SHA-256 as the answer table, a win is two different headers whose branches are valid. -/
theorem executionWins_sha256_iff [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    -- A claim: a body root, and two execution headers with a branch each.
    {claim : ExecutionClaim preset fork} :
    -- With SHA-256 as the answer table, a win means the following.
    ExecutionWins (evalWithAnswerFn sha256Answers (extractExecution claim)) ↔
      -- The two headers differ.
      claim.first ≠ claim.second ∧
      -- The first header has the root `firstLeaf`.
      ∃ firstLeaf secondLeaf,
        SszType.hashTreeRoot claim.first = .ok firstLeaf ∧
        -- The second header has the root `secondLeaf`.
        SszType.hashTreeRoot claim.second = .ok secondLeaf ∧
        -- The first branch climbs from the first root, at node 25, to the body root.
        isValidMerkleBranch firstLeaf claim.firstBranch (Nat.log2 EXECUTION_PAYLOAD_GINDEX)
          (EXECUTION_PAYLOAD_GINDEX % 2 ^ Nat.log2 EXECUTION_PAYLOAD_GINDEX) claim.root = true ∧
        -- The second branch climbs from the second root, at node 25, to the body root.
        isValidMerkleBranch secondLeaf claim.secondBranch (Nat.log2 EXECUTION_PAYLOAD_GINDEX)
          (EXECUTION_PAYLOAD_GINDEX % 2 ^ Nat.log2 EXECUTION_PAYLOAD_GINDEX) claim.root =
            true := by
  -- With SHA-256 as the table, each leaf is the root of its header.
  have read : ∀ header : ExecutionPayloadHeader preset fork,
      Bind.bind (m := Except Err) (hashTreeRootM (Hasher.ofHash (m := Id)
        (tableHash sha256Answers)) (SszType.desc (ExecutionPayloadHeader preset fork))
          (SszType.toValue header)).run toChunk = SszType.hashTreeRoot header := by
    intro header
    rw [tableHash_sha256Answers, ofHash_sha256, SszType.hashTreeRoot_eq]
    rfl
  simp only [extractExecution, evalWithAnswerFn_bind, evalWithAnswerFn_extract, read]
  generalize SszType.hashTreeRoot claim.first = first
  generalize SszType.hashTreeRoot claim.second = second
  -- Without both leaves the extraction climbs nothing, and the check has no leaf to climb from.
  cases first with
  | error => simp [ExecutionWins]
  | ok firstLeaf =>
    cases second with
    | error => simp [ExecutionWins]
    | ok secondLeaf =>
      -- The climbs, run with the SHA-256 table, are the climbs of the check.
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, extractBranches,
        evalWithAnswerFn_climbBranchM, tableHash_sha256Answers]
      simp only [ExecutionWins, Option.some.injEq, exists_eq_left', Except.ok.injEq,
        isValidMerkleBranch_eq_true_iff, toChunk_ok_iff]
      -- A branch of 4 nodes keeps all of them, so the extraction climbs the whole branch.
      constructor
      · rintro ⟨differ, firstCount, secondCount, firstClimbed, secondClimbed⟩
        rw [List.take_of_length_le firstCount.le] at firstClimbed
        rw [List.take_of_length_le secondCount.le] at secondClimbed
        exact ⟨differ, _, _, rfl, rfl, ⟨firstCount, firstClimbed⟩, secondCount, secondClimbed⟩
      · rintro ⟨differ, _, _, rfl, rfl, ⟨firstCount, firstClimbed⟩, secondCount, secondClimbed⟩
        refine ⟨differ, firstCount, secondCount, ?_, ?_⟩
        · rw [List.take_of_length_le firstCount.le]
          exact firstClimbed
        · rw [List.take_of_length_le secondCount.le]
          exact secondClimbed

/-- Two valid headers with one body root and different execution headers win, with SHA-256. -/
theorem executionWins_of_isValidLightClientHeader [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    {config : Config}
    -- The fork is Capella or later.
    (capella : .shapella ≤ fork)
    -- The fork is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    {first second : LightClientHeader preset fork}
    -- The first header is valid.
    (firstValid : isValidLightClientHeader config first = .ok true)
    -- The second header is valid.
    (secondValid : isValidLightClientHeader config second = .ok true)
    -- The slot of the first header is from the Capella fork epoch on.
    (firstStarted : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset first.beacon.slot)
    -- The slot of the second header is from the Capella fork epoch on.
    (secondStarted : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset second.beacon.slot)
    -- At Deneb or later, the slot of the first header is from the Deneb fork epoch on.
    (firstFull : .dencun ≤ fork →
      config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset first.beacon.slot)
    -- At Deneb or later, the slot of the second header is from the Deneb fork epoch on.
    (secondFull : .dencun ≤ fork →
      config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset second.beacon.slot)
    -- The two headers have one body root.
    (sameRoot : first.beacon.bodyRoot = second.beacon.bodyRoot)
    -- Their execution headers differ.
    (differ : first.execution ⟨capella, beforeGloas⟩ ≠ second.execution ⟨capella, beforeGloas⟩) :
    -- With SHA-256 answers, the claim of the two headers and their branches wins.
    ExecutionWins (evalWithAnswerFn sha256Answers (extractExecution
      { root := first.beacon.bodyRoot
        first := first.execution ⟨capella, beforeGloas⟩
        firstBranch := (first.executionBranch capella).toList
        second := second.execution ⟨capella, beforeGloas⟩
        secondBranch := (second.executionBranch capella).toList })) := by
  -- Each header climbs from its execution root, which is the root of its execution header.
  obtain ⟨firstLeaf, firstRead, firstClimbs⟩ :=
    isValidLightClientHeader_executionBranch capella beforeGloas firstValid firstStarted
  obtain ⟨firstRoot, firstRooted, firstExecution⟩ :=
    getLcExecutionRoot_execution capella beforeGloas firstStarted firstFull
  rw [firstExecution, Except.ok.injEq] at firstRead
  subst firstRead
  obtain ⟨secondLeaf, secondRead, secondClimbs⟩ :=
    isValidLightClientHeader_executionBranch capella beforeGloas secondValid secondStarted
  obtain ⟨secondRoot, secondRooted, secondExecution⟩ :=
    getLcExecutionRoot_execution capella beforeGloas secondStarted secondFull
  rw [secondExecution, Except.ok.injEq] at secondRead
  subst secondRead
  rw [← sameRoot] at secondClimbs
  exact executionWins_sha256_iff.mpr ⟨differ, _, _, firstRooted, secondRooted, firstClimbs,
    secondClimbs⟩

/-- The claim of the execution experiment at Capella for two headers of a fork from Deneb to Fulu.

It holds the body root of the first header, and each execution header cut to Capella.

Each cut comes with the branch of its header. -/
def capellaClaim (deneb : .dencun ≤ fork) (beforeGloas : fork < .glamsterdam)
    (headers : LightClientHeader preset fork × LightClientHeader preset fork) :
    ExecutionClaim preset .shapella :=
  { root := headers.1.beacon.bodyRoot
    first :=
      (headers.1.execution ⟨Nat.le_trans (by decide) deneb, beforeGloas⟩).toCapella
        (Nat.le_trans (by decide) deneb)
    firstBranch := (headers.1.executionBranch (Nat.le_trans (by decide) deneb)).toList
    second :=
      (headers.2.execution ⟨Nat.le_trans (by decide) deneb, beforeGloas⟩).toCapella
        (Nat.le_trans (by decide) deneb)
    secondBranch := (headers.2.executionBranch (Nat.le_trans (by decide) deneb)).toList }

/-- Two valid headers before Deneb, of one body root and different execution headers, win. -/
theorem executionWins_of_isValidLightClientHeader_capella
    -- The preset gives the logs bloom a nonzero size.
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    {config : Config}
    -- The fork of the headers is Deneb or later.
    (deneb : .dencun ≤ fork)
    -- The fork of the headers is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    -- The two headers have that fork.
    {first second : LightClientHeader preset fork}
    -- The first header is valid.
    (firstValid : isValidLightClientHeader config first = .ok true)
    -- The second header is valid.
    (secondValid : isValidLightClientHeader config second = .ok true)
    -- The slot of the first header is from the Capella fork epoch on.
    (firstStarted : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset first.beacon.slot)
    -- The slot of the second header is from the Capella fork epoch on.
    (secondStarted : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset second.beacon.slot)
    -- The slot of the first header is before the Deneb fork epoch.
    (firstEarly : computeEpochAtSlot preset first.beacon.slot < config.DENEB_FORK_EPOCH)
    -- The slot of the second header is before the Deneb fork epoch.
    (secondEarly : computeEpochAtSlot preset second.beacon.slot < config.DENEB_FORK_EPOCH)
    -- The two headers have one body root.
    (sameRoot : first.beacon.bodyRoot = second.beacon.bodyRoot)
    -- Their execution headers differ.
    (differ : first.execution ⟨Nat.le_trans (by decide) deneb, beforeGloas⟩ ≠
      second.execution ⟨Nat.le_trans (by decide) deneb, beforeGloas⟩) :
    -- The claim at Capella, of their Capella forms, wins with SHA-256 as the node hash.
    ExecutionWins (evalWithAnswerFn sha256Answers
      (extractExecution (capellaClaim deneb beforeGloas (first, second)))) := by
  have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) deneb
  -- Each header climbs from its execution root, which is the root of its Capella form.
  --
  -- The Capella form drops both blob gas fields.
  obtain ⟨firstLeaf, firstRead, firstClimbs⟩ :=
    isValidLightClientHeader_executionBranch capella beforeGloas firstValid firstStarted
  obtain ⟨firstRoot, firstRooted, firstExecution⟩ :=
    getLcExecutionRoot_toCapella capella beforeGloas firstStarted firstEarly
  rw [firstExecution, Except.ok.injEq] at firstRead
  subst firstRead
  obtain ⟨secondLeaf, secondRead, secondClimbs⟩ :=
    isValidLightClientHeader_executionBranch capella beforeGloas secondValid secondStarted
  obtain ⟨secondRoot, secondRooted, secondExecution⟩ :=
    getLcExecutionRoot_toCapella capella beforeGloas secondStarted secondEarly
  rw [secondExecution, Except.ok.injEq] at secondRead
  subst secondRead
  rw [← sameRoot] at secondClimbs
  -- Before Deneb both blob gas fields are zero.
  --
  -- So each execution payload header is the upgrade of its Capella form.
  --
  -- Two different execution payload headers therefore have different Capella forms.
  have cutsDiffer : (first.execution ⟨capella, beforeGloas⟩).toCapella capella ≠
      (second.execution ⟨capella, beforeGloas⟩).toCapella capella := by
    intro same
    apply differ
    rw [isValidLightClientHeader_eq_upgrade_toCapella deneb beforeGloas firstValid firstEarly,
      isValidLightClientHeader_eq_upgrade_toCapella deneb beforeGloas secondValid secondEarly, same]
  exact executionWins_sha256_iff.mpr ⟨cutsDiffer, _, _, firstRooted, secondRooted, firstClimbs,
    secondClimbs⟩

/-- The bound of the experiment at Capella for an adversary that outputs two headers. -/
theorem prEvent_executionWins_capellaClaim_le [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    -- The fork of the headers is Deneb or later.
    (deneb : .dencun ≤ fork)
    -- The fork of the headers is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    -- An adversary that outputs two light client headers, whose Capella forms make the claim.
    (adversary : OracleComp (unifSpec + HashOracle)
      (LightClientHeader preset fork × LightClientHeader preset fork)) {q : Nat}
    -- It makes at most `q` hash queries, its private sampling aside.
    (hq : IsQueryBoundP adversary (fun t => t.isRight = true) q) :
    -- The cache of the oracle starts empty, and `n` bounds the hashes of a Capella header root.
    Pr{let z ← (simulateQ HashOracle.romImpl (experimentWith extractExecution
        (capellaClaim deneb beforeGloas <$> adversary))).run ∅}[
      -- A win has probability at most `(q + 4 * n + 8)^2 / 2^256`.
      ExecutionWins z.1] ≤ (q + 4 * headerHashBound preset .shapella + 8 : Nat) *
        (((q + 4 * headerHashBound preset .shapella + 8 : Nat) : ℝ≥0∞) / 2 ^ 256) :=
  -- Cutting the headers makes no oracle call.
  prEvent_executionWins_le_of_adversary _ (by
    rw [map_eq_bind_pure_comp]
    exact (isQueryBoundP_bind hq fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega))

/-- At mainnet, a win of the claim at Capella has probability at most `(q + 100)^2 / 2^256`.

It needs a fork from Deneb to Fulu, and the adversary to make at most `q` hash queries. -/
theorem prEvent_executionWins_capellaClaim_le_mainnet
    -- The fork of the headers is Deneb or later.
    (deneb : .dencun ≤ fork)
    -- The fork of the headers is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    -- An adversary that outputs two light client headers, as at mainnet.
    (adversary : OracleComp (unifSpec + HashOracle)
      (LightClientHeader .mainnet fork × LightClientHeader .mainnet fork)) {q : Nat}
    -- It makes at most `q` hash queries, its private sampling aside.
    (hq : IsQueryBoundP adversary (fun t => t.isRight = true) q) :
    -- The cache of the oracle starts empty, and the claim holds the Capella forms of the headers.
    Pr{let z ← (simulateQ HashOracle.romImpl (experimentWith extractExecution
        (capellaClaim deneb beforeGloas <$> adversary))).run ∅}[
      -- A win has probability at most `(q + 100)^2 / 2^256`.
      ExecutionWins z.1] ≤ (q + 100 : Nat) * (((q + 100 : Nat) : ℝ≥0∞) / 2 ^ 256) := by
  have bound := prEvent_executionWins_capellaClaim_le deneb beforeGloas adversary hq
  rw [headerHashBound_mainnet_of_lt_dencun (by decide)] at bound
  exact bound

/-- Two valid headers of a fork from Gloas, with one body root and different block hashes, win. -/
theorem branchWins_of_isValidLightClientHeader {config : Config}
    -- The fork of the headers is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {first second : LightClientHeader preset fork}
    -- The first header is valid.
    (firstValid : isValidLightClientHeader config first = .ok true)
    -- The second header is valid.
    (secondValid : isValidLightClientHeader config second = .ok true)
    -- The slot of the first header is from the Capella fork epoch on.
    (firstStarted : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset first.beacon.slot)
    -- The slot of the second header is from the Capella fork epoch on.
    (secondStarted : config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset second.beacon.slot)
    -- Both slots give one block hash index.
    (sameIndex : executionBlockHashGindexAtSlot (preset := preset) config first.beacon.slot =
      executionBlockHashGindexAtSlot (preset := preset) config second.beacon.slot)
    -- The two headers have one body root.
    (sameRoot : first.beacon.bodyRoot = second.beacon.bodyRoot)
    -- Their block hashes differ.
    (differ : first.executionBlockHash gloas ≠ second.executionBlockHash gloas) :
    -- The branch experiment is won at the depth of that index.
    BranchWins
      (Nat.log2 (executionBlockHashGindexAtSlot (preset := preset) config first.beacon.slot))
      -- It runs with SHA-256 as the node hash, at that depth.
      (extractBranches (m := Id) Cryptography.Hash.Sha256.hash
        (Nat.log2 (executionBlockHashGindexAtSlot (preset := preset) config first.beacon.slot))
        -- The claim is the two block hashes and their normalized branches at that index.
        (normalizedClaim
          (executionBlockHashGindexAtSlot (preset := preset) config first.beacon.slot)
          (first.executionBlockHash gloas)
          (first.executionBranch (Nat.le_trans (by decide) gloas)).toList
          (second.executionBlockHash gloas)
          (second.executionBranch (Nat.le_trans (by decide) gloas)).toList)).run := by
  -- Each header passes the normalized check at the index of its slot.
  have firstClimbs := isValidLightClientHeader_blockHashBranch gloas firstValid
    (.inr (.inr firstStarted))
  have secondClimbs := isValidLightClientHeader_blockHashBranch gloas secondValid
    (.inr (.inr secondStarted))
  rw [← sameIndex, ← sameRoot] at secondClimbs
  exact branchWins_of_isValidNormalizedMerkleBranch
    (two_le_executionBlockHashGindexAtSlot config _) differ firstClimbs secondClimbs

end EthLib.Consensus
