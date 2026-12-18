module

public import EthLib.Execution.History.HeaderProof
public import EthLib.Serialization.Proofs.Ssz.Merkle.Branch
public import EthLib.Serialization.Proofs.Ssz.Type.PathSteps
public import EthLib.Serialization.Proofs.Ssz.Merkle.MultiproofPositions
import EthLib.Base.Proofs.CodeInjective
import EthLib.Base.Except

/-!
# Proofs: the header proofs of history files

Two proofs of one place that pass open one block hash.

Two that open different hashes there name a SHA-256 collision, which a search returns.

The epoch check passes exactly when the file starts an epoch whose root it matches.
-/

@[expose] public section

namespace EthLib.Execution.History

open EthLib.Base
open EthLib.Serialization
open EthLib.Serialization.Ssz

/-- Two errors with one code come from one constructor. -/
theorem HeaderProofError.code_injective (e₁ e₂ : HeaderProofError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective HeaderProofError.code

/-- The accumulator check passes exactly when the epoch of the block has a trusted root.

The branch must also climb from the hash, at the place of the block, to that root. -/
theorem verifyAccumulatorProof_eq_ok_iff {roots : HistoryRoots} {blockHash : Hash32}
    {number : Nat} {proof : BlockProofHistoricalHashesAccumulator} :
    verifyAccumulatorProof roots blockHash number proof = .ok () ↔
      ∃ root, roots.epochRoots[number / EPOCH_SIZE]? = some root ∧
        isValidMerkleBranch blockHash proof.toList ACCUMULATOR_PROOF_DEPTH
          (accumulatorProofIndex (number % EPOCH_SIZE)) root = true := by
  unfold verifyAccumulatorProof
  cases hroot : roots.epochRoots[number / EPOCH_SIZE]? with
  | none => simp [hroot, throw, throwThe, MonadExceptOf.throw]
  | some root =>
    by_cases valid : isValidMerkleBranch blockHash proof.toList ACCUMULATOR_PROOF_DEPTH
        (accumulatorProofIndex (number % EPOCH_SIZE)) root = true <;>
      simp [hroot, valid, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- Two proofs of one block number that pass against one set of roots open one block hash. -/
theorem verifyAccumulatorProof_binding {roots : HistoryRoots} {blockHash other : Hash32}
    -- These are the block number and the two proofs.
    {number : Nat} {proof otherProof : BlockProofHistoricalHashesAccumulator}
    -- The first proof passes for the hash `blockHash` at that number.
    (first : verifyAccumulatorProof roots blockHash number proof = .ok ())
    -- The second proof passes for the hash `other` at that number.
    (second : verifyAccumulatorProof roots other number otherProof = .ok ()) :
    -- The two proofs open one block hash.
    blockHash = other ∨
      -- Or the search over the two climbs in the epoch names a SHA-256 collision.
      BranchCollision
        (2 ^ ACCUMULATOR_PROOF_DEPTH + accumulatorProofIndex (number % EPOCH_SIZE))
        blockHash other proof.toList otherProof.toList := by
  obtain ⟨root, hroot, valid⟩ := verifyAccumulatorProof_eq_ok_iff.mp first
  obtain ⟨root', hroot', valid'⟩ := verifyAccumulatorProof_eq_ok_iff.mp second
  rw [hroot] at hroot'
  cases hroot'
  -- The place of the block sits below `2^15`, so its generalized index has depth 15.
  have below : accumulatorProofIndex (number % EPOCH_SIZE) < 2 ^ ACCUMULATOR_PROOF_DEPTH := by
    have := Nat.mod_lt number (show 0 < EPOCH_SIZE by decide)
    simp only [accumulatorProofIndex, ACCUMULATOR_PROOF_DEPTH, EPOCH_SIZE, MAX_ERA1_BLOCKS]
      at this ⊢
    omega
  have reduced : (2 ^ ACCUMULATOR_PROOF_DEPTH + accumulatorProofIndex (number % EPOCH_SIZE))
      % 2 ^ ACCUMULATOR_PROOF_DEPTH = accumulatorProofIndex (number % EPOCH_SIZE) := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt below]
  rw [← reduced] at valid valid'
  exact isValidMerkleBranch_findBranchCollision (by unfold ACCUMULATOR_PROOF_DEPTH; omega)
    (log2_two_pow_add below) valid valid'

/-- The check through a beacon block passes exactly when both branches climb. -/
theorem verifyBeaconProof_eq_ok_iff {gindex beaconDepth slot : Nat} {trusted : Bytes32}
    -- These are the block hash, the root of the beacon block, and the two branches.
    {blockHash : Hash32} {beaconBlockRoot : Bytes32} {executionBlockProof beaconBlockProof :
      List Bytes32} :
    -- The check through the beacon block passes exactly when both branches climb.
    verifyBeaconProof gindex blockHash executionBlockProof beaconBlockRoot beaconBlockProof slot
        beaconDepth trusted = .ok () ↔
      -- The hash climbs to the root of the beacon block, from the node `gindex`.
      isValidMerkleBranch blockHash executionBlockProof (Nat.log2 gindex)
          (gindex % 2 ^ Nat.log2 gindex) beaconBlockRoot = true ∧
        -- That root climbs to the trusted root, from its slot within the period.
        isValidMerkleBranch beaconBlockRoot beaconBlockProof beaconDepth
          (slot % SLOTS_PER_HISTORICAL_ROOT) trusted = true := by
  unfold verifyBeaconProof
  by_cases inner : isValidMerkleBranch blockHash executionBlockProof (Nat.log2 gindex)
      (gindex % 2 ^ Nat.log2 gindex) beaconBlockRoot = true <;>
    by_cases outer : isValidMerkleBranch beaconBlockRoot beaconBlockProof beaconDepth
      (slot % SLOTS_PER_HISTORICAL_ROOT) trusted = true <;>
    simp [inner, outer, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind,
      Except.bind]

/-- Two proofs through beacon blocks of one slot, against one trusted root, open one hash. -/
theorem verifyBeaconProof_binding {gindex beaconDepth slot : Nat} {trusted : Bytes32}
    -- These are the two block hashes, the two roots of beacon blocks, and their branches.
    {blockHash other : Hash32} {beaconBlockRoot otherRoot : Bytes32}
    {executionBlockProof otherExecution beaconBlockProof otherBeacon : List Bytes32}
    -- The generalized index is at least 2.
    (named : 2 ≤ gindex)
    -- The beacon branch has at least 13 levels.
    (deep : 13 ≤ beaconDepth)
    -- The first proof passes for the hash `blockHash`.
    (first : verifyBeaconProof gindex blockHash executionBlockProof beaconBlockRoot
      beaconBlockProof slot beaconDepth trusted = .ok ())
    -- The second proof passes for the hash `other`, at the same slot.
    (second : verifyBeaconProof gindex other otherExecution otherRoot otherBeacon slot beaconDepth
      trusted = .ok ()) :
    -- The two proofs open one block hash.
    blockHash = other ∨
      -- Or the search over the climbs in the beacon block names a SHA-256 collision.
      BranchCollision gindex blockHash other executionBlockProof otherExecution ∨
      -- Or the search over the climbs in the period names a SHA-256 collision.
      BranchCollision (2 ^ beaconDepth + slot % SLOTS_PER_HISTORICAL_ROOT) beaconBlockRoot
        otherRoot beaconBlockProof otherBeacon := by
  obtain ⟨inner, outer⟩ := verifyBeaconProof_eq_ok_iff.mp first
  obtain ⟨inner', outer'⟩ := verifyBeaconProof_eq_ok_iff.mp second
  -- The slot within its period sits below `2^beaconDepth`.
  have below : slot % SLOTS_PER_HISTORICAL_ROOT < 2 ^ beaconDepth := by
    have := Nat.mod_lt slot (show 0 < SLOTS_PER_HISTORICAL_ROOT by decide)
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) deep
    simp only [SLOTS_PER_HISTORICAL_ROOT] at *
    omega
  have reduced : (2 ^ beaconDepth + slot % SLOTS_PER_HISTORICAL_ROOT) % 2 ^ beaconDepth =
      slot % SLOTS_PER_HISTORICAL_ROOT := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt below]
  rw [← reduced] at outer outer'
  have positive : 2 ≤ 2 ^ beaconDepth + slot % SLOTS_PER_HISTORICAL_ROOT := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ beaconDepth by omega)
    omega
  -- First the beacon roots: equal, or a collision in the beacon branches.
  rcases isValidMerkleBranch_findBranchCollision positive (log2_two_pow_add below) outer outer'
    with same | collision
  · subst same
    -- Then the hashes, under one beacon root.
    rcases isValidMerkleBranch_findBranchCollision named rfl inner inner' with same | collision
    · exact .inl same
    · exact .inr (.inl collision)
  · exact .inr (.inr collision)

/-- A typed proof passes exactly when the header reads, and its fork asks for the type.

The proof object must also tie the hash of the header, at its number, to the trusted roots. -/
theorem verifyHeaderProof_eq_ok_iff {config : ChainConfig} {roots : HistoryRoots}
    {header object : ByteArray} {proofType : ProofType} :
    verifyHeaderProof config roots header proofType object = .ok () ↔
      ∃ blockHash number, headerFacts config header = .ok { blockHash, number, proofType } ∧
        verifyProofObject roots blockHash number proofType object = .ok () := by
  unfold verifyHeaderProof
  cases facts : headerFacts config header with
  | error e => simp [bind, Except.bind]
  | ok result =>
    obtain ⟨blockHash, number, expected⟩ := result
    by_cases same : proofType = expected
    · subst same
      simp [bind, Except.bind]
      exact ⟨fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨hb, hn⟩, h⟩ => hb ▸ hn ▸ h⟩
    · simp [same, Ne.symm same, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Two accumulator proofs that pass for one block number open one block hash. -/
theorem verifyProofObject_accumulator_binding {roots : HistoryRoots} {blockHash other : Hash32}
    -- These are the block number, the two proof objects, and the proofs that they read as.
    {number : Nat} {object otherObject : ByteArray}
    {proof otherProof : BlockProofHistoricalHashesAccumulator}
    -- The first object reads as the proof `proof`.
    (decoded : SszType.decode object = .ok proof)
    -- The second object reads as the proof `otherProof`.
    (otherDecoded : SszType.decode otherObject = .ok otherProof)
    -- The first object passes as an accumulator proof for the hash `blockHash`.
    (first : verifyProofObject roots blockHash number .historicalHashesAccumulator object = .ok ())
    -- The second object passes as an accumulator proof for the hash `other`, at the same number.
    (second :
      verifyProofObject roots other number .historicalHashesAccumulator otherObject = .ok ()) :
    -- The two proofs open one block hash.
    blockHash = other ∨
      -- Or the search over the two climbs in the epoch names a SHA-256 collision.
      BranchCollision (2 ^ ACCUMULATOR_PROOF_DEPTH + accumulatorProofIndex (number % EPOCH_SIZE))
        blockHash other proof.toList otherProof.toList := by
  have one : verifyAccumulatorProof roots blockHash number proof = .ok () := by
    simpa [verifyProofObject, decoded, Except.mapError, bind, Except.bind] using first
  have two : verifyAccumulatorProof roots other number otherProof = .ok () := by
    simpa [verifyProofObject, otherDecoded, Except.mapError, bind, Except.bind] using second
  exact verifyAccumulatorProof_binding one two

/-- Two historical roots proofs that pass for one slot open one block hash. -/
theorem verifyProofObject_historicalRoots_binding {roots : HistoryRoots}
    -- These are the two block hashes, their numbers, the two proof objects, and their proofs.
    {blockHash other : Hash32} {number otherNumber : Nat} {object otherObject : ByteArray}
    {proof otherProof : BlockProofHistoricalRoots}
    -- The first object reads as the proof `proof`.
    (decoded : SszType.decode object = .ok proof)
    -- The second object reads as the proof `otherProof`.
    (otherDecoded : SszType.decode otherObject = .ok otherProof)
    -- The two proofs name one slot.
    (sameSlot : proof.slot = otherProof.slot)
    -- The first object passes as a historical roots proof for the hash `blockHash`.
    (first : verifyProofObject roots blockHash number .historicalRoots object = .ok ())
    -- The second object passes as a historical roots proof for the hash `other`.
    (second : verifyProofObject roots other otherNumber .historicalRoots otherObject = .ok ()) :
    -- The two proofs open one block hash.
    blockHash = other ∨
      -- Or the search over the climbs in the beacon block names a SHA-256 collision.
      BranchCollision EXECUTION_PROOF_GINDEX blockHash other proof.executionBlockProof.toList
        otherProof.executionBlockProof.toList ∨
      -- Or the search over the climbs in the period names a SHA-256 collision.
      BranchCollision
        (2 ^ HISTORICAL_ROOTS_PROOF_DEPTH + proof.slot.toNat % SLOTS_PER_HISTORICAL_ROOT)
        proof.beaconBlockRoot otherProof.beaconBlockRoot proof.beaconBlockProof.toList
        otherProof.beaconBlockProof.toList := by
  have one := first
  have two := second
  simp only [verifyProofObject, decoded, otherDecoded, Except.mapError, bind, Except.bind]
    at one two
  obtain ⟨trusted, hroot, one⟩ := bind_ok_iff.mp one
  obtain ⟨trusted', hroot', two⟩ := bind_ok_iff.mp two
  rw [← sameSlot] at hroot' two
  rw [hroot] at hroot'
  cases hroot'
  exact verifyBeaconProof_binding (by decide) (by decide) one two

/-- Two summaries proofs of one node that pass for one slot open one block hash. -/
theorem verifySummariesProof_binding {roots : HistoryRoots} {gindex : Nat}
    -- These are the two block hashes and their summaries proofs.
    {blockHash other : Hash32} {proof otherProof : BlockProofHistoricalSummaries (Nat.log2 gindex)}
    -- The generalized index is at least 2.
    (named : 2 ≤ gindex)
    -- The two proofs name one slot.
    (sameSlot : proof.slot = otherProof.slot)
    -- The first proof passes the summaries check for the hash `blockHash`.
    (first : verifySummariesProof roots gindex blockHash proof = .ok ())
    -- The second proof passes the summaries check for the hash `other`.
    (second : verifySummariesProof roots gindex other otherProof = .ok ()) :
    -- The two proofs open one block hash.
    blockHash = other ∨
      -- Or the search over the climbs in the beacon block names a SHA-256 collision.
      BranchCollision gindex blockHash other proof.executionBlockProof.toList
        otherProof.executionBlockProof.toList ∨
      -- Or the search over the climbs in the period names a SHA-256 collision.
      BranchCollision
        (2 ^ HISTORICAL_SUMMARIES_PROOF_DEPTH + proof.slot.toNat % SLOTS_PER_HISTORICAL_ROOT)
        proof.beaconBlockRoot otherProof.beaconBlockRoot proof.beaconBlockProof.toList
        otherProof.beaconBlockProof.toList := by
  obtain ⟨trusted, hroot, one⟩ := bind_ok_iff.mp first
  obtain ⟨trusted', hroot', two⟩ := bind_ok_iff.mp second
  rw [← sameSlot] at hroot' two
  rw [hroot] at hroot'
  cases hroot'
  exact verifyBeaconProof_binding named (by decide) one two

/-- A proof of type 2, 3 or 4 passes exactly when it reads and passes the summaries check. -/
theorem verifyProofObject_summaries_eq_ok_iff {roots : HistoryRoots} {blockHash : Hash32}
    -- These are the block number, the node, the type and the proof object.
    {number gindex : Nat} {proofType : ProofType} {object : ByteArray}
    -- The type is 2, 3 or 4, and `gindex` is the node of the block hash for that type.
    (typed : proofType = .historicalSummariesCapella ∧ gindex = EXECUTION_PROOF_GINDEX ∨
      proofType = .historicalSummariesDeneb ∧ gindex = EXECUTION_PROOF_GINDEX_DENEB ∨
      proofType = .historicalSummariesGloas ∧ gindex = EXECUTION_PROOF_GINDEX_GLOAS) :
    -- The object passes for its type exactly when it reads as a summaries proof that passes.
    verifyProofObject roots blockHash number proofType object = .ok () ↔
      ∃ proof : BlockProofHistoricalSummaries (Nat.log2 gindex),
        -- The object reads as that proof, the object of the node of its type.
        SszType.decode object = .ok proof ∧
          -- The proof passes the summaries check at that node.
          verifySummariesProof roots gindex blockHash proof = .ok () := by
  -- Each of the three types reads the object as a summaries proof, then checks it.
  have key : ∀ g : Nat, ((SszType.decode (α := BlockProofHistoricalSummaries (Nat.log2 g))
      object).mapError HeaderProofError.ssz >>= fun p => verifySummariesProof roots g blockHash p)
      = .ok () ↔ ∃ proof : BlockProofHistoricalSummaries (Nat.log2 g),
        SszType.decode object = .ok proof ∧
          verifySummariesProof roots g blockHash proof = .ok () :=
    fun g => by
      cases SszType.decode (α := BlockProofHistoricalSummaries (Nat.log2 g)) object <;>
        simp [Except.mapError, bind, Except.bind]
  rcases typed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [verifyProofObject]
    exact key _

/-- A passing e2hs summaries check has a trusted root that the beacon check accepts. -/
private theorem verifyE2hsSummaries_ok {roots : HistoryRoots} {gindex : Nat} {blockHash : Hash32}
    -- These are the proof object and the e2hs summaries proof that it reads as.
    {object : ByteArray} {proof : E2hsBlockProofHistoricalSummaries}
    -- The object reads as the proof `proof`.
    (decoded : SszType.decode object = .ok proof)
    -- The object passes the e2hs summaries check for the hash `blockHash`.
    (h : verifyE2hsSummaries roots gindex blockHash object = .ok ()) :
    -- The period of the slot of the proof has a block summary root `trusted`.
    ∃ trusted, blockSummaryRootAt roots proof.slot.toNat = .ok trusted ∧
      -- The check through the beacon block passes against that root.
      verifyBeaconProof gindex blockHash proof.executionBlockProof.data.toList
        proof.beaconBlockRoot proof.beaconBlockProof.toList proof.slot.toNat
        HISTORICAL_SUMMARIES_PROOF_DEPTH trusted = .ok () := by
  simp only [verifyE2hsSummaries, decoded, Except.mapError, bind, Except.bind] at h
  split at h
  · exact bind_ok_iff.mp h
  · simp at h

/-- Two e2hs summaries proofs of one node that pass for one slot open one block hash. -/
theorem verifyE2hsSummaries_binding {roots : HistoryRoots} {gindex : Nat}
    -- These are the two block hashes, the two proof objects, and the proofs that they read as.
    {blockHash other : Hash32} {object otherObject : ByteArray}
    {proof otherProof : E2hsBlockProofHistoricalSummaries}
    -- The generalized index is at least 2.
    (named : 2 ≤ gindex)
    -- The first object reads as the proof `proof`.
    (decoded : SszType.decode object = .ok proof)
    -- The second object reads as the proof `otherProof`.
    (otherDecoded : SszType.decode otherObject = .ok otherProof)
    -- The two proofs name one slot.
    (sameSlot : proof.slot = otherProof.slot)
    -- The first object passes the e2hs summaries check for the hash `blockHash`.
    (first : verifyE2hsSummaries roots gindex blockHash object = .ok ())
    -- The second object passes the e2hs summaries check for the hash `other`.
    (second : verifyE2hsSummaries roots gindex other otherObject = .ok ()) :
    -- The two proofs open one block hash.
    blockHash = other ∨
      -- Or the search over the climbs in the beacon block names a SHA-256 collision.
      BranchCollision gindex blockHash other proof.executionBlockProof.data.toList
        otherProof.executionBlockProof.data.toList ∨
      -- Or the search over the climbs in the period names a SHA-256 collision.
      BranchCollision
        (2 ^ HISTORICAL_SUMMARIES_PROOF_DEPTH + proof.slot.toNat % SLOTS_PER_HISTORICAL_ROOT)
        proof.beaconBlockRoot otherProof.beaconBlockRoot proof.beaconBlockProof.toList
        otherProof.beaconBlockProof.toList := by
  obtain ⟨trusted, hroot, one⟩ := verifyE2hsSummaries_ok decoded first
  obtain ⟨trusted', hroot', two⟩ := verifyE2hsSummaries_ok otherDecoded second
  rw [← sameSlot] at hroot' two
  rw [hroot] at hroot'
  cases hroot'
  exact verifyBeaconProof_binding named (by decide) one two

/-- The hash of the header at the place `i` of an epoch is node `2^15 + 2 i` of its record list.

So the accumulator proof opens the hash field of the record of the block. -/
theorem accumulatorProofIndex_gindex {i : Nat} (inside : i < EPOCH_SIZE) :
    getGeneralizedIndex (SszType.desc (SszList HeaderRecord MAX_ERA1_BLOCKS))
      [.position i, .field "block_hash"] =
      .ok (2 ^ ACCUMULATOR_PROOF_DEPTH + accumulatorProofIndex i) := by
  -- The list has 8192 records of one chunk each, below the length word at node 2.
  have listed := resolveStep_list (SszType.desc HeaderRecord) 8192 i inside
  have item : (SszType.desc HeaderRecord).itemLength = 32 := rfl
  have leaves : nextPow2 ((8192 * 32 + bytesPerChunk - 1) / bytesPerChunk) = 2 ^ 13 := by
    decide +kernel
  have chunk : i * 32 / bytesPerChunk = i := by
    show i * 32 / 32 = i
    omega
  rw [item, leaves, chunk, gindexConcat_eq (by decide) (by omega)] at listed
  have small : i < 2 ^ 13 := inside
  have log : Nat.log2 (2 ^ 13 + i) = 13 := by
    rw [Nat.log2_eq_iff (by omega)]
    omega
  rw [log] at listed
  have resolved : (SszType.desc (SszList HeaderRecord MAX_ERA1_BLOCKS)).resolveStep
      (.position i) = .ok (2 ^ 14 + i, some (SszType.desc HeaderRecord)) := by
    have sum : 2 * 2 ^ 13 + (2 ^ 13 + i - 2 ^ 13) = 2 ^ 14 + i := by omega
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, sum] at listed
    exact listed
  -- A record has 2 fields, so its block hash is node 2.
  have named : (SszType.desc HeaderRecord).resolveStep (.field "block_hash") =
      .ok (2, some (SszType.desc Hash32)) := by
    have desc : SszType.desc HeaderRecord =
        .container ["block_hash", "total_difficulty"] [SszType.desc Hash32, SszType.desc U256] :=
      rfl
    rw [desc]
    simpa [nextPow2, depthFor] using resolveStep_container ["block_hash", "total_difficulty"]
      [SszType.desc Hash32, SszType.desc U256] "block_hash" 0 _ rfl rfl
  have field := getGeneralizedIndex_step named (getGeneralizedIndex_nil _)
    (gindexConcat_root_right (by omega))
  refine getGeneralizedIndex_step resolved field ?_
  rw [gindexConcat_eq (by omega) (by omega)]
  have two : Nat.log2 2 = 1 := rfl
  rw [two]
  simp only [ACCUMULATOR_PROOF_DEPTH, accumulatorProofIndex]
  congr 1
  omega

/-- A block summary root is read at the period of the slot less the number of historical roots.

A period before the last historical root has none. -/
theorem blockSummaryRootAt_eq_ok_iff {roots : HistoryRoots} {slot : Nat} {root : Bytes32} :
    blockSummaryRootAt roots slot = .ok root ↔
      roots.historicalRoots.size ≤ slot / SLOTS_PER_HISTORICAL_ROOT ∧
        roots.blockSummaryRoots[slot / SLOTS_PER_HISTORICAL_ROOT - roots.historicalRoots.size]? =
          some root := by
  unfold blockSummaryRootAt
  by_cases before : slot / SLOTS_PER_HISTORICAL_ROOT < roots.historicalRoots.size
  · simp [before, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    omega
  · have after : roots.historicalRoots.size ≤ slot / SLOTS_PER_HISTORICAL_ROOT := by omega
    cases hget : roots.blockSummaryRoots[slot / SLOTS_PER_HISTORICAL_ROOT -
        roots.historicalRoots.size]? with
    | none => simp [before, after, hget, throw, throwThe, MonadExceptOf.throw]
    | some r =>
      simp [before, after, hget, pure, Except.pure, eq_comm]

/-- Two summaries proof objects of one type, 2, 3 or 4, that pass for one slot open one hash. -/
theorem verifyProofObject_summaries_binding {roots : HistoryRoots} {blockHash other : Hash32}
    -- These are the numbers, the node, the type, the two proof objects, and their proofs.
    {number otherNumber gindex : Nat} {proofType : ProofType} {object otherObject : ByteArray}
    {proof otherProof : BlockProofHistoricalSummaries (Nat.log2 gindex)}
    -- The type is 2, 3 or 4, and `gindex` is the node of the block hash for that type.
    (typed : proofType = .historicalSummariesCapella ∧ gindex = EXECUTION_PROOF_GINDEX ∨
      proofType = .historicalSummariesDeneb ∧ gindex = EXECUTION_PROOF_GINDEX_DENEB ∨
      proofType = .historicalSummariesGloas ∧ gindex = EXECUTION_PROOF_GINDEX_GLOAS)
    -- The first object reads as the proof `proof`.
    (decoded : SszType.decode object = .ok proof)
    -- The second object reads as the proof `otherProof`.
    (otherDecoded : SszType.decode otherObject = .ok otherProof)
    -- The two proofs name one slot.
    (sameSlot : proof.slot = otherProof.slot)
    -- The first object passes for its type and the hash `blockHash`.
    (first : verifyProofObject roots blockHash number proofType object = .ok ())
    -- The second object passes for the same type and the hash `other`.
    (second : verifyProofObject roots other otherNumber proofType otherObject = .ok ()) :
    -- The two proofs open one block hash.
    blockHash = other ∨
      -- Or the search over the climbs in the beacon block names a SHA-256 collision.
      BranchCollision gindex blockHash other proof.executionBlockProof.toList
        otherProof.executionBlockProof.toList ∨
      -- Or the search over the climbs in the period names a SHA-256 collision.
      BranchCollision
        (2 ^ HISTORICAL_SUMMARIES_PROOF_DEPTH + proof.slot.toNat % SLOTS_PER_HISTORICAL_ROOT)
        proof.beaconBlockRoot otherProof.beaconBlockRoot proof.beaconBlockProof.toList
        otherProof.beaconBlockProof.toList := by
  have named : 2 ≤ gindex := by
    rcases typed with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> subst h <;> decide
  obtain ⟨p, hp, one⟩ := (verifyProofObject_summaries_eq_ok_iff typed).mp first
  obtain ⟨q, hq, two⟩ := (verifyProofObject_summaries_eq_ok_iff typed).mp second
  rw [decoded] at hp
  rw [otherDecoded] at hq
  cases hp
  cases hq
  exact verifySummariesProof_binding named sameSlot one two

/-- An ere block without a proof is not tied to the chain.

It serves as a rewrite rule for the check of a block. -/
theorem verifyEreProof_none {config : ChainConfig} {roots : HistoryRoots} {header : ByteArray} :
    verifyEreProof config roots header none = .error .noProof := by
  rfl

/-- A typed proof of an ere block is checked as a typed proof of its header.

It serves as a rewrite rule for the check of a block. -/
theorem verifyEreProof_typed {config : ChainConfig} {roots : HistoryRoots} {header : ByteArray}
    {proofType : ProofType} {object : ByteArray} :
    verifyEreProof config roots header (some (.typed proofType object)) =
      verifyHeaderProof config roots header proofType object := by
  rfl

/-- The unread record of block 0 passes exactly when its fork asks for the accumulator proof.

The record must also hold a typed proof, which passes for the header. -/
theorem verifyEreProof_genesis_eq_ok_iff {config : ChainConfig} {roots : HistoryRoots}
    -- These are the header and the data of the proof record of block 0.
    {header data : ByteArray} :
    -- The check passes exactly when three facts hold.
    verifyEreProof config roots header (some (.genesis data)) = .ok () ↔
      ∃ blockHash number proofType object,
        -- The header reads, and its fork asks for the accumulator proof.
        headerFacts config header =
          .ok { blockHash, number, proofType := .historicalHashesAccumulator } ∧
        -- The record reads as a typed proof.
        readProof 0 { type := PROOF, data } = .ok (.typed proofType object) ∧
        -- That typed proof passes for the header.
        verifyHeaderProof config roots header proofType object = .ok () := by
  unfold verifyEreProof
  cases facts : headerFacts config header with
  | error e => simp [bind, Except.bind]
  | ok result =>
    obtain ⟨blockHash, number, expected⟩ := result
    by_cases acc : expected = .historicalHashesAccumulator
    · subst acc
      cases hr : readProof 0 ⟨PROOF, data⟩ with
      | error e =>
        simp [hr, Except.mapError, bind, Except.bind]
      | ok r =>
        cases r with
        | typed proofType object =>
          simp [hr, Except.mapError, bind, Except.bind]
          exact ⟨fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨a, b⟩, h⟩ => a ▸ b ▸ h⟩
        | genesis d =>
          simp [hr, Except.mapError, bind, Except.bind]
    · simp [acc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- An e2hs proof passes exactly when the header reads, and its object passes for its fork. -/
theorem verifyE2hsProof_eq_ok_iff {config : ChainConfig} {roots : HistoryRoots}
    -- These are the header and its proof.
    {header proof : ByteArray} :
    -- The check passes exactly when the header reads and its proof passes for its fork, not Gloas.
    verifyE2hsProof config roots header proof = .ok () ↔
      ∃ blockHash number expected,
        -- The header reads to its hash, its number and the proof type of its fork.
        headerFacts config header = .ok { blockHash, number, proofType := expected } ∧
        -- Block 0 has the accumulator type, so it passes only before the Merge.
        (number = 0 → expected = .historicalHashesAccumulator) ∧
        -- The accumulator or historical roots type passes the check of its proof object.
        ((expected = .historicalHashesAccumulator ∨ expected = .historicalRoots) ∧
            verifyProofObject roots blockHash number expected proof = .ok () ∨
          -- Or the Capella type passes the e2hs summaries check at the Capella node.
          expected = .historicalSummariesCapella ∧
            verifyE2hsSummaries roots EXECUTION_PROOF_GINDEX blockHash proof = .ok () ∨
          -- Or the Deneb type passes the e2hs summaries check at the Deneb node.
          expected = .historicalSummariesDeneb ∧
            verifyE2hsSummaries roots EXECUTION_PROOF_GINDEX_DENEB blockHash proof = .ok ()) := by
  unfold verifyE2hsProof
  cases facts : headerFacts config header with
  | error e => simp [bind, Except.bind]
  | ok result =>
    obtain ⟨blockHash, number, expected⟩ := result
    -- The existential has one witness: the facts of the header.
    have key : ∀ P : Hash32 → Nat → ProofType → Prop,
        (∃ b n e,
            (Except.ok ⟨blockHash, number, expected⟩ : Except HeaderProofError HeaderFacts) =
              .ok ⟨b, n, e⟩ ∧ P b n e) ↔
          P blockHash number expected := by
      intro P
      simp
      grind
    rw [key]
    cases expected <;> by_cases zero : number = 0 <;>
      simp [zero, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- The epoch check passes exactly when the file starts an epoch.

The trusted root of that epoch must also be the accumulator of the file. -/
theorem checkEpochRoot_eq_ok_iff {roots : HistoryRoots} {startingNumber : Nat}
    {accumulator : Bytes32} :
    checkEpochRoot roots startingNumber accumulator = .ok () ↔
      startingNumber % EPOCH_SIZE = 0 ∧
        roots.epochRoots[startingNumber / EPOCH_SIZE]? = some accumulator := by
  unfold checkEpochRoot
  by_cases start : startingNumber % EPOCH_SIZE = 0
  · cases hroot : roots.epochRoots[startingNumber / EPOCH_SIZE]? with
    | none => simp [start, hroot, throw, throwThe, MonadExceptOf.throw]
    | some root =>
      by_cases same : accumulator = root
      · subst same
        simp [start, hroot, pure, Except.pure]
      · simp [start, hroot, same, Ne.symm same, throw, throwThe, MonadExceptOf.throw]
  · simp [start, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

end EthLib.Execution.History
