module

public import EthLib.Execution.History.HeaderProof
public import EthLib.Execution.Proofs.History.Era1
public import EthLib.Serialization.Proofs.Ssz.Merkle.Branch
public import EthLib.Serialization.Proofs.Ssz.Merkle.MultiproofPositions
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: the header proofs of history files

A proof that passes opens one block hash at its place.

Two that open different hashes there name a SHA-256 collision, which a search returns.

An era1 file that passes the epoch check holds the blocks of the trusted epoch root.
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

/-- The search over two climbs from the generalized index `gindex` names a SHA-256 collision.

The two messages it returns differ, have 64 bytes each, and have one hash. -/
def BranchCollision (gindex : Nat) (leaf other : Bytes32) (branch otherBranch : List Bytes32) :
    Prop :=
  ∃ a b, findBranchCollision gindex 0 ⟨leaf.toArray⟩ ⟨other.toArray⟩
      (branch.map fun node => ⟨node.toArray⟩) (otherBranch.map fun node => ⟨node.toArray⟩) =
      some (a, b) ∧
    a.size = 64 ∧ b.size = 64 ∧ a ≠ b ∧
    Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b

/-- The accumulator check passes exactly when the epoch of the block has a trusted root.

And the branch climbs from the hash, at the place of the block, to that root. -/
theorem verifyAccumulatorProof_eq_ok_iff {roots : HistoryRoots} {blockHash : Hash32}
    {number : Nat} {proof : BlockProofHistoricalHashesAccumulator} :
    verifyAccumulatorProof roots blockHash number proof = .ok () ↔
      ∃ root, roots.epochRoots[number / MAX_ERA1_BLOCKS]? = some root ∧
        isValidMerkleBranch blockHash proof.toList ACCUMULATOR_PROOF_DEPTH
          (accumulatorProofIndex (number % MAX_ERA1_BLOCKS)) root = true := by
  unfold verifyAccumulatorProof
  cases hroot : roots.epochRoots[number / MAX_ERA1_BLOCKS]? with
  | none => simp [hroot, throw, throwThe, MonadExceptOf.throw]
  | some root =>
    by_cases valid : isValidMerkleBranch blockHash proof.toList ACCUMULATOR_PROOF_DEPTH
        (accumulatorProofIndex (number % MAX_ERA1_BLOCKS)) root = true <;>
      simp [hroot, valid, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- Two proofs of one block number that pass against one set of roots open one block hash.

Otherwise the search over the two climbs names a SHA-256 collision. -/
theorem verifyAccumulatorProof_binding {roots : HistoryRoots} {blockHash other : Hash32}
    {number : Nat} {proof otherProof : BlockProofHistoricalHashesAccumulator}
    (first : verifyAccumulatorProof roots blockHash number proof = .ok ())
    (second : verifyAccumulatorProof roots other number otherProof = .ok ()) :
    blockHash = other ∨
      BranchCollision
        (2 ^ ACCUMULATOR_PROOF_DEPTH + accumulatorProofIndex (number % MAX_ERA1_BLOCKS))
        blockHash other proof.toList otherProof.toList := by
  obtain ⟨root, hroot, valid⟩ := verifyAccumulatorProof_eq_ok_iff.mp first
  obtain ⟨root', hroot', valid'⟩ := verifyAccumulatorProof_eq_ok_iff.mp second
  rw [hroot] at hroot'
  cases hroot'
  -- The place of the block sits below `2^15`, so its generalized index has depth 15.
  have below : accumulatorProofIndex (number % MAX_ERA1_BLOCKS) < 2 ^ ACCUMULATOR_PROOF_DEPTH := by
    have := Nat.mod_lt number (show 0 < MAX_ERA1_BLOCKS by decide)
    simp only [accumulatorProofIndex, ACCUMULATOR_PROOF_DEPTH, MAX_ERA1_BLOCKS] at this ⊢
    omega
  have reduced : (2 ^ ACCUMULATOR_PROOF_DEPTH + accumulatorProofIndex (number % MAX_ERA1_BLOCKS))
      % 2 ^ ACCUMULATOR_PROOF_DEPTH = accumulatorProofIndex (number % MAX_ERA1_BLOCKS) := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt below]
  rw [← reduced] at valid valid'
  exact isValidMerkleBranch_findBranchCollision (by unfold ACCUMULATOR_PROOF_DEPTH; omega)
    (log2_two_pow_add below) valid valid'

/-- The check through a beacon block passes exactly when both branches climb.

The hash climbs to the root of the beacon block, and that root to the trusted root. -/
theorem verifyBeaconProof_eq_ok_iff {gindex beaconDepth slot : Nat} {trusted : Bytes32}
    {blockHash : Hash32} {beaconBlockRoot : Bytes32} {executionBlockProof beaconBlockProof :
      List Bytes32} :
    verifyBeaconProof gindex trusted beaconDepth blockHash beaconBlockRoot executionBlockProof
        beaconBlockProof slot = .ok () ↔
      isValidMerkleBranch blockHash executionBlockProof (Nat.log2 gindex)
          (gindex % 2 ^ Nat.log2 gindex) beaconBlockRoot = true ∧
        isValidMerkleBranch beaconBlockRoot beaconBlockProof beaconDepth
          (slot % SLOTS_PER_HISTORICAL_ROOT) trusted = true := by
  unfold verifyBeaconProof
  by_cases inner : isValidMerkleBranch blockHash executionBlockProof (Nat.log2 gindex)
      (gindex % 2 ^ Nat.log2 gindex) beaconBlockRoot = true <;>
    by_cases outer : isValidMerkleBranch beaconBlockRoot beaconBlockProof beaconDepth
      (slot % SLOTS_PER_HISTORICAL_ROOT) trusted = true <;>
    simp [inner, outer, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind,
      Except.bind]

/-- Two proofs through beacon blocks of one slot, against one trusted root, open one hash.

The generalized index is at least two, and the beacon branch has at least 13 levels.

Otherwise the search over the climbs of one of the two branches names a SHA-256 collision. -/
theorem verifyBeaconProof_binding {gindex beaconDepth slot : Nat} {trusted : Bytes32}
    {blockHash other : Hash32} {beaconBlockRoot otherRoot : Bytes32}
    {executionBlockProof otherExecution beaconBlockProof otherBeacon : List Bytes32}
    (named : 2 ≤ gindex) (deep : 13 ≤ beaconDepth)
    (first : verifyBeaconProof gindex trusted beaconDepth blockHash beaconBlockRoot
      executionBlockProof beaconBlockProof slot = .ok ())
    (second : verifyBeaconProof gindex trusted beaconDepth other otherRoot otherExecution
      otherBeacon slot = .ok ()) :
    blockHash = other ∨
      BranchCollision gindex blockHash other executionBlockProof otherExecution ∨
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

/-- A typed proof passes only if its type is the one of the fork of the header. -/
theorem verifyHeaderProof_proofType {config : ChainConfig} {roots : HistoryRoots}
    {header object : ByteArray} {proofType : ProofType}
    (h : verifyHeaderProof config roots header proofType object = .ok ()) :
    ∃ blockHash number, headerFacts config header = .ok (blockHash, number, proofType) := by
  unfold verifyHeaderProof at h
  cases facts : headerFacts config header with
  | error e => simp [facts, bind, Except.bind] at h
  | ok triple =>
    obtain ⟨blockHash, number, expected⟩ := triple
    by_cases same : proofType = expected
    · subst same
      exact ⟨blockHash, number, rfl⟩
    · simp [facts, same, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- The epoch check passes exactly when the file starts an epoch.

And the trusted root of that epoch is the accumulator of the file. -/
theorem checkEpochRoot_eq_ok_iff {roots : HistoryRoots} {startingNumber : Nat}
    {accumulator : Bytes32} :
    checkEpochRoot roots startingNumber accumulator = .ok () ↔
      startingNumber % MAX_ERA1_BLOCKS = 0 ∧
        roots.epochRoots[startingNumber / MAX_ERA1_BLOCKS]? = some accumulator := by
  unfold checkEpochRoot
  by_cases start : startingNumber % MAX_ERA1_BLOCKS = 0
  · cases hroot : roots.epochRoots[startingNumber / MAX_ERA1_BLOCKS]? with
    | none => simp [start, hroot, throw, throwThe, MonadExceptOf.throw]
    | some root =>
      by_cases same : accumulator = root
      · subst same
        simp [start, hroot, pure, Except.pure]
      · simp [start, hroot, same, Ne.symm same, throw, throwThe, MonadExceptOf.throw]
  · simp [start, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- An accepted era1 file that passes the epoch check holds the blocks of the trusted root.

The list of the hash and total difficulty of each block has the root of its epoch. -/
theorem decodeEra1_checkEpochRoot {roots : HistoryRoots} {bytes : ByteArray} {era1 : Era1}
    (decoded : decodeEra1 bytes = .ok era1)
    (checked : checkEpochRoot roots era1.startingNumber era1.accumulator = .ok ()) :
    ∃ root, roots.epochRoots[era1.startingNumber / MAX_ERA1_BLOCKS]? = some root ∧
      accumulatorRoot era1.blocks = .ok root := by
  obtain ⟨-, root⟩ := checkEpochRoot_eq_ok_iff.mp checked
  exact ⟨era1.accumulator, root, decodeEra1_accumulator decoded⟩

end EthLib.Execution.History
