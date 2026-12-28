-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Consensus.Proofs.LightClient.Execution
public import EthLib.Consensus.Proofs.ForkSchedule
import EthLib.Serialization.Proofs.Ssz.Merkle.Branch

/-!
# Proofs: Gloas light client bootstrap acceptance at an earlier payload root

At a Capella-to-Fulu slot, Gloas bootstrap acceptance reduces to padding and an earlier bootstrap.

On success, the inner execution branch proves the block hash against the rebuilt payload root.

See the Altair, Capella, Deneb, Electra, and Gloas light client specifications.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base EthLib.Serialization.Ssz

/-- Convert a Merkle branch check into a Merkle proof verification. -/
private theorem branch_iff_proof {i : Nat} {a b : Bytes32} {xs : List Bytes32} (hi : 2 ≤ i) :
    isValidMerkleBranch a xs (Nat.log2 i) (i % 2 ^ Nat.log2 i) b = true ↔
      verifyMerkleProof ⟨a.toArray⟩ (xs.map fun z => ⟨z.toArray⟩) i ⟨b.toArray⟩ = .ok true := by
  rw [isValidMerkleBranch_iff_verifyMerkleProof (log2_pos hi) (Nat.mod_lt _ (Nat.two_pow_pos _)),
    two_pow_log2_add_mod (by omega : 1 ≤ i)]

/-- Lifting `getSubtreeIndex` yields `i % 2 ^ Nat.log2 i` for every index `2 ≤ i`. -/
private theorem subtree_index_eq {i : Nat} (hi : 2 ≤ i) :
    LightClientError.liftRoot (getSubtreeIndex i) = .ok (i % 2 ^ Nat.log2 i) := by
  have h : i ≠ 0 := by omega
  rw [LightClientError.liftRoot_ok]
  simp [getSubtreeIndex, gindexDepth, gindexBelow, h, bind, Except.bind, pure, Except.pure]

/-- A successful rebuild gives a proof inside the payload header, without its padding. -/
private theorem inner_proof_of_rebuild {p : Preset} {h : Fork} {a b : Bytes32} {xs : List Bytes32}
    (built : rebuildLcExecutionRoot (preset := p) false a xs h = .ok b) :
    let j := payloadHeaderBlockHashGindex h
    let ys := xs.take (xs.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX)
    verifyMerkleProof ⟨a.toArray⟩ ((ys.drop (ys.length - Nat.log2 j)).map fun z => ⟨z.toArray⟩)
      j ⟨b.toArray⟩ = .ok true := by
  intro j ys
  have hj : 2 ≤ payloadHeaderBlockHashGindex h := by
    unfold payloadHeaderBlockHashGindex
    split <;> decide
  have computed : computeMerkleBranchRoot a (ys.drop (ys.length - Nat.log2 j))
      (Nat.log2 j) (j % 2 ^ Nat.log2 j) = .ok b := by
    unfold rebuildLcExecutionRoot at built
    simp only [Bool.false_eq_true, ↓reduceIte, subtree_index_eq hj, bind, Except.bind,
      LightClientError.liftRoot_ok] at built
    exact built
  have len : (ys.drop (ys.length - Nat.log2 j)).length = Nat.log2 j := by
    by_cases lt : (ys.drop (ys.length - Nat.log2 j)).length < Nat.log2 j
    · unfold computeMerkleBranchRoot at computed
      rw [ite_eq_left lt] at computed
      cases computed
    · rw [List.length_drop] at lt ⊢
      omega
  rw [← branch_iff_proof (show 2 ≤ j from hj)]
  simp only [isValidMerkleBranch, len, computed, beq_self_eq_true, Bool.true_and]

/-- At a verified payload root the full check reduces to zero padding and the outer path. -/
private theorem split_at_payload {a b top : Bytes32} {xs : List Bytes32} {j k : Nat}
    -- Joining the payload index with the block hash index gives its index in the body.
    (join : gindexConcat EXECUTION_PAYLOAD_GINDEX j = .ok k)
    -- Both indices lie below their roots.
    (hk : 2 ≤ k) (hj : 2 ≤ j)
    -- The inner siblings prove the block hash against the payload root.
    (verified : let ys := xs.take (xs.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX)
      verifyMerkleProof ⟨a.toArray⟩ ((ys.drop (ys.length - Nat.log2 j)).map fun z => ⟨z.toArray⟩)
        j ⟨b.toArray⟩ = .ok true) :
    -- The outer path starts at `m` and only nodes before the inner siblings must be zero.
    let m := xs.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX
    let pad := ∀ z ∈ xs.take (m - Nat.log2 j), z = ZERO_HASH
    -- The padded path verifies exactly when padding is zero and the outer path verifies.
    (isValidNormalizedMerkleBranch a xs k top = .ok true ↔ pad ∧
      isValidMerkleBranch b (xs.drop m) (Nat.log2 EXECUTION_PAYLOAD_GINDEX)
        (EXECUTION_PAYLOAD_GINDEX % 2 ^ Nat.log2 EXECUTION_PAYLOAD_GINDEX) top = true) ∧
    -- Zero padding also gives a normalized proof up to the payload root.
    (pad → isValidNormalizedMerkleBranch a (xs.take m) j b = .ok true) := by
  intro m pad
  have hm : m ≤ xs.length := Nat.sub_le _ _
  have sz : (xs.take m).length = m := by rw [List.length_take, Nat.min_eq_left hm]
  dsimp only at verified
  rw [sz] at verified
  obtain ⟨len, middle⟩ := calculateMerkleRootUnchecked_shape
    ((verifyMerkleProof_eq_true_iff ..).mp verified).2.2
  have cut : xs.drop (m - Nat.log2 j) =
      (xs.take m).drop (m - Nat.log2 j) ++ xs.drop m := by
    rw [List.drop_take]
    have split := List.take_append_drop (m - (m - Nat.log2 j)) (xs.drop (m - Nat.log2 j))
    rw [List.drop_drop, Nat.add_sub_of_le (Nat.sub_le m (Nat.log2 j))] at split
    exact split.symm
  constructor
  · have depth : xs.length - Nat.log2 k = m - Nat.log2 j := by
      rw [gindexConcat_depth join, ← Nat.sub_sub]
    have ho : 2 ≤ EXECUTION_PAYLOAD_GINDEX := by decide
    rw [isValidNormalizedMerkleBranch_iff hk, branch_iff_proof ho, depth, cut, List.map_append]
    constructor
    · rintro ⟨zeros, path⟩
      have back := verifyMerkleProof_of_append join ho len path
      rw [middle] at back
      exact ⟨zeros, back⟩
    · rintro ⟨zeros, back⟩
      exact ⟨zeros, verifyMerkleProof_append join verified back⟩
  · intro zeros
    rw [isValidNormalizedMerkleBranch_iff hj, sz, List.take_take,
      Nat.min_eq_left (Nat.sub_le _ _)]
    exact ⟨zeros, verified⟩

variable {p : Preset} {c : Config} {g f : Fork}

/-- Relate epoch fork boundaries to the active fork of an epoch between Capella and Fulu. -/
private theorem epochs_of_slot_fork {e : Epoch} (ordered : c.ForkEpochsOrdered)
    (atSlot : c.consensusForkAtEpoch e = f) (cap : .shapella ≤ f) (early : f < .glamsterdam) :
    c.CAPELLA_FORK_EPOCH ≤ e ∧ e < c.GLOAS_FORK_EPOCH ∧
      (c.DENEB_FORK_EPOCH ≤ e ↔ .dencun ≤ f) := by
  obtain ⟨u, first, started⟩ := Config.activationEpoch_consensusForkAtEpoch (config := c) e
  rw [atSlot] at first
  have active_iff : ∀ {k : Fork} {v : Epoch}, c.activationEpoch k = some v → (v ≤ e ↔ k ≤ f) := by
    intro k v act
    constructor
    · intro h
      rw [← atSlot]
      exact Config.le_consensusForkAtEpoch act h
    · intro h
      exact UInt64.le_trans (Config.activationEpoch_le_of_le ordered act first h) started
  refine ⟨(active_iff (k := .shapella) rfl).mpr cap, UInt64.not_le.mp ?_,
    active_iff (k := .dencun) rfl⟩
  exact fun h => Nat.not_le_of_lt early ((active_iff (k := .glamsterdam) rfl).mp h)

/-- At the fork of the slot the header check is the path from the payload to the body root. -/
private theorem legacy_header_iff [NeZero p.BYTES_PER_LOGS_BLOOM.toNat]
    -- The header format carries a payload header.
    (cap : .shapella ≤ f) (early : f < .glamsterdam) (A : LightClientHeader p f)
    -- Capella has started at this slot.
    (started : c.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot p A.beacon.slot)
    -- If the format has blob gas fields, Deneb has started too.
    (active : .dencun ≤ f → c.DENEB_FORK_EPOCH ≤ computeEpochAtSlot p A.beacon.slot)
    -- The payload header hashes to `R`.
    {R : Root} (hash : SszType.hashTreeRoot (A.execution ⟨cap, early⟩) = .ok R) :
    -- The header passes exactly when its branch proves `R` at the payload index.
    isValidLightClientHeader c A = .ok true ↔
      isValidMerkleBranch R (A.executionBranch cap).toList (Nat.log2 EXECUTION_PAYLOAD_GINDEX)
        (EXECUTION_PAYLOAD_GINDEX % 2 ^ Nat.log2 EXECUTION_PAYLOAD_GINDEX)
        A.beacon.bodyRoot = true := by
  obtain ⟨r, hashed, get⟩ := getLcExecutionRoot_execution cap early started active (header := A)
  have eq : r = R := Except.ok.inj (hashed.symm.trans hash)
  have alt : Fork.altair ≤ f := Nat.le_trans (by decide) cap
  have no : ¬ Fork.glamsterdam ≤ f := Nat.not_le_of_lt early
  have idx := subtree_index_eq (show 2 ≤ EXECUTION_PAYLOAD_GINDEX by decide)
  unfold isValidLightClientHeader
  simp only [LightClientError.requireFork, alt, no, cap, ↓reduceIte, ↓reduceDIte,
    UInt64.not_lt.mpr started, get, eq, idx, bind, Except.bind, pure, Except.pure]
  by_cases d : Fork.dencun ≤ f
  · simp only [d, ↓reduceDIte, UInt64.not_lt.mpr (active d), false_and, ↓reduceIte, Except.ok.injEq]
  · simp only [d, ↓reduceDIte, Except.ok.injEq]

/-- Split the Gloas header check at the root rebuilt for a slot from Capella to Fulu. -/
private theorem gloas_header_iff (gloas : .glamsterdam ≤ g) (H : LightClientHeader p g)
    -- The slot is from Capella on.
    (started : c.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot p H.beacon.slot)
    -- The slot precedes Gloas.
    (earlier : computeEpochAtSlot p H.beacon.slot < c.GLOAS_FORK_EPOCH)
    -- The slot and the fork agree on the depth of the block hash.
    (layout : c.DENEB_FORK_EPOCH ≤ computeEpochAtSlot p H.beacon.slot ↔ .dencun ≤ f)
    -- The header is not empty, so the rebuild reads the branch.
    (full : sameSszValue H (LightClientHeader.empty p g) = false)
    -- The rebuild succeeds with root `R`.
    {R : Root} (rebuilt : getLcExecutionRoot c H = .ok R) :
    -- Split the execution branch into padding, inner siblings, and outer siblings.
    let xs := (H.executionBranch (Nat.le_trans (by decide) gloas)).toList
    let m := xs.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX
    let j := payloadHeaderBlockHashGindex f
    let pad := ∀ z ∈ xs.take (m - Nat.log2 j), z = ZERO_HASH
    -- Validity requires exactly zero padding and the body proof from `R`.
    (isValidLightClientHeader c H = .ok true ↔ pad ∧
      isValidMerkleBranch R (xs.drop m) (Nat.log2 EXECUTION_PAYLOAD_GINDEX)
        (EXECUTION_PAYLOAD_GINDEX % 2 ^ Nat.log2 EXECUTION_PAYLOAD_GINDEX)
        H.beacon.bodyRoot = true) ∧
    -- Zero padding gives a normalized inner proof against `R`.
    (pad → isValidNormalizedMerkleBranch (H.executionBlockHash gloas)
      (xs.take m) j R = .ok true) := by
  intro xs m j pad
  let k := if .dencun ≤ f then EXECUTION_BLOCK_HASH_GINDEX_DENEB else EXECUTION_BLOCK_HASH_GINDEX
  have spec : isValidLightClientHeader c H = .ok true ↔
      isValidNormalizedMerkleBranch (H.executionBlockHash gloas) xs k
        H.beacon.bodyRoot = .ok true := by
    have alt : Fork.altair ≤ g := Nat.le_trans (by decide) gloas
    unfold isValidLightClientHeader
    by_cases d : Fork.dencun ≤ f <;>
      simp only [LightClientError.requireFork, alt, gloas, ↓reduceIte, ↓reduceDIte,
        UInt64.not_le.mpr earlier, layout, started, d, bind, Except.bind,
        LightClientError.liftRoot_ok, xs, k]
  rw [getLcExecutionRoot_rebuild gloas earlier (.inl started), full] at rebuilt
  have inner := inner_proof_of_rebuild rebuilt
  have same : payloadHeaderBlockHashGindex
      (if c.DENEB_FORK_EPOCH ≤ computeEpochAtSlot p H.beacon.slot then .dencun
        else .shapella) = j := by
    by_cases d : Fork.dencun ≤ f <;> simp +decide [j, payloadHeaderBlockHashGindex, layout, d]
  rw [same] at inner
  have join : gindexConcat EXECUTION_PAYLOAD_GINDEX j = .ok k := by
    by_cases d : Fork.dencun ≤ f
    · simp only [k, j, payloadHeaderBlockHashGindex, d, ↓reduceIte]
      exact gindexConcat_payloadHeaderBlockHash_deneb
    · simp only [k, j, payloadHeaderBlockHashGindex, d, ↓reduceIte]
      exact gindexConcat_payloadHeaderBlockHash_capella
  have hk : 2 ≤ k := by
    unfold k
    split <;> decide
  have hj : 2 ≤ j := by
    unfold j payloadHeaderBlockHashGindex
    split <;> decide
  rw [spec]
  exact split_at_payload join hk hj inner

/-- With the committee index fixed, the checks determine the initial store. -/
private theorem initialize_iff_at_index (B : LightClientBootstrap p g) (alt : .altair ≤ g) {i : Nat}
    -- The state layout at this slot puts the current committee at `i`.
    (ix : currentSyncCommitteeGindexAtSlot (preset := p) (fork := g) c B.header.beacon.slot = .ok i)
    -- Any trusted root and candidate store.
    (r : Root) (T : LightClientStore p g) :
    -- Both headers start at the bootstrap header, with only the current committee known.
    let initial : LightClientStore p g := {
      finalizedHeader := B.header
      currentSyncCommittee := B.currentSyncCommittee
      nextSyncCommittee := SyncCommittee.empty p
      bestValidUpdate := none
      optimisticHeader := B.header
      previousMaxActiveParticipants := 0
      currentMaxActiveParticipants := 0 }
    -- Initialization succeeds exactly when header, trusted root, and committee branch pass.
    initializeLightClientStore c r B = .ok T ↔
      isValidLightClientHeader c B.header = .ok true ∧
      SszType.hashTreeRoot B.header.beacon = .ok r ∧
      (∃ leaf, SszType.hashTreeRoot B.currentSyncCommittee = .ok leaf ∧
        isValidNormalizedMerkleBranch leaf B.currentSyncCommitteeBranch.toList i
          B.header.beacon.stateRoot = .ok true) ∧
      T = initial := by
  intro initial
  have form : ∀ {a}, isValidLightClientHeader c B.header = .ok true →
      SszType.hashTreeRoot B.header.beacon = .ok r →
      SszType.hashTreeRoot B.currentSyncCommittee = .ok a →
      isValidNormalizedMerkleBranch a B.currentSyncCommitteeBranch.toList i
        B.header.beacon.stateRoot = .ok true →
      initializeLightClientStore c r B = .ok initial := by
    intro a valid trusted leaf branch
    simp only [initial, initializeLightClientStore, LightClientError.requireFork, alt, ↓reduceIte,
      valid, LightClientError.liftRoot_ok.mpr trusted, LightClientError.liftRoot_ok.mpr leaf, ix,
      LightClientError.liftRoot_ok.mpr branch, Base.ensure, bind, Except.bind, pure, Except.pure]
  constructor
  · intro done
    have valid := initializeLightClientStore_header_valid done
    obtain ⟨trusted, -, j, a, ji, leaf, branch⟩ := initializeLightClientStore_proves done
    obtain rfl := Except.ok.inj (ji.symm.trans ix)
    exact ⟨valid, trusted, ⟨a, leaf, branch⟩, Except.ok.inj
      (done.symm.trans (form valid trusted leaf branch))⟩
  · rintro ⟨valid, trusted, ⟨a, leaf, branch⟩, rfl⟩
    exact form valid trusted leaf branch

/-- Splitting a normalized committee branch into zero padding and its unpadded suffix. -/
private theorem committee_branch_iff {i : Nat} (hi : 2 ≤ i) (ys : List Bytes32)
    (enough : Nat.log2 i ≤ ys.length) (leaf root : Bytes32) :
    let n := ys.length - Nat.log2 i
    isValidNormalizedMerkleBranch leaf ys i root = .ok true ↔
      (∀ z ∈ ys.take n, z = ZERO_HASH) ∧
        isValidNormalizedMerkleBranch leaf (ys.drop n) i root = .ok true := by
  intro n
  have sz : (ys.drop n).length = Nat.log2 i := by
    rw [List.length_drop]
    exact Nat.sub_sub_self enough
  rw [isValidNormalizedMerkleBranch_iff hi, isValidNormalizedMerkleBranch_iff hi,
    sz, Nat.sub_self, List.drop_zero]
  simp [ZERO_HASH, n]

/-- Monotonicity of `Nat.log2` on positive naturals. -/
private theorem depth_le_of_index_le {i j : Nat} (pos : i ≠ 0) (le : i ≤ j) :
    Nat.log2 i ≤ Nat.log2 j :=
  (Nat.le_log2 (by omega : j ≠ 0)).mpr (Nat.le_trans (Nat.log2_self_le pos) le)

/-- The committee branch depth at a pre-Gloas fork is at most the depth at Gloas or later. -/
private theorem committee_depth_le (gloas : .glamsterdam ≤ g) (early : f < .glamsterdam) :
    Nat.log2 (currentSyncCommitteeGindex f) ≤ Nat.log2 (currentSyncCommitteeGindex g) := by
  have no : ¬ Fork.glamsterdam ≤ f := Nat.not_le_of_lt early
  simp only [currentSyncCommitteeGindex, gloas, no, ↓reduceIte]
  split <;> exact depth_le_of_index_le (by decide) (by decide)

/-- The execution branch suffix above the payload has the exact depth of a pre-Gloas branch. -/
private theorem execution_suffix_length (gloas : .glamsterdam ≤ g) (early : f < .glamsterdam) :
    Nat.log2 (executionBranchGindex g) -
      (Nat.log2 (executionBranchGindex g) - Nat.log2 EXECUTION_PAYLOAD_GINDEX) =
      Nat.log2 (executionBranchGindex f) := by
  have no : ¬ Fork.glamsterdam ≤ f := Nat.not_le_of_lt early
  simp only [executionBranchGindex, no, gloas, ↓reduceIte]
  exact Nat.sub_sub_self (depth_le_of_index_le (by decide) (by decide))

/-- Trim a Gloas or later bootstrap to a pre-Gloas bootstrap carrying a supplied payload header. -/
def LightClientBootstrap.toPreGloas {p : Preset} {g f : Fork}
    -- The received bootstrap uses the Gloas format or a later one.
    (gloas : .glamsterdam ≤ g)
    -- The target fork is between Capella and Fulu inclusive.
    (cap : .shapella ≤ f) (early : f < .glamsterdam)
    -- The received bootstrap and the supplied payload header for the target fork.
    (B : LightClientBootstrap p g) (E : ExecutionPayloadHeader p f) :
    LightClientBootstrap p f :=
  let H := B.header
  let X := (H.executionBranch (Nat.le_trans cap (Nat.le_trans (Nat.le_of_lt early) gloas))).toList
  let Y := B.currentSyncCommitteeBranch.toList
  let m := X.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX
  let n := Y.length - Nat.log2 (currentSyncCommitteeGindex f)
  have size : Nat.log2 (currentSyncCommitteeGindex f) ≤ Y.length := by
    simpa only [Y, Vector.length_toList] using committee_depth_le gloas early
  have hx : (X.drop m).toArray.size = Nat.log2 (executionBranchGindex f) := by
    simpa only [List.size_toArray, List.length_drop, m, X, Vector.length_toList]
      using execution_suffix_length gloas early
  have hy : (Y.drop n).toArray.size = Nat.log2 (currentSyncCommitteeGindex f) := by
    rw [List.size_toArray, List.length_drop]
    exact Nat.sub_sub_self size
  { header := {
      beacon := H.beacon
      execution := fun _ => E
      executionBlockHash := fun _ => ZERO_HASH
      executionBranch := fun _ => ⟨(X.drop m).toArray, hx⟩ }
    currentSyncCommittee := B.currentSyncCommittee
    currentSyncCommitteeBranch := ⟨(Y.drop n).toArray, hy⟩ }

/-- Gloas bootstrap acceptance reduces to zero padding and acceptance of the trimmed bootstrap. -/
theorem initializeLightClientStore_gloas_iff_preGloas {p : Preset}
    [NeZero p.BYTES_PER_LOGS_BLOOM.toNat]
    -- Fork epochs are ordered, with ties allowed.
    {c : Config} (ordered : c.ForkEpochsOrdered) {g f : Fork}
    -- The received bootstrap uses the Gloas format or a later one.
    (gloas : .glamsterdam ≤ g) (B : LightClientBootstrap p g)
    -- The slot selects fork `f`.
    (slotFork : c.consensusForkAtEpoch (computeEpochAtSlot p B.header.beacon.slot) = f)
    -- The selected fork is between Capella and Fulu inclusive.
    (cap : .shapella ≤ f) (early : f < .glamsterdam)
    -- The rebuild reads the branch rather than the empty payload header.
    (full : sameSszValue B.header (LightClientHeader.empty p g) = false)
    -- A payload header for that slot format and its root.
    (E : ExecutionPayloadHeader p f) {R : Root}
    -- Hashing the payload header gives `R`.
    (payload : SszType.hashTreeRoot E = .ok R)
    -- The received header rebuilds the same root `R`.
    (rebuilt : getLcExecutionRoot c B.header = .ok R)
    -- Any trusted root and candidate store.
    (r : Root) (T : LightClientStore p g) :
    -- Read the execution and committee paths in their received order.
    let X := (B.header.executionBranch
      (Nat.le_trans cap (Nat.le_trans (Nat.le_of_lt early) gloas))).toList
    let Y := B.currentSyncCommitteeBranch.toList
    -- The suffixes start at `m` and `n`, and `j` indexes the block hash inside the payload.
    let m := X.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX
    let j := payloadHeaderBlockHashGindex f
    let n := Y.length - Nat.log2 (currentSyncCommitteeGindex f)
    -- The received bootstrap gives `T` exactly when padding is zero and the earlier one succeeds.
    initializeLightClientStore c r B = .ok T ↔
      -- The nodes before the block hash proof are zero.
      (∀ z ∈ X.take (m - Nat.log2 j), z = ZERO_HASH) ∧
      -- The nodes before the committee proof are zero.
      (∀ z ∈ Y.take n, z = ZERO_HASH) ∧
      -- The earlier bootstrap succeeds at the same root with matching committees and counts.
      ∃ S : LightClientStore p f,
        initializeLightClientStore c r (B.toPreGloas gloas cap early E) = .ok S ∧
        T = { finalizedHeader := B.header
              currentSyncCommittee := S.currentSyncCommittee
              nextSyncCommittee := S.nextSyncCommittee
              bestValidUpdate := none
              optimisticHeader := B.header
              previousMaxActiveParticipants := S.previousMaxActiveParticipants
              currentMaxActiveParticipants := S.currentMaxActiveParticipants } := by
  intro X Y m j n
  set A := B.toPreGloas gloas cap early E
  have alt : Fork.altair ≤ f := Nat.le_trans (by decide) cap
  have late : f ≤ g := Nat.le_trans (Nat.le_of_lt early) gloas
  have size : Nat.log2 (currentSyncCommitteeGindex f) ≤ Y.length := by
    simpa only [Y, Vector.length_toList] using committee_depth_le gloas early
  have beacon : A.header.beacon = B.header.beacon := rfl
  have exec : A.header.execution ⟨cap, early⟩ = E := rfl
  have out : (A.header.executionBranch cap).toList = X.drop m := by
    simp [A, LightClientBootstrap.toPreGloas, Vector.toList, X, m]
  have key : A.currentSyncCommittee = B.currentSyncCommittee := rfl
  have tail : A.currentSyncCommitteeBranch.toList = Y.drop n := by
    simp [A, LightClientBootstrap.toPreGloas, Vector.toList, Y, n]
  obtain ⟨started, before, deneb⟩ := epochs_of_slot_fork ordered slotFork cap early
  have old := legacy_header_iff (c := c) (R := R) cap early A.header
    (by rw [beacon]; exact started) (by rw [beacon]; exact deneb.mpr) (by rw [exec]; exact payload)
  rw [beacon, out] at old
  obtain ⟨valid, -⟩ := gloas_header_iff gloas B.header started before deneb full rebuilt
  rw [← old] at valid
  obtain ⟨-, -, -, -, ef, -⟩ := ordered
  have ix := (stateForkAtSlot_gindices alt late slotFork ef).2.1
  have iy := (stateForkAtSlot_gindices alt (Nat.le_refl _) slotFork ef).2.1
  have iz : currentSyncCommitteeGindexAtSlot (preset := p) (fork := f) c A.header.beacon.slot =
      .ok (currentSyncCommitteeGindex f) := by rw [beacon]; exact iy
  have hi : 2 ≤ currentSyncCommitteeGindex f := by
    unfold currentSyncCommitteeGindex
    split_ifs <;> decide
  simp only [initialize_iff_at_index B (Nat.le_trans alt late) ix,
    initialize_iff_at_index A alt iz, beacon, key, tail]
  constructor
  · rintro ⟨v, trust, ⟨leaf, hash, branch⟩, rfl⟩
    obtain ⟨px, va⟩ := valid.mp v
    obtain ⟨py, smaller⟩ :=
      (committee_branch_iff hi Y size leaf B.header.beacon.stateRoot).mp branch
    exact ⟨px, py, _, ⟨va, trust, ⟨leaf, hash, smaller⟩, rfl⟩, rfl⟩
  · rintro ⟨px, py, S, ⟨va, trust, ⟨leaf, hash, smaller⟩, rfl⟩, rfl⟩
    have branch :=
      (committee_branch_iff hi Y size leaf B.header.beacon.stateRoot).mpr ⟨py, smaller⟩
    exact ⟨valid.mpr ⟨px, va⟩, trust, ⟨leaf, hash, branch⟩, rfl⟩

/-- On acceptance at a pre-Gloas slot, the inner branch proves the block hash against `R`. -/
theorem inner_branch_of_initializeLightClientStore_gloas {p : Preset}
    -- Fork epochs are ordered, with ties allowed.
    {c : Config} (ordered : c.ForkEpochsOrdered) {g f : Fork}
    -- The received bootstrap uses the Gloas format or a later one.
    (gloas : .glamsterdam ≤ g) {B : LightClientBootstrap p g}
    -- The slot selects fork `f`.
    (slotFork : c.consensusForkAtEpoch (computeEpochAtSlot p B.header.beacon.slot) = f)
    -- The selected fork is between Capella and Fulu inclusive.
    (cap : .shapella ≤ f) (early : f < .glamsterdam)
    -- The rebuild reads the branch rather than the empty payload header.
    (full : sameSszValue B.header (LightClientHeader.empty p g) = false)
    -- The header rebuilds payload root `R`.
    {R r : Root} (rebuilt : getLcExecutionRoot c B.header = .ok R)
    -- The bootstrap is accepted at trusted root `r`.
    {T : LightClientStore p g} (accepted : initializeLightClientStore c r B = .ok T) :
    -- The inner slice of the execution branch proves the block hash against `R`.
    let X := (B.header.executionBranch (Nat.le_trans (by decide) gloas)).toList
    let m := X.length - Nat.log2 EXECUTION_PAYLOAD_GINDEX
    isValidNormalizedMerkleBranch (B.header.executionBlockHash gloas) (X.take m)
      (payloadHeaderBlockHashGindex f) R = .ok true := by
  obtain ⟨started, before, deneb⟩ := epochs_of_slot_fork ordered slotFork cap early
  obtain ⟨valid, inside⟩ := gloas_header_iff gloas B.header started before deneb full rebuilt
  exact inside (valid.mp (initializeLightClientStore_header_valid accepted)).1

end EthLib.Consensus
