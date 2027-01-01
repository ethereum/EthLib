module

public import EthLib.Consensus.Proofs.LightClient.Containers
public import EthLib.Consensus.Proofs.LightClient.FullNode
public import EthLib.Consensus.Proofs.LightClient.Sync
public import EthLib.Consensus.Proofs.SignatureChecks

/-!
# Proofs: what an accepted light client update authenticates

An update carries a header that the sync committee signed, the attested header.

Its branches prove a finalized root and a next committee against the state root of that header.

The signature needs an assumption: an aggregate verifies only if every signer signed the message.

No signature scheme meets it with certainty.

A separate module bounds the probability of a forgery, for keys with proofs of possession.

Ethereum's keys carry deposit signatures instead, so the assumption stays unproved for them.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

/-- A normalized branch that verifies against the root of a value opens the value's node. -/
theorem isValidNormalizedMerkleBranch_value {α : Type} [SszType α] [LawfulSszType α]
    -- A leaf, a node, a root, a branch and a generalized index.
    {leaf node root : Bytes32} {branch : List Bytes32} {gindex : Nat}
    -- The index names a node below the root.
    (named : 2 ≤ gindex)
    -- The branch proves the leaf at the index against the root.
    (valid : isValidNormalizedMerkleBranch leaf branch gindex root = .ok true)
    -- A value of an SSZ type.
    (value : α)
    -- Its root is that root.
    (rooted : SszType.hashTreeRoot value = .ok root)
    -- The node of the value at the index is `node`.
    (read : nodeRoot (SszType.desc α) (SszType.toValue value) gindex = .ok ⟨node.toArray⟩) :
    -- The leaf is that node.
    leaf = node ∨
      -- Or the full node builds a branch `honest` for the value at the index.
      ∃ honest a b, computeMerkleProof value gindex = .ok honest ∧
      -- The search over the last log2(gindex) nodes of the two branches names `a` and `b`.
      findBranchCollision gindex 0 ⟨leaf.toArray⟩ ⟨node.toArray⟩
          ((branch.drop (branch.length - Nat.log2 gindex)).map fun node => ⟨node.toArray⟩)
          ((honest.drop (honest.length - Nat.log2 gindex)).map fun node => ⟨node.toArray⟩) =
        some (a, b) ∧
      -- They are messages of 64 bytes each.
      a.size = 64 ∧ b.size = 64 ∧
      -- They differ.
      a ≠ b ∧
      -- They have one SHA-256 digest.
      Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b := by
  obtain ⟨valueRoot, honest, valueRooted, built, honestValid⟩ :=
    computeMerkleProof_isValidNormalizedMerkleBranch value (SszType.sized_of_hashTreeRoot rooted)
      named read
  obtain rfl : valueRoot = root := Except.ok.inj (valueRooted.symm.trans rooted)
  rcases isValidNormalizedMerkleBranch_binding named valid honestValid with same | collision
  · exact .inl same
  · obtain ⟨a, b, rest⟩ := collision
    exact .inr ⟨honest, a, b, built, rest⟩

variable {preset : Preset} {fork : Fork}

/-- An accepted finality check of an update that proves finality verifies its finality branch. -/
theorem validateFinality_proves {config : Config} {update : LightClientUpdate preset fork}
    -- The finality check accepts the update.
    (accepted : validateFinality config update = .ok ())
    -- The update proves finality.
    (finality : update.isFinalityUpdate = true) :
    -- The index of the finalized root, in the state at the attested slot, is `gindex`.
    ∃ gindex leaf, finalizedRootGindexAtSlot (preset := preset) (fork := fork) config
        update.attestedHeader.beacon.slot = .ok gindex ∧
      -- The leaf is zero when the finalized header is the empty header.
      (sameSszValue update.finalizedHeader (LightClientHeader.empty preset fork) = true ∧
          leaf = ZERO_HASH ∨
        -- Otherwise the leaf is the root of the finalized beacon header.
        sameSszValue update.finalizedHeader (LightClientHeader.empty preset fork) = false ∧
          SszType.hashTreeRoot update.finalizedHeader.beacon = .ok leaf) ∧
      -- The finality branch proves the leaf at the index against the attested state root.
      isValidNormalizedMerkleBranch leaf update.finalityBranch.toList gindex
        update.attestedHeader.beacon.stateRoot = .ok true := by
  unfold validateFinality at accepted
  simp only [finality, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at accepted
  split at accepted
  · rename_i empty
    obtain ⟨_, zero, rest⟩ := Base.bind_ok_iff.mp accepted
    cases zero
    obtain ⟨gindex, indexed, rest⟩ := Base.bind_ok_iff.mp rest
    obtain ⟨verdict, checked, rest⟩ := Base.bind_ok_iff.mp rest
    obtain rfl := Base.ensure_ok_iff.mp rest
    exact ⟨gindex, _, indexed, .inl ⟨empty, rfl⟩, LightClientError.liftRoot_ok.mp checked⟩
  · rename_i later
    simp only [Bool.not_eq_true] at later
    obtain ⟨_, -, rest⟩ := Base.bind_ok_iff.mp accepted
    obtain ⟨_, -, rest⟩ := Base.bind_ok_iff.mp rest
    obtain ⟨leaf, rooted, rest⟩ := Base.bind_ok_iff.mp rest
    obtain ⟨gindex, indexed, rest⟩ := Base.bind_ok_iff.mp rest
    obtain ⟨verdict, checked, rest⟩ := Base.bind_ok_iff.mp rest
    obtain rfl := Base.ensure_ok_iff.mp rest
    exact ⟨gindex, leaf, indexed, .inr ⟨later, LightClientError.liftRoot_ok.mp rooted⟩,
      LightClientError.liftRoot_ok.mp checked⟩

/-- An accepted committee branch verifies the root of the next committee of an update. -/
theorem validateNextSyncCommitteeBranch_proves {config : Config}
    {update : LightClientUpdate preset fork}
    -- The check of the committee branch accepts the update.
    (accepted : validateNextSyncCommitteeBranch config update = .ok ()) :
    -- The index of the next committee, in the state at the attested slot, is `gindex`.
    ∃ gindex leaf, nextSyncCommitteeGindexAtSlot (preset := preset) (fork := fork) config
        update.attestedHeader.beacon.slot = .ok gindex ∧
      -- The leaf is the root of the next committee.
      SszType.hashTreeRoot update.nextSyncCommittee = .ok leaf ∧
      -- The committee branch proves the leaf at the index against the attested state root.
      isValidNormalizedMerkleBranch leaf update.nextSyncCommitteeBranch.toList gindex
        update.attestedHeader.beacon.stateRoot = .ok true := by
  unfold validateNextSyncCommitteeBranch at accepted
  obtain ⟨leaf, rooted, rest⟩ := Base.bind_ok_iff.mp accepted
  obtain ⟨gindex, indexed, rest⟩ := Base.bind_ok_iff.mp rest
  obtain ⟨verdict, checked, rest⟩ := Base.bind_ok_iff.mp rest
  obtain rfl := Base.ensure_ok_iff.mp rest
  exact ⟨gindex, leaf, indexed, LightClientError.liftRoot_ok.mp rooted,
    LightClientError.liftRoot_ok.mp checked⟩

/-- The index of the finalized root at a slot names a node below the root. -/
theorem finalizedRootGindexAtSlot_named {config : Config} {slot : Slot} {gindex : Nat}
    (indexed : finalizedRootGindexAtSlot (preset := preset) (fork := fork) config slot =
      .ok gindex) : 2 ≤ gindex := by
  unfold finalizedRootGindexAtSlot at indexed
  cases forked : stateForkAtSlot (preset := preset) (fork := fork) config slot with
  | error => simp [forked, Functor.map, Except.map] at indexed
  | ok state =>
    simp only [forked, Functor.map, Except.map, Except.ok.injEq] at indexed
    subst indexed
    unfold finalizedRootGindex
    split <;> (try split) <;> decide

/-- The index of the next committee at a slot names a node below the root. -/
theorem nextSyncCommitteeGindexAtSlot_named {config : Config} {slot : Slot} {gindex : Nat}
    (indexed : nextSyncCommitteeGindexAtSlot (preset := preset) (fork := fork) config slot =
      .ok gindex) : 2 ≤ gindex := by
  unfold nextSyncCommitteeGindexAtSlot at indexed
  cases forked : stateForkAtSlot (preset := preset) (fork := fork) config slot with
  | error => simp [forked, Functor.map, Except.map] at indexed
  | ok state =>
    simp only [forked, Functor.map, Except.map, Except.ok.injEq] at indexed
    subst indexed
    unfold nextSyncCommitteeGindex
    split <;> (try split) <;> decide

/-- The index of the current committee at a slot names a node below the root. -/
theorem currentSyncCommitteeGindexAtSlot_named {config : Config} {slot : Slot} {gindex : Nat}
    (indexed : currentSyncCommitteeGindexAtSlot (preset := preset) (fork := fork) config slot =
      .ok gindex) : 2 ≤ gindex := by
  unfold currentSyncCommitteeGindexAtSlot at indexed
  cases forked : stateForkAtSlot (preset := preset) (fork := fork) config slot with
  | error => simp [forked, Functor.map, Except.map] at indexed
  | ok state =>
    simp only [forked, Functor.map, Except.map, Except.ok.injEq] at indexed
    subst indexed
    unfold currentSyncCommitteeGindex
    split <;> (try split) <;> decide

/-- What a new store proves about its bootstrap. -/
theorem initializeLightClientStore_proves {config : Config} {trustedBlockRoot : Root}
    {bootstrap : LightClientBootstrap preset fork} {store : LightClientStore preset fork}
    -- A bootstrap, with a trusted block root, gives the store `store`.
    (computed : initializeLightClientStore config trustedBlockRoot bootstrap = .ok store) :
    -- The header of the bootstrap has the trusted block root.
    SszType.hashTreeRoot bootstrap.header.beacon = .ok trustedBlockRoot ∧
      -- The store keeps the committee of the bootstrap.
      store.currentSyncCommittee = bootstrap.currentSyncCommittee ∧
      -- The index of the current committee, in the state at the slot of the header, is `gindex`.
      ∃ gindex leaf, currentSyncCommitteeGindexAtSlot (preset := preset) (fork := fork) config
          bootstrap.header.beacon.slot = .ok gindex ∧
        -- The leaf is the root of the committee of the bootstrap.
        SszType.hashTreeRoot bootstrap.currentSyncCommittee = .ok leaf ∧
        -- The committee branch proves the leaf at the index against the state root of the header.
        isValidNormalizedMerkleBranch leaf bootstrap.currentSyncCommitteeBranch.toList gindex
          bootstrap.header.beacon.stateRoot = .ok true := by
  unfold initializeLightClientStore at computed
  obtain ⟨_, _, rest⟩ := Base.bind_ok_iff.mp computed
  obtain ⟨_, _, rest⟩ := Base.bind_ok_iff.mp rest
  obtain ⟨_, _, rest⟩ := Base.bind_ok_iff.mp rest
  obtain ⟨headerRoot, headerRooted, rest⟩ := Base.bind_ok_iff.mp rest
  obtain ⟨_, trusted, rest⟩ := Base.bind_ok_iff.mp rest
  obtain ⟨leaf, leafRooted, rest⟩ := Base.bind_ok_iff.mp rest
  obtain ⟨gindex, indexed, rest⟩ := Base.bind_ok_iff.mp rest
  obtain ⟨verdict, checked, rest⟩ := Base.bind_ok_iff.mp rest
  obtain ⟨_, accepted, built⟩ := Base.bind_ok_iff.mp rest
  obtain rfl := Base.ensure_ok_iff.mp trusted
  obtain rfl := Base.ensure_ok_iff.mp accepted
  cases built
  exact ⟨LightClientError.liftRoot_ok.mp headerRooted, rfl, gindex, leaf, indexed,
    LightClientError.liftRoot_ok.mp leafRooted, LightClientError.liftRoot_ok.mp checked⟩

/-- What an accepted update proves, before any assumption on the signature. -/
theorem validateLightClientUpdate_proves {config : Config} {checks : SignatureChecks}
    {store : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root}
    -- The client accepts the update against the store at the current slot.
    (accepted : validateLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok ()) :
    -- At least the minimum of bits of the aggregate are set.
    preset.MIN_SYNC_COMMITTEE_PARTICIPANTS.toNat ≤ update.syncAggregate.participants ∧
      -- The finality check passes.
      validateFinality config update = .ok () ∧
      -- So does the branch of a next committee that the update carries.
      (update.isSyncCommitteeUpdate = true →
        validateNextSyncCommitteeBranch config update = .ok ()) ∧
      -- An update without a committee branch carries the zero committee.
      (update.isSyncCommitteeUpdate = false →
        update.nextSyncCommittee = SyncCommittee.empty preset) ∧
      -- The signing root of the attested header is computed, as `signingRoot`.
      ∃ signingRoot, syncCommitteeSigningRoot config update genesisValidatorsRoot =
          .ok signingRoot ∧
        -- The signature check accepts the keys of the members whose bits are set, on that root.
        checks.fastAggregateVerify
          ((store.signatureCommittee update).participantKeys
            update.syncAggregate.syncCommitteeBits)
          (bytesOfVector signingRoot) update.syncAggregate.syncCommitteeSignature =
          true := by
  obtain ⟨-, participants, -, -, -, -, -, -, -, finality, empty, branch, signed⟩ :=
    validateLightClientUpdate_eq_ok_iff.mp accepted
  exact ⟨participants, finality, fun carried => (branch carried).2, empty, signed⟩

/-- An accepted update's finalized root is a node of the attested state, or SHA-256 collides. -/
theorem validateLightClientUpdate_finalized {config : Config} {checks : SignatureChecks}
    {store : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root}
    -- The client accepts the update against the store at the current slot.
    (accepted : validateLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok ())
    -- The update proves finality.
    (finality : update.isFinalityUpdate = true) {α : Type} [SszType α] [LawfulSszType α]
    -- Take any value whose root is the attested state root, such as the beacon state of that block.
    (state : α) (rooted : SszType.hashTreeRoot state = .ok update.attestedHeader.beacon.stateRoot) :
    -- The index of the finalized root, in the state at the attested slot, is `gindex`.
    ∃ gindex leaf, finalizedRootGindexAtSlot (preset := preset) (fork := fork) config
        update.attestedHeader.beacon.slot = .ok gindex ∧
      -- The leaf is the root of the finalized beacon header, or zero for the empty header.
      (sameSszValue update.finalizedHeader (LightClientHeader.empty preset fork) = true ∧
          leaf = ZERO_HASH ∨
        sameSszValue update.finalizedHeader (LightClientHeader.empty preset fork) = false ∧
          SszType.hashTreeRoot update.finalizedHeader.beacon = .ok leaf) ∧
      -- This holds for any 32-byte node `node`.
      ∀ node : Bytes32,
        -- The node of the value `state` at the index is `node`.
        nodeRoot (SszType.desc α) (SszType.toValue state) gindex = .ok ⟨node.toArray⟩ →
      -- The node of the value at the index of the finality branch is the proved leaf.
      leaf = node ∨
        -- Or the full node builds a branch `honest` for the value at the index.
        ∃ honest a b, computeMerkleProof state gindex = .ok honest ∧
        -- The search over the last log2(gindex) nodes of the two branches names `a` and `b`.
        findBranchCollision gindex 0 ⟨leaf.toArray⟩ ⟨node.toArray⟩
            ((update.finalityBranch.toList.drop
              (update.finalityBranch.toList.length - Nat.log2 gindex)).map
                fun node => ⟨node.toArray⟩)
            ((honest.drop (honest.length - Nat.log2 gindex)).map fun node => ⟨node.toArray⟩) =
          some (a, b) ∧
        -- They are messages of 64 bytes each.
        a.size = 64 ∧ b.size = 64 ∧
        -- They differ.
        a ≠ b ∧
        -- They have one SHA-256 digest.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b := by
  obtain ⟨gindex, leaf, indexed, named, valid⟩ :=
    validateFinality_proves (validateLightClientUpdate_proves accepted).2.1 finality
  exact ⟨gindex, leaf, indexed, named, fun node read =>
    isValidNormalizedMerkleBranch_value (finalizedRootGindexAtSlot_named indexed) valid state
      rooted read⟩

/-- An accepted update's next committee root is a node of the attested state, or a collision. -/
theorem validateLightClientUpdate_nextSyncCommittee {config : Config}
    {checks : SignatureChecks} {store : LightClientStore preset fork}
    {update : LightClientUpdate preset fork} {currentSlot : Slot} {genesisValidatorsRoot : Root}
    -- The client accepts the update against the store at the current slot.
    (accepted : validateLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok ())
    -- This holds for an update that carries a committee branch.
    (committee : update.isSyncCommitteeUpdate = true) {α : Type} [SszType α] [LawfulSszType α]
    -- Take any value whose root is the attested state root, such as the beacon state of that block.
    (state : α) (rooted : SszType.hashTreeRoot state = .ok update.attestedHeader.beacon.stateRoot) :
    -- The index of the next committee, in the state at the attested slot, is `gindex`.
    ∃ gindex leaf, nextSyncCommitteeGindexAtSlot (preset := preset) (fork := fork) config
        update.attestedHeader.beacon.slot = .ok gindex ∧
      -- The leaf is the root of the next committee of the update.
      SszType.hashTreeRoot update.nextSyncCommittee = .ok leaf ∧
      -- This holds for any 32-byte node `node`.
      ∀ node : Bytes32,
        -- The node of the value `state` at the index is `node`.
        nodeRoot (SszType.desc α) (SszType.toValue state) gindex = .ok ⟨node.toArray⟩ →
      -- The node of the value at the index of the committee branch is the update's committee root.
      leaf = node ∨
        -- Or the full node builds a branch `honest` for the value at the index.
        ∃ honest a b, computeMerkleProof state gindex = .ok honest ∧
        -- The search over the last log2(gindex) nodes of the two branches names `a` and `b`.
        findBranchCollision gindex 0 ⟨leaf.toArray⟩ ⟨node.toArray⟩
            ((update.nextSyncCommitteeBranch.toList.drop
              (update.nextSyncCommitteeBranch.toList.length - Nat.log2 gindex)).map
                fun node => ⟨node.toArray⟩)
            ((honest.drop (honest.length - Nat.log2 gindex)).map fun node => ⟨node.toArray⟩) =
          some (a, b) ∧
        -- They are messages of 64 bytes each.
        a.size = 64 ∧ b.size = 64 ∧
        -- They differ.
        a ≠ b ∧
        -- They have one SHA-256 digest.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b := by
  obtain ⟨gindex, leaf, indexed, committeeRoot, valid⟩ :=
    validateNextSyncCommitteeBranch_proves
      ((validateLightClientUpdate_proves accepted).2.2.1 committee)
  exact ⟨gindex, leaf, indexed, committeeRoot, fun node read =>
    isValidNormalizedMerkleBranch_value (nextSyncCommitteeGindexAtSlot_named indexed) valid state
      rooted read⟩

/-- The client reads each light client node at the index of the fork the fork schedule gives. -/
theorem stateForkAtSlot_gindices {config : Config} {slot : Slot} {stateFork : Fork}
    -- The fork `stateFork` is Altair or later.
    (altair : .altair ≤ stateFork)
    -- The fork of the store is that fork or later.
    (later : stateFork ≤ fork)
    -- The fork schedule gives that fork at the epoch of the slot.
    (scheduled : config.consensusForkAtEpoch (computeEpochAtSlot preset slot) = stateFork)
    -- The fork schedule must start Electra no later than Fulu.
    (electraFulu : config.ELECTRA_FORK_EPOCH ≤ config.FULU_FORK_EPOCH)
    -- At Heze, the fork schedule must start Gloas no later than Heze.
    (gloasHeze : stateFork = .heze → config.GLOAS_FORK_EPOCH ≤ config.HEZE_FORK_EPOCH) :
    -- The finalized root sits at its index for the fork of the slot, as the theorems below assume.
    finalizedRootGindexAtSlot (preset := preset) (fork := fork) config slot =
        -- From Electra the three are the deeper indices of Electra, and from Gloas those of Gloas.
        .ok (finalizedRootGindex stateFork) ∧
      -- The current committee sits at its index for the fork of the slot.
      currentSyncCommitteeGindexAtSlot (preset := preset) (fork := fork) config slot =
        .ok (currentSyncCommitteeGindex stateFork) ∧
      -- The next committee sits at its index for the fork of the slot.
      nextSyncCommitteeGindexAtSlot (preset := preset) (fork := fork) config slot =
        .ok (nextSyncCommitteeGindex stateFork) := by
  have storeAltair : Fork.altair ≤ fork := Nat.le_trans altair later
  have forkAt : stateForkAtSlot (preset := preset) (fork := fork) config slot =
      .ok (if .glamsterdam ≤ stateFork then .glamsterdam
        else if .pectra ≤ stateFork then .pectra else .altair) := by
    simp only [stateForkAtSlot, LightClientError.requireFork, storeAltair, ↓reduceIte, bind,
      Except.bind, pure, Except.pure]
    unfold Config.consensusForkAtEpoch at scheduled
    generalize computeEpochAtSlot preset slot = epoch at scheduled ⊢
    have order : ∀ a b : Fork, (a ≤ b) = (a.ctorIdx ≤ b.ctorIdx) := fun _ _ => rfl
    split_ifs at scheduled <;> subst scheduled <;> split_ifs <;>
      first
      | rfl
      | (exfalso
         simp only [order, Fork.ctorIdx, UInt64.le_iff_toNat_le,
           not_and, Nat.not_le, true_implies, false_implies, reduceCtorEq] at *
         omega)
  unfold finalizedRootGindexAtSlot currentSyncCommitteeGindexAtSlot nextSyncCommitteeGindexAtSlot
  rw [forkAt]
  -- The three indices depend only on whether the fork is from Gloas, or else from Electra.
  simp only [Functor.map, Except.map, Except.ok.injEq]
  split_ifs <;>
    simp_all +decide [finalizedRootGindex, currentSyncCommitteeGindex, nextSyncCommitteeGindex]

/-- When a client reads the current committee at the index of its own fork, at a slot of that fork.

Under any fork schedule, only a Fulu slot before the Electra fork epoch reads another one.

So does a Heze slot before the Gloas fork epoch. -/
theorem currentSyncCommitteeGindexAtSlot_eq_iff {config : Config} {slot : Slot}
    -- The fork of the client is Altair or later.
    (altair : .altair ≤ fork)
    -- The fork schedule gives that fork at the epoch of the slot.
    (scheduled : config.consensusForkAtEpoch (computeEpochAtSlot preset slot) = fork) :
    -- The client reads the current committee at the index of its own fork.
    currentSyncCommitteeGindexAtSlot (preset := preset) (fork := fork) config slot =
        .ok (currentSyncCommitteeGindex fork) ↔
      -- That holds unless the fork is Fulu and the slot is before the Electra fork epoch.
      (fork = .fusaka → config.ELECTRA_FORK_EPOCH ≤ computeEpochAtSlot preset slot) ∧
        -- And at Heze, the slot is at or after the Gloas fork epoch.
        (fork = .heze → config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset slot) := by
  unfold currentSyncCommitteeGindexAtSlot
  simp only [stateForkAtSlot, LightClientError.requireFork, altair, ↓reduceIte, bind,
    Except.bind, pure, Except.pure]
  unfold Config.consensusForkAtEpoch at scheduled
  generalize computeEpochAtSlot preset slot = epoch at scheduled ⊢
  by_cases gloas : config.GLOAS_FORK_EPOCH ≤ epoch <;>
    by_cases electra : config.ELECTRA_FORK_EPOCH ≤ epoch <;>
    simp only [gloas, electra, ↓reduceIte] at scheduled <;>
    split_ifs at scheduled <;> subst scheduled <;>
    first
    | exact absurd altair (by decide)
    | simp +decide [currentSyncCommitteeGindex, Functor.map, Except.map, gloas, electra]

/-- An accepted update's finalized root is the attested state's one, or SHA-256 collides. -/
theorem validateLightClientUpdate_finalizedCheckpoint {config : Config}
    {checks : SignatureChecks} {store : LightClientStore preset fork}
    {update : LightClientUpdate preset fork} {currentSlot : Slot} {genesisValidatorsRoot : Root}
    -- The client accepts the update against the store at the current slot.
    (accepted : validateLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok ())
    -- The update proves finality.
    (finality : update.isFinalityUpdate = true) {stateFork : Fork}
    -- The beacon state of that fork has a lawful SSZ type, and the fork is Altair or later.
    [LawfulSszType (BeaconState preset stateFork)] (altair : .altair ≤ stateFork)
    (state : BeaconState preset stateFork)
    -- The root of the beacon state `state` is the attested state root.
    (rooted : SszType.hashTreeRoot state = .ok update.attestedHeader.beacon.stateRoot)
    -- At the attested slot, the client must read the finalized root at the index of that fork.
    (layout : finalizedRootGindexAtSlot (preset := preset) (fork := fork) config
      update.attestedHeader.beacon.slot = .ok (finalizedRootGindex stateFork)) :
    -- There are a proved root `leaf` and a root `node`.
    ∃ leaf node,
      -- The proved root is the root of the finalized beacon header, or zero for the empty header.
      (sameSszValue update.finalizedHeader (LightClientHeader.empty preset fork) = true ∧
          leaf = ZERO_HASH ∨
        sameSszValue update.finalizedHeader (LightClientHeader.empty preset fork) = false ∧
          SszType.hashTreeRoot update.finalizedHeader.beacon = .ok leaf) ∧
      -- The root `node` is the root in the finalized checkpoint of the state.
      SszType.hashTreeRoot state.finalizedCheckpoint.root = .ok node ∧
      -- The proved root is that root.
      (leaf = node ∨
        -- Or the full node builds a branch `honest` for the state at the index of that fork.
        ∃ honest a b, computeMerkleProof state (finalizedRootGindex stateFork) = .ok honest ∧
        -- The search over the last log2(index) nodes of the two branches names `a` and `b`.
        findBranchCollision (finalizedRootGindex stateFork) 0 ⟨leaf.toArray⟩ ⟨node.toArray⟩
            ((update.finalityBranch.toList.drop (update.finalityBranch.toList.length -
              Nat.log2 (finalizedRootGindex stateFork))).map fun node => ⟨node.toArray⟩)
            ((honest.drop (honest.length - Nat.log2 (finalizedRootGindex stateFork))).map
              fun node => ⟨node.toArray⟩) = some (a, b) ∧
        -- They are messages of 64 bytes each.
        a.size = 64 ∧ b.size = 64 ∧
        -- They differ.
        a ≠ b ∧
        -- They have one SHA-256 digest.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b) := by
  obtain ⟨gindex, leaf, indexed, named, bound⟩ :=
    validateLightClientUpdate_finalized accepted finality state rooted
  rw [layout, Except.ok.injEq] at indexed
  subst indexed
  exact ⟨leaf, state.finalizedCheckpoint.root, named,
    SszType.hashTreeRoot_bytes32 state.finalizedCheckpoint.root,
    bound _ (BeaconState.nodeRoot_finalizedCheckpoint_root altair state
      (fun _ => SszType.sized_of_hashTreeRoot rooted))⟩

/-- An accepted update's committee is the attested state's next one, or SHA-256 collides. -/
theorem validateLightClientUpdate_nextSyncCommittee_state {config : Config}
    {checks : SignatureChecks} {store : LightClientStore preset fork}
    {update : LightClientUpdate preset fork} {currentSlot : Slot} {genesisValidatorsRoot : Root}
    -- The client accepts the update against the store at the current slot.
    (accepted : validateLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok ())
    -- This holds for an update that carries a committee branch.
    (committee : update.isSyncCommitteeUpdate = true) {stateFork : Fork}
    -- The beacon state of that fork has a lawful SSZ type, and a committee has at least one seat.
    [LawfulSszType (BeaconState preset stateFork)] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    -- The fork of the state is Altair or later.
    (altair : .altair ≤ stateFork) (state : BeaconState preset stateFork)
    -- The root of the beacon state `state` is the attested state root.
    (rooted : SszType.hashTreeRoot state = .ok update.attestedHeader.beacon.stateRoot)
    -- At the attested slot, the client must read the committee at the index of that fork.
    (layout : nextSyncCommitteeGindexAtSlot (preset := preset) (fork := fork) config
      update.attestedHeader.beacon.slot = .ok (nextSyncCommitteeGindex stateFork)) :
    -- The root of the committee of the update is `leaf`.
    ∃ leaf node, SszType.hashTreeRoot update.nextSyncCommittee = .ok leaf ∧
      -- The root of the next committee of the state is `node`.
      SszType.hashTreeRoot (state.nextSyncCommittee altair) = .ok node ∧
      -- The root of the committee of the update is the root of the next committee of the state.
      (leaf = node ∨
        -- Or the full node builds a branch `honest` for the state at the index of that fork.
        ∃ honest a b, computeMerkleProof state (nextSyncCommitteeGindex stateFork) = .ok honest ∧
        -- The search over the last log2(index) nodes of the two branches names `a` and `b`.
        findBranchCollision (nextSyncCommitteeGindex stateFork) 0 ⟨leaf.toArray⟩ ⟨node.toArray⟩
            ((update.nextSyncCommitteeBranch.toList.drop
              (update.nextSyncCommitteeBranch.toList.length -
                Nat.log2 (nextSyncCommitteeGindex stateFork))).map fun node => ⟨node.toArray⟩)
            ((honest.drop (honest.length - Nat.log2 (nextSyncCommitteeGindex stateFork))).map
              fun node => ⟨node.toArray⟩) = some (a, b) ∧
        -- They are messages of 64 bytes each.
        a.size = 64 ∧ b.size = 64 ∧
        -- They differ.
        a ≠ b ∧
        -- They have one SHA-256 digest.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b) := by
  obtain ⟨gindex, leaf, indexed, committeeRooted, bound⟩ :=
    validateLightClientUpdate_nextSyncCommittee accepted committee state rooted
  rw [layout, Except.ok.injEq] at indexed
  subst indexed
  -- A committee is a fixed number of keys, so it has a root.
  obtain ⟨node, nodeRooted⟩ := SszType.hashTreeRoot_total
    (SszType.sized_of_countsBounded rfl (state.nextSyncCommittee altair))
  exact ⟨leaf, node, committeeRooted, nodeRooted,
    bound node (BeaconState.nodeRoot_nextSyncCommittee altair state
      (fun _ => SszType.sized_of_hashTreeRoot rooted) nodeRooted)⟩

/-- A new store's committee is the trusted state's current one, or SHA-256 collides. -/
theorem initializeLightClientStore_currentSyncCommittee {config : Config}
    {trustedBlockRoot : Root} {bootstrap : LightClientBootstrap preset fork}
    {store : LightClientStore preset fork}
    -- The client initializes the store `store` from the bootstrap and the trusted block root.
    (computed : initializeLightClientStore config trustedBlockRoot bootstrap = .ok store)
    -- The beacon state of a fork `stateFork` has a lawful SSZ type.
    {stateFork : Fork} [LawfulSszType (BeaconState preset stateFork)]
    -- A committee has at least one seat, and the fork of the state is Altair or later.
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] (altair : .altair ≤ stateFork)
    (state : BeaconState preset stateFork)
    -- The root of the beacon state `state` is the state root of the bootstrap header.
    (rooted : SszType.hashTreeRoot state = .ok bootstrap.header.beacon.stateRoot)
    -- At the slot of that header, the client must read the committee at the index of that fork.
    (layout : currentSyncCommitteeGindexAtSlot (preset := preset) (fork := fork) config
      bootstrap.header.beacon.slot = .ok (currentSyncCommitteeGindex stateFork)) :
    -- The root of the committee of the store is `leaf`.
    ∃ leaf node, SszType.hashTreeRoot store.currentSyncCommittee = .ok leaf ∧
      -- The root of the current committee of the state is `node`.
      SszType.hashTreeRoot (state.currentSyncCommittee altair) = .ok node ∧
      -- The two roots are equal, as the branch of the bootstrap proves.
      (leaf = node ∨
        -- Or the full node builds a branch `honest` for the state at the index of that fork.
        ∃ honest a b, computeMerkleProof state (currentSyncCommitteeGindex stateFork) = .ok honest ∧
        -- The search over the last log2(index) nodes of the two branches names `a` and `b`.
        findBranchCollision (currentSyncCommitteeGindex stateFork) 0 ⟨leaf.toArray⟩ ⟨node.toArray⟩
            ((bootstrap.currentSyncCommitteeBranch.toList.drop
              (bootstrap.currentSyncCommitteeBranch.toList.length -
                Nat.log2 (currentSyncCommitteeGindex stateFork))).map fun node => ⟨node.toArray⟩)
            ((honest.drop (honest.length - Nat.log2 (currentSyncCommitteeGindex stateFork))).map
              fun node => ⟨node.toArray⟩) = some (a, b) ∧
        -- They are messages of 64 bytes each.
        a.size = 64 ∧ b.size = 64 ∧
        -- They differ.
        a ≠ b ∧
        -- They have one SHA-256 digest.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b) := by
  obtain ⟨_, kept, gindex, leaf, indexed, leafRooted, valid⟩ :=
    initializeLightClientStore_proves computed
  rw [kept]
  rw [layout, Except.ok.injEq] at indexed
  subst indexed
  -- A committee is a fixed number of keys, so it has a root.
  obtain ⟨node, nodeRooted⟩ := SszType.hashTreeRoot_total
    (SszType.sized_of_countsBounded rfl (state.currentSyncCommittee altair))
  exact ⟨leaf, node, leafRooted, nodeRooted,
    isValidNormalizedMerkleBranch_value (currentSyncCommitteeGindexAtSlot_named layout) valid state
      rooted (BeaconState.nodeRoot_currentSyncCommittee altair state
        (fun _ => SszType.sized_of_hashTreeRoot rooted) nodeRooted)⟩

/-- The one aggregate call that the client checks on an update, as a set of calls.

The call holds the keys of the members whose bit is set, for the committee of the store.

It holds the signing root of the attested header, as bytes, and the signature of the aggregate.

The set is empty when the signing root cannot be computed, and the client then rejects the update.
-/
def updateSignatureCall (config : Config) (store : LightClientStore preset fork)
    (update : LightClientUpdate preset fork) (genesisValidatorsRoot : Root) :
    Array Cryptography.Bls.BLSPubkey × ByteArray × Cryptography.Bls.BLSSignature → Prop :=
  fun call => ∃ signingRoot,
    syncCommitteeSigningRoot config update genesisValidatorsRoot = .ok signingRoot ∧
      call = ((store.signatureCommittee update).participantKeys
          update.syncAggregate.syncCommitteeBits,
        bytesOfVector signingRoot, update.syncAggregate.syncCommitteeSignature)

/-- What the signature of an accepted update authenticates, under the assumption on it. -/
theorem validateLightClientUpdate_signed {config : Config} {checks : SignatureChecks}
    {store : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root}
    -- The client accepts the update against the store at the current slot.
    (accepted : validateLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok ())
    -- A relation that says which key signed which message.
    {signed : Cryptography.Bls.BLSPubkey → ByteArray → Prop}
    -- The assumption on aggregate checks holds for the one call the client checks on this update.
    (sound : checks.AggregateSoundOn
      (updateSignatureCall config store update genesisValidatorsRoot) signed) :
    -- The signing root of the attested header is computed, as `signingRoot`.
    ∃ signingRoot, syncCommitteeSigningRoot config update genesisValidatorsRoot =
        .ok signingRoot ∧
      -- At least `MIN_SYNC_COMMITTEE_PARTICIPANTS` keys have their bits set.
      preset.MIN_SYNC_COMMITTEE_PARTICIPANTS.toNat ≤
        -- They are seats of the committee of the store for the signature period of the update.
        ((store.signatureCommittee update).participantKeys
          update.syncAggregate.syncCommitteeBits).size ∧
      -- Every member whose bit is set signed the signing root of the attested header.
      ∀ key ∈ (store.signatureCommittee update).participantKeys
          update.syncAggregate.syncCommitteeBits,
        signed key (bytesOfVector signingRoot) := by
  obtain ⟨participants, -, -, -, signingRoot, rooted, verified⟩ :=
    validateLightClientUpdate_proves accepted
  refine ⟨signingRoot, rooted, by rw [SyncCommittee.size_participantKeys]; exact participants,
    fun key member => sound _ _ _ ⟨signingRoot, rooted, rfl⟩ verified _ member⟩

/-- An accepted update was signed by a member outside any set that holds fewer committee seats. -/
theorem validateLightClientUpdate_signed_outside {config : Config} {checks : SignatureChecks}
    {store : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root}
    -- The client accepts the update against the store at the current slot.
    (accepted : validateLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok ())
    -- A relation that says which key signed which message.
    {signed : Cryptography.Bls.BLSPubkey → ByteArray → Prop}
    -- The assumption on aggregate checks holds for the one call the client checks on this update.
    (sound : checks.AggregateSoundOn
      (updateSignatureCall config store update genesisValidatorsRoot) signed)
    -- Take a set of keys, such as those that may sign anything.
    (excluded : Cryptography.Bls.BLSPubkey → Bool)
    -- Suppose it holds fewer seats of the signing committee than there are signers.
    (few : (store.signatureCommittee update).pubkeys.toList.countP excluded <
      update.syncAggregate.participants) :
    -- The signed root is the signing root of the attested header.
    ∃ signingRoot, syncCommitteeSigningRoot config update genesisValidatorsRoot =
        .ok signingRoot ∧
      -- Some key of the signing committee has its bit set.
      ∃ key ∈ (store.signatureCommittee update).participantKeys
          update.syncAggregate.syncCommitteeBits,
        -- That key is outside the set.
        excluded key = false ∧
        -- It signed the signing root.
        signed key (bytesOfVector signingRoot) := by
  obtain ⟨signingRoot, rooted, -, all⟩ := validateLightClientUpdate_signed accepted sound
  refine ⟨signingRoot, rooted, ?_⟩
  -- The signers are seats of the committee, so the set holds fewer of them than there are.
  have seats := ((store.signatureCommittee update).participantKeys_sublist
    update.syncAggregate.syncCommitteeBits).countP_le (p := excluded)
  have count := SyncCommittee.size_participantKeys (store.signatureCommittee update)
    update.syncAggregate.syncCommitteeBits
  generalize (store.signatureCommittee update).participantKeys
    update.syncAggregate.syncCommitteeBits = signers at seats count all ⊢
  -- If every signer were in the set, the set would hold every signer.
  refine Classical.byContradiction fun none => absurd few (Nat.not_lt.mpr ?_)
  have inside : ∀ key ∈ signers.toList, excluded key = true := fun key member => by
    cases outside : excluded key
    · exact absurd ⟨key, Array.mem_toList_iff.mp member, outside,
        all key (Array.mem_toList_iff.mp member)⟩ none
    · rfl
  rw [SyncAggregate.participants, ← count, ← Array.length_toList,
    ← List.countP_eq_length.mpr inside]
  exact seats

end EthLib.Consensus
