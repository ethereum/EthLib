module

public import EthLib.Consensus.Proofs.LightClient.Authenticate

/-!
# Proofs: two updates that move the finalized header share a third of the committee

A light client moves its finalized header only when two thirds of the sync committee signed.

So two such updates, under one committee, have at least a third of its seats set in both.

Under the signature assumption, the keys of those seats signed the attested headers of both.

That is not a fault by itself: an honest member signs a new head at every slot.

Two such updates with one attested beacon header prove one finalized root.

Otherwise a search over the two finality branches names a SHA-256 collision.

A forced update moves the finalized header without two thirds, so these results leave it out.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

/-- Two bit lists of one length have many bits set in both.

The two counts of set bits add up to at most the length plus the count of bits set in both. -/
theorem count_add_count_le_count_zipWith_and :
    ∀ first second : List Bool, first.length = second.length →
      first.count true + second.count true ≤
        first.length + (List.zipWith (· && ·) first second).count true
  | [], [], _ => by simp
  | [], _ :: _, same => absurd same (by simp)
  | _ :: _, [], same => absurd same (by simp)
  | a :: first, b :: second, same => by
    have rest := count_add_count_le_count_zipWith_and first second (by simpa using same)
    cases a <;> cases b <;> simp <;> omega

variable {preset : Preset} {fork : Fork}

/-- An update moves the finalized header exactly when two thirds signed and its header is newer. -/
theorem processLightClientUpdate_finalizedHeader_ne_iff {config : Config}
    {checks : SignatureChecks} {store after : LightClientStore preset fork}
    {update : LightClientUpdate preset fork} {currentSlot : Slot} {genesisValidatorsRoot : Root}
    -- The store processes the update, at the current slot, into the store `after`.
    (computed : processLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok after) :
    -- The finalized header changes exactly when the two facts below hold.
    after.finalizedHeader ≠ store.finalizedHeader ↔
      -- At least two thirds of the seats of the committee signed the update.
      preset.SYNC_COMMITTEE_SIZE.toNat * 2 ≤ update.syncAggregate.participants * 3 ∧
        -- The finalized header of the update is at a later slot than the one of the store.
        store.finalizedHeader.beacon.slot < update.finalizedHeader.beacon.slot := by
  rw [processLightClientUpdate_finalizedHeader computed]
  split
  · rename_i moved
    refine ⟨fun _ => moved, fun _ same => ?_⟩
    have newer := moved.2
    rw [same] at newer
    exact UInt64.lt_irrefl _ newer
  · rename_i kept
    exact ⟨fun moved => absurd rfl moved, fun moved => absurd moved kept⟩

/-- An update that moves the finalized header proves a finalized root.

The finalized slot is above the slot of the store, so the header is not the empty one.

An update without a finality branch carries the empty header, whose slot is zero. -/
theorem processLightClientUpdate_isFinalityUpdate {config : Config}
    {checks : SignatureChecks} {store after : LightClientStore preset fork}
    {update : LightClientUpdate preset fork} {currentSlot : Slot} {genesisValidatorsRoot : Root}
    (computed : processLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok after)
    (moved : after.finalizedHeader ≠ store.finalizedHeader) :
    update.isFinalityUpdate = true := by
  have newer := ((processLightClientUpdate_finalizedHeader_ne_iff computed).mp moved).2
  have checked := (validateLightClientUpdate_proves
    (processLightClientUpdate_eq_ok_iff.mp computed).1).2.1
  cases finality : update.isFinalityUpdate
  · -- Without a finality branch, the check holds the finalized header to the empty header.
    unfold validateFinality at checked
    simp only [finality, Bool.not_false, ↓reduceIte] at checked
    rw [LightClientHeader.slot_eq_zero_of_sameSszValue_empty (Base.ensure_ok_iff.mp checked)]
      at newer
    exact (UInt64.not_lt_zero newer).elim
  · rfl

/-- Two updates that move the finalized header have a third of the committee set in both. -/
theorem processLightClientUpdate_overlap {config : Config} {checks : SignatureChecks}
    {store₁ after₁ store₂ after₂ : LightClientStore preset fork}
    {update₁ update₂ : LightClientUpdate preset fork} {currentSlot₁ currentSlot₂ : Slot}
    {genesisValidatorsRoot : Root}
    -- The first store processes the first update into the store `after₁`.
    (computed₁ : processLightClientUpdate config checks store₁ update₁ currentSlot₁
      genesisValidatorsRoot = .ok after₁)
    -- The first update moves the finalized header of the first store.
    (moved₁ : after₁.finalizedHeader ≠ store₁.finalizedHeader)
    -- The second store processes the second update into the store `after₂`.
    (computed₂ : processLightClientUpdate config checks store₂ update₂ currentSlot₂
      genesisValidatorsRoot = .ok after₂)
    -- The second update moves the finalized header of the second store.
    (moved₂ : after₂.finalizedHeader ≠ store₂.finalizedHeader) :
    -- A third of the committee size is at most the count of seats set in both bit lists.
    preset.SYNC_COMMITTEE_SIZE.toNat ≤
      3 * (List.zipWith (· && ·) update₁.syncAggregate.syncCommitteeBits.bits.toList
        update₂.syncAggregate.syncCommitteeBits.bits.toList).count true := by
  have first := ((processLightClientUpdate_finalizedHeader_ne_iff computed₁).mp moved₁).1
  have second := ((processLightClientUpdate_finalizedHeader_ne_iff computed₂).mp moved₂).1
  have shared := count_add_count_le_count_zipWith_and
    update₁.syncAggregate.syncCommitteeBits.bits.toList
    update₂.syncAggregate.syncCommitteeBits.bits.toList (by simp)
  unfold SyncAggregate.participants at first second
  simp only [Vector.length_toList] at shared
  omega

/-- Under the signature assumption, the key of each seat whose bit is set signed the update. -/
theorem validateLightClientUpdate_signed_seat {config : Config} {checks : SignatureChecks}
    {store : LightClientStore preset fork} {update : LightClientUpdate preset fork}
    {currentSlot : Slot} {genesisValidatorsRoot : Root}
    -- The store accepts the update at the current slot.
    (accepted : validateLightClientUpdate config checks store update currentSlot
      genesisValidatorsRoot = .ok ())
    {signed : Cryptography.Bls.BLSPubkey → ByteArray → Prop}
    -- Signature assumption: an aggregate the checks accept on this call was signed by each key.
    (sound : checks.AggregateSoundOn
      (updateSignatureCall config store update genesisValidatorsRoot) signed)
    {signingRoot : Root}
    -- The update has the signing root `signingRoot`, that of its attested header.
    (rooted : syncCommitteeSigningRoot config update genesisValidatorsRoot = .ok signingRoot)
    -- A seat of the committee.
    (seat : Fin preset.SYNC_COMMITTEE_SIZE.toNat)
    -- Its bit is set in the update.
    (set : update.syncAggregate.syncCommitteeBits.bits[seat] = true) :
    -- The key at that seat, in the committee that the store reads for the update, signed that root.
    signed (store.signatureCommittee update).pubkeys[seat] (bytesOfVector signingRoot) := by
  obtain ⟨root, computedRoot, -, all⟩ := validateLightClientUpdate_signed accepted sound
  obtain rfl : root = signingRoot := Except.ok.inj (computedRoot.symm.trans rooted)
  exact all _ (SyncCommittee.mem_participantKeys _ _ seat set)

/-- Under one committee, the key of a seat set in two accepted updates signed both of them. -/
theorem validateLightClientUpdate_overlap_signed {config : Config} {checks : SignatureChecks}
    {store₁ store₂ : LightClientStore preset fork}
    {update₁ update₂ : LightClientUpdate preset fork} {currentSlot₁ currentSlot₂ : Slot}
    {genesisValidatorsRoot : Root}
    -- The first store accepts the first update.
    (accepted₁ : validateLightClientUpdate config checks store₁ update₁ currentSlot₁
      genesisValidatorsRoot = .ok ())
    -- The second store accepts the second update.
    (accepted₂ : validateLightClientUpdate config checks store₂ update₂ currentSlot₂
      genesisValidatorsRoot = .ok ())
    -- Each store reads one committee for its update, the same for both.
    (committee : store₁.signatureCommittee update₁ = store₂.signatureCommittee update₂)
    {signed : Cryptography.Bls.BLSPubkey → ByteArray → Prop}
    -- Signature assumption on the aggregate call of the first update.
    (sound₁ : checks.AggregateSoundOn
      (updateSignatureCall config store₁ update₁ genesisValidatorsRoot) signed)
    -- Signature assumption on the aggregate call of the second update.
    (sound₂ : checks.AggregateSoundOn
      (updateSignatureCall config store₂ update₂ genesisValidatorsRoot) signed)
    {signingRoot₁ signingRoot₂ : Root}
    -- The signing root of the attested header of the first update.
    (rooted₁ : syncCommitteeSigningRoot config update₁ genesisValidatorsRoot = .ok signingRoot₁)
    -- The signing root of the attested header of the second update.
    (rooted₂ : syncCommitteeSigningRoot config update₂ genesisValidatorsRoot = .ok signingRoot₂)
    -- A seat of the committee.
    (seat : Fin preset.SYNC_COMMITTEE_SIZE.toNat)
    -- Its bit is set in the first update.
    (set₁ : update₁.syncAggregate.syncCommitteeBits.bits[seat] = true)
    -- Its bit is set in the second update.
    (set₂ : update₂.syncAggregate.syncCommitteeBits.bits[seat] = true) :
    -- The key at that seat signed the first signing root.
    signed (store₁.signatureCommittee update₁).pubkeys[seat] (bytesOfVector signingRoot₁) ∧
      -- It signed the second signing root.
      signed (store₁.signatureCommittee update₁).pubkeys[seat] (bytesOfVector signingRoot₂) := by
  refine ⟨validateLightClientUpdate_signed_seat accepted₁ sound₁ rooted₁ seat set₁, ?_⟩
  rw [committee]
  exact validateLightClientUpdate_signed_seat accepted₂ sound₂ rooted₂ seat set₂

/-- Two updates that move the finalized header from one attested beacon header agree on its root. -/
theorem processLightClientUpdate_finalized_agree {config : Config} {checks : SignatureChecks}
    {store₁ after₁ store₂ after₂ : LightClientStore preset fork}
    {update₁ update₂ : LightClientUpdate preset fork} {currentSlot₁ currentSlot₂ : Slot}
    {genesisValidatorsRoot : Root}
    -- The first store processes the first update into the store `after₁`.
    (computed₁ : processLightClientUpdate config checks store₁ update₁ currentSlot₁
      genesisValidatorsRoot = .ok after₁)
    -- The first update moves the finalized header of the first store.
    (moved₁ : after₁.finalizedHeader ≠ store₁.finalizedHeader)
    -- The second store processes the second update into the store `after₂`.
    (computed₂ : processLightClientUpdate config checks store₂ update₂ currentSlot₂
      genesisValidatorsRoot = .ok after₂)
    -- The second update moves the finalized header of the second store.
    (moved₂ : after₂.finalizedHeader ≠ store₂.finalizedHeader)
    -- The two updates have one attested beacon header.
    (attested : update₁.attestedHeader.beacon = update₂.attestedHeader.beacon) :
    -- The slot of that header gives the index `gindex` of the finalized root.
    ∃ gindex root₁ root₂, finalizedRootGindexAtSlot (preset := preset) (fork := fork) config
        update₁.attestedHeader.beacon.slot = .ok gindex ∧
      -- The finalized beacon header of the first update has the root `root₁`.
      SszType.hashTreeRoot update₁.finalizedHeader.beacon = .ok root₁ ∧
      -- The finalized beacon header of the second update has the root `root₂`.
      SszType.hashTreeRoot update₂.finalizedHeader.beacon = .ok root₂ ∧
      -- The two finalized block roots are equal.
      (root₁ = root₂ ∨
        -- Or the search over the last log2(gindex) nodes of the finality branches names `a`, `b`.
        ∃ a b,
        findBranchCollision gindex 0 ⟨root₁.toArray⟩ ⟨root₂.toArray⟩
            ((update₁.finalityBranch.toList.drop
              (update₁.finalityBranch.toList.length - Nat.log2 gindex)).map
                fun node => ⟨node.toArray⟩)
            ((update₂.finalityBranch.toList.drop
              (update₂.finalityBranch.toList.length - Nat.log2 gindex)).map
                fun node => ⟨node.toArray⟩) =
          some (a, b) ∧
        -- They are messages of 64 bytes each.
        a.size = 64 ∧ b.size = 64 ∧
        -- They differ.
        a ≠ b ∧
        -- They have one SHA-256 digest.
        Cryptography.Hash.Sha256.hash a = Cryptography.Hash.Sha256.hash b) := by
  -- Each update proves its finalized root with its branch, at the index of the attested slot.
  have proves (store after : LightClientStore preset fork) (update : LightClientUpdate preset fork)
      (currentSlot : Slot)
      (computed : processLightClientUpdate config checks store update currentSlot
        genesisValidatorsRoot = .ok after)
      (moved : after.finalizedHeader ≠ store.finalizedHeader) :
      ∃ gindex root, finalizedRootGindexAtSlot (preset := preset) (fork := fork) config
          update.attestedHeader.beacon.slot = .ok gindex ∧
        SszType.hashTreeRoot update.finalizedHeader.beacon = .ok root ∧
        isValidNormalizedMerkleBranch root update.finalityBranch.toList gindex
          update.attestedHeader.beacon.stateRoot = .ok true := by
    have newer := ((processLightClientUpdate_finalizedHeader_ne_iff computed).mp moved).2
    obtain ⟨gindex, root, indexed, named, valid⟩ := validateFinality_proves
      (validateLightClientUpdate_proves (processLightClientUpdate_eq_ok_iff.mp computed).1).2.1
      (processLightClientUpdate_isFinalityUpdate computed moved)
    -- The finalized slot is above the slot of the store, so the header is not the empty one.
    rcases named with ⟨empty, -⟩ | ⟨-, rooted⟩
    · rw [LightClientHeader.slot_eq_zero_of_sameSszValue_empty empty] at newer
      exact (UInt64.not_lt_zero newer).elim
    · exact ⟨gindex, root, indexed, rooted, valid⟩
  obtain ⟨gindex, root₁, indexed₁, rooted₁, valid₁⟩ :=
    proves store₁ after₁ update₁ currentSlot₁ computed₁ moved₁
  obtain ⟨gindex₂, root₂, indexed₂, rooted₂, valid₂⟩ :=
    proves store₂ after₂ update₂ currentSlot₂ computed₂ moved₂
  rw [← attested, indexed₁, Except.ok.injEq] at indexed₂
  subst indexed₂
  rw [← attested] at valid₂
  exact ⟨gindex, root₁, root₂, indexed₁, rooted₁, rooted₂,
    isValidNormalizedMerkleBranch_binding (finalizedRootGindexAtSlot_named indexed₁) valid₁
      valid₂⟩

end EthLib.Consensus
