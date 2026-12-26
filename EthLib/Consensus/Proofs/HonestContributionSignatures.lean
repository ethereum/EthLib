module

public import EthLib.Consensus.Proofs.HonestAggregation
public import EthLib.Consensus.Proofs.Gossip.SyncCommittee
public import EthLib.Consensus.Proofs.HonestSyncCommittee
public import EthLib.Consensus.Proofs.HonestValidator
public import EthLib.Cryptography.Proofs.Bls.AggregatePerm

/-!
# Proofs: honest sync contributions pass their signature check

The contribution counts one signature per participating seat, in the order read by gossip.

A key that holds several seats contributes its signature once for each of those seats.

Repeated messages for a key do not add signatures: each seat takes the first matching message.

The selected secret keys must not sum to zero.

A contribution and proof that its aggregator makes and signs passes both of its signature checks.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- A subcommittee slice has one key for each of its seats. -/
private theorem syncSubcommitteePubkeys_length {committee : SyncCommittee preset}
    {subcommitteeIndex : UInt64} (inRange : subcommitteeIndex < SYNC_COMMITTEE_SUBNET_COUNT) :
    (syncSubcommitteePubkeys committee subcommitteeIndex.toNat).length =
      syncSubcommitteeSize preset := by
  have below : subcommitteeIndex.toNat < Networking.Enr.SYNC_COMMITTEE_SUBNET_COUNT := by
    simpa [SYNC_COMMITTEE_SUBNET_COUNT, Networking.Enr.SYNC_COMMITTEE_SUBNET_COUNT,
      UInt64.lt_iff_toNat_lt] using inRange
  have room : (subcommitteeIndex.toNat + 1) * syncSubcommitteeSize preset ≤
      preset.SYNC_COMMITTEE_SIZE.toNat :=
    calc (subcommitteeIndex.toNat + 1) * syncSubcommitteeSize preset
        ≤ Networking.Enr.SYNC_COMMITTEE_SUBNET_COUNT * syncSubcommitteeSize preset :=
          Nat.mul_le_mul_right _ below
      _ ≤ preset.SYNC_COMMITTEE_SIZE.toNat := Nat.mul_div_le _ _
  rw [Nat.succ_mul] at room
  simp only [syncSubcommitteePubkeys, List.length_take, List.length_drop, Vector.length_toList]
  omega

/-- Reading the seats in order gives the subcommittee slice. -/
private theorem syncSubcommitteePubkeys_eq_map {committee : SyncCommittee preset}
    {subcommitteeIndex : UInt64} (inRange : subcommitteeIndex < SYNC_COMMITTEE_SUBNET_COUNT) :
    syncSubcommitteePubkeys committee subcommitteeIndex.toNat =
      (List.finRange (syncSubcommitteeSize preset)).map
        (syncSubcommitteeKey committee subcommitteeIndex inRange) := by
  apply List.ext_getElem
  · simp [syncSubcommitteePubkeys_length inRange]
  · intro index left right
    simp [syncSubcommitteeKey, List.getElem_map, List.getElem_finRange]

/-- The first input message for each participating seat, with its registry key. -/
private def contributionEntries (keyed : List (BLSPubkey × SyncCommitteeMessage))
    (pubkeys : List BLSPubkey) : List (BLSPubkey × SyncCommitteeMessage) :=
  pubkeys.filterMap fun pubkey => keyed.find? (·.1 = pubkey)

/-- The selected entries have exactly the keys picked by the bits, with multiplicity. -/
private theorem contributionEntries_keys (keyed : List (BLSPubkey × SyncCommitteeMessage))
    (pubkeys : List BLSPubkey) :
    (contributionEntries keyed pubkeys).map Prod.fst =
      (pubkeys.zip (pubkeys.map fun pubkey => keyed.any (·.1 = pubkey))).filterMap
        (fun (pubkey, bit) => if bit then some pubkey else none) := by
  induction pubkeys with
  | nil => rfl
  | cons pubkey pubkeys ih =>
    have foundSome := List.isSome_find? (xs := keyed) (f := fun entry => decide (entry.1 = pubkey))
    cases found : keyed.find? (·.1 = pubkey) with
    | none =>
      have absent : keyed.any (·.1 = pubkey) = false := by simpa [found] using foundSome.symm
      simpa [contributionEntries, found, absent] using ih
    | some entry =>
      have present : keyed.any (·.1 = pubkey) = true := by simpa [found] using foundSome.symm
      have same : entry.1 = pubkey := by simpa using List.find?_some found
      simpa [contributionEntries, found, present, same] using congrArg (pubkey :: ·) ih

/-- Every entry selected for a seat came from the registry lookup. -/
private theorem mem_keyed_of_mem_contributionEntries
    {keyed : List (BLSPubkey × SyncCommitteeMessage)} {pubkeys : List BLSPubkey}
    {entry : BLSPubkey × SyncCommitteeMessage}
    (member : entry ∈ contributionEntries keyed pubkeys) : entry ∈ keyed := by
  obtain ⟨pubkey, _, found⟩ := List.mem_filterMap.mp member
  exact List.mem_of_find?_eq_some found

/-- Mapping the selected entries is the same as selecting their images. -/
private theorem map_selected {α β : Type} (entries : List (α × Bool)) (f : α → β) :
    (entries.filterMap (fun (value, bit) => if bit then some value else none)).map f =
      entries.filterMap (fun (value, bit) => if bit then some (f value) else none) := by
  rw [List.map_filterMap]
  congr 1
  funext entry
  rcases entry with ⟨value, bit⟩
  cases bit <;> rfl

/-- Selected registry messages verify under their keys in seat order. -/
private theorem contributionEntries_verify
    -- Messages with their registry keys, the keys of the seats, the secret keys and the message.
    (keyed : List (BLSPubkey × SyncCommitteeMessage)) (pubkeys : List BLSPubkey)
    (secret : BLSPubkey → Signatures.SecretKey) (message : ByteArray)
    -- Take each entry of the keyed messages.
    (honest : ∀ entry ∈ keyed,
      -- Its key is the public key of its secret key.
      entry.1 = Signatures.skToPk (secret entry.1) ∧
        -- That secret key signs the message to the signature of the entry.
        Signatures.sign (secret entry.1) message = .ok entry.2.signature)
    {signature : BLSSignature}
    -- The signatures of the first message for each set seat aggregate to `signature`.
    (aggregated : Signatures.aggregate
      ((contributionEntries keyed pubkeys).map fun entry => entry.2.signature).toArray =
        .ok signature)
    -- The secret keys of those entries do not sum to zero.
    (nonzero : (((contributionEntries keyed pubkeys).map fun entry => secret entry.1).map
      (·.val)).sum ≠ 0) :
    -- The aggregate verifies on the message under the keys of those entries, in seat order.
    Signatures.fastAggregateVerify
      ((contributionEntries keyed pubkeys).map Prod.fst).toArray message signature = true := by
  have signed : List.Forall₂ (fun key sig => Signatures.sign key message = .ok sig)
      ((contributionEntries keyed pubkeys).map fun entry => secret entry.1)
      ((contributionEntries keyed pubkeys).map fun entry => entry.2.signature) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro entry member
    exact (honest entry (mem_keyed_of_mem_contributionEntries member)).2
  have nonempty : (contributionEntries keyed pubkeys).map (fun entry => secret entry.1) ≠ [] := by
    intro empty
    simp [empty] at nonzero
  have verifies := Signatures.fastAggregateVerify_aggregate_of_forall₂ signed nonempty nonzero
    (by simpa [List.map_map, Function.comp_def] using aggregated)
  have keys : (((contributionEntries keyed pubkeys).map fun entry => secret entry.1).map
      Signatures.skToPk) =
      (contributionEntries keyed pubkeys).map Prod.fst := by
    -- A lambda, not a composition, so the kernel never unfolds a key to compare it.
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro entry member
    exact (honest entry (mem_keyed_of_mem_contributionEntries member)).1.symm
  simpa only [keys] using verifies

/-- A contribution of honest messages passes the signature check of its topic. -/
theorem isValidContributionSignature_constructSyncCommitteeContribution
    {config : Config} {state : BeaconState preset fork} {committee : SyncCommittee preset}
    {blockRoot : Root} {subcommitteeIndex : UInt64} {messages : List SyncCommitteeMessage}
    {contribution : SyncCommitteeContribution preset} {domain : Domain} {signingRoot : Root}
    -- The secret key behind each public key.
    (secret : BLSPubkey → Signatures.SecretKey)
    -- The contribution is built from the messages, on the block root and the subcommittee.
    (built : constructSyncCommitteeContribution state committee blockRoot subcommitteeIndex
      messages = .ok contribution)
    -- The domain of sync committees at the epoch of the slot of the state is `domain`.
    (domained : getDomain config state DOMAIN_SYNC_COMMITTEE
      (some (computeEpochAtSlot preset state.slot)) = .ok domain)
    -- The signing root of the block root under that domain is `signingRoot`.
    (rooted : computeSigningRoot blockRoot domain = .ok signingRoot)
    -- Take each message on the block root at the slot of the state, and its validator.
    (honest : ∀ message ∈ messages, message.slot = state.slot →
      message.beaconBlockRoot = blockRoot → ∀ validator,
      getValidator state message.validatorIndex = .ok validator →
        -- The registered public key of the validator is that of its secret key.
        validator.pubkey = Signatures.skToPk (secret validator.pubkey) ∧
          -- That secret key signs the signing root to the signature of the message.
          Signatures.sign (secret validator.pubkey) (Base.bytesOfVector signingRoot) =
            .ok message.signature)
    -- The secret keys of the set seats, counted once per seat, do not sum to zero.
    (nonzero : ((((syncSubcommitteePubkeys committee subcommitteeIndex.toNat).zip
        contribution.aggregationBits.bits.toList).filterMap
        (fun (pubkey, bit) => if bit then some (secret pubkey) else none)).map (·.val)).sum ≠ 0) :
    -- The check, on the same subcommittee keys as the construction, passes.
    isValidContributionSignature config .bls state
      (syncSubcommitteePubkeys committee subcommitteeIndex.toNat) contribution = .ok true := by
  unfold constructSyncCommitteeContribution at built
  split at built
  · rename_i inRange
    dsimp only at built
    split at built
    · simp [throw, throwThe, MonadExceptOf.throw] at built
    obtain ⟨keyed, keyedOk, built⟩ := bind_ok_iff.mp built
    split at built
    · simp [throw, throwThe, MonadExceptOf.throw] at built
    obtain ⟨signature, aggregated, built⟩ := bind_ok_iff.mp built
    -- At the point at infinity there is no contribution.
    cases signature with
    | none => simp [throw, throwThe, MonadExceptOf.throw] at built
    | some signature =>
    simp only [pure, Except.pure, Except.ok.injEq] at built
    subst built
    let pubkeys := syncSubcommitteePubkeys committee subcommitteeIndex.toNat
    have pubkeysEq := syncSubcommitteePubkeys_eq_map (committee := committee) inRange
    have bitsEq :
        (Vector.ofFn fun seat : Fin (syncSubcommitteeSize preset) =>
          keyed.any (·.1 = syncSubcommitteeKey committee subcommitteeIndex inRange seat)).toList =
        pubkeys.map (fun pubkey => keyed.any (·.1 = pubkey)) := by
      rw [show pubkeys = _ from pubkeysEq]
      simp [Vector.toList_ofFn, List.finRange, List.map_ofFn, Function.comp_def]
    have entriesHonest : ∀ entry ∈ keyed,
        entry.1 = Signatures.skToPk (secret entry.1) ∧
          Signatures.sign (secret entry.1) (Base.bytesOfVector signingRoot) =
            .ok entry.2.signature := by
      rintro ⟨pubkey, message⟩ member
      obtain ⟨original, originalMember, read⟩ := mapM_ok_mem keyedOk _ member
      obtain ⟨validator, found, read⟩ := bind_ok_iff.mp read
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at read
      obtain ⟨rfl, rfl⟩ := read
      have sameMessage := List.mem_filter.mp originalMember
      exact honest original sameMessage.1 (of_decide_eq_true sameMessage.2).1
        (of_decide_eq_true sameMessage.2).2 validator (mapError_ok_iff.mp found)
    have aggregated' : Signatures.aggregate
        ((contributionEntries keyed pubkeys).map fun entry => entry.2.signature).toArray =
          .ok signature := by
      rw [mapError_ok_iff, blsAggregateSignatures_eq_ok_some_iff] at aggregated
      simpa only [contributionEntries, pubkeys, pubkeysEq, List.map_filterMap,
        List.filterMap_map, Function.comp_def] using aggregated.1
    have selected :
        (contributionEntries keyed pubkeys).map (fun entry => secret entry.1) =
        (pubkeys.zip (pubkeys.map fun pubkey => keyed.any (·.1 = pubkey))).filterMap
          (fun (pubkey, bit) => if bit then some (secret pubkey) else none) := by
      calc
        _ = ((contributionEntries keyed pubkeys).map Prod.fst).map secret := by
          simp [List.map_map]
        _ = _ := by rw [contributionEntries_keys, map_selected]
    have nonzero' : (((contributionEntries keyed pubkeys).map fun entry => secret entry.1).map
        (·.val)).sum ≠ 0 := by
      rw [selected]
      simpa only [bitsEq] using nonzero
    have verifies := contributionEntries_verify keyed pubkeys secret
        (Base.bytesOfVector signingRoot)
      entriesHonest aggregated' nonzero'
    have participants :
        (pubkeys.zip (pubkeys.map fun pubkey => keyed.any (·.1 = pubkey))).filterMap
          (fun entry => if entry.2 then some entry.1 else none) =
        (contributionEntries keyed pubkeys).map Prod.fst :=
      (contributionEntries_keys keyed pubkeys).symm
    simp only [isValidContributionSignature, domained, rooted, Except.mapError, bind,
      Except.bind, pure, Except.pure]
    apply congrArg (Except.ok (ε := ForkChoiceError))
    unfold syncAggregateVerify
    dsimp only [pubkeys] at participants verifies bitsEq
    simp only [bitsEq, participants, SignatureChecks.bls, verifies, Bool.or_true]
  · simp [throw, throwThe, MonadExceptOf.throw] at built

/-- A key with a seat on the subnet of a subcommittee is a key of that subcommittee. -/
private theorem mem_syncSubcommitteePubkeys_of_subnet {committee : SyncCommittee preset}
    {subcommitteeIndex : UInt64} {pubkey : BLSPubkey}
    -- The subcommittee index is below the number of subnets.
    (inRange : subcommitteeIndex < SYNC_COMMITTEE_SUBNET_COUNT)
    -- The subcommittee has a seat.
    (nonempty : syncSubcommitteePubkeys committee subcommitteeIndex.toNat ≠ [])
    -- The subnets of the key hold the index.
    (onSubnet : subcommitteeIndex ∈ syncSubnetsOfPubkey committee pubkey) :
    -- The key holds a seat of the slice of the subcommittee.
    pubkey ∈ syncSubcommitteePubkeys committee subcommitteeIndex.toNat := by
  obtain ⟨position, seat, subnet⟩ := mem_syncSubnetsOfPubkey.mp onSubnet
  have positive : 0 < syncSubcommitteeSize preset := by
    rw [← syncSubcommitteePubkeys_length (committee := committee) inRange]
    exact List.length_pos_iff.mpr nonempty
  have inside : position < preset.SYNC_COMMITTEE_SIZE.toNat := by
    simpa using (List.getElem?_eq_some_iff.mp seat).1
  have index : position / syncSubcommitteeSize preset = subcommitteeIndex.toNat := by
    have := preset.SYNC_COMMITTEE_SIZE.toNat_lt
    have := Nat.div_le_self position (syncSubcommitteeSize preset)
    rw [← subnet, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  -- The seat is at the position of its remainder in the slice.
  refine List.mem_iff_getElem?.mpr ⟨position % syncSubcommitteeSize preset, ?_⟩
  rw [syncSubcommitteePubkeys, List.getElem?_take_of_lt (Nat.mod_lt _ positive),
    List.getElem?_drop, ← index, Nat.mul_comm, Nat.div_add_mod]
  exact seat

/-- A nonzero sum over selected keys needs at least one set bit. -/
private theorem any_of_nonzero_selected (pubkeys : List BLSPubkey) (bits : List Bool)
    (secret : BLSPubkey → Signatures.SecretKey)
    (nonzero : (((pubkeys.zip bits).filterMap
      (fun (pubkey, bit) => if bit then some (secret pubkey) else none)).map (·.val)).sum ≠ 0) :
    bits.any id = true := by
  have nonempty : (pubkeys.zip bits).filterMap
      (fun (pubkey, bit) => if bit then some (secret pubkey) else none) ≠ [] := by
    intro empty
    simp [empty] at nonzero
  obtain ⟨key, member⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨⟨pubkey, bit⟩, seated, chosen⟩ := List.mem_filterMap.mp member
  have set : bit = true := by cases bit <;> simp_all
  exact List.any_eq_true.mpr ⟨bit, (List.of_mem_zip seated).2, set⟩

/-- An honest contribution passes the check of its aggregate signature on its topic. -/
theorem validateContributionAndProof_eq_accept_of_construct
    {config : Config} {state : BeaconState preset fork} {committee : SyncCommittee preset}
    {blockRoot : Root} {subcommitteeIndex : UInt64} {messages : List SyncCommitteeMessage}
    {signed : SignedContributionAndProof preset} {domain : Domain} {signingRoot : Root}
    {seen : Seen} {store : Store preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    {currentTimeMs : UInt64} {current selected signedByAggregator : Bool} {aggregator : Validator}
    -- The secret key behind each public key.
    (secret : BLSPubkey → Signatures.SecretKey)
    -- The contribution is built from the messages, on the block root and the subcommittee.
    (built : constructSyncCommitteeContribution state committee blockRoot subcommitteeIndex
      messages = .ok signed.message.contribution)
    -- The domain of sync committees at the epoch of the slot of the state is `domain`.
    (domained : getDomain config state DOMAIN_SYNC_COMMITTEE
      (some (computeEpochAtSlot preset state.slot)) = .ok domain)
    -- The signing root of the block root under that domain is `signingRoot`.
    (rooted : computeSigningRoot blockRoot domain = .ok signingRoot)
    -- Take each message on the block root at the slot of the state, and its validator.
    (honest : ∀ message ∈ messages, message.slot = state.slot →
      message.beaconBlockRoot = blockRoot → ∀ validator,
      getValidator state message.validatorIndex = .ok validator →
        -- The registered public key of the validator is that of its secret key.
        validator.pubkey = Signatures.skToPk (secret validator.pubkey) ∧
          -- That secret key signs the signing root to the signature of the message.
          Signatures.sign (secret validator.pubkey) (Base.bytesOfVector signingRoot) =
            .ok message.signature)
    -- The secret keys of the set seats, counted once per seat, do not sum to zero.
    (nonzero : ((((syncSubcommitteePubkeys committee subcommitteeIndex.toNat).zip
        signed.message.contribution.aggregationBits.bits.toList).filterMap
        (fun (pubkey, bit) => if bit then some (secret pubkey) else none)).map (·.val)).sum ≠ 0)
    -- The check of the clock gives `current`.
    (clock : store.isCurrentSlot config signed.message.contribution.slot currentTimeMs =
      .ok current)
    -- The head state of the store is `state`.
    (head : store.headState config = .ok state)
    -- The aggregator is a validator of the registry.
    (found : state.validators.data[signed.message.aggregatorIndex.toNat]? = some aggregator)
    -- The sync committee at the slot of the contribution is `committee`.
    (seats : syncCommitteeAtSlot state altair signed.message.contribution.slot = some committee)
    -- The check of the selection proof gives `selected`.
    (selection : isValidSignatureAtSlot config .bls state DOMAIN_SYNC_COMMITTEE_SELECTION_PROOF
      signed.message.contribution.slot
      (SyncAggregatorSelectionData.mk signed.message.contribution.slot
        signed.message.contribution.subcommitteeIndex)
      aggregator.pubkey signed.message.selectionProof = .ok selected)
    -- The check of the signature of the aggregator gives `signedByAggregator`.
    (bySigner : isValidSignatureAtSlot config .bls state DOMAIN_CONTRIBUTION_AND_PROOF
      signed.message.contribution.slot signed.message aggregator.pubkey signed.signature =
        .ok signedByAggregator) :
    -- The subnet and nonempty checks hold, and the topic accepts exactly when those below pass.
    validateContributionAndProof config .bls seen store altair signed currentTimeMs = .ok .accept ↔
      -- No earlier contribution of the slot, block root and subcommittee covers its bits.
      isNonStrictSuperset (seen.contributionBits
          (signed.message.contribution.slot, signed.message.contribution.beaconBlockRoot,
            signed.message.contribution.subcommitteeIndex))
          signed.message.contribution.aggregationBits.bits.toList = false ∧
        -- The aggregator has not yet been seen for the slot and the subcommittee.
        (signed.message.contribution.slot, signed.message.aggregatorIndex,
          signed.message.contribution.subcommitteeIndex) ∉ seen.syncContributionAggregatorKeys ∧
        -- The slot is current.
        current = true ∧
        -- The selection proof makes the validator an aggregator.
        isSyncCommitteeAggregator preset signed.message.selectionProof = true ∧
        -- The aggregator holds a seat of the subcommittee.
        aggregator.pubkey ∈ syncSubcommitteePubkeys committee subcommitteeIndex.toNat ∧
        -- The selection proof and the signature of the aggregator pass.
        selected = true ∧ signedByAggregator = true := by
  have participants := isValidContributionSignature_constructSyncCommitteeContribution
    secret built domained rooted honest nonzero
  obtain ⟨inRange, _, _, sameIndex, _⟩ := constructSyncCommitteeContribution_spec built
  have inside : signed.message.contribution.subcommitteeIndex < SYNC_COMMITTEE_SUBNET_COUNT :=
    sameIndex ▸ inRange
  have bitsSet := any_of_nonzero_selected
    (syncSubcommitteePubkeys committee subcommitteeIndex.toNat)
    signed.message.contribution.aggregationBits.bits.toList secret nonzero
  have members : getSyncSubcommitteePubkeys committee
      signed.message.contribution.subcommitteeIndex =
        .ok (syncSubcommitteePubkeys committee subcommitteeIndex.toNat) := by
    rw [getSyncSubcommitteePubkeys_eq inside, sameIndex]
  rw [validateContributionAndProof_eq_accept clock head found seats members selection bySigner
    participants]
  simp only [inside, bitsSet, and_true, true_and]

/-- An honest contribution and proof is accepted on its topic exactly when the other checks pass. -/
theorem validateContributionAndProof_eq_accept_of_getContributionAndProof
    {config : Config} {state : BeaconState preset fork} {committee : SyncCommittee preset}
    {blockRoot : Root} {subcommitteeIndex : UInt64} {messages : List SyncCommitteeMessage}
    {signed : SignedContributionAndProof preset} {domain : Domain} {signingRoot : Root}
    {seen : Seen} {store : Store preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    {currentTimeMs : UInt64} {current : Bool} {aggregator : Validator}
    -- The secret key of the aggregator, and the secret key behind each public key.
    {key : Signatures.SecretKey} (secret : BLSPubkey → Signatures.SecretKey)
    -- The contribution is built from the messages, on the block root and the subcommittee.
    (built : constructSyncCommitteeContribution state committee blockRoot subcommitteeIndex
      messages = .ok signed.message.contribution)
    -- The domain of sync committees at the epoch of the slot of the state is `domain`.
    (domained : getDomain config state DOMAIN_SYNC_COMMITTEE
      (some (computeEpochAtSlot preset state.slot)) = .ok domain)
    -- The signing root of the block root under that domain is `signingRoot`.
    (rooted : computeSigningRoot blockRoot domain = .ok signingRoot)
    -- Take each message on the block root at the slot of the state, and its validator.
    (honest : ∀ message ∈ messages, message.slot = state.slot →
      message.beaconBlockRoot = blockRoot → ∀ validator,
      getValidator state message.validatorIndex = .ok validator →
        -- The registered public key of the validator is that of its secret key.
        validator.pubkey = Signatures.skToPk (secret validator.pubkey) ∧
          -- That secret key signs the signing root to the signature of the message.
          Signatures.sign (secret validator.pubkey) (Base.bytesOfVector signingRoot) =
            .ok message.signature)
    -- The secret keys of the set seats, counted once per seat, do not sum to zero.
    (nonzero : ((((syncSubcommitteePubkeys committee subcommitteeIndex.toNat).zip
        signed.message.contribution.aggregationBits.bits.toList).filterMap
        (fun (pubkey, bit) => if bit then some (secret pubkey) else none)).map (·.val)).sum ≠ 0)
    -- The check of the clock gives `current`.
    (clock : store.isCurrentSlot config signed.message.contribution.slot currentTimeMs =
      .ok current)
    -- The head state of the store, from which the aggregator signs, is `state`.
    (head : store.headState config = .ok state)
    -- The aggregator is a validator of the registry.
    (found : state.validators.data[signed.message.aggregatorIndex.toNat]? = some aggregator)
    -- The aggregator holds the public key of its secret key.
    (owned : aggregator.pubkey = Signatures.skToPk key)
    -- The sync committee at the slot of the contribution is `committee`.
    (seats : syncCommitteeAtSlot state altair signed.message.contribution.slot = some committee)
    -- The aggregator makes the contribution and proof from the contribution.
    (made : getContributionAndProof config state signed.message.aggregatorIndex
      signed.message.contribution key = .ok signed.message)
    -- The aggregator signs the contribution and proof.
    (signedBy : getContributionAndProofSignature config state signed.message key =
      .ok signed.signature) :
    -- The proof and signature checks hold, and the topic accepts exactly when those below pass.
    validateContributionAndProof config .bls seen store altair signed currentTimeMs = .ok .accept ↔
      -- No earlier contribution of the slot, block root and subcommittee covers its bits.
      isNonStrictSuperset (seen.contributionBits
          (signed.message.contribution.slot, signed.message.contribution.beaconBlockRoot,
            signed.message.contribution.subcommitteeIndex))
          signed.message.contribution.aggregationBits.bits.toList = false ∧
        -- The aggregator has not yet been seen for the slot and the subcommittee.
        (signed.message.contribution.slot, signed.message.aggregatorIndex,
          signed.message.contribution.subcommitteeIndex) ∉ seen.syncContributionAggregatorKeys ∧
        -- The slot is current.
        current = true ∧
        -- The selection proof makes the validator an aggregator.
        isSyncCommitteeAggregator preset signed.message.selectionProof = true ∧
        -- The aggregator holds a seat of the subcommittee.
        aggregator.pubkey ∈ syncSubcommitteePubkeys committee subcommitteeIndex.toNat := by
  have selection := (getContributionAndProof_spec made).2.2
  have bySigner := isValidSignatureAtSlot_getContributionAndProofSignature signedBy
  rw [← owned] at selection bySigner
  rw [validateContributionAndProof_eq_accept_of_construct secret built domained rooted honest
    nonzero clock head found seats selection bySigner]
  simp only [and_true]

/-- Within one fork, gossip accepts an honest contribution and proof under another head state. -/
theorem validateContributionAndProof_eq_accept_of_getContributionAndProof_of_runs
    {config : Config} {checks : SignatureChecks} {seen : Seen} {store : Store preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    {common duty head : BeaconState preset fork} {committee : SyncCommittee preset}
    {blockRoot : Root} {subcommitteeIndex : UInt64} {messages : List SyncCommitteeMessage}
    {signed : SignedContributionAndProof preset} {aggregator : Validator}
    {currentTimeMs : UInt64} {current : Bool}
    -- The secret key of the aggregator, and the secret key behind each public key.
    {key : Signatures.SecretKey} (secret : BLSPubkey → Signatures.SecretKey)
    -- A run within one fork leads from `common` to the state of the duty.
    (toDuty : Run config checks ⟨fork, common⟩ ⟨fork, duty⟩)
    -- Another leads from `common` to the head state.
    (toHead : Run config checks ⟨fork, common⟩ ⟨fork, head⟩)
    -- The state `common` holds the committee that signs in the slot of the duty.
    (known : (syncCommitteeAtSlot common altair duty.slot).isSome)
    -- In the state of the duty, that committee is `committee`.
    (seats : syncCommitteeAtSlot duty altair duty.slot = some committee)
    -- The contribution is built from the messages, on the block root and the subcommittee.
    (built : constructSyncCommitteeContribution duty committee blockRoot subcommitteeIndex
      messages = .ok signed.message.contribution)
    -- Take each message on the block root at the slot of the duty, and its validator.
    (honest : ∀ message ∈ messages, message.slot = duty.slot →
      message.beaconBlockRoot = blockRoot → ∀ validator,
      getValidator duty message.validatorIndex = .ok validator →
        -- The registered public key of the validator is that of its secret key.
        validator.pubkey = Signatures.skToPk (secret validator.pubkey) ∧
          -- Under the state of the duty, that key signs the block root to the message's signature.
          signAtEpoch config duty DOMAIN_SYNC_COMMITTEE (computeEpochAtSlot preset duty.slot)
            blockRoot (secret validator.pubkey) = .ok message.signature)
    -- The secret keys of the set seats, counted once per seat, do not sum to zero.
    (nonzero : ((((syncSubcommitteePubkeys committee subcommitteeIndex.toNat).zip
        signed.message.contribution.aggregationBits.bits.toList).filterMap
        (fun (pubkey, bit) => if bit then some (secret pubkey) else none)).map (·.val)).sum ≠ 0)
    -- The aggregator is in the registry of `common`.
    (found : getValidator common signed.message.aggregatorIndex = .ok aggregator)
    -- Its public key is that of its secret key.
    (keyed : aggregator.pubkey = Signatures.skToPk key)
    -- A seat of its key in `committee` is on the subnet of the subcommittee.
    (onSubnet : subcommitteeIndex ∈ syncSubnetsOfPubkey committee aggregator.pubkey)
    -- The aggregator makes the contribution and proof under the state of its duty.
    (made : getContributionAndProof config duty signed.message.aggregatorIndex
      signed.message.contribution key = .ok signed.message)
    -- It signs them under that state.
    (signedBy : getContributionAndProofSignature config duty signed.message key =
      .ok signed.signature)
    -- The state after the head of the receiver is `head`.
    (headRead : store.headState config = .ok head)
    -- That state is at most one slot after the duty.
    (behind : head.slot.toNat ≤ duty.slot.toNat + 1)
    -- The clock gives `current`: whether it is in the slot, up to the disparity.
    (clock : store.isCurrentSlot config duty.slot currentTimeMs = .ok current) :
    -- The topic accepts the contribution exactly when the checks below pass.
    validateContributionAndProof config .bls seen store altair signed currentTimeMs =
        .ok .accept ↔
      -- No earlier contribution of the slot, block root and subcommittee covers its bits.
      isNonStrictSuperset (seen.contributionBits (duty.slot, blockRoot, subcommitteeIndex))
          signed.message.contribution.aggregationBits.bits.toList = false ∧
        -- The aggregator has not yet been seen for the slot and the subcommittee.
        (duty.slot, signed.message.aggregatorIndex, subcommitteeIndex) ∉
          seen.syncContributionAggregatorKeys ∧
        -- The clock is in the slot.
        current = true ∧
        -- The selection proof makes the validator an aggregator.
        isSyncCommitteeAggregator preset signed.message.selectionProof = true := by
  obtain ⟨inRange, sameSlot, sameRoot, sameIndex, -⟩ :=
    constructSyncCommitteeContribution_spec built
  -- The domain and the signing root that the members sign always have a value.
  obtain ⟨domain, domained⟩ := getDomain_total config duty DOMAIN_SYNC_COMMITTEE
    (some (computeEpochAtSlot preset duty.slot))
  obtain ⟨signingRoot, rooted⟩ :=
    computeSigningRoot_total blockRoot (SszType.AlwaysSized.sized _) domain
  have participants := isValidContributionSignature_constructSyncCommitteeContribution
    secret built domained rooted (fun message member sameSlot sameRoot validator read => by
      obtain ⟨owned, signs⟩ := honest message member sameSlot sameRoot validator read
      obtain ⟨domain', domained', signs⟩ := bind_ok_iff.mp signs
      obtain ⟨root', rooted', signs⟩ := bind_ok_iff.mp signs
      rw [mapError_ok_iff] at domained' rooted' signs
      cases domained.symm.trans domained'
      cases rooted.symm.trans rooted'
      exact ⟨owned, signs⟩) nonzero
  have bitsSet := any_of_nonzero_selected _ _ secret nonzero
  -- Both states hold the committee of the slot with one list of keys.
  obtain ⟨base, held⟩ := Option.isSome_iff_exists.mp known
  obtain ⟨dutyKept, dutyHeld, dutyKeys⟩ := toDuty.syncCommitteeAtSlot_pubkeys
    (commonAltair := altair) (altair := altair) held (Nat.le_succ _)
  obtain ⟨kept, keptHeld, keptKeys⟩ := toHead.syncCommitteeAtSlot_pubkeys
    (commonAltair := altair) (altair := altair) held behind
  rw [seats, Option.some.injEq] at dutyHeld
  subst dutyHeld
  have slice : syncSubcommitteePubkeys kept subcommitteeIndex.toNat =
      syncSubcommitteePubkeys committee subcommitteeIndex.toNat := by
    simp only [syncSubcommitteePubkeys, keptKeys, dutyKeys]
  have members : getSyncSubcommitteePubkeys kept signed.message.contribution.subcommitteeIndex =
      .ok (syncSubcommitteePubkeys committee subcommitteeIndex.toNat) := by
    rw [sameIndex, getSyncSubcommitteePubkeys_eq inRange, slice]
  -- The head state holds the key of the aggregator, which has a seat of the slice.
  obtain ⟨member, memberFound, memberKey⟩ :=
    exists_getValidator_of_chainSteps toHead.chainSteps found
  have seated : member.pubkey ∈ syncSubcommitteePubkeys committee subcommitteeIndex.toNat := by
    rw [memberKey]
    exact mem_syncSubcommitteePubkeys_of_subnet inRange (fun empty => nonzero (by simp [empty]))
      onSubnet
  -- Both states read one domain at each epoch, so every signature check also passes under `head`.
  have dutyContext := SigningContextKept.of_chainSteps toDuty.chainSteps
  have headContext := SigningContextKept.of_chainSteps toHead.chainSteps
  simp only [isValidContributionSignature, ← dutyContext.getDomain_eq headContext] at participants
  have madeUnderHead : getContributionAndProof config head signed.message.aggregatorIndex
      signed.message.contribution key = .ok signed.message := by
    rw [← made]
    simp only [getContributionAndProof, getSyncCommitteeSelectionProof,
      dutyContext.signAtEpoch_eq headContext]
  have selection := (getContributionAndProof_spec madeUnderHead).2.2
  have bySigner := isValidSignatureAtSlot_getContributionAndProofSignature
    ((dutyContext.signAtEpoch_eq headContext _ _ _ _).trans signedBy)
  rw [← keyed, ← memberKey] at selection bySigner
  rw [← sameSlot] at clock keptHeld
  rw [validateContributionAndProof_eq_accept clock headRead
    (getValidator_eq_ok_iff.mp memberFound) keptHeld members selection bySigner participants]
  simp only [sameSlot, sameRoot, sameIndex, inRange, bitsSet, seated, and_true, true_and]

end EthLib.Consensus
