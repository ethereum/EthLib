module

public import EthLib.Consensus.Proofs.Containers.SyncCommittee
public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Transition.SyncAggregate

/-!
# Proofs: the sync aggregate of a block

A successful sync aggregate step, and the step of a member that signed, each give a named run.

A successful sync aggregate step means that the wrapper of the configured check accepted the keys.

The step keeps the sizes of the registry and the balances.

A reward changes only balances, so it keeps the proposer of the slot.

With the proposer read before it, each reward step equals the step that reads it after the reward.

Run again on its result, the step repeats the reward fold of the first run.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- With no key, the check passes exactly for the signature of the point at infinity.

That holds for every signature checks that reject an empty key list, as BLS does. -/
theorem syncAggregateVerify_empty {message : ByteArray} {signature : BLSSignature}
    (rejectsEmpty : checks.fastAggregateVerify #[] message signature = false) :
    syncAggregateVerify checks #[] message signature = true ↔
      signature = Signatures.G2_POINT_AT_INFINITY := by
  -- The wrapper accepts an empty key list with the signature of the point at infinity.
  --
  -- In every other case the configured check decides.
  simp [syncAggregateVerify, rejectsEmpty]

/-- With a key, the check is the configured fast aggregate check. -/
theorem syncAggregateVerify_of_ne_empty {keys : Array BLSPubkey} (listed : keys ≠ #[])
    (message : ByteArray) (signature : BLSSignature) :
    syncAggregateVerify checks keys message signature =
      checks.fastAggregateVerify keys message signature := by
  simp [syncAggregateVerify, listed]

/-- The checks of BLS reject an empty key list. -/
theorem bls_fastAggregateVerify_empty (message : ByteArray) (signature : BLSSignature) :
    SignatureChecks.bls.fastAggregateVerify #[] message signature = false := by
  simp [SignatureChecks.bls, Signatures.fastAggregateVerify]
  rfl

/-- The values that a successful sync aggregate step computes, each with the fact that gives it. -/
structure SyncAggregateRun (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (altair : .altair ≤ fork ∧ fork < .pq)
    (aggregate : SyncAggregate preset) where
  /-- The keys whose sum the check of the signature uses. -/
  pubkeys : Array BLSPubkey
  /-- The domain of the sync committee at the epoch of the slot before the state's. -/
  domain : Domain
  /-- The root of the block at the slot before the state's. -/
  root : Root
  /-- The signing root of that block root in that domain. -/
  signingRoot : Root
  /-- The reward of a member that signs, which is also what a member that did not sign pays. -/
  reward : Gwei
  /-- The share of the proposer for each member that signs. -/
  proposerReward : Gwei
  /-- The validator index of each member of the committee, in committee order. -/
  members : Array ValidatorIndex
  /-- The state after the reward of each member. -/
  next : BeaconState preset fork
  /-- The keys come from the current sync committee and the bits of the aggregate. -/
  pubkeysOk : syncParticipantPubkeys (state.currentSyncCommittee altair).value
    aggregate.syncCommitteeBits = .ok pubkeys
  /-- The domain is computed. -/
  domainOk : getDomain config state DOMAIN_SYNC_COMMITTEE
    (some (computeEpochAtSlot preset (saturatingSub state.slot 1))) = .ok domain
  /-- The block root is read. -/
  rootOk : getBlockRootAtSlot state (saturatingSub state.slot 1) = .ok root
  /-- The signing root is computed. -/
  signingRootOk : computeSigningRoot root domain = .ok signingRoot
  /-- The wrapper of the configured check accepts the keys, the signing root and the signature. -/
  verified : syncAggregateVerify checks pubkeys (bytesOfVector signingRoot)
    aggregate.syncCommitteeSignature = true
  /-- The reward is computed. -/
  rewardOk : syncParticipantReward state = .ok reward
  /-- The share is computed. -/
  proposerRewardOk : syncProposerReward reward = .ok proposerReward
  /-- Each member index is the first validator with the key of that member. -/
  membersOk : (state.currentSyncCommittee altair).value.pubkeys.toArray.mapM
    (validatorIndexOfPubkey state) = .ok members
  /-- Each member, in committee order, earns or pays its reward, from the state before. -/
  nextOk : (members.zip aggregate.syncCommitteeBits.bits.toArray).foldlM
    (applySyncReward reward proposerReward (getBeaconProposerIndex state)) state = .ok next

/-- The result of a successful sync aggregate step: the state after the rewards. -/
abbrev SyncAggregateRun.result {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (run : SyncAggregateRun config checks state altair aggregate) : BeaconState preset fork :=
  run.next

/-- A successful sync aggregate step computes the values of a run, and returns its result. -/
theorem processSyncAggregate_ok {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (computed : processSyncAggregate config checks state altair aggregate = .ok after) :
    ∃ run : SyncAggregateRun config checks state altair aggregate, after = run.result := by
  unfold processSyncAggregate at computed
  simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok, liftSsz_ok] at computed
  obtain ⟨pubkeys, pubkeysOk, domain, domainOk, root, rootOk, signingRoot, signingRootOk, _,
    verified, reward, rewardOk, proposerReward, proposerRewardOk, members, membersOk,
    folded⟩ := computed
  exact ⟨⟨pubkeys, domain, root, signingRoot, reward, proposerReward, members, after, pubkeysOk,
    domainOk, rootOk, signingRootOk, verified, rewardOk, proposerRewardOk, membersOk, folded⟩,
    rfl⟩

/-- The values of a run make the sync aggregate step succeed, with the result of the run. -/
theorem processSyncAggregate_eq_result {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (run : SyncAggregateRun config checks state altair aggregate) :
    processSyncAggregate config checks state altair aggregate = .ok run.result := by
  unfold processSyncAggregate
  -- Each bind of the body reads its value from the fact of the run, up to the fold.
  simp only [run.pubkeysOk, liftAccessor_ok.mpr run.domainOk, liftAccessor_ok.mpr run.rootOk,
    liftSsz_ok.mpr run.signingRootOk, run.verified, run.rewardOk, run.proposerRewardOk,
    run.membersOk, ensure, ↓reduceIte, bind, Except.bind]
  exact run.nextOk

/-- What a successful sync aggregate step checked. -/
theorem processSyncAggregate_signed
    -- The fork is Altair or later.
    {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    -- The sync aggregate step succeeds with the state `after`.
    (computed : processSyncAggregate config checks state altair aggregate = .ok after) :
    -- Some key list, domain, block root and signing root satisfy the facts below.
    ∃ pubkeys domain root signingRoot,
      -- The key list is the aggregate key, that key less the absent keys, or the signing keys.
      syncParticipantPubkeys (state.currentSyncCommittee altair).value aggregate.syncCommitteeBits =
        -- Only the list less the absent keys decodes keys, so a member key need not decode.
        .ok pubkeys ∧
      -- The domain is the sync committee domain at the epoch of the slot before the state's.
      getDomain config state DOMAIN_SYNC_COMMITTEE
        (some (computeEpochAtSlot preset (saturatingSub state.slot 1))) = .ok domain ∧
      -- The block root is the root at the slot before the state's.
      getBlockRootAtSlot state (saturatingSub state.slot 1) = .ok root ∧
      -- The computed root is the signing root of that block root under the domain.
      computeSigningRoot root domain = .ok signingRoot ∧
      -- The wrapper of the configured check accepted the computed key list and that root.
      syncAggregateVerify checks pubkeys (bytesOfVector signingRoot)
        -- The checks are a parameter, so the signature need not be valid.
        aggregate.syncCommitteeSignature = true := by
  obtain ⟨run, -⟩ := processSyncAggregate_ok computed
  exact ⟨run.pubkeys, run.domain, run.root, run.signingRoot, run.pubkeysOk, run.domainOk,
    run.rootOk, run.signingRootOk, run.verified⟩

/-- The values of a successful sync reward step of a member that signed.

Each comes with the fact that gives it. -/
structure SignedSyncRewardRun (reward proposerReward : Gwei)
    (proposer : Except AccessorError ValidatorIndex) (state : BeaconState preset fork)
    (index : ValidatorIndex) where
  /-- The state after the member earns the reward. -/
  raised : BeaconState preset fork
  /-- The index that the given read of the proposer returns. -/
  proposerIndex : ValidatorIndex
  /-- The state after the proposer earns its share. -/
  paid : BeaconState preset fork
  /-- The balance of the member rises by the reward. -/
  raisedOk : increaseBalance state index reward = .ok raised
  /-- The index of the proposer is read. -/
  proposerIndexOk : proposer = .ok proposerIndex
  /-- The balance of the proposer rises by its share. -/
  paidOk : increaseBalance raised proposerIndex proposerReward = .ok paid

/-- The result of a successful sync reward step of a member that signed. -/
abbrev SignedSyncRewardRun.result {reward proposerReward : Gwei}
    {proposer : Except AccessorError ValidatorIndex} {index : ValidatorIndex}
    (run : SignedSyncRewardRun reward proposerReward proposer state index) :
    BeaconState preset fork :=
  run.paid

/-- A successful sync reward step of a member that signed computes the values of a run.

It returns the result of the run. -/
theorem applySyncReward_ok_of_signed {reward proposerReward : Gwei}
    {proposer : Except AccessorError ValidatorIndex} {member : ValidatorIndex × Bool}
    (signed : member.2 = true)
    (computed : applySyncReward reward proposerReward proposer state member = .ok after) :
    ∃ run : SignedSyncRewardRun reward proposerReward proposer state member.1,
      after = run.result := by
  unfold applySyncReward at computed
  simp only [signed, ↓reduceIte, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨raised, raisedOk, proposerIndex, proposerIndexOk, paidOk⟩ := computed
  exact ⟨⟨raised, proposerIndex, after, raisedOk, proposerIndexOk, paidOk⟩, rfl⟩

/-- Given a run, the sync reward step of a member that signed succeeds and returns its result. -/
theorem applySyncReward_eq_result_of_signed {reward proposerReward : Gwei}
    {proposer : Except AccessorError ValidatorIndex} {member : ValidatorIndex × Bool}
    (signed : member.2 = true)
    (run : SignedSyncRewardRun reward proposerReward proposer state member.1) :
    applySyncReward reward proposerReward proposer state member = .ok run.result := by
  unfold applySyncReward
  -- Each bind of the signed branch reads its value from the fact of the run.
  simp only [signed, ↓reduceIte, liftAccessor_ok.mpr run.raisedOk,
    liftAccessor_ok.mpr run.proposerIndexOk, liftAccessor_ok.mpr run.paidOk, bind, Except.bind]

/-- The sync reward step of a member that did not sign lowers its balance by the reward, down to 0.

It succeeds exactly when that lowering does, with the same state. -/
theorem applySyncReward_ok_iff_of_unsigned {reward proposerReward : Gwei}
    {proposer : Except AccessorError ValidatorIndex} {member : ValidatorIndex × Bool}
    (unsigned : member.2 = false) :
    applySyncReward reward proposerReward proposer state member = .ok after ↔
      decreaseBalance state member.1 reward = .ok after := by
  unfold applySyncReward
  simp only [unsigned, Bool.false_eq_true, ↓reduceIte]
  exact liftAccessor_ok

/-- A balance write keeps the proposer of the slot, which reads no balance. -/
private theorem getBeaconProposerIndex_putBalance {index : Nat}
    (inside : index < state.balances.data.size) (balance : Gwei) :
    getBeaconProposerIndex (state.putBalance index inside balance) =
      getBeaconProposerIndex state :=
  rfl

/-- Raising a balance keeps the proposer of the slot. -/
theorem getBeaconProposerIndex_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) :
    getBeaconProposerIndex after = getBeaconProposerIndex state := by
  obtain ⟨_, set⟩ := increaseBalance_ok computed
  obtain ⟨inside, rfl⟩ := setBalance_ok set
  exact getBeaconProposerIndex_putBalance inside _

/-- Lowering a balance keeps the proposer of the slot. -/
theorem getBeaconProposerIndex_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) :
    getBeaconProposerIndex after = getBeaconProposerIndex state := by
  obtain ⟨_, set⟩ := decreaseBalance_ok computed
  obtain ⟨inside, rfl⟩ := setBalance_ok set
  exact getBeaconProposerIndex_putBalance inside _

/-- One step of the sync rewards keeps the proposer of the slot, whatever proposer it is given. -/
theorem getBeaconProposerIndex_applySyncReward {reward proposerReward : Gwei}
    {proposer : Except AccessorError ValidatorIndex} {member : ValidatorIndex × Bool}
    (computed : applySyncReward reward proposerReward proposer state member = .ok after) :
    getBeaconProposerIndex after = getBeaconProposerIndex state := by
  cases signed : member.2
  · exact getBeaconProposerIndex_decreaseBalance
      ((applySyncReward_ok_iff_of_unsigned signed).mp computed)
  · obtain ⟨run, rfl⟩ := applySyncReward_ok_of_signed signed computed
    rw [getBeaconProposerIndex_increaseBalance run.paidOk,
      getBeaconProposerIndex_increaseBalance run.raisedOk]

/-- Given the proposer of the state, the step of a member that signed is the specification step.

That step raises the member's balance, then reads the proposer of the new state and pays it. -/
theorem applySyncReward_signed (reward proposerReward : Gwei) (index : ValidatorIndex) :
    applySyncReward reward proposerReward (getBeaconProposerIndex state) state (index, true) =
      (do
        let raised ← liftAccessor (increaseBalance state index reward)
        let proposer ← liftAccessor (getBeaconProposerIndex raised)
        liftAccessor (increaseBalance raised proposer proposerReward)) := by
  simp only [applySyncReward, ↓reduceIte]
  cases raised : increaseBalance state index reward with
  | error _ => simp only [liftAccessor, Except.mapError, bind, Except.bind]
  | ok middle =>
    simp only [liftAccessor, Except.mapError, bind, Except.bind,
      getBeaconProposerIndex_increaseBalance raised]

/-- One step of the sync rewards keeps the sizes of the registry and the balances. -/
theorem sameSizes_applySyncReward {reward proposerReward : Gwei}
    {proposer : Except AccessorError ValidatorIndex} {member : ValidatorIndex × Bool}
    (computed : applySyncReward reward proposerReward proposer state member = .ok after) :
    SameSizes state after := by
  cases signed : member.2
  · exact sameSizes_decreaseBalance ((applySyncReward_ok_iff_of_unsigned signed).mp computed)
  · obtain ⟨run, rfl⟩ := applySyncReward_ok_of_signed signed computed
    exact (sameSizes_increaseBalance run.raisedOk).trans (sameSizes_increaseBalance run.paidOk)

/-- The sync aggregate step keeps the sizes of the registry and the balances. -/
theorem sameSizes_processSyncAggregate {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (computed : processSyncAggregate config checks state altair aggregate = .ok after) :
    SameSizes state after := by
  obtain ⟨run, rfl⟩ := processSyncAggregate_ok computed
  have folded := run.nextOk
  rw [← Array.foldlM_toList] at folded
  exact foldlM_ok_invariant (SameSizes state) (fun _ _ _ hp step =>
    hp.trans (sameSizes_applySyncReward step)) (SameSizes.refl state) folded

/-- The sync aggregate changes only the balances. -/
theorem processSyncAggregate_eq {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (computed : processSyncAggregate config checks state altair aggregate = .ok after) :
    ∃ balances, after = { state with balances } := by
  obtain ⟨run, rfl⟩ := processSyncAggregate_ok computed
  have folded := run.nextOk
  rw [← Array.foldlM_toList] at folded
  refine foldlM_ok_invariant (fun t => ∃ balances, t = { state with balances }) ?_
    ⟨_, rfl⟩ folded
  rintro _ member _ ⟨_, rfl⟩ stepped
  cases signed : member.2
  · obtain ⟨_, rfl⟩ :=
      decreaseBalance_eq_ok_iff.mp ((applySyncReward_ok_iff_of_unsigned signed).mp stepped)
    exact ⟨_, rfl⟩
  · obtain ⟨step, rfl⟩ := applySyncReward_ok_of_signed signed stepped
    -- Each of the two raises writes only the balances.
    rw [SignedSyncRewardRun.result, increaseBalance_frame step.paidOk,
      increaseBalance_frame step.raisedOk]
    exact ⟨_, rfl⟩

/-- When at most half of a nonempty committee signs, the check reads the keys of the signers.

They are the keys of the members whose bit is set, in committee order. -/
theorem syncParticipantPubkeys_eq_of_le_half [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    {committee : SyncCommittee preset}
    {bits : Serialization.Ssz.Bitvector preset.SYNC_COMMITTEE_SIZE.toNat} {keys : Array BLSPubkey}
    (computed : syncParticipantPubkeys committee bits = .ok keys)
    (half : bits.bits.toArray.countP id ≤ preset.SYNC_COMMITTEE_SIZE.toNat / 2) :
    keys = committee.participantKeys bits := by
  have size := NeZero.ne preset.SYNC_COMMITTEE_SIZE.toNat
  -- Neither the case where all sign nor the case where more than half sign applies.
  have notAll : bits.bits.toArray.countP id ≠ preset.SYNC_COMMITTEE_SIZE.toNat := by omega
  have notMore : ¬preset.SYNC_COMMITTEE_SIZE.toNat / 2 < bits.bits.toArray.countP id := by omega
  unfold syncParticipantPubkeys at computed
  simp only [notAll, notMore, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at computed
  exact computed.symm

/-- When at most half of a nonempty committee signs, the check reads only keys of members. -/
theorem syncParticipantPubkeys_mem_of_le_half [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    {committee : SyncCommittee preset}
    {bits : Serialization.Ssz.Bitvector preset.SYNC_COMMITTEE_SIZE.toNat} {keys : Array BLSPubkey}
    (computed : syncParticipantPubkeys committee bits = .ok keys)
    (half : bits.bits.toArray.countP id ≤ preset.SYNC_COMMITTEE_SIZE.toNat / 2)
    {key : BLSPubkey} (member : key ∈ keys) : key ∈ committee.pubkeys.toList := by
  rw [syncParticipantPubkeys_eq_of_le_half computed half] at member
  exact SyncCommittee.mem_pubkeys_of_mem_participantKeys member

/-- A sync check that reads no key has no signer: no bit of the committee is set. -/
theorem SyncCommittee.participantKeys_eq_empty_of_syncParticipantPubkeys
    {committee : SyncCommittee preset}
    {bits : Serialization.Ssz.Bitvector preset.SYNC_COMMITTEE_SIZE.toNat}
    (computed : syncParticipantPubkeys committee bits = .ok #[]) :
    committee.participantKeys bits = #[] := by
  unfold syncParticipantPubkeys at computed
  dsimp only at computed
  -- The first two cases read one key, and the third reads the keys of the signers.
  split at computed
  · simp [pure, Except.pure] at computed
  · split at computed
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨_, _, _, _, _, _, one⟩ := computed
      simp at one
    · simpa [pure, Except.pure] using computed

/-! ## The step run again on its result -/

/-- The members of a run, each paired with its bit, are not empty.

The reward divides by the committee size, so that size is not zero.

The list has one entry per seat. -/
theorem SyncAggregateRun.members_ne_nil {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (run : SyncAggregateRun config checks state altair aggregate) :
    (run.members.zip aggregate.syncCommitteeBits.bits.toArray).toList ≠ [] := by
  -- The last division of the reward is by the committee size, which is therefore not zero.
  have nonzero : preset.SYNC_COMMITTEE_SIZE ≠ 0 := by
    intro zero
    have computed := run.rewardOk
    simp only [syncParticipantReward, bind_ok_iff, liftAccessor_ok, liftArith,
      mapError_ok_iff] at computed
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, divided⟩ := computed
    simp [divChecked, zero] at divided
  -- The members and the bits each have one entry per seat of the committee.
  have members : run.members.size = preset.SYNC_COMMITTEE_SIZE.toNat := by
    simpa using (array_mapM_ok run.membersOk).1
  have positive : 0 < preset.SYNC_COMMITTEE_SIZE.toNat :=
    Nat.pos_of_ne_zero fun zero => nonzero (UInt64.toNat_inj.mp zero)
  intro empty
  have sizes := congrArg List.length empty
  simp [members] at sizes
  omega

/-- Run again on the result of a run, the step is the reward fold of that run, from that result.

The fold keeps the reward, the share, the members and the proposer of the first run. -/
theorem processSyncAggregate_replay {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (run : SyncAggregateRun config checks state altair aggregate) :
    processSyncAggregate config checks run.result altair aggregate =
      (run.members.zip aggregate.syncCommitteeBits.bits.toArray).foldlM
        (applySyncReward run.reward run.proposerReward (getBeaconProposerIndex state))
        run.result := by
  obtain ⟨balances, written⟩ := processSyncAggregate_eq (processSyncAggregate_eq_result run)
  -- Every value that the step reads before the fold ignores the balances.
  have keys : validatorIndexOfPubkey {state with balances} = validatorIndexOfPubkey state :=
    funext fun _ => rfl
  have domain : ∀ d e, getDomain config {state with balances} d e =
      getDomain config state d e := fun _ _ => rfl
  have root : ∀ slot, getBlockRootAtSlot {state with balances} slot =
      getBlockRootAtSlot state slot := fun _ => rfl
  have reward : syncParticipantReward {state with balances} = syncParticipantReward state := rfl
  have proposer : getBeaconProposerIndex {state with balances} =
      getBeaconProposerIndex state := rfl
  rw [written]
  unfold processSyncAggregate
  simp only [domain, root, reward, proposer, keys, run.pubkeysOk,
    liftAccessor_ok.mpr run.domainOk, liftAccessor_ok.mpr run.rootOk,
    liftSsz_ok.mpr run.signingRootOk, run.verified, run.rewardOk, run.proposerRewardOk,
    run.membersOk, ensure, ↓reduceIte, bind, Except.bind]

/-- Looking up a key that a validator of the registry holds does not fail for an unknown member. -/
private theorem validatorIndexOfPubkey_ne_unknown {key other : BLSPubkey}
    (held : ∃ validator ∈ state.validators.data, validator.pubkey = key) :
    validatorIndexOfPubkey state key ≠ .error (.unknownSyncCommitteeMember other) := by
  obtain ⟨validator, listed, rfl⟩ := held
  have located : (state.validators.data.findIdx? (·.pubkey == validator.pubkey)).isSome := by
    rw [Array.findIdx?_isSome, Array.any_eq_true']
    exact ⟨validator, listed, by simp⟩
  obtain ⟨_, located⟩ := Option.isSome_iff_exists.mp located
  unfold validatorIndexOfPubkey
  rw [located]
  intro failed
  obtain ⟨_, _, wrong⟩ := mapError_eq_error failed
  cases wrong

/-- A lifted accessor error is never an unknown sync committee member error. -/
private theorem liftAccessor_ne_unknown {α : Type} {result : Except AccessorError α}
    {error : TransitionError} (failed : liftAccessor result = .error error)
    (key : BLSPubkey) : error ≠ .unknownSyncCommitteeMember key := by
  obtain ⟨_, _, rfl⟩ := mapError_eq_error failed
  exact nofun

/-- The sync participant reward fails only with an accessor error. -/
private theorem syncParticipantReward_ne_unknown {error : TransitionError}
    (failed : syncParticipantReward state = .error error) (key : BLSPubkey) :
    error ≠ .unknownSyncCommitteeMember key := by
  unfold syncParticipantReward at failed
  rcases bind_eq_error failed with total | ⟨_, -, failed⟩
  · exact liftAccessor_ne_unknown total key
  rcases bind_eq_error failed with perIncrement | ⟨_, -, failed⟩
  · exact liftAccessor_ne_unknown perIncrement key
  · exact liftAccessor_ne_unknown failed key

/-- One member reward step fails only with an accessor error. -/
private theorem applySyncReward_ne_unknown {reward proposerReward : Gwei}
    {proposer : Except AccessorError ValidatorIndex} {member : ValidatorIndex × Bool}
    {error : TransitionError}
    (failed : applySyncReward reward proposerReward proposer state member = .error error)
    (key : BLSPubkey) : error ≠ .unknownSyncCommitteeMember key := by
  unfold applySyncReward at failed
  split at failed
  · rcases bind_eq_error failed with raised | ⟨_, -, failed⟩
    · exact liftAccessor_ne_unknown raised key
    rcases bind_eq_error failed with read | ⟨_, -, failed⟩
    · exact liftAccessor_ne_unknown read key
    · exact liftAccessor_ne_unknown failed key
  · exact liftAccessor_ne_unknown failed key

/-- Selecting participant keys fails only with an invalid key error. -/
private theorem syncParticipantPubkeys_ne_unknown {committee : SyncCommittee preset}
    {bits : Serialization.Ssz.Bitvector preset.SYNC_COMMITTEE_SIZE.toNat}
    {error : TransitionError}
    (failed : syncParticipantPubkeys committee bits = .error error) (key : BLSPubkey) :
    error ≠ .unknownSyncCommitteeMember key := by
  unfold syncParticipantPubkeys at failed
  dsimp only at failed
  split at failed
  · cases failed
  split at failed
  · rcases bind_eq_error failed with absent | ⟨_, -, failed⟩
    · obtain ⟨cause, -, rfl⟩ := mapError_eq_error absent
      cases cause <;> first
        | (intro same; cases same)
        | (rename_i position; cases position <;> (intro same; cases same))
    rcases bind_eq_error failed with total | ⟨_, -, failed⟩
    · obtain ⟨_, _, rfl⟩ := mapError_eq_error total
      exact nofun
    rcases bind_eq_error failed with point | ⟨_, -, failed⟩
    · obtain ⟨_, _, rfl⟩ := mapError_eq_error point
      exact nofun
    · cases failed
  · cases failed

/-- On a state whose registry holds every current committee key, the step finds every member.

No other part of the sync aggregate step returns the unknown member error. -/
theorem processSyncAggregate_ne_unknownSyncCommitteeMember
    -- The fork is Altair or later, before PQ.
    {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    -- A validator of the registry holds every key of the current sync committee.
    (held : ∀ key ∈ (state.currentSyncCommittee altair).value.pubkeys.toList,
      ∃ validator ∈ state.validators.data, validator.pubkey = key)
    {error : TransitionError}
    -- The sync aggregate step fails with `error`.
    (failed : processSyncAggregate config checks state altair aggregate = .error error)
    (key : BLSPubkey) :
    -- The failure is not an unknown sync committee member.
    error ≠ .unknownSyncCommitteeMember key := by
  unfold processSyncAggregate at failed
  dsimp only at failed
  rcases bind_eq_error failed with pubkeys | ⟨_, -, failed⟩
  · exact syncParticipantPubkeys_ne_unknown pubkeys key
  rcases bind_eq_error failed with domain | ⟨_, -, failed⟩
  · exact liftAccessor_ne_unknown domain key
  rcases bind_eq_error failed with root | ⟨_, -, failed⟩
  · exact liftAccessor_ne_unknown root key
  rcases bind_eq_error failed with signing | ⟨_, -, failed⟩
  · obtain ⟨_, _, rfl⟩ := mapError_eq_error signing
    exact nofun
  rcases bind_eq_error failed with check | ⟨_, -, failed⟩
  · rw [(ensure_eq_error_iff.mp check).2]
    exact nofun
  rcases bind_eq_error failed with reward | ⟨_, -, failed⟩
  · exact syncParticipantReward_ne_unknown reward key
  rcases bind_eq_error failed with share | ⟨_, -, failed⟩
  · exact liftAccessor_ne_unknown share key
  rcases bind_eq_error failed with lookup | ⟨_, -, failed⟩
  · -- The lookup fails on a key of the current committee, which a validator of the registry holds.
    have onList : (state.currentSyncCommittee altair).value.pubkeys.toArray.toList.mapM
        (validatorIndexOfPubkey state) = .error error := by
      rw [← Array.toList_mapM, lookup]
      rfl
    obtain ⟨member, listed, bad⟩ := exists_mem_of_mapM_error onList
    intro same
    subst same
    exact validatorIndexOfPubkey_ne_unknown (held member (by simpa using listed)) bad
  · -- Each reward step updates balances through accessors only.
    rw [← Array.foldlM_toList] at failed
    exact foldlM_error_of_step (fun _ => True)
      (fun cause => cause ≠ .unknownSyncCommitteeMember key) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ step => applySyncReward_ne_unknown step key) trivial failed

end EthLib.Consensus
