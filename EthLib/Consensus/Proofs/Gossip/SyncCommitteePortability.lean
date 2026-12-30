module

public import EthLib.Consensus.Gossip.SyncCommittee
public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.DirectSafety.Fields
import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
import EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry
import EthLib.Consensus.Proofs.Gossip.SyncCommittee
import EthLib.Consensus.Proofs.Transition.SigningContextKept
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance

/-!
# Proofs: forwarding sync committee messages and contributions from Altair

Both topics read the committee, the validator and the genesis validators root in the head state.

So an honest node from the same anchor never rejects what another accepts, if their heads meet.

The only exception: a search over one root finds two different blocks in the two stores.

The two heads may lie on different branches, but their walks back must reach one block.

The slot after the signed slot must be at most one sync committee period past that block's state.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Networking.Gossip Serialization.Ssz

section Helpers

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A run keeps the keys of the current or next committee of its start for a near period. -/
private theorem committee_pubkeys_of_run {common s : BeaconState preset fork}
    -- The fork is from Altair onward.
    (altair : .altair ≤ fork)
    -- A run leads from `common` to `s`.
    (tail : Run config checks ⟨fork, common⟩ ⟨fork, s⟩)
    {period : UInt64}
    -- The queried period is the period of `common` or the next period.
    (near : period.toNat ≤
      (computeSyncCommitteePeriod preset (getCurrentEpoch common)).toNat + 1)
    {committee : SyncCommittee preset}
    -- The state `s` holds `committee` for `period`.
    (read : syncCommitteeOfPeriod s altair period = some committee) :
    -- The keys of `committee` match the current or next committee of `common`.
    committee.pubkeys.toList =
      if period.toNat = (computeSyncCommitteePeriod preset (getCurrentEpoch common)).toNat
      then (common.currentSyncCommittee altair).value.pubkeys.toList
      else (common.nextSyncCommittee altair).value.pubkeys.toList := by
  have maxEq : max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
      preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat :=
    Nat.max_eq_right (Nat.pos_of_ne_zero fun zero =>
      preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD_ne_zero (UInt64.toNat_inj.mp zero))
  have periodOf (state : BeaconState preset fork) :
      (computeSyncCommitteePeriod preset (getCurrentEpoch state)).toNat =
        (getCurrentEpoch state).toNat / preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat :=
    UInt64.toNat_div _ _
  -- The period only grows along the run.
  have low : (getCurrentEpoch common).toNat ≤ (getCurrentEpoch s).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  have lowDiv := Nat.div_le_div_right (c := preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) low
  unfold syncCommitteeOfPeriod at read
  dsimp only at read
  rw [periodOf] at near ⊢
  split at read
  · -- The period is the current one of `s`: the current or the next committee of `common`.
    rename_i now
    cases read
    have nowNat : period.toNat =
        (getCurrentEpoch s).toNat / preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat :=
      (congrArg UInt64.toNat now).trans (periodOf s)
    by_cases stays : period.toNat =
        (getCurrentEpoch common).toNat / preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat
    · rw [ite_eq_left stays]
      exact tail.currentSyncCommittee_eq_of_same_period
        (by dsimp only; rw [maxEq]; omega) altair altair
    · rw [ite_eq_right stays]
      exact tail.currentSyncCommittee_eq_nextSyncCommittee_of_next_period
        preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD_ne_zero
        (by dsimp only; rw [maxEq]; omega) altair altair
  · split at read
    · -- The period is the next one of `s`, so `s` is still in the period of `common`.
      rename_i _ ahead
      cases read
      rw [periodOf] at ahead
      rw [ite_eq_right (by omega)]
      exact tail.nextSyncCommittee_eq_of_same_period
        (by dsimp only; rw [maxEq]; omega) altair altair
    · cases read

/-- A validator on one branch with a key of the common state has its index and key on the other. -/
private theorem member_kept {common one other : BeaconState preset fork}
    -- Both states keep the signing context of `common`.
    (toOne : SigningContextKept common one) (toOther : SigningContextKept common other)
    -- The keys of the registry of `one` are distinct.
    (unique : PubkeysDistinct one) {index : Nat} {v : Validator}
    -- The validator `v` is at `index` in `one`.
    (found : one.validators.data[index]? = some v)
    -- Its key is in the registry of `common`.
    (member : v.pubkey ∈ validatorKeys common) :
    -- The state `other` has a validator with that key at `index`.
    ∃ w, other.validators.data[index]? = some w ∧ w.pubkey = v.pubkey := by
  obtain ⟨u, inside, keyU⟩ := List.mem_map.mp member
  obtain ⟨j, atU⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp inside)
  obtain ⟨u', atOne, keyOne⟩ := validators_getElem?_of_validatorKeys_prefix toOne.keys atU
  obtain rfl := unique.index_eq atOne found (keyOne.trans keyU)
  obtain ⟨w, atOther, keyOther⟩ := validators_getElem?_of_validatorKeys_prefix toOther.keys atU
  exact ⟨w, atOther, keyOther.trans keyU⟩

/-- What two head states agree on for the sync committee of one slot. -/
private structure SyncHeadsAgree (altair : .altair ≤ fork) (slot : Slot)
    (one other : BeaconState preset fork) : Prop where
  -- Committees that both states hold for the slot have the same keys.
  committee : ∀ a b, syncCommitteeAtSlot one altair slot = some a →
    syncCommitteeAtSlot other altair slot = some b → b.pubkeys.toList = a.pubkeys.toList
  -- A member of the committee of `one` has the same index and key in `other`.
  member : ∀ a, syncCommitteeAtSlot one altair slot = some a → ∀ (index : Nat) (v : Validator),
    one.validators.data[index]? = some v → v.pubkey ∈ a.pubkeys.toList →
    ∃ w, other.validators.data[index]? = some w ∧ w.pubkey = v.pubkey
  -- Both states have the same genesis validators root.
  genesisValidatorsRoot : other.genesisValidatorsRoot = one.genesisValidatorsRoot

/-- A sync committee message accepted under one head is not rejected under the other. -/
private theorem message_kept {altair : .altair ≤ fork} {first second : Store preset fork}
    {message : SyncCommitteeMessage}
    -- The head states of the two stores agree on the sync committee for `message.slot`.
    (agree : ∀ one other, first.headState config = .ok one →
      second.headState config = .ok other → SyncHeadsAgree altair message.slot one other)
    {firstSeen secondSeen : Seen} {firstTime secondTime subnetId : UInt64}
    -- The first store accepts the message.
    (accepted : validateSyncCommitteeMessage config checks firstSeen first altair message
      firstTime subnetId = .ok .accept)
    -- Any rejection reason.
    (reason : String) :
    -- The second store does not reject the message.
    validateSyncCommitteeMessage config checks secondSeen second altair message
      secondTime subnetId ≠ .ok (.reject reason) := by
  intro h
  unfold validateSyncCommitteeMessage at accepted h
  -- The first store passes each check, under its head state `one`.
  obtain ⟨-, a⟩ := ValidationResult.andThenM_eq_ok_accept.mp accepted
  obtain ⟨_, -, a⟩ := bind_ok_iff.mp a
  obtain ⟨-, a⟩ := ValidationResult.andThenM_eq_ok_accept.mp a
  obtain ⟨one, oneOk, a⟩ := bind_ok_iff.mp a
  rcases atOne : one.validators.data[message.validatorIndex.toNat]? with _ | v
  · simp [atOne, pure, Except.pure] at a
  rcases readOne : syncCommitteeAtSlot one altair message.slot with _ | committee
  · simp [atOne, readOne, pure, Except.pure] at a
  simp only [atOne, readOne] at a
  obtain ⟨member, a⟩ := ValidationResult.andThenM_eq_ok_accept.mp a
  obtain ⟨valid, validOk, sure⟩ := bind_ok_iff.mp a
  simp only [pure, Except.pure, Except.ok.injEq, rejectUnless_eq_accept] at member sure
  subst sure
  -- An ignore check cannot reject, so the second store reaches its head state `other`.
  rw [ignoreUnless_andThenM] at h
  split at h
  swap
  · simp [pure, Except.pure] at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rw [ignoreUnless_andThenM] at h
  split at h
  swap
  · simp [pure, Except.pure] at h
  obtain ⟨other, otherOk, h⟩ := bind_ok_iff.mp h
  have same := agree one other oneOk otherOk
  -- The same validator holds the same seat, so the index and subnet checks pass.
  have seat := (mem_syncSubnetsOfPubkey.mp (List.contains_iff_mem.mp member))
  obtain ⟨position, atPosition, -⟩ := seat
  obtain ⟨w, atOther, key⟩ :=
    same.member _ readOne _ v atOne (List.mem_of_getElem? atPosition)
  rcases readOther : syncCommitteeAtSlot other altair message.slot with _ | committee'
  · simp [atOther, readOther, pure, Except.pure] at h
  have keysEq := same.committee _ _ readOne readOther
  simp only [atOther, readOther, key, syncSubnetsOfPubkey, keysEq] at h
  simp only [syncSubnetsOfPubkey] at member
  rw [rejectUnless_andThenM, ite_eq_left member] at h
  -- The signature check reads only the genesis validators root of the head state.
  obtain ⟨_, validOk', h⟩ := bind_ok_iff.mp h
  simp only [isValidSyncSignature, syncCommitteeDomain, same.genesisValidatorsRoot] at validOk'
  simp only [isValidSyncSignature, syncCommitteeDomain] at validOk
  rw [validOk] at validOk'
  cases validOk'
  simp [pure, Except.pure, rejectUnless] at h

/-- A sync committee contribution accepted under one head is not rejected under the other. -/
private theorem contribution_kept {altair : .altair ≤ fork} {first second : Store preset fork}
    {signed : SignedContributionAndProof preset}
    -- The head states of the two stores agree on the sync committee for the contribution slot.
    (agree : ∀ one other, first.headState config = .ok one →
      second.headState config = .ok other →
        SyncHeadsAgree altair signed.message.contribution.slot one other)
    {firstSeen secondSeen : Seen} {firstTime secondTime : UInt64}
    -- The first store accepts the contribution.
    (accepted : validateContributionAndProof config checks firstSeen first altair signed
      firstTime = .ok .accept)
    -- Any rejection reason.
    (reason : String) :
    -- The second store does not reject the contribution.
    validateContributionAndProof config checks secondSeen second altair signed
      secondTime ≠ .ok (.reject reason) := by
  intro h
  unfold validateContributionAndProof at accepted h
  -- The first store passes each check, under its head state `one`.
  obtain ⟨-, a⟩ := ValidationResult.andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, a⟩ := ValidationResult.andThenM_eq_ok_accept.mp a
  obtain ⟨_, -, a⟩ := bind_ok_iff.mp a
  obtain ⟨-, a⟩ := ValidationResult.andThenM_eq_ok_accept.mp a
  obtain ⟨range, a⟩ := ValidationResult.andThenM_eq_ok_accept.mp a
  obtain ⟨some, a⟩ := ValidationResult.andThenM_eq_ok_accept.mp a
  obtain ⟨aggregator, a⟩ := ValidationResult.andThenM_eq_ok_accept.mp a
  obtain ⟨one, oneOk, a⟩ := bind_ok_iff.mp a
  rw [rejectUnless_eq_accept] at range some aggregator
  have inRange := of_decide_eq_true range
  rcases atOne : one.validators.data[signed.message.aggregatorIndex.toNat]? with _ | v
  · simp [atOne, pure, Except.pure] at a
  rcases readOne : syncCommitteeAtSlot one altair signed.message.contribution.slot
    with _ | committee
  · simp [atOne, readOne, pure, Except.pure] at a
  simp only [atOne, readOne, getSyncSubcommitteePubkeys_eq inRange] at a
  obtain ⟨_, keysOk, a⟩ := bind_ok_iff.mp a
  cases keysOk
  obtain ⟨member, a⟩ := ValidationResult.andThenM_eq_ok_accept.mp a
  obtain ⟨selected, selectedOk, a⟩ := bind_ok_iff.mp a
  obtain ⟨selectedTrue, a⟩ := ValidationResult.andThenM_eq_ok_accept.mp a
  obtain ⟨valid, validOk, a⟩ := bind_ok_iff.mp a
  obtain ⟨validTrue, a⟩ := ValidationResult.andThenM_eq_ok_accept.mp a
  obtain ⟨whole, wholeOk, sure⟩ := bind_ok_iff.mp a
  rw [rejectUnless_eq_accept] at member selectedTrue validTrue
  simp only [pure, Except.pure, Except.ok.injEq, rejectUnless_eq_accept] at sure
  subst selectedTrue validTrue sure
  -- Ignore checks cannot reject, and the second store passes the first reject checks too.
  simp only [ignoreUnless_andThenM] at h
  split at h
  swap
  · simp [pure, Except.pure] at h
  split at h
  swap
  · simp [pure, Except.pure] at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  split at h
  swap
  · simp [pure, Except.pure] at h
  rw [rejectUnless_andThenM, ite_eq_left range, rejectUnless_andThenM, ite_eq_left some,
    rejectUnless_andThenM, ite_eq_left aggregator] at h
  obtain ⟨other, otherOk, h⟩ := bind_ok_iff.mp h
  have same := agree one other oneOk otherOk
  -- The aggregator has the same index and key, and the subcommittee has the same keys.
  obtain ⟨w, atOther, key⟩ := same.member _ readOne _ v atOne
    (List.mem_of_mem_drop (List.mem_of_mem_take (List.contains_iff_mem.mp member)))
  rcases readOther : syncCommitteeAtSlot other altair signed.message.contribution.slot
    with _ | committee'
  · simp [atOther, readOther, pure, Except.pure] at h
  have keysEq := same.committee _ _ readOne readOther
  simp only [atOther, readOther, key, getSyncSubcommitteePubkeys_eq inRange,
    syncSubcommitteePubkeys, keysEq] at h
  simp only [syncSubcommitteePubkeys] at member
  obtain ⟨_, keysOk, h⟩ := bind_ok_iff.mp h
  cases keysOk
  rw [rejectUnless_andThenM, ite_eq_left member] at h
  -- The signature checks read only the genesis validators root of the head state.
  have syncSig {α : Type} [SszType α] (domainType : DomainType) (slot : Slot) (object : α)
      (key : Cryptography.Bls.BLSPubkey) (signature : Cryptography.Bls.BLSSignature) :
      isValidSyncSignature config checks other domainType slot object key signature =
        isValidSyncSignature config checks one domainType slot object key signature := by
    simp only [isValidSyncSignature, syncCommitteeDomain, same.genesisValidatorsRoot]
  have wholeSig (pubkeys : List Cryptography.Bls.BLSPubkey) :
      isValidContributionSignature config checks other pubkeys signed.message.contribution =
        isValidContributionSignature config checks one pubkeys signed.message.contribution := by
    simp only [isValidContributionSignature, syncCommitteeDomain, same.genesisValidatorsRoot]
  simp only [syncSubcommitteePubkeys] at wholeOk
  simp only [syncSig, wholeSig, selectedOk, validOk, wholeOk, bind, Except.bind,
    rejectUnless_andThenM, ite_true, pure, Except.pure] at h
  simp [rejectUnless] at h

/-- A run leads to the head state from the held state of a block on the head's walk back. -/
private theorem head_run_of_ancestor
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    -- The store is forward-reachable from the anchor state and block.
    (reached : store.ForwardReachableWith config checks anchorState anchorBlock)
    -- The anchor block is at or before the anchor state slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- No upgrade is due at any held state of the store.
    (early : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄,
      store.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The store has head `head`.
    {head node : ForkChoiceNode} {slot : Slot} (headOk : store.getHead config = .ok head)
    -- Walking back from `head` to `slot` reaches `node`.
    (walk : store.getAncestor head slot = .ok node)
    -- Reading the head state returns `state`.
    {state : BeaconState preset fork} (read : store.headState config = .ok state) :
    -- The store holds a state `base` at `node`.
    ∃ base : BeaconState preset fork, store.blockStates[node.root]? = some base ∧
      -- It holds `state` at the head.
      store.blockStates[head.root]? = some state ∧
      -- A run leads from `base` to `state`.
      Nonempty (Run config checks ⟨fork, base⟩ ⟨fork, state⟩) := by
  obtain ⟨block, known, -⟩ := Store.getAncestor_le walk
  obtain ⟨base, baseHeld, -⟩ := reached.blockStatesFromParents known
  unfold Store.headState at read
  obtain ⟨_, nodeOk, h⟩ := bind_ok_iff.mp read
  obtain rfl := Except.ok.inj (headOk.symm.trans nodeOk)
  have found := Store.blockState_ok_iff.mp h
  refine ⟨base, baseHeld, found, ?_⟩
  -- Each block on the walk adds its slots and itself to the run.
  exact reached.reachable.getAncestor_induction
    (fun _ s => Nonempty (Run config checks ⟨fork, base⟩ ⟨fork, s⟩))
    (fun {root parent s t} {checks' engine signed} blockFound _ _ notAnchor hChecks transition
        ⟨pre⟩ => by
      cases hChecks
      obtain ⟨kept, keptFound, -, notA⟩ := reached.blockStatesFromParents blockFound
      obtain ⟨_, _, _, _, _, msgEq, _, transKept⟩ := notA notAnchor
      have slotK := (stateTransition_slot transKept).2
      have before : ∀ next ∈ config.nextConsensusFork fork,
          signed.message.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat :=
        fun next scheduled => by
          have hEarly := early next scheduled keptFound
          rw [← msgEq, ← slotK]
          exact hEarly
      obtain ⟨_, slots, due, applied, -⟩ := run_of_stateTransition transition before
      exact ⟨(pre.append slots).snoc (.block _ _ due applied)⟩)
    anchorSlot reached.blockStatesFromParents walk found baseHeld ⟨.nil⟩

/-- Two heads that descend from one state by runs agree on the sync committee of a near slot. -/
private theorem agree_of_common {slot : Slot} {base one other : BeaconState preset fork}
    -- The fork is from Altair onward.
    (altair : .altair ≤ fork)
    -- A run leads from `base` to `one`.
    (toOne : Run config checks ⟨fork, base⟩ ⟨fork, one⟩)
    -- A run leads from `base` to `other`.
    (toOther : Run config checks ⟨fork, base⟩ ⟨fork, other⟩)
    -- Validator public keys are distinct in `one`.
    (unique : PubkeysDistinct one)
    -- Current sync committee keys of `base` appear in the validator registry of `base`.
    (current : ∀ key ∈ (base.currentSyncCommittee altair).value.pubkeys.toList,
      key ∈ validatorKeys base)
    -- Next sync committee keys of `base` appear in the validator registry of `base`.
    (next : ∀ key ∈ (base.nextSyncCommittee altair).value.pubkeys.toList,
      key ∈ validatorKeys base)
    -- The slot lies in the period of `base` or the next period.
    (near : (computeSyncCommitteePeriodAtSlot preset (slot + 1)).toNat ≤
      (computeSyncCommitteePeriod preset (getCurrentEpoch base)).toNat + 1) :
    -- The two states agree on the sync committee of `slot`.
    SyncHeadsAgree altair slot one other := by
  have sigOne : SigningContextKept base one := .of_chainSteps toOne.chainSteps
  have sigOther : SigningContextKept base other := .of_chainSteps toOther.chainSteps
  -- A committee that signs in the slot is the committee of the period of the slot after.
  have read {s : BeaconState preset fork} {c : SyncCommittee preset}
      (h : syncCommitteeAtSlot s altair slot = some c) :
      syncCommitteeOfPeriod s altair (computeSyncCommitteePeriodAtSlot preset (slot + 1)) =
        some c := by
    unfold syncCommitteeAtSlot at h
    rcases added : Uint64.addChecked slot 1 with _ | after
    · rw [added] at h
      cases h
    · rw [added] at h
      have sum := Uint64.addChecked_ok_iff.mp added
      have same : after = slot + 1 := by
        rw [← UInt64.toNat_inj, UInt64.toNat_add, Nat.mod_eq_of_lt sum.1]
        exact sum.2
      rw [← same]
      exact h
  refine
    { committee := ?_
      member := ?_
      genesisValidatorsRoot := sigOther.genesisValidatorsRoot.trans
        sigOne.genesisValidatorsRoot.symm }
  · intro a b ha hb
    rw [committee_pubkeys_of_run altair toOne near (read ha),
      committee_pubkeys_of_run altair toOther near (read hb)]
  · intro a ha index v found member
    refine member_kept sigOne sigOther unique found ?_
    rw [committee_pubkeys_of_run altair toOne near (read ha)] at member
    split at member
    · exact current _ member
    · exact next _ member

end Helpers

section Network

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {anchor : Store preset fork} {g : ForkedBeaconState preset}
  -- The fork-choice model allows any choice of signed statements and send rule.
  {ν κ : Type*} [DecidableEq ν] {sources : BlockSources preset fork}
  {statements : Message preset fork → Set (ν × κ)}
  {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
  -- The set of honest nodes.
  {J : Set ν}

/-- Two honest stores whose heads share an ancestor agree on the sync committee of a near slot. -/
private theorem honest_heads_agree
    -- The fork is from Altair onward.
    (altair : .altair ≤ fork)
    -- Any execution of the fork-choice network model.
    (e : Execution (forkChoice config checks sources statements sends) J)
    -- The anchor store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest node starts at the anchor store.
    (start : ∀ v ∈ J, e.start v = anchor)
    -- The anchor block is at or before the anchor state's slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- A genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- A run leads from that genesis state to the anchor state.
    (chain : Run config checks g ⟨fork, anchorState⟩)
    -- The sender is honest.
    {sender receiver : ν} (senderHonest : sender ∈ J)
    -- The receiver is honest.
    (receiverHonest : receiver ∈ J) {n k : ℕ}
    -- No upgrade is due at a state held by the sender.
    (earlySend : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄,
      ((e.world n).state sender).blockStates[root]? = some state →
        state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- No upgrade is due at a state held by the receiver.
    (earlyRecv : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄,
      ((e.world k).state receiver).blockStates[root]? = some state →
        state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    {senderHead receiverHead senderShared receiverShared : ForkChoiceNode}
    {senderSplit receiverSplit slot : Slot}
    -- The sender's store after `n` events has head `senderHead`.
    (senderHeadOk : ((e.world n).state sender).getHead config = .ok senderHead)
    -- The receiver's store after `k` events has head `receiverHead`.
    (receiverHeadOk : ((e.world k).state receiver).getHead config = .ok receiverHead)
    -- Walking back from the sender's head to `senderSplit` reaches `senderShared`.
    (senderWalk :
      ((e.world n).state sender).getAncestor senderHead senderSplit = .ok senderShared)
    -- Walking back from the receiver's head to `receiverSplit` reaches `receiverShared`.
    (receiverWalk :
      ((e.world k).state receiver).getAncestor receiverHead receiverSplit = .ok receiverShared)
    -- Both walks land on the same block root.
    (shared : senderShared.root = receiverShared.root)
    -- The slot after the signed slot is at most one sync committee period past the shared state.
    (near : ∀ base : BeaconState preset fork,
      ((e.world n).state sender).blockState senderShared.root = .ok base →
        (computeSyncCommitteePeriodAtSlot preset (slot + 1)).toNat ≤
          (computeSyncCommitteePeriod preset (getCurrentEpoch base)).toNat + 1)
    -- The two stores agree on every block they both hold.
    (sameBlocks : ∀ (r : Root) left right, ((e.world n).state sender).blocks[r]? = some left →
      ((e.world k).state receiver).blocks[r]? = some right → left = right) :
    -- Any head states of the two stores agree on the sync committee of `slot`.
    ∀ one other, ((e.world n).state sender).headState config = .ok one →
      ((e.world k).state receiver).headState config = .ok other →
        SyncHeadsAgree altair slot one other := by
  have reached := e.forwardReachableWith
    (fun v honest => (start v honest) ▸ Store.ForwardReachableWith.anchor anchored)
  have sent := reached n sender senderHonest
  intro one other oneOk otherOk
  obtain ⟨base, baseHeld, oneHeld, ⟨toOne⟩⟩ :=
    head_run_of_ancestor sent anchorSlot earlySend senderHeadOk senderWalk oneOk
  obtain ⟨base', baseHeld', -, ⟨toOther⟩⟩ :=
    head_run_of_ancestor (reached k receiver receiverHonest) anchorSlot earlyRecv
      receiverHeadOk receiverWalk otherOk
  -- Both stores hold the same state at the shared root.
  rw [← shared] at baseHeld'
  obtain rfl := e.blockStates_eq anchored (start sender senderHonest)
    (start receiver receiverHonest) sameBlocks baseHeld baseHeld'
  -- Runs from genesis give the committee keys of `base` and distinct keys in `one`.
  obtain ⟨tail⟩ := sent.reachable.nonempty_run_of_blockState sent.blockStatesFromParents
    earlySend baseHeld
  obtain ⟨whole⟩ := sent.reachable.nonempty_run_of_blockState sent.blockStatesFromParents
    earlySend oneHeld
  have keys := (chain.append tail).syncCommittee_keys genesis altair
  exact agree_of_common altair toOne toOther ((chain.append whole).pubkeysDistinct genesis)
    keys.1 keys.2 (near base (Store.blockState_ok_iff.mpr baseHeld))

/-- An honest node never rejects a sync committee message that another accepts, or blocks differ.

The heads share a block whose state is at most one sync committee period before the next slot.

The receiver may still ignore the message, or fail with an error. -/
theorem Execution.validateSyncCommitteeMessage_ne_reject_or_collision
    -- The fork is from Altair onward.
    (altair : .altair ≤ fork)
    -- Any execution of the fork-choice network model.
    (e : Execution (forkChoice config checks sources statements sends) J)
    -- The anchor store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest node starts at the anchor store.
    (start : ∀ v ∈ J, e.start v = anchor)
    -- The anchor block is at or before the anchor state's slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- A genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- A run leads from that genesis state to the anchor state.
    (chain : Run config checks g ⟨fork, anchorState⟩)
    -- The sender is honest.
    {sender receiver : ν} (senderHonest : sender ∈ J)
    -- The receiver is honest.
    (receiverHonest : receiver ∈ J) {n k : ℕ}
    -- No upgrade is due at a state held by the sender.
    (earlySend : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄,
      ((e.world n).state sender).blockStates[root]? = some state →
        state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- No upgrade is due at a state held by the receiver.
    (earlyRecv : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄,
      ((e.world k).state receiver).blockStates[root]? = some state →
        state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    {senderHead receiverHead senderShared receiverShared : ForkChoiceNode}
    {senderSplit receiverSplit : Slot}
    -- The sender's store after `n` events has head `senderHead`.
    (senderHeadOk : ((e.world n).state sender).getHead config = .ok senderHead)
    -- The receiver's store after `k` events has head `receiverHead`.
    (receiverHeadOk : ((e.world k).state receiver).getHead config = .ok receiverHead)
    -- Walking back from the sender's head to `senderSplit` reaches `senderShared`.
    (senderWalk :
      ((e.world n).state sender).getAncestor senderHead senderSplit = .ok senderShared)
    -- Walking back from the receiver's head to `receiverSplit` reaches `receiverShared`.
    (receiverWalk :
      ((e.world k).state receiver).getAncestor receiverHead receiverSplit = .ok receiverShared)
    -- Both walks land on the same block root.
    (shared : senderShared.root = receiverShared.root)
    {message : SyncCommitteeMessage}
    -- The slot after the signed slot is at most one sync committee period past the shared state.
    (near : ∀ base : BeaconState preset fork,
      ((e.world n).state sender).blockState senderShared.root = .ok base →
        (computeSyncCommitteePeriodAtSlot preset (message.slot + 1)).toNat ≤
          (computeSyncCommitteePeriod preset (getCurrentEpoch base)).toNat + 1)
    {senderSeen receiverSeen : Seen} {senderClock receiverClock subnetId : UInt64}
    -- The sender's store accepts the message on `subnetId`.
    (accepted : validateSyncCommitteeMessage config checks senderSeen ((e.world n).state sender)
      altair message senderClock subnetId = .ok .accept) :
    -- Either the receiver's store never rejects it on `subnetId`,
    (∀ reason : String, validateSyncCommitteeMessage config checks receiverSeen
      ((e.world k).state receiver) altair message receiverClock subnetId ≠
        .ok (.reject reason)) ∨
      -- or a search over one root names two different blocks in those two stores.
      ∃ root collision, Store.findBlockCollision ((e.world n).state sender)
        ((e.world k).state receiver) [root] = some collision := by
  by_cases sameBlocks : ∀ (r : Root) left right,
      ((e.world n).state sender).blocks[r]? = some left →
      ((e.world k).state receiver).blocks[r]? = some right → left = right
  · exact .inl (message_kept (honest_heads_agree altair e anchored start anchorSlot genesis chain
      senderHonest receiverHonest earlySend earlyRecv senderHeadOk receiverHeadOk senderWalk
      receiverWalk shared near sameBlocks) accepted)
  · -- Otherwise a search over a shared root finds two different blocks.
    push Not at sameBlocks
    obtain ⟨root, left, right, heldLeft, heldRight, different⟩ := sameBlocks
    exact .inr ⟨root, (root, left, right),
      by simp [Store.findBlockCollision, heldLeft, heldRight, different]⟩

/-- An honest node never rejects a contribution that another accepts, unless blocks differ.

The heads share a block whose state is at most one sync committee period before the next slot.

The receiver may still ignore the contribution, or fail with an error. -/
theorem Execution.validateContributionAndProof_ne_reject_or_collision
    -- The fork is from Altair onward.
    (altair : .altair ≤ fork)
    -- Any execution of the fork-choice network model.
    (e : Execution (forkChoice config checks sources statements sends) J)
    -- The anchor store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest node starts at the anchor store.
    (start : ∀ v ∈ J, e.start v = anchor)
    -- The anchor block is at or before the anchor state's slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- A genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- A run leads from that genesis state to the anchor state.
    (chain : Run config checks g ⟨fork, anchorState⟩)
    -- The sender is honest.
    {sender receiver : ν} (senderHonest : sender ∈ J)
    -- The receiver is honest.
    (receiverHonest : receiver ∈ J) {n k : ℕ}
    -- No upgrade is due at a state held by the sender.
    (earlySend : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄,
      ((e.world n).state sender).blockStates[root]? = some state →
        state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- No upgrade is due at a state held by the receiver.
    (earlyRecv : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄,
      ((e.world k).state receiver).blockStates[root]? = some state →
        state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    {senderHead receiverHead senderShared receiverShared : ForkChoiceNode}
    {senderSplit receiverSplit : Slot}
    -- The sender's store after `n` events has head `senderHead`.
    (senderHeadOk : ((e.world n).state sender).getHead config = .ok senderHead)
    -- The receiver's store after `k` events has head `receiverHead`.
    (receiverHeadOk : ((e.world k).state receiver).getHead config = .ok receiverHead)
    -- Walking back from the sender's head to `senderSplit` reaches `senderShared`.
    (senderWalk :
      ((e.world n).state sender).getAncestor senderHead senderSplit = .ok senderShared)
    -- Walking back from the receiver's head to `receiverSplit` reaches `receiverShared`.
    (receiverWalk :
      ((e.world k).state receiver).getAncestor receiverHead receiverSplit = .ok receiverShared)
    -- Both walks land on the same block root.
    (shared : senderShared.root = receiverShared.root)
    {signed : SignedContributionAndProof preset}
    -- The slot after the signed slot is at most one sync committee period past the shared state.
    (near : ∀ base : BeaconState preset fork,
      ((e.world n).state sender).blockState senderShared.root = .ok base →
        (computeSyncCommitteePeriodAtSlot preset (signed.message.contribution.slot + 1)).toNat ≤
          (computeSyncCommitteePeriod preset (getCurrentEpoch base)).toNat + 1)
    {senderSeen receiverSeen : Seen} {senderClock receiverClock : UInt64}
    -- The sender's store accepts the signed contribution.
    (accepted : validateContributionAndProof config checks senderSeen ((e.world n).state sender)
      altair signed senderClock = .ok .accept) :
    -- Either the receiver's store never rejects it,
    (∀ reason : String, validateContributionAndProof config checks receiverSeen
      ((e.world k).state receiver) altair signed receiverClock ≠ .ok (.reject reason)) ∨
      -- or a search over one root names two different blocks in those two stores.
      ∃ root collision, Store.findBlockCollision ((e.world n).state sender)
        ((e.world k).state receiver) [root] = some collision := by
  by_cases sameBlocks : ∀ (r : Root) left right,
      ((e.world n).state sender).blocks[r]? = some left →
      ((e.world k).state receiver).blocks[r]? = some right → left = right
  · exact .inl (contribution_kept (honest_heads_agree altair e anchored start anchorSlot genesis
      chain senderHonest receiverHonest earlySend earlyRecv senderHeadOk receiverHeadOk senderWalk
      receiverWalk shared near sameBlocks) accepted)
  · -- Otherwise a search over a shared root finds two different blocks.
    push Not at sameBlocks
    obtain ⟨root, left, right, heldLeft, heldRight, different⟩ := sameBlocks
    exact .inr ⟨root, (root, left, right),
      by simp [Store.findBlockCollision, heldLeft, heldRight, different]⟩

end Network

end EthLib.Consensus.Models.Network
