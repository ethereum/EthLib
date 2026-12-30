module

public import EthLib.Consensus.Proofs.Gossip.SyncCommittee
public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
import EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry
import EthLib.Consensus.Proofs.Transition.SigningContextKept
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
import EthLib.Consensus.Proofs.DirectSafety.Fields

/-!
# Proofs: cross-node portability of accepted sync committee messages

A sync committee message or contribution that one honest node accepts is not rejected by another.

The two nodes' heads may lie on different branches, provided they share a recent ancestor block.

Otherwise two honest nodes hold different blocks under one root, a hash collision.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Networking.Gossip Serialization.Ssz

section Helpers

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A state holds only one of the two committee key lists of a common ancestor for a near period. -/
private theorem committee_pubkeys_of_run {common s : BeaconState preset fork}
    -- The fork is from Altair onward and the sync committee period is nonzero.
    (altair : .altair ≤ fork) (syncPeriod : preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0)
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
  have periodPos : 0 < preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat := by
    have neZero : preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat ≠ 0 := fun h =>
      syncPeriod (UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; exact h))
    omega
  have maxEq : max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
      preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat := Nat.max_eq_right periodPos
  have periodOf (state : BeaconState preset fork) :
      (computeSyncCommitteePeriod preset (getCurrentEpoch state)).toNat =
        (getCurrentEpoch state).toNat / preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat :=
    UInt64.toNat_div _ _
  have low : (getCurrentEpoch common).toNat ≤ (getCurrentEpoch s).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  have lowDiv := Nat.div_le_div_right (c := preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) low
  unfold syncCommitteeOfPeriod at read
  dsimp only at read
  rw [periodOf] at near ⊢
  split at read
  · rename_i now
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
      exact tail.currentSyncCommittee_eq_nextSyncCommittee_of_next_period syncPeriod
        (by dsimp only; rw [maxEq]; omega) altair altair
  · split at read
    · rename_i _ ahead
      cases read
      rw [periodOf] at ahead
      rw [ite_eq_right (by omega)]
      exact tail.nextSyncCommittee_eq_of_same_period
        (by dsimp only; rw [maxEq]; omega) altair altair
    · cases read

/-- A committee member of one branch has the same index and key on the other branch. -/
private theorem member_kept {common one other : BeaconState preset fork}
    (toOne : SigningContextKept common one) (toOther : SigningContextKept common other)
    (unique : PubkeysDistinct one) {index : Nat} {v : Validator}
    (found : one.validators.data[index]? = some v)
    (member : v.pubkey ∈ validatorKeys common) :
    ∃ w, other.validators.data[index]? = some w ∧ w.pubkey = v.pubkey := by
  obtain ⟨j, inside, atJ⟩ := List.getElem_of_mem member
  have base : (validatorKeys common)[j]? = some v.pubkey := by
    rw [List.getElem?_eq_getElem inside, atJ]
  have read {s : BeaconState preset fork} (kept : validatorKeys common <+: validatorKeys s) :
      ∃ w, s.validators.data[j]? = some w ∧ w.pubkey = v.pubkey := by
    obtain ⟨rest, split⟩ := kept
    have atS : (validatorKeys s)[j]? = some v.pubkey := by
      rw [← split, List.getElem?_append_left inside, base]
    simpa [validatorKeys] using atS
  obtain ⟨u, atU, keyU⟩ := read toOne.keys
  obtain rfl := unique.index_eq atU found keyU
  exact read toOther.keys

private theorem past_ignore {ε : Type} {condition : Bool} {text reason : String}
    {next : Unit → Except ε ValidationResult}
    (h : (ignoreUnless condition text).andThenM next = .ok (.reject reason)) :
    next () = .ok (.reject reason) := by
  cases condition
  · cases h
  · exact h

private theorem past_reject {ε : Type} {condition : Bool} {text reason : String}
    {next : Unit → Except ε ValidationResult}
    (h : (rejectUnless condition text).andThenM next = .ok (.reject reason))
    (holds : condition = true) : next () = .ok (.reject reason) := by
  subst holds
  exact h

private theorem past_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem taken {ε : Type} {first : ValidationResult}
    {next : Unit → Except ε ValidationResult}
    (h : first.andThenM next = .ok .accept) : first = .accept ∧ next () = .ok .accept :=
  ValidationResult.andThenM_eq_ok_accept.mp h

private theorem subnet_member {committee : SyncCommittee preset} {key : Cryptography.Bls.BLSPubkey}
    {subnetId : UInt64} (h : (syncSubnetsOfPubkey committee key).contains subnetId = true) :
    key ∈ committee.pubkeys.toList := by
  rw [List.contains_iff_mem, syncSubnetsOfPubkey, List.mem_eraseDups, List.mem_filterMap] at h
  obtain ⟨⟨k, position⟩, member, some⟩ := h
  by_cases same : k = key
  · subst same
    exact (List.mem_zipIdx member).2.2 ▸ List.getElem_mem _
  · simp [same] at some

private theorem subcommittee_member {committee : SyncCommittee preset} {index : UInt64}
    {pubkeys : List Cryptography.Bls.BLSPubkey}
    (read : getSyncSubcommitteePubkeys committee index = .ok pubkeys)
    {key : Cryptography.Bls.BLSPubkey} (h : pubkeys.contains key = true) :
    key ∈ committee.pubkeys.toList := by
  rw [List.contains_iff_mem] at h
  obtain ⟨_, -, same⟩ := past_bind read
  simp only [pure, Except.pure, Except.ok.injEq] at same
  subst same
  unfold syncSubcommitteePubkeys at h
  exact List.mem_of_mem_drop (List.mem_of_mem_take h)

private theorem syncSubnetsOfPubkey_eq_of_pubkeys {a b : SyncCommittee preset}
    (same : a.pubkeys.toList = b.pubkeys.toList) (key : Cryptography.Bls.BLSPubkey) :
    syncSubnetsOfPubkey a key = syncSubnetsOfPubkey b key := by
  simp only [syncSubnetsOfPubkey, same]

private theorem getSyncSubcommitteePubkeys_eq_of_pubkeys {a b : SyncCommittee preset}
    (same : a.pubkeys.toList = b.pubkeys.toList) (index : UInt64) :
    getSyncSubcommitteePubkeys a index = getSyncSubcommitteePubkeys b index := by
  simp only [getSyncSubcommitteePubkeys, syncSubcommitteePubkeys, same]

/-- What two heads agree on for the sync committee of one slot. -/
private structure SyncHeadsAgree (altair : .altair ≤ fork) (slot : Slot)
    (one other : BeaconState preset fork) : Prop where
  committee : ∀ a b, syncCommitteeAtSlot one altair slot = some a →
    syncCommitteeAtSlot other altair slot = some b → b.pubkeys.toList = a.pubkeys.toList
  member : ∀ a, syncCommitteeAtSlot one altair slot = some a → ∀ (index : Nat) (v : Validator),
    one.validators.data[index]? = some v → v.pubkey ∈ a.pubkeys.toList →
    ∃ w, other.validators.data[index]? = some w ∧ w.pubkey = v.pubkey
  versions : other.forkVersions = one.forkVersions
  genesis : other.genesisValidatorsRoot = one.genesisValidatorsRoot

private theorem SyncHeadsAgree.signature {altair : .altair ≤ fork} {slot : Slot}
    {one other : BeaconState preset fork} (agree : SyncHeadsAgree altair slot one other)
    {α : Type} [SszType α] (domainType : DomainType) (atSlot : Slot) (object : α)
    (key : Cryptography.Bls.BLSPubkey) (signature : Cryptography.Bls.BLSSignature) :
    isValidSignatureAtSlot config checks other domainType atSlot object key signature =
      isValidSignatureAtSlot config checks one domainType atSlot object key signature := by
  simp only [isValidSignatureAtSlot, isValidSignatureAtEpoch, getDomain,
    agree.versions, agree.genesis, Option.getD_some]

/-- A sync committee message accepted under one head is not rejected under the other. -/
private theorem message_kept {altair : .altair ≤ fork} {first second : Store preset fork}
    {message : SyncCommitteeMessage}
    -- The head states of the two stores agree on the sync committee for `message.slot`.
    (agree : ∀ one other, first.headState config = .ok one →
      second.headState config = .ok other → SyncHeadsAgree altair message.slot one other)
    {firstSeen secondSeen : Seen} {firstTime secondTime subnetId : UInt64}
    -- The first store accepts the message.
    (accepted : validateSyncCommitteeMessage config checks firstSeen first altair message
      firstTime subnetId = .ok .accept) (reason : String) :
    -- The second store does not reject the message.
    validateSyncCommitteeMessage config checks secondSeen second altair message
      secondTime subnetId ≠ .ok (.reject reason) := by
  intro h
  unfold validateSyncCommitteeMessage at accepted h
  obtain ⟨-, a⟩ := taken accepted
  obtain ⟨_, -, a⟩ := past_bind a
  obtain ⟨-, a⟩ := taken a
  obtain ⟨one, oneOk, a⟩ := past_bind a
  obtain ⟨_, -, h⟩ := past_bind (past_ignore h)
  obtain ⟨other, otherOk, h⟩ := past_bind (past_ignore h)
  have same := agree one other oneOk otherOk
  rcases atOne : one.validators.data[message.validatorIndex.toNat]? with _ | v
  · simp only [atOne] at a
    cases a
  rcases readOne : syncCommitteeAtSlot one altair message.slot with _ | committee
  · simp only [atOne, readOne] at a
    cases a
  simp only [atOne, readOne] at a
  obtain ⟨member, a⟩ := taken a
  obtain ⟨valid, validOk, sure⟩ := past_bind a
  simp only [pure, Except.pure, Except.ok.injEq] at sure
  rw [rejectUnless_eq_accept] at member sure
  obtain ⟨w, atOther, key⟩ := same.member _ readOne _ v atOne (subnet_member member)
  rcases readOther : syncCommitteeAtSlot other altair message.slot with _ | committee'
  · simp only [atOther, readOther] at h
    cases h
  have keysEq := same.committee _ _ readOne readOther
  simp only [atOther, readOther, key, syncSubnetsOfPubkey_eq_of_pubkeys keysEq] at h
  obtain ⟨_, validOk', h⟩ := past_bind (past_reject h member)
  rw [same.signature, validOk] at validOk'
  cases validOk'
  subst sure
  cases h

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
      firstTime = .ok .accept) (reason : String) :
    -- The second store does not reject the contribution.
    validateContributionAndProof config checks secondSeen second altair signed
      secondTime ≠ .ok (.reject reason) := by
  intro h
  unfold validateContributionAndProof at accepted h
  obtain ⟨-, a⟩ := taken accepted
  obtain ⟨-, a⟩ := taken a
  obtain ⟨_, -, a⟩ := past_bind a
  obtain ⟨-, a⟩ := taken a
  obtain ⟨range, a⟩ := taken a
  obtain ⟨some, a⟩ := taken a
  obtain ⟨aggregator, a⟩ := taken a
  obtain ⟨one, oneOk, a⟩ := past_bind a
  rw [rejectUnless_eq_accept] at range some aggregator
  obtain ⟨_, -, h⟩ := past_bind (past_ignore (past_ignore h))
  obtain ⟨other, otherOk, h⟩ :=
    past_bind (past_reject (past_reject (past_reject (past_ignore h) range) some) aggregator)
  have same := agree one other oneOk otherOk
  rcases atOne : one.validators.data[signed.message.aggregatorIndex.toNat]? with _ | v
  · simp only [atOne] at a
    cases a
  rcases readOne : syncCommitteeAtSlot one altair signed.message.contribution.slot
    with _ | committee
  · simp only [atOne, readOne] at a
    cases a
  simp only [atOne, readOne] at a
  obtain ⟨pubkeys, keysOk, a⟩ := past_bind a
  obtain ⟨member, a⟩ := taken a
  obtain ⟨selected, selectedOk, a⟩ := past_bind a
  obtain ⟨selectedTrue, a⟩ := taken a
  obtain ⟨valid, validOk, a⟩ := past_bind a
  obtain ⟨validTrue, a⟩ := taken a
  obtain ⟨whole, wholeOk, sure⟩ := past_bind a
  simp only [pure, Except.pure, Except.ok.injEq] at sure
  rw [rejectUnless_eq_accept] at member selectedTrue validTrue sure
  have keysRead : getSyncSubcommitteePubkeys committee
      signed.message.contribution.subcommitteeIndex = .ok pubkeys := by
    cases read : getSyncSubcommitteePubkeys committee
        signed.message.contribution.subcommitteeIndex with
    | error e => rw [read] at keysOk; cases keysOk
    | ok found => rw [read] at keysOk; cases keysOk; rfl
  obtain ⟨w, atOther, key⟩ :=
    same.member _ readOne _ v atOne (subcommittee_member keysRead member)
  rcases readOther : syncCommitteeAtSlot other altair signed.message.contribution.slot
    with _ | committee'
  · simp only [atOther, readOther] at h
    cases h
  have keysEq := same.committee _ _ readOne readOther
  simp only [atOther, readOther, key, getSyncSubcommitteePubkeys_eq_of_pubkeys keysEq] at h
  obtain ⟨_, keysOk', h⟩ := past_bind h
  rw [keysOk] at keysOk'
  cases keysOk'
  obtain ⟨_, selectedOk', h⟩ := past_bind (past_reject h member)
  rw [same.signature, selectedOk] at selectedOk'
  cases selectedOk'
  obtain ⟨_, validOk', h⟩ := past_bind (past_reject h selectedTrue)
  rw [same.signature, validOk] at validOk'
  cases validOk'
  obtain ⟨_, wholeOk', h⟩ := past_bind (past_reject h validTrue)
  unfold isValidContributionSignature at wholeOk wholeOk'
  have domEq : getDomain config other DOMAIN_SYNC_COMMITTEE
      (Option.some (computeEpochAtSlot preset signed.message.contribution.slot)) =
      getDomain config one DOMAIN_SYNC_COMMITTEE
      (Option.some (computeEpochAtSlot preset signed.message.contribution.slot)) := by
    simp only [getDomain, same.versions, same.genesis, Option.getD_some]
  rw [domEq, wholeOk] at wholeOk'
  cases wholeOk'
  subst sure
  cases h

private theorem known_of_walk {store : Store preset fork} {node ancestor : ForkChoiceNode}
    {slot : Slot} (walk : store.getAncestor node slot = .ok ancestor) :
    ∃ block, store.blocks[ancestor.root]? = some block := by
  induction walk using Store.getAncestor_ok_induction with
  | stop node block blockFound le => exact ⟨block, blockFound⟩
  | step node ancestor block parent blockFound above parentFound lower walk ih => exact ih

/-- The head state follows the state of each block of the store on its chain by a run. -/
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
    -- The store has head `head`, whose ancestor walk reaches `node`, and head state `state`.
    {head node : ForkChoiceNode} {slot : Slot} (headOk : store.getHead config = .ok head)
    -- Walking back from `head` to `slot` reaches `node`.
    (walk : store.getAncestor head slot = .ok node)
    -- Reading the head state returns `state`.
    {state : BeaconState preset fork} (read : store.headState config = .ok state) :
    -- A held state at `node` leads to `state` by a run.
    ∃ base : BeaconState preset fork, store.blockStates[node.root]? = some base ∧
      store.blockStates[head.root]? = some state ∧
      Nonempty (Run config checks ⟨fork, base⟩ ⟨fork, state⟩) := by
  have reachable := reached.reachable
  obtain ⟨block, known⟩ := known_of_walk walk
  obtain ⟨base, baseHeld, -⟩ := reached.blockStatesFromParents known
  unfold Store.headState at read
  obtain ⟨_, nodeOk, h⟩ := past_bind read
  obtain rfl := Except.ok.inj (headOk.symm.trans nodeOk)
  have found := Store.blockState_ok_iff.mp h
  refine ⟨base, baseHeld, found, ?_⟩
  exact reachable.getAncestor_induction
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

/-- Two heads that descend from one block by runs agree on the sync committee of a near slot. -/
private theorem agree_of_common {slot : Slot} {base one other : BeaconState preset fork}
    -- The fork is from Altair onward and the sync committee period is nonzero.
    (altair : .altair ≤ fork) (syncPeriod : preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0)
    -- Runs lead from `base` to `one` and to `other`.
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
  refine ⟨fun a b ha hb => ?_, fun a ha index v found member => ?_,
    sigOther.forkVersions.trans sigOne.forkVersions.symm,
    sigOther.genesisValidatorsRoot.trans sigOne.genesisValidatorsRoot.symm⟩
  · rw [committee_pubkeys_of_run altair syncPeriod toOne near (read ha),
      committee_pubkeys_of_run altair syncPeriod toOther near (read hb)]
  · refine member_kept sigOne sigOther unique found ?_
    rw [committee_pubkeys_of_run altair syncPeriod toOne near (read ha)] at member
    split at member
    · exact current _ member
    · exact next _ member

end Helpers

section Network

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {anchor : Store preset fork} {sources : BlockSources preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {g : ForkedBeaconState preset}

/-- Two honest nodes whose heads share a recent ancestor agree on the sync committee of a slot. -/
private theorem honest_heads_agree
    -- The fork is from Altair onward and the sync committee period is nonzero.
    (altair : .altair ≤ fork) (syncPeriod : preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0)
    -- An execution where each honest node starts from the anchor store.
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock
      assignment genesisTimeMs) J)
    -- The anchor store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest node starts at the anchor store.
    (start : ∀ v ∈ J, e.start v = anchor)
    -- The anchor block is at or before the anchor state's slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- A genesis state built from deposits leads by a run to the anchor state.
    (genesis : Genesis config checks g)
    -- The anchor state is reached from that genesis state.
    (chain : Run config checks g ⟨fork, anchorState⟩)
    -- Two honest nodes at events by time `last`.
    {sender receiver : ValidatorIndex} (senderHonest : sender ∈ J) (receiverHonest : receiver ∈ J)
    -- Both events occur at or before time `last`.
    {n k last : ℕ} (sendTime : (e.world n).time ≤ last) (receiveTime : (e.world k).time ≤ last)
    -- No upgrade is due at a state held by either node.
    (earlySend : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄,
      ((e.world n).state sender).blockStates[root]? = some state →
        state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- No upgrade is due at a state held by the receiver.
    (earlyRecv : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄,
      ((e.world k).state receiver).blockStates[root]? = some state →
        state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The chains of the two heads share a block at or before `split`.
    {senderHead receiverHead senderShared receiverShared : ForkChoiceNode} {split slot : Slot}
    -- The sender's store has head `senderHead`.
    (senderHeadOk : ((e.world n).state sender).getHead config = .ok senderHead)
    -- The receiver's store has head `receiverHead`.
    (receiverHeadOk : ((e.world k).state receiver).getHead config = .ok receiverHead)
    -- Walking back from the sender's head to `split` reaches `senderShared`.
    (senderWalk : ((e.world n).state sender).getAncestor senderHead split = .ok senderShared)
    -- Walking back from the receiver's head to `split` reaches `receiverShared`.
    (receiverWalk :
      ((e.world k).state receiver).getAncestor receiverHead split = .ok receiverShared)
    -- Both walks land on the same block root.
    (shared : senderShared.root = receiverShared.root)
    -- The slot is served by the committee of the shared block's period or the next period.
    (near : ∀ base : BeaconState preset fork,
      ((e.world n).state sender).blockState senderShared.root = .ok base →
        (computeSyncCommitteePeriodAtSlot preset (slot + 1)).toNat ≤
          (computeSyncCommitteePeriod preset (getCurrentEpoch base)).toNat + 1)
    -- Honest stores agree on blocks up to `last`.
    (agree : ∀ u ∈ J, ∀ v ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
      ∀ (r : Root) (a b : BeaconBlock preset fork), ((e.world i).state u).blocks[r]? = some a →
        ((e.world j).state v).blocks[r]? = some b → a = b) :
    -- Any head states of the two stores agree on the sync committee of `slot`.
    ∀ one other, ((e.world n).state sender).headState config = .ok one →
      ((e.world k).state receiver).headState config = .ok other →
        SyncHeadsAgree altair slot one other := by
  have sameBlocks := agree sender senderHonest receiver receiverHonest n k sendTime receiveTime
  have reached := e.forwardReachableWith
    (fun v honest => (start v honest) ▸ Store.ForwardReachableWith.anchor anchored)
  have sent := reached n sender senderHonest
  intro one other oneOk otherOk
  obtain ⟨base, baseHeld, oneHeld, ⟨toOne⟩⟩ :=
    head_run_of_ancestor sent anchorSlot earlySend senderHeadOk senderWalk oneOk
  obtain ⟨base', baseHeld', -, ⟨toOther⟩⟩ :=
    head_run_of_ancestor (reached k receiver receiverHonest) anchorSlot earlyRecv
      receiverHeadOk receiverWalk otherOk
  rw [← shared] at baseHeld'
  obtain rfl := e.blockStates_eq anchored (start sender senderHonest)
    (start receiver receiverHonest) sameBlocks baseHeld baseHeld'
  obtain ⟨tail⟩ := sent.reachable.nonempty_run_of_blockState sent.blockStatesFromParents
    earlySend baseHeld
  obtain ⟨whole⟩ := sent.reachable.nonempty_run_of_blockState sent.blockStatesFromParents
    earlySend oneHeld
  have keys := (chain.append tail).syncCommittee_keys genesis altair
  exact agree_of_common altair syncPeriod toOne toOther
    ((chain.append whole).pubkeysDistinct genesis)
    keys.1 keys.2 (near base (Store.blockState_ok_iff.mpr baseHeld))

/-- A sync committee message accepted by one honest node is not rejected by another. -/
theorem Execution.validateSyncCommitteeMessage_ne_reject_of_accept
    -- The fork is from Altair onward.
    (altair : .altair ≤ fork)
    -- The sync committee period is nonzero.
    (syncPeriod : preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0)
    -- An execution where each honest node starts from the anchor store.
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock
      assignment genesisTimeMs) J)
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
    -- The sender and receiver are honest validators.
    {sender receiver : ValidatorIndex} (senderHonest : sender ∈ J) (receiverHonest : receiver ∈ J)
    -- Both events occur at or before time `last`.
    {n k last : ℕ} (sendTime : (e.world n).time ≤ last) (receiveTime : (e.world k).time ≤ last)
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
    -- The chains of the two heads share a block at or before `split`.
    {senderHead receiverHead senderShared receiverShared : ForkChoiceNode} {split slot : Slot}
    -- The sender's store has head `senderHead`.
    (senderHeadOk : ((e.world n).state sender).getHead config = .ok senderHead)
    -- The receiver's store has head `receiverHead`.
    (receiverHeadOk : ((e.world k).state receiver).getHead config = .ok receiverHead)
    -- Walking back from the sender's head to `split` reaches `senderShared`.
    (senderWalk : ((e.world n).state sender).getAncestor senderHead split = .ok senderShared)
    -- Walking back from the receiver's head to `split` reaches `receiverShared`.
    (receiverWalk :
      ((e.world k).state receiver).getAncestor receiverHead split = .ok receiverShared)
    -- Both walks land on the same block root.
    (shared : senderShared.root = receiverShared.root)
    -- The slot is served by the committee of the shared block's period or the next period.
    (near : ∀ base : BeaconState preset fork,
      ((e.world n).state sender).blockState senderShared.root = .ok base →
        (computeSyncCommitteePeriodAtSlot preset (slot + 1)).toNat ≤
          (computeSyncCommitteePeriod preset (getCurrentEpoch base)).toNat + 1)
    -- Arbitrary seen caches and clocks for both nodes.
    {senderSeen receiverSeen : Seen} {senderClock receiverClock : UInt64} :
    -- Any sync committee message for `slot` accepted by the sender is not rejected by the receiver.
    (∀ (message : SyncCommitteeMessage) (subnetId : UInt64), message.slot = slot →
      validateSyncCommitteeMessage config checks senderSeen ((e.world n).state sender)
        altair message senderClock subnetId = .ok .accept →
      ∀ reason : String, validateSyncCommitteeMessage config checks receiverSeen
        ((e.world k).state receiver) altair message receiverClock subnetId ≠
          .ok (.reject reason)) ∨
    -- Or two honest nodes hold different blocks under one root.
    HonestCollision (e := e) last := by
  rcases e.blocksAgree_or_collision last with agree | collision
  · refine .inl fun message subnetId atSlot accepted => ?_
    subst atSlot
    exact message_kept
      (honest_heads_agree altair syncPeriod e anchored start anchorSlot genesis chain
        senderHonest receiverHonest sendTime receiveTime earlySend earlyRecv
        senderHeadOk receiverHeadOk senderWalk receiverWalk shared near agree) accepted
  · exact .inr collision

/-- A sync committee contribution accepted by one honest node is not rejected by another. -/
theorem Execution.validateContributionAndProof_ne_reject_of_accept
    -- The fork is from Altair onward.
    (altair : .altair ≤ fork)
    -- The sync committee period is nonzero.
    (syncPeriod : preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0)
    -- An execution where each honest node starts from the anchor store.
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock
      assignment genesisTimeMs) J)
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
    -- The sender and receiver are honest validators.
    {sender receiver : ValidatorIndex} (senderHonest : sender ∈ J) (receiverHonest : receiver ∈ J)
    -- Both events occur at or before time `last`.
    {n k last : ℕ} (sendTime : (e.world n).time ≤ last) (receiveTime : (e.world k).time ≤ last)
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
    -- The chains of the two heads share a block at or before `split`.
    {senderHead receiverHead senderShared receiverShared : ForkChoiceNode} {split slot : Slot}
    -- The sender's store has head `senderHead`.
    (senderHeadOk : ((e.world n).state sender).getHead config = .ok senderHead)
    -- The receiver's store has head `receiverHead`.
    (receiverHeadOk : ((e.world k).state receiver).getHead config = .ok receiverHead)
    -- Walking back from the sender's head to `split` reaches `senderShared`.
    (senderWalk : ((e.world n).state sender).getAncestor senderHead split = .ok senderShared)
    -- Walking back from the receiver's head to `split` reaches `receiverShared`.
    (receiverWalk :
      ((e.world k).state receiver).getAncestor receiverHead split = .ok receiverShared)
    -- Both walks land on the same block root.
    (shared : senderShared.root = receiverShared.root)
    -- The slot is served by the committee of the shared block's period or the next period.
    (near : ∀ base : BeaconState preset fork,
      ((e.world n).state sender).blockState senderShared.root = .ok base →
        (computeSyncCommitteePeriodAtSlot preset (slot + 1)).toNat ≤
          (computeSyncCommitteePeriod preset (getCurrentEpoch base)).toNat + 1)
    -- Arbitrary seen caches and clocks for both nodes.
    {senderSeen receiverSeen : Seen} {senderClock receiverClock : UInt64} :
    -- Any contribution for `slot` accepted by the sender is not rejected by the receiver.
    (∀ signed : SignedContributionAndProof preset,
      signed.message.contribution.slot = slot →
      validateContributionAndProof config checks senderSeen ((e.world n).state sender)
        altair signed senderClock = .ok .accept →
      ∀ reason : String, validateContributionAndProof config checks receiverSeen
        ((e.world k).state receiver) altair signed receiverClock ≠ .ok (.reject reason)) ∨
    -- Or two honest nodes hold different blocks under one root.
    HonestCollision (e := e) last := by
  rcases e.blocksAgree_or_collision last with agree | collision
  · refine .inl fun signed atSlot accepted => ?_
    subst atSlot
    exact contribution_kept
      (honest_heads_agree altair syncPeriod e anchored start anchorSlot genesis chain
        senderHonest receiverHonest sendTime receiveTime earlySend earlyRecv
        senderHeadOk receiverHeadOk senderWalk receiverWalk shared near agree) accepted
  · exact .inr collision

end Network

end EthLib.Consensus.Models.Network
