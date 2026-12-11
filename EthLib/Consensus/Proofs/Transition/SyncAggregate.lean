module

public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Transition.SyncAggregate

/-!
# Proofs: the sync aggregate of a block

A successful sync aggregate step, and the step of a member that signed, each give a named run.

A successful sync aggregate step means that the wrapper of the configured check accepted the keys.

The step keeps the sizes of the registry and the balances.

A reward changes only balances, so it keeps the proposer of the slot.

With the proposer read before it, each reward step equals the step that reads it after the reward.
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
  verified : syncAggregateVerify checks pubkeys (packBytes signingRoot)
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

/-- What a successful sync aggregate step checked.

This does not show that the signature is valid, or that each member key decodes. -/
theorem processSyncAggregate_signed {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (computed : processSyncAggregate config checks state altair aggregate = .ok after) :
    ∃ pubkeys domain root signingRoot,
      -- The key list is the stored aggregate key, or that key less the absent keys.
      --
      -- Otherwise it is the signing keys.
      --
      -- Only the case without the absent keys decodes keys while it computes the list.
      syncParticipantPubkeys (state.currentSyncCommittee altair).value aggregate.syncCommitteeBits =
        .ok pubkeys ∧
      -- The computed root is the signing root of the block root at the slot before the state's.
      --
      -- Its domain is the sync committee domain at the epoch of that slot.
      getDomain config state DOMAIN_SYNC_COMMITTEE
        (some (computeEpochAtSlot preset (saturatingSub state.slot 1))) = .ok domain ∧
      getBlockRootAtSlot state (saturatingSub state.slot 1) = .ok root ∧
      computeSigningRoot root domain = .ok signingRoot ∧
      -- The wrapper of the configured check accepted the computed key list and that root.
      syncAggregateVerify checks pubkeys (packBytes signingRoot)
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

/-! ## Replay of the sync aggregate -/

open Serialization.Ssz

/-- The balance at an index, as a natural number, with zero past the balances. -/
private def syncBalance (s : BeaconState preset fork) (j : ValidatorIndex) : Nat :=
  (s.balances.data[j.toNat]?).elim 0 UInt64.toNat

/-- A balance write at the balance already there changes nothing. -/
private theorem putBalance_self {s : BeaconState preset fork} {i : Nat}
    (inside : i < s.balances.data.size) :
    s.putBalance i inside s.balances.data[i] = s := by
  unfold BeaconState.putBalance
  have hbal : (⟨s.balances.data.set i s.balances.data[i] inside,
      by simpa using s.balances.bound⟩ : Balances preset fork) = s.balances := by
    revert inside
    cases h : s.balances with
    | mk data bound =>
      intro inside
      simp only [Array.set_getElem_self inside]
  rw [hbal]

/-- The balance read after a balance write. -/
private theorem syncBalance_putBalance {s : BeaconState preset fork} {i : Nat}
    (inside : i < s.balances.data.size) (value : Gwei) (j : ValidatorIndex) :
    syncBalance (s.putBalance i inside value) j =
      if j.toNat = i then value.toNat else syncBalance s j := by
  unfold syncBalance BeaconState.putBalance
  by_cases h : j.toNat = i
  · subst h
    simp [Array.getElem?_set_self inside]
  · simp [h, Array.getElem?_set_ne inside (Ne.symm h)]

/-- Raising a balance adds the amount at that index and keeps every other balance. -/
private theorem syncBalance_increaseBalance {s t : BeaconState preset fork} {i : ValidatorIndex}
    {delta : Gwei} (computed : increaseBalance s i delta = .ok t) (j : ValidatorIndex) :
    syncBalance t j = if j = i then syncBalance s j + delta.toNat else syncBalance s j := by
  obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp computed
  rw [syncBalance_putBalance inside]
  by_cases h : j = i
  · subst h
    simp only [↓reduceIte]
    unfold syncBalance
    rw [Array.getElem?_eq_getElem inside]
    simp only [Option.elim_some]
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]
  · have hj : j.toNat ≠ i.toNat := fun hj => h (UInt64.toNat_inj.mp hj)
    simp [h, hj]

/-- Raising a balance by zero changes nothing, at an index that names a balance. -/
private theorem increaseBalance_zero {s : BeaconState preset fork} {i : ValidatorIndex}
    (inside : i.toNat < s.balances.data.size) :
    increaseBalance s i 0 = .ok s := by
  apply increaseBalance_eq_ok_iff.mpr
  refine ⟨inside, ?_, ?_⟩
  · simp only [show ((0 : Gwei)).toNat = 0 from rfl, Nat.add_zero]
    exact UInt64.toNat_lt _
  · rw [show s.balances.data[i.toNat] + (0 : Gwei) = s.balances.data[i.toNat] from
      UInt64.toNat_inj.mp (by simp)]
    exact (putBalance_self inside).symm

/-- Lowering a balance by zero changes nothing, at an index that names a balance. -/
private theorem decreaseBalance_zero {s : BeaconState preset fork} {i : ValidatorIndex}
    (inside : i.toNat < s.balances.data.size) :
    decreaseBalance s i 0 = .ok s := by
  apply decreaseBalance_eq_ok_iff.mpr
  refine ⟨inside, ?_⟩
  have h0 : saturatingSub s.balances.data[i.toNat] 0 = s.balances.data[i.toNat] :=
    UInt64.toNat_inj.mp (by rw [toNat_saturatingSub]; simp)
  rw [h0]
  exact (putBalance_self inside).symm

/-- A reward step of zero changes nothing, at an index that names a balance. -/
private theorem applySyncReward_zero {proposer : Except AccessorError ValidatorIndex}
    {s : BeaconState preset fork} {member : ValidatorIndex × Bool}
    (inside : member.1.toNat < s.balances.data.size)
    (proposerOk : member.2 = true →
      ∃ p, proposer = .ok p ∧ p.toNat < s.balances.data.size) :
    applySyncReward 0 0 proposer s member = .ok s := by
  cases hs : member.2 with
  | false =>
    exact (applySyncReward_ok_iff_of_unsigned hs).mpr (decreaseBalance_zero inside)
  | true =>
    obtain ⟨p, hp, hpinside⟩ := proposerOk hs
    exact applySyncReward_eq_result_of_signed hs
      ⟨s, p, s, increaseBalance_zero inside, hp, increaseBalance_zero hpinside⟩

/-- A reward step that succeeds names a balance at its member index. -/
private theorem inside_of_applySyncReward {reward proposerReward : Gwei}
    {proposer : Except AccessorError ValidatorIndex} {s t : BeaconState preset fork}
    {member : ValidatorIndex × Bool}
    (computed : applySyncReward reward proposerReward proposer s member = .ok t) :
    member.1.toNat < s.balances.data.size := by
  cases hs : member.2 with
  | false =>
    have decreased := (applySyncReward_ok_iff_of_unsigned hs).mp computed
    exact (decreaseBalance_eq_ok_iff.mp decreased).choose
  | true =>
    obtain ⟨run, -⟩ := applySyncReward_ok_of_signed hs computed
    exact (increaseBalance_eq_ok_iff.mp run.raisedOk).choose

/-- Every member of a successful reward fold names a balance of the starting state. -/
private theorem inside_of_fold {reward proposerReward : Gwei}
    {proposer : Except AccessorError ValidatorIndex} {s t : BeaconState preset fork}
    {L : List (ValidatorIndex × Bool)}
    (folded : L.foldlM (applySyncReward reward proposerReward proposer) s = .ok t) :
    ∀ m ∈ L, m.1.toNat < s.balances.data.size := by
  induction L generalizing s with
  | nil =>
    intro m hm
    cases hm
  | cons m L ih =>
    rw [List.foldlM_cons] at folded
    cases step : applySyncReward reward proposerReward proposer s m with
    | error _ =>
      rw [step] at folded
      cases folded
    | ok s' =>
      simp only [step, bind, Except.bind] at folded
      intro x hx
      cases List.mem_cons.mp hx with
      | inl h =>
        subst h
        exact inside_of_applySyncReward step
      | inr hx =>
        have := ih folded x hx
        rwa [(sameSizes_applySyncReward step).2] at this

/-- A successful reward fold with a signing member reads a proposer. -/
private theorem proposerOk_of_fold {reward proposerReward : Gwei}
    {proposer : Except AccessorError ValidatorIndex} {s t : BeaconState preset fork}
    {L : List (ValidatorIndex × Bool)}
    (folded : L.foldlM (applySyncReward reward proposerReward proposer) s = .ok t) :
    ∀ m ∈ L, m.2 = true → ∃ p, proposer = .ok p ∧ p.toNat < s.balances.data.size := by
  induction L generalizing s with
  | nil =>
    intro m hm
    cases hm
  | cons m L ih =>
    rw [List.foldlM_cons] at folded
    cases step : applySyncReward reward proposerReward proposer s m with
    | error _ =>
      rw [step] at folded
      cases folded
    | ok s' =>
      simp only [step, bind, Except.bind] at folded
      intro x hx hs
      cases List.mem_cons.mp hx with
      | inl h =>
        subst h
        obtain ⟨run, -⟩ := applySyncReward_ok_of_signed hs step
        have hpinside : run.proposerIndex.toNat < s.balances.data.size := by
          have h := (increaseBalance_eq_ok_iff.mp run.paidOk).choose
          have h2 := (sameSizes_increaseBalance run.raisedOk).2
          omega
        exact ⟨run.proposerIndex, run.proposerIndexOk, hpinside⟩
      | inr hx =>
        obtain ⟨p, hp, hpinside⟩ := ih folded x hx hs
        have h2 := (sameSizes_applySyncReward step).2
        exact ⟨p, hp, by omega⟩

/-- A reward fold of zero is the identity, when its members name balances. -/
private theorem fold_zero {proposer : Except AccessorError ValidatorIndex}
    {s : BeaconState preset fork} {L : List (ValidatorIndex × Bool)}
    (inside : ∀ m ∈ L, m.1.toNat < s.balances.data.size)
    (proposerOk : ∀ m ∈ L, m.2 = true →
      ∃ p, proposer = .ok p ∧ p.toNat < s.balances.data.size) :
    L.foldlM (applySyncReward 0 0 proposer) s = .ok s := by
  induction L generalizing s with
  | nil => rfl
  | cons m L ih =>
    rw [List.foldlM_cons,
      applySyncReward_zero (inside m (List.mem_cons_self))
        (proposerOk m (List.mem_cons_self))]
    exact ih (fun x hx => inside x (List.mem_cons_of_mem m hx))
      (fun x hx => proposerOk x (List.mem_cons_of_mem m hx))

/-- The share of a zero reward is zero. -/
private theorem syncProposerReward_zero : syncProposerReward 0 = .ok 0 := by
  simp [syncProposerReward, liftAccessor, liftArith, mulChecked, divChecked, PROPOSER_WEIGHT,
    WEIGHT_DENOMINATOR, Except.mapError, bind, Except.bind,
    show (0 : UInt64) / 56 = 0 from rfl]

/-- A signing member’s reward step keeps or raises every balance.

It raises that member’s balance by at least the reward. -/
private theorem syncBalance_le_of_signed_step {reward proposerReward : Gwei}
    {proposer : Except AccessorError ValidatorIndex} {s t : BeaconState preset fork}
    {member : ValidatorIndex × Bool} (hs : member.2 = true)
    (step : applySyncReward reward proposerReward proposer s member = .ok t)
    (j : ValidatorIndex) :
    syncBalance s j ≤ syncBalance t j ∧
      (member.1 = j → syncBalance s j + reward.toNat ≤ syncBalance t j) := by
  obtain ⟨run, rfl⟩ := applySyncReward_ok_of_signed hs step
  rw [syncBalance_increaseBalance run.paidOk j, syncBalance_increaseBalance run.raisedOk j]
  constructor
  · split <;> split <;> omega
  · intro h
    subst h
    simp only [↓reduceIte]
    split <;> omega

/-- A fold over signing members keeps or raises every balance.

It raises each member’s balance by at least the reward. -/
private theorem syncBalance_le_of_fold {reward proposerReward : Gwei}
    {proposer : Except AccessorError ValidatorIndex} {s t : BeaconState preset fork}
    {L : List (ValidatorIndex × Bool)}
    (folded : L.foldlM (applySyncReward reward proposerReward proposer) s = .ok t)
    (signed : ∀ m ∈ L, m.2 = true) (j : ValidatorIndex) :
    syncBalance s j ≤ syncBalance t j ∧
      ((∃ m ∈ L, m.1 = j) → syncBalance s j + reward.toNat ≤ syncBalance t j) := by
  induction L generalizing s with
  | nil =>
    cases folded
    exact ⟨Nat.le_refl _, fun ⟨m, hm, _⟩ => absurd hm (by simp)⟩
  | cons m L ih =>
    rw [List.foldlM_cons] at folded
    cases step : applySyncReward reward proposerReward proposer s m with
    | error _ =>
      rw [step] at folded
      cases folded
    | ok s' =>
      simp only [step, bind, Except.bind] at folded
      obtain ⟨hstep, hstep'⟩ := syncBalance_le_of_signed_step (signed m (List.mem_cons_self)) step j
      obtain ⟨hrest, hrest'⟩ := ih folded (fun x hx => signed x (List.mem_cons_of_mem m hx))
      constructor
      · omega
      · rintro ⟨x, hx, rfl⟩
        cases List.mem_cons.mp hx with
        | inl h =>
          subst h
          have h1 := hstep' rfl
          omega
        | inr hx =>
          have := hrest' ⟨x, hx, rfl⟩
          omega

/-- Replaying a successful sync aggregate repeats its reward fold on the returned state. -/
theorem SyncAggregateRun.replay {during : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (run : SyncAggregateRun config checks state during aggregate) :
    processSyncAggregate config checks run.next during aggregate =
      (run.members.zip aggregate.syncCommitteeBits.bits.toArray).foldlM
        (applySyncReward run.reward run.proposerReward (getBeaconProposerIndex state))
        run.next := by
  obtain ⟨balances, hbal⟩ := processSyncAggregate_eq (processSyncAggregate_eq_result run)
  have hfun : validatorIndexOfPubkey {state with balances} = validatorIndexOfPubkey state :=
    funext fun _ => rfl
  have hd : ∀ d e, getDomain config {state with balances} d e =
      getDomain config state d e := fun _ _ => rfl
  have hr : ∀ sl, getBlockRootAtSlot {state with balances} sl =
      getBlockRootAtSlot state sl := fun _ => rfl
  have hw : syncParticipantReward {state with balances} =
      syncParticipantReward state := rfl
  have hp : getBeaconProposerIndex {state with balances} =
      getBeaconProposerIndex state := rfl
  rw [show run.next = {state with balances} from hbal]
  unfold processSyncAggregate
  simp only [hd, hr, hw, hp, hfun, run.pubkeysOk, liftAccessor_ok.mpr run.domainOk,
    liftAccessor_ok.mpr run.rootOk, liftSsz_ok.mpr run.signingRootOk, run.verified,
    run.rewardOk, run.proposerRewardOk, run.membersOk, ensure, ↓reduceIte, bind,
    Except.bind]

/-- A successful sync aggregate with zero reward replays to the same state. -/
theorem SyncAggregateRun.replay_eq_self_of_zero {during : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (run : SyncAggregateRun config checks state during aggregate) (hzero : run.reward = 0) :
    processSyncAggregate config checks run.next during aggregate = .ok run.next := by
  rw [run.replay, hzero]
  have hpr : run.proposerReward = 0 := by
    have hprOk := run.proposerRewardOk
    rw [hzero, syncProposerReward_zero] at hprOk
    exact (Except.ok.inj hprOk).symm
  rw [hpr, ← Array.foldlM_toList]
  have folded := run.nextOk
  rw [← Array.foldlM_toList] at folded
  have sameSize : run.next.balances.data.size = state.balances.data.size :=
    (sameSizes_processSyncAggregate (processSyncAggregate_eq_result run)).2
  have inside_state := inside_of_fold folded
  have inside_after : ∀ m ∈ (run.members.zip
      aggregate.syncCommitteeBits.bits.toArray).toList,
      m.1.toNat < run.next.balances.data.size := by
    intro m hm
    have h := inside_state m hm
    omega
  refine fold_zero inside_after (fun m hm hs => ?_)
  obtain ⟨p, hp, hpi⟩ := proposerOk_of_fold folded m hm hs
  exact ⟨p, hp, by omega⟩

/-- A successful replay with a positive reward changes the state if every member signed.

The list of members must be nonempty. -/
theorem SyncAggregateRun.replay_ne_self_of_pos {during : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset} {after₂ : BeaconState preset fork}
    (run : SyncAggregateRun config checks state during aggregate) (hpos : 0 < run.reward)
    (hsigned : ∀ m ∈ (run.members.zip aggregate.syncCommitteeBits.bits.toArray).toList,
      m.2 = true)
    (hne : (run.members.zip aggregate.syncCommitteeBits.bits.toArray).toList ≠ [])
    (hreplay : processSyncAggregate config checks run.next during aggregate = .ok after₂) :
    after₂ ≠ run.next := by
  rw [run.replay] at hreplay
  rw [← Array.foldlM_toList] at hreplay
  obtain ⟨m₀, L, hL⟩ := List.exists_cons_of_ne_nil hne
  have hmem : ∃ m ∈ (run.members.zip
      aggregate.syncCommitteeBits.bits.toArray).toList, m.1 = m₀.1 :=
    ⟨m₀, by rw [hL]; exact List.mem_cons_self, rfl⟩
  obtain ⟨-, hgrow⟩ := syncBalance_le_of_fold hreplay hsigned m₀.1
  have h := hgrow hmem
  have hpos' : 0 < run.reward.toNat := hpos
  intro heq
  rw [heq] at h
  omega

end EthLib.Consensus
