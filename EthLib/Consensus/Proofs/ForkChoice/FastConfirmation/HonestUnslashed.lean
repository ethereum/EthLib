module

public import EthLib.Consensus.Proofs.DirectSafety.Execution
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
import EthLib.Consensus.Proofs.ForkChoice.HonestEquivocators
import EthLib.Consensus.Proofs.ForkChoice.HonestProposal
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.SlashedNames

/-!
# Proofs: honest validators are never slashed

No new block accepted by an honest store carries a slashing of an honest validator.

That assumes one block per slot and unforgeable block signatures for honest validators.

Consequently, no honest validator is marked slashed in any counted or checkpoint state.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Serialization.Ssz

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}

/-- A slashed flag reads as false with default false exactly when it is not set to true. -/
private theorem slashedFlagAt_getD_eq_false_iff {f : Fork} (state : BeaconState preset f)
    (i : Nat) :
    (slashedFlagAt state i).getD false = false ↔ slashedFlagAt state i ≠ some true := by
  cases slashedFlagAt state i with
  | none => simp
  | some b => cases b <;> simp

/-- A block transition sets a slashed flag only by a slashing carried in the block. -/
private theorem slashedFlagAt_stateTransition {engine : ExecutionEngine preset fork}
    {pre : BeaconState preset fork} {signed : SignedBeaconBlock preset fork}
    {after : BeaconState preset fork}
    -- The state transition succeeds with validation enabled.
    (moved : stateTransition config checks engine pre signed true = .ok after)
    -- The validator is marked slashed in the resulting state.
    (v : ValidatorIndex) (marked : slashedFlagAt after v.toNat = some true) :
    -- Either it was already slashed before the block, or a slashing in the block names it.
    slashedFlagAt pre v.toNat = some true ∨
      (∃ sl ∈ signed.message.body.proposerSlashings.data,
        sl.signedHeader1.message.proposerIndex = v) ∨
      ∃ sl ∈ signed.message.body.attesterSlashings.data,
        v ∈ sl.attestation1.attestingIndices.data ∧ v ∈ sl.attestation2.attestingIndices.data := by
  obtain ⟨run, rfl⟩ := stateTransition_steps moved
  rcases processBlock_slashed_of_slashed run.block.processedOk marked with
    before | ⟨sl, member, equal⟩ | ⟨sl, member, i, named, equal⟩
  · exact .inl (by
      have h := slashedFlagAt_processSlots run.advancedOk v.toNat
      rw [before] at h
      cases hpre : slashedFlagAt pre v.toNat with
      | none => simp [hpre] at h
      | some b => cases b <;> simp [hpre] at h ⊢)
  · exact .inr (.inl ⟨sl, Array.mem_toList_iff.mp member, UInt64.toNat_inj.mp equal⟩)
  · obtain rfl := UInt64.toNat_inj.mp equal
    rw [slashingIndices, mem_sortedSet, List.mem_filter, decide_eq_true_iff] at named
    exact .inr (.inr ⟨sl, Array.mem_toList_iff.mp member, Array.mem_toList_iff.mp named.1,
      Array.mem_toList_iff.mp named.2⟩)

/-- Every slashing in an applied block passed its transition checks. -/
private theorem slashings_checked_of_stateTransition {engine : ExecutionEngine preset fork}
    {pre : BeaconState preset fork} {signed : SignedBeaconBlock preset fork}
    {after : BeaconState preset fork}
    -- The state transition succeeds with validation enabled.
    (moved : stateTransition config checks engine pre signed true = .ok after) :
    -- Each proposer slashing passed its run and each attester slashing holds slashable data.
    (∀ sl ∈ signed.message.body.proposerSlashings.data, ∃ state : BeaconState preset fork,
      Nonempty (ProposerSlashingRun config checks state sl)) ∧
    ∀ sl ∈ signed.message.body.attesterSlashings.data,
      isSlashableAttestationData sl.attestation1.data sl.attestation2.data = true := by
  obtain ⟨run, -⟩ := stateTransition_steps moved
  obtain ⟨input, _, _, _, -, proposers, attesters, -⟩ := processBlock_folds run.block.processedOk
  refine ⟨fun sl member => ?_, fun sl member => ?_⟩
  · obtain ⟨_, _, state, _, -, -, ok⟩ :=
      foldlM_ok_of_mem (Array.mem_toList_iff.mpr member) proposers
    obtain ⟨steps, -⟩ := processProposerSlashing_steps ok
    exact ⟨state, ⟨steps⟩⟩
  · obtain ⟨_, _, state, _, -, -, ok⟩ :=
      foldlM_ok_of_mem (Array.mem_toList_iff.mpr member) attesters
    exact (processAttesterSlashing_checks ok).1

/-- The slot of a block header equals the slot of its block. -/
private theorem blockHeader_slot {block : BeaconBlock preset fork} {header : BeaconBlockHeader}
    (made : DirectSafety.blockHeader block = some header) : header.slot = block.slot := by
  unfold DirectSafety.blockHeader at made
  cases hashed : (SszType.hashTreeRoot block.body).toOption with
  | none => simp [hashed] at made
  | some root =>
    simp [hashed] at made
    rw [← made]

/-- No new block accepted by an honest store carries an attester slashing of an honest validator. -/
theorem Execution.no_attesterSlashing_of_honest_onBlock
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    {u : ValidatorIndex} {n : Nat} {signed : SignedBeaconBlock preset fork}
    {after : Store preset fork} {root : Root}
    -- The block was sent in the network by event `n`.
    (sent : .block signed ∈ (e.world n).sent)
    -- The block has hash tree root `root`.
    (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- The block is not yet in the store.
    (fresh : ((e.world n).state u).blocks.contains root = false)
    -- The store accepts the block.
    (added : ((e.world n).state u).onBlock config checks sources signed = .ok after) :
    -- No attester slashing in the block names an honest validator in both attestations.
    ∀ slashing ∈ signed.message.body.attesterSlashings.data, ∀ v ∈ J,
      ¬(v ∈ slashing.attestation1.attestingIndices.data ∧
        v ∈ slashing.attestation2.attestingIndices.data) := by
  obtain ⟨run⟩ := Store.onBlock_run rooted (by simp [fresh]) added
  obtain ⟨pre, -, moved⟩ := run.parentState
  have attesters := (slashings_checked_of_stateTransition moved).2
  intro sl member v honest both
  have safe := e.isSlashableAttestationData_honest slots n honest sent sent
    (d₁ := sl.attestation1.data) (d₂ := sl.attestation2.data)
    (.inr ⟨sl, member, .inl ⟨both.1, rfl⟩⟩) (.inr ⟨sl, member, .inr ⟨both.2, rfl⟩⟩)
  rw [attesters sl member] at safe
  exact Bool.false_ne_true safe.symm

/-- No new block accepted by an honest store carries a proposer slashing of an honest validator. -/
theorem Execution.no_proposerSlashing_of_honest_onBlock
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    -- An honest validator sends at most one block in every slot.
    (oneBlock : ∀ v ∈ J, ∀ n m (signed other : SignedBeaconBlock preset fork),
      e.events n = .send v (.block signed) → e.events m = .send v (.block other) →
      signed.message.slot = other.message.slot → signed = other)
    {u : ValidatorIndex} {n : Nat} {signed : SignedBeaconBlock preset fork}
    {after : Store preset fork} {root : Root}
    -- The block has hash tree root `root`.
    (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- The block is not yet in the store.
    (fresh : ((e.world n).state u).blocks.contains root = false)
    -- The store accepts the block.
    (added : ((e.world n).state u).onBlock config checks sources signed = .ok after)
    -- Every valid proposer-slashing header naming an honest validator comes from a block it sent.
    (unforged : ∀ slashing ∈ signed.message.body.proposerSlashings.data, ∀ header,
      header = slashing.signedHeader1 ∨ header = slashing.signedHeader2 →
      header.message.proposerIndex ∈ J →
      (∃ (state : BeaconState preset fork) (proposer : Validator),
        getValidator state header.message.proposerIndex = .ok proposer ∧
        checkHeaderSignature config checks state proposer.pubkey header = .ok ()) →
      ∃ m own, e.events m = .send header.message.proposerIndex (.block own) ∧
        DirectSafety.blockHeader own.message = some header.message) :
    -- No proposer slashing in the block names an honest validator.
    ∀ slashing ∈ signed.message.body.proposerSlashings.data,
      slashing.signedHeader1.message.proposerIndex ∉ J := by
  obtain ⟨run⟩ := Store.onBlock_run rooted (by simp [fresh]) added
  obtain ⟨pre, -, moved⟩ := run.parentState
  have proposers := (slashings_checked_of_stateTransition moved).1
  intro sl member honest
  obtain ⟨state, ⟨steps⟩⟩ := proposers sl member
  obtain ⟨m, own, sends, header⟩ := unforged sl member _ (.inl rfl) honest
    ⟨state, steps.proposer, steps.proposerOk, steps.firstSigned⟩
  obtain ⟨m', own', sends', header'⟩ := unforged sl member _ (.inr rfl)
    (steps.sameProposer ▸ honest)
    ⟨state, steps.proposer, steps.sameProposer ▸ steps.proposerOk, steps.secondSigned⟩
  rw [← steps.sameProposer] at sends'
  have same := oneBlock _ honest m m' own own' sends sends'
    ((blockHeader_slot header).symm.trans (steps.sameSlot.trans (blockHeader_slot header')))
  subst same
  exact steps.distinct (Option.some.inj (header.symm.trans header'))

/-- No block state held by an honest store marks an honest validator as slashed. -/
private theorem Execution.blockStates_unslashed_honest
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    {anchor : Store preset fork}
    -- The anchor state and block build `anchor`.
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest node starts from `anchor`.
    (anchored : ∀ u ∈ J, e.start u = anchor)
    -- No honest validator is slashed in the anchor state.
    (clean : ∀ v ∈ J, (slashedFlagAt anchorState v.toNat).getD false = false)
    -- An honest validator sends at most one block in every slot.
    (oneBlock : ∀ v ∈ J, ∀ n m (signed other : SignedBeaconBlock preset fork),
      e.events n = .send v (.block signed) → e.events m = .send v (.block other) →
      signed.message.slot = other.message.slot → signed = other)
    -- Every valid proposer-slashing header naming an honest validator comes from a block it sent.
    (unforged : ∀ u ∈ J, ∀ n (signed : SignedBeaconBlock preset fork)
      (after : Store preset fork) root,
      .block signed ∈ (e.world n).sent → SszType.hashTreeRoot signed.message = .ok root →
      ((e.world n).state u).blocks.contains root = false →
      ((e.world n).state u).onBlock config checks sources signed = .ok after →
      ∀ slashing ∈ signed.message.body.proposerSlashings.data, ∀ header,
        header = slashing.signedHeader1 ∨ header = slashing.signedHeader2 →
        header.message.proposerIndex ∈ J →
        (∃ (state : BeaconState preset fork) (proposer : Validator),
          getValidator state header.message.proposerIndex = .ok proposer ∧
          checkHeaderSignature config checks state proposer.pubkey header = .ok ()) →
        ∃ m own, e.events m = .send header.message.proposerIndex (.block own) ∧
          DirectSafety.blockHeader own.message = some header.message)
    (n : Nat) {u : ValidatorIndex}
    -- Node `u` is honest.
    (hu : u ∈ J) {root : Root} {state : BeaconState preset fork}
    -- Node `u` holds `state` for `root` at event `n`.
    (found : ((e.world n).state u).blockStates[root]? = some state) :
    -- No honest validator is marked slashed in `state`.
    ∀ v ∈ J, slashedFlagAt state v.toNat ≠ some true := by
  induction n generalizing root state with
  | zero =>
    intro v hv
    rw [Execution.world_zero] at found
    have start : (e.start u).blockStates[root]? = some state := found
    obtain ⟨anchorRoot, -, -, states⟩ := getForkchoiceStore_maps anchorStore
    rw [anchored u hu, states, Std.TreeMap.getElem?_insert] at start
    by_cases same : compare anchorRoot root = .eq
    · simp only [same, ↓reduceIte, Option.some.injEq] at start
      subst start
      exact (slashedFlagAt_getD_eq_false_iff _ _).mp (clean v hv)
    · simp [same] at start
  | succ n ih =>
    intro v hv
    rcases e.state_succ n u with same | ⟨-, moved⟩
    · exact ih (same ▸ found) v hv
    · have keep : ((e.world (n + 1)).state u).blockStates = ((e.world n).state u).blockStates →
          slashedFlagAt state v.toNat ≠ some true :=
        fun same => ih (same ▸ found) v hv
      cases moved with
      | tick _ _ ok => exact keep (Store.onTick_frame ok).2.2.2
      | @block signed mem added =>
        rcases Store.onBlock_cases added with same | ⟨blockRoot, rooted, fresh, -, ⟨run⟩⟩
        · exact keep (congrArg _ same)
        · rw [run.blockStates, Std.TreeMap.getElem?_insert] at found
          by_cases here : compare blockRoot root = .eq
          · simp only [here, ↓reduceIte, Option.some.injEq] at found
            subst found
            intro marked
            obtain ⟨pre, parent, transition⟩ := run.parentState
            have sent := e.view_subset_sent n u mem
            have freshBool := Bool.eq_false_iff.mpr fresh
            have noProposer := e.no_proposerSlashing_of_honest_onBlock oneBlock rooted
              freshBool added (unforged u hu n signed _ blockRoot sent rooted freshBool added)
            have noAttester := e.no_attesterSlashing_of_honest_onBlock slots sent rooted
              freshBool added
            rcases slashedFlagAt_stateTransition transition v marked with
              before | ⟨sl, member, equal⟩ | ⟨sl, member, both⟩
            · exact ih parent v hv before
            · exact noProposer sl member (equal ▸ hv)
            · exact noAttester sl member v hv both
          · simp only [here, ↓reduceIte] at found
            exact ih found v hv
      | blockAttestation _ _ _ _ ok => exact keep (Store.onAttestation_frame ok).2.2.1
      | blockAttesterSlashing _ _ _ _ ok => exact keep (Store.onAttesterSlashing_frame ok).2.2.1
      | attestation _ ok => exact keep (Store.onAttestation_frame ok).2.2.1
      | attesterSlashing _ ok => exact keep (Store.onAttesterSlashing_frame ok).2.2.1
      | payloadAttestation _ ok =>
        exact keep (Store.onPayloadAttestationMessage_onlyPtcVotes ok).frame.2.2
      | envelope _ ok => exact keep (Store.onExecutionPayloadEnvelope_frame ok).2.2

/-- No honest validator is marked slashed in any state where an honest node counts votes. -/
theorem Execution.honestCountedStatesUnslashed
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    {anchor : Store preset fork}
    -- The anchor state and block build `anchor`.
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest node starts from `anchor`.
    (anchored : ∀ u ∈ J, e.start u = anchor)
    -- No honest validator is slashed in the anchor state.
    (clean : ∀ v ∈ J, (slashedFlagAt anchorState v.toNat).getD false = false)
    -- An honest validator sends at most one block in every slot.
    (oneBlock : ∀ v ∈ J, ∀ n m (signed other : SignedBeaconBlock preset fork),
      e.events n = .send v (.block signed) → e.events m = .send v (.block other) →
      signed.message.slot = other.message.slot → signed = other)
    -- Every valid proposer-slashing header naming an honest validator comes from a block it sent.
    (unforged : ∀ u ∈ J, ∀ n (signed : SignedBeaconBlock preset fork)
      (after : Store preset fork) root,
      .block signed ∈ (e.world n).sent → SszType.hashTreeRoot signed.message = .ok root →
      ((e.world n).state u).blocks.contains root = false →
      ((e.world n).state u).onBlock config checks sources signed = .ok after →
      ∀ slashing ∈ signed.message.body.proposerSlashings.data, ∀ header,
        header = slashing.signedHeader1 ∨ header = slashing.signedHeader2 →
        header.message.proposerIndex ∈ J →
        (∃ (state : BeaconState preset fork) (proposer : Validator),
          getValidator state header.message.proposerIndex = .ok proposer ∧
          checkHeaderSignature config checks state proposer.pubkey header = .ok ()) →
        ∃ m own, e.events m = .send header.message.proposerIndex (.block own) ∧
          DirectSafety.blockHeader own.message = some header.message)
    -- The bound holds for every time horizon.
    (last : Nat) :
    -- No honest validator is marked slashed in any counted state through `last`.
    HonestCountedStatesUnslashed (e := e) last := by
  intro w hw k state _ counted v hv
  obtain ⟨root, base, found, rfl | ⟨_, _, _, _, _, _, _, ok⟩⟩ := counted
  · exact (slashedFlagAt_getD_eq_false_iff _ _).mpr
      (e.blockStates_unslashed_honest slots anchorStore anchored clean oneBlock unforged k hw
        found v hv)
  · rw [slashedFlagAt_processSlots ok v.toNat]
    exact (slashedFlagAt_getD_eq_false_iff _ _).mpr
      (e.blockStates_unslashed_honest slots anchorStore anchored clean oneBlock unforged k hw
        found v hv)

/-- No honest validator is marked slashed in any checkpoint state of an honest node. -/
theorem Execution.checkpointState_unslashed_honest
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    {anchor : Store preset fork}
    -- The anchor state and block build `anchor`.
    (anchorStore : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest node starts from `anchor`.
    (anchored : ∀ u ∈ J, e.start u = anchor)
    -- No honest validator is slashed in the anchor state.
    (clean : ∀ v ∈ J, (slashedFlagAt anchorState v.toNat).getD false = false)
    -- An honest validator sends at most one block in every slot.
    (oneBlock : ∀ v ∈ J, ∀ n m (signed other : SignedBeaconBlock preset fork),
      e.events n = .send v (.block signed) → e.events m = .send v (.block other) →
      signed.message.slot = other.message.slot → signed = other)
    -- Every valid proposer-slashing header naming an honest validator comes from a block it sent.
    (unforged : ∀ u ∈ J, ∀ n (signed : SignedBeaconBlock preset fork)
      (after : Store preset fork) root,
      .block signed ∈ (e.world n).sent → SszType.hashTreeRoot signed.message = .ok root →
      ((e.world n).state u).blocks.contains root = false →
      ((e.world n).state u).onBlock config checks sources signed = .ok after →
      ∀ slashing ∈ signed.message.body.proposerSlashings.data, ∀ header,
        header = slashing.signedHeader1 ∨ header = slashing.signedHeader2 →
        header.message.proposerIndex ∈ J →
        (∃ (state : BeaconState preset fork) (proposer : Validator),
          getValidator state header.message.proposerIndex = .ok proposer ∧
          checkHeaderSignature config checks state proposer.pubkey header = .ok ()) →
        ∃ m own, e.events m = .send header.message.proposerIndex (.block own) ∧
          DirectSafety.blockHeader own.message = some header.message)
    {u : ValidatorIndex}
    -- Node `u` is honest.
    (hu : u ∈ J) {n : Nat} {checkpoint : Checkpoint} {state : BeaconState preset fork}
    -- Node `u` holds `state` for `checkpoint` at event `n`.
    (read : ((e.world n).state u).checkpointState checkpoint = .ok state) :
    -- No honest validator is marked slashed in that checkpoint state.
    ∀ v ∈ J, (slashedFlagAt state v.toNat).getD false = false := by
  intro v hv
  obtain ⟨base, slot, found, -, advanced⟩ :=
    e.checkpointStates_fixedChecks anchorStore anchored hu (Store.checkpointState_ok_iff.mp read)
  have fine := (slashedFlagAt_getD_eq_false_iff _ _).mpr
    (e.blockStates_unslashed_honest slots anchorStore anchored clean oneBlock unforged n hu
      found v hv)
  rcases lookaheadState_eq_ok_iff.mp advanced with ⟨-, ok⟩ | ⟨-, rfl⟩
  · rw [slashedFlagAt_processSlots ok v.toNat]
    exact fine
  · exact fine

end EthLib.Consensus.Models.Network
