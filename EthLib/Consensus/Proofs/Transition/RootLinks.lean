module

public import EthLib.Consensus.Proofs.Containers.Block
public import EthLib.Consensus.Proofs.Transition.FfgRoots
public import EthLib.Consensus.Proofs.Transition.PayloadInputs
public import EthLib.Consensus.Proofs.Transition.Slot

/-!
# Proofs: the roots that a beacon state records follow the blocks applied to it

A state records the root of its latest block header at each slot that it passes.

One transition records the parent root of its block at each slot from the slot of the state.

The exception is a state before the transition that hashes to the zero root.

The first slot then leaves the header unfilled.

The same holds along a run of a chain, where blocks and upgrades come between the slots.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz SszType

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The latest block header across upgrades -/

/-- The queue of a validator that waits for activation keeps the inputs of a payload. -/
private theorem payloadInputs_queuePreActivation {fork : Fork}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : queuePreActivation state electra index = .ok after) :
    PayloadInputs state after := by
  obtain ⟨_, _, _, rfl⟩ := queuePreActivation_writes computed
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The queue of the excess balance of a validator keeps the inputs of a payload. -/
private theorem payloadInputs_queueCompoundingExcess {fork : Fork}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {index : Nat}
    (computed : queueCompoundingExcess state electra index = .ok after) :
    PayloadInputs state after := by
  rcases queueCompoundingExcess_cases computed with rfl | ⟨_, -, -, queueOk⟩
  · exact PayloadInputs.refl _
  · obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes queueOk
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Each upgrade keeps the latest block header. -/
private theorem latestBlockHeader_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
    post.val.state.latestBlockHeader = pre.state.latestBlockHeader := by
  obtain ⟨fork, before⟩ := pre
  cases fork <;> simp only [upgradeNext] at computed
  all_goals try solve | cases computed; rfl | cases computed
  all_goals simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  case phase0 =>
    obtain ⟨after, upgraded, rfl⟩ := computed
    obtain ⟨middle, folded, committee, rfl⟩ := upgradeToAltair_ok upgraded
    obtain ⟨participation, rfl, _⟩ := foldlM_translateAttestation folded
    rfl
  case dencun =>
    obtain ⟨after, upgraded, rfl⟩ := computed
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, _, _, _, _, _, _, _, middle, queued, compounded⟩ := upgraded
    exact ((PayloadInputs.foldlM (fun _ _ _ ok => payloadInputs_queuePreActivation ok)
      queued).trans (PayloadInputs.foldlM
        (fun _ _ _ ok => payloadInputs_queueCompoundingExcess ok) compounded)).latestBlockHeader
  case pectra =>
    obtain ⟨after, upgraded, rfl⟩ := computed
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, _, rfl⟩ := upgraded
    rfl
  case fusaka =>
    obtain ⟨after, upgraded, rfl⟩ := computed
    obtain ⟨_, _, _, _, rfl, -⟩ := upgradeToGloas_steps upgraded
    rfl
  case hegota =>
    obtain ⟨after, upgraded, rfl⟩ := computed
    obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
    rfl

/-- The upgrades due at a slot keep the latest block header. -/
theorem latestBlockHeader_processUpgrades {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) :
    after.state.latestBlockHeader = forked.state.latestBlockHeader :=
  processUpgrades_induction
    (property := fun state => state.state.latestBlockHeader = forked.state.latestBlockHeader)
    (fun same stepOk => (latestBlockHeader_upgradeNext stepOk).trans same) rfl computed

/-- Each upgrade keeps the genesis time. -/
private theorem genesisTime_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
    post.val.state.genesisTime = pre.state.genesisTime := by
  obtain ⟨fork, before⟩ := pre
  cases fork <;> simp only [upgradeNext] at computed
  all_goals try solve | cases computed; rfl | cases computed
  all_goals simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  case phase0 =>
    obtain ⟨after, upgraded, rfl⟩ := computed
    obtain ⟨middle, folded, committee, rfl⟩ := upgradeToAltair_ok upgraded
    obtain ⟨participation, rfl, _⟩ := foldlM_translateAttestation folded
    rfl
  case dencun =>
    obtain ⟨after, upgraded, rfl⟩ := computed
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, _, _, _, _, _, _, _, middle, queued, compounded⟩ := upgraded
    exact ((PayloadInputs.foldlM (fun _ _ _ ok => payloadInputs_queuePreActivation ok)
      queued).trans (PayloadInputs.foldlM
        (fun _ _ _ ok => payloadInputs_queueCompoundingExcess ok) compounded)).genesisTime
  case pectra =>
    obtain ⟨after, upgraded, rfl⟩ := computed
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, _, rfl⟩ := upgraded
    rfl
  case fusaka =>
    obtain ⟨after, upgraded, rfl⟩ := computed
    unfold upgradeToGloas at upgraded
    obtain ⟨_, _, rest⟩ := bind_ok_iff.mp upgraded
    obtain ⟨_, _, onboarded⟩ := bind_ok_iff.mp rest
    obtain ⟨⟨_, _, rfl⟩, _⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    rfl
  case hegota =>
    obtain ⟨after, upgraded, rfl⟩ := computed
    obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
    rfl

/-- The upgrades due at a slot keep the genesis time. -/
theorem genesisTime_processUpgrades {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) :
    after.state.genesisTime = forked.state.genesisTime :=
  processUpgrades_induction
    (property := fun state => state.state.genesisTime = forked.state.genesisTime)
    (fun same stepOk => (genesisTime_upgradeNext stepOk).trans same) rfl computed

/-- A run of slots across the upgrades keeps the genesis time. -/
private theorem genesisTime_advanceSlotsAcross :
    ∀ (count : Nat) {forked after : ForkedBeaconState preset},
      advanceSlotsAcross config checks count forked = .ok after →
      after.state.genesisTime = forked.state.genesisTime
  | 0, _, _, computed => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    rw [computed]
  | count + 1, _, _, computed => by
    simp only [advanceSlotsAcross, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp nextOk
    -- The slot keeps the genesis time, and so do the upgrades after it.
    obtain ⟨_, cachedOk, genesisKept, -⟩ := advanceSlot_cachedRoots advancedOk
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    rw [genesisTime_advanceSlotsAcross count rest, genesisTime_processUpgrades upgraded]
    exact genesisKept

/-- The slots up to a later slot, with the upgrades on the way, keep the genesis time. -/
theorem genesisTime_processSlotsAcross {forked after : ForkedBeaconState preset} {slot : Slot}
    (computed : processSlotsAcross config checks forked slot = .ok after) :
    after.state.genesisTime = forked.state.genesisTime := by
  simp only [processSlotsAcross, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, _, advanced⟩ := computed
  exact genesisTime_advanceSlotsAcross _ advanced

/-! ## One transition -/

section Transition

variable {fork : Fork} {engine : ExecutionEngine preset fork}
  {state after : BeaconState preset fork}

/-- A root read after a block is older, the parent root, or the header root of a zero-hash state. -/
private theorem getBlockRootAtSlot_stateTransition {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool}
    -- The state transition takes `state` to `after` with the block `signed`.
    (computed : stateTransition config checks engine state signed validateResult = .ok after)
    -- The state `after` reads the root `root` at the slot `slot`.
    {slot : Slot} {root : Root} (read : getBlockRootAtSlot after slot = .ok root) :
    -- Either the slot is before that of `state`, and `state` reads the same root there.
    (slot < state.slot ∧ getBlockRootAtSlot state slot = .ok root) ∨
      -- Or the slot is at least that of `state`, and the root is the parent root of the block.
      (state.slot ≤ slot ∧ (root = signed.message.parentRoot ∨
        -- Or, at such a slot, the state `state` hashes to the zero root.
        (hashTreeRoot state = .ok (Vector.replicate 32 0) ∧
          -- In that case the root is that of the latest block header of `state`.
          hashTreeRoot state.latestBlockHeader = .ok root))) := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  have blockOk := run.block.processedOk
  rw [getBlockRootAtSlot_congr (processBlock_slot blockOk) (processBlock_blockRoots blockOk)]
    at read
  obtain ⟨-, slotsOk⟩ := processSlots_ok_iff.mp run.advancedOk
  -- The first slot after a block fills the state root of the header of that block.
  --
  -- So it records the root of the block, when the block step checks its state root.
  rcases getBlockRootAtSlot_advanceSlots _ slotsOk read with older | ⟨later, rooted | zero⟩
  · exact .inl older
  · refine .inr ⟨later, .inl ?_⟩
    -- Then comes the header check of the next block.
    --
    -- It makes the parent root of that block the root recorded at the slot before it.
    have parent := (processBlock_parentRoot blockOk).2.2
    rw [rooted] at parent
    exact Except.ok.inj parent
  -- There is one exception.
  --
  -- When the state before hashes to the zero root, the first slot leaves the header unfilled.
  --
  -- That slot then records the root of the header as it was.
  · exact .inr ⟨later, .inr zero⟩

/-- A root recorded from the slot of the state is the parent root, or the state hashes to zero. -/
theorem getBlockRootAtSlot_stateTransition_cases {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool}
    -- The state transition takes `state` to `after` with the block `signed`.
    (computed : stateTransition config checks engine state signed validateResult = .ok after)
    -- The slot `slot` is at least the slot of `state`.
    {slot : Slot} {root : Root} (atLeast : state.slot ≤ slot)
    -- The state `after` reads the root `root` at that slot.
    (read : getBlockRootAtSlot after slot = .ok root) :
    -- Either the root is the parent root of the block.
    root = signed.message.parentRoot ∨
      -- Or the state `state` hashes to the zero root.
      (hashTreeRoot state = .ok (Vector.replicate 32 0) ∧
        -- In that case the first slot records the root of the latest block header as it was.
        hashTreeRoot state.latestBlockHeader = .ok root) := by
  rcases getBlockRootAtSlot_stateTransition computed read with ⟨older, -⟩ | ⟨-, cases⟩
  · exact absurd atLeast (UInt64.not_le.mpr older)
  · exact cases

/-- A block that the state transition accepts keeps the roots of the slots before the state. -/
theorem getBlockRootAtSlot_stateTransition_of_lt {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool}
    (computed : stateTransition config checks engine state signed validateResult = .ok after)
    {slot : Slot} {root : Root} (before : slot < state.slot)
    (read : getBlockRootAtSlot after slot = .ok root) :
    getBlockRootAtSlot state slot = .ok root := by
  rcases getBlockRootAtSlot_stateTransition computed read with ⟨-, older⟩ | ⟨later, -⟩
  · exact older
  · exact absurd before (UInt64.not_lt.mpr later)

end Transition

/-! ## A run of a chain -/

/-- One slot of a chain, with the upgrades due at the slot it reaches. -/
theorem advanceSlotAcross_cases {forked after : ForkedBeaconState preset}
    -- The slot, with its upgrades, takes `forked` to `after`.
    (computed : advanceSlotAcross config checks forked = .ok after) :
    -- The slot moves on by one.
    after.state.slot.toNat = forked.state.slot.toNat + 1 ∧
      -- The new latest block header hashes to some root `root`.
      (∃ root, hashTreeRoot after.state.latestBlockHeader = .ok root ∧
        -- That root is written at the slot before the new one.
        readCircular after.state.blockRoots.elements (after.state.slot - 1) = .ok root) ∧
      -- A root that the state after reads at a slot was readable before, or is that header root.
      (∀ {slot : Slot} {root : Root}, getBlockRootAtSlot after.state slot = .ok root →
        -- Either the slot is before that of `forked`, and `forked` reads the same root there.
        (slot < forked.state.slot ∧ getBlockRootAtSlot forked.state slot = .ok root) ∨
          -- Or the slot is that of `forked`, and the root is that of the new header.
          (slot = forked.state.slot ∧ hashTreeRoot after.state.latestBlockHeader = .ok root)) ∧
      -- The state before hashes to some root `root`.
      ∃ root, hashTreeRoot forked.state = .ok root ∧
        -- The new header is the one before, with its state root filled by `root` if it was zero.
        after.state.latestBlockHeader =
          if forked.state.latestBlockHeader.stateRoot = Vector.replicate 32 0 then
            { forked.state.latestBlockHeader with stateRoot := root }
          else forked.state.latestBlockHeader := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  have slot := processUpgrades_slot upgraded
  have roots := processUpgrades_blockRoots upgraded
  have header := latestBlockHeader_processUpgrades upgraded
  refine ⟨(congrArg UInt64.toNat slot).trans (advanceSlot_slot advancedOk), ?_, ?_, ?_⟩
  · obtain ⟨root, rooted, read⟩ := advanceSlot_latestBlockRoot advancedOk
    exact ⟨root, by rw [header]; exact rooted, by rw [roots, slot]; exact read⟩
  · intro slot' root read
    rw [getBlockRootAtSlot_congr slot roots] at read
    rw [header]
    exact getBlockRootAtSlot_advanceSlot_cases advancedOk read
  · obtain ⟨root, hashed, filled⟩ := advanceSlot_latestBlockHeader advancedOk
    exact ⟨root, hashed, by rw [header]; exact filled⟩

/-- After one slot or more across the upgrades, the root at the slot before the last one is known.

It is the root of the latest block header. -/
private theorem advanceSlotsAcross_latestBlockRoot :
    ∀ (count : Nat) {forked after : ForkedBeaconState preset},
      advanceSlotsAcross config checks (count + 1) forked = .ok after →
      ∃ root, hashTreeRoot after.state.latestBlockHeader = .ok root ∧
        readCircular after.state.blockRoots.elements (after.state.slot - 1) = .ok root
  | 0, _, _, computed => by
    simp only [advanceSlotsAcross, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, first, rfl⟩ := computed
    exact (advanceSlotAcross_cases first).2.1
  | count + 1, _, _, computed => by
    rw [advanceSlotsAcross, bind_ok_iff] at computed
    obtain ⟨_, _, rest⟩ := computed
    exact advanceSlotsAcross_latestBlockRoot count rest

/-- After the slots up to a later slot across the upgrades, the root at the slot before it is known.

It is the root of the latest block header of the result. -/
theorem processSlotsAcross_latestBlockRoot {forked after : ForkedBeaconState preset} {slot : Slot}
    (computed : processSlotsAcross config checks forked slot = .ok after) :
    ∃ root, hashTreeRoot after.state.latestBlockHeader = .ok root ∧
      readCircular after.state.blockRoots.elements (slot - 1) = .ok root := by
  have reached := processSlotsAcross_slot computed
  simp only [processSlotsAcross, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, later, advanced⟩ := computed
  have later' := UInt64.lt_iff_toNat_lt.mp later
  obtain ⟨count, counted⟩ : ∃ count, slot.toNat - forked.state.slot.toNat = count + 1 :=
    ⟨slot.toNat - forked.state.slot.toNat - 1, by omega⟩
  rw [counted] at advanced
  obtain ⟨root, hashed, read⟩ := advanceSlotsAcross_latestBlockRoot count advanced
  rw [reached.2] at read
  exact ⟨root, hashed, read⟩

/-- The slot step at the last slot of an epoch reaches the next epoch. -/
theorem advanceSlotAcross_epoch_of_lastSlot {forked after : ForkedBeaconState preset}
    -- The slot, with its upgrades, takes `forked` to `after`.
    (computed : advanceSlotAcross config checks forked = .ok after)
    -- The slot of `forked` is the last of its epoch.
    (lastSlot : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0) :
    -- The epoch moves on by one.
    (getCurrentEpoch after.state).toNat = (getCurrentEpoch forked.state).toNat + 1 := by
  rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, (advanceSlotAcross_cases computed).1]
  exact Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero lastSlot)

/-- A step of a chain keeps the slot, or moves to the next slot and records a root.

A step that keeps the slot leaves the latest block header at that slot.

A step to the next slot records the root of that header at the slot before the new one. -/
theorem ChainStep.latestBlockHeader_cases {before last : ForkedBeaconState preset}
    (step : ChainStep config checks before last) :
    (last.state.slot = before.state.slot ∧
        last.state.latestBlockHeader.slot = last.state.slot) ∨
      (last.state.slot.toNat = before.state.slot.toNat + 1 ∧ ∃ root,
        readCircular last.state.blockRoots.elements (last.state.slot - 1) = .ok root ∧
          hashTreeRoot last.state.latestBlockHeader = .ok root) := by
  cases step with
  | slot computed =>
    -- A slot step moves to the next slot.
    obtain ⟨next, ⟨root, hashed, read⟩, -⟩ := advanceSlotAcross_cases computed
    exact .inr ⟨next, root, read, hashed⟩
  | @block fork pre post engine signed validateResult applied =>
    -- A block step keeps the slot and leaves the header of its block.
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
    obtain ⟨atSlot, -, -⟩ := processBlock_parentRoot blockRun.processedOk
    obtain ⟨_, -, header⟩ := latestBlockHeader_processBlock blockRun.processedOk
    have slot := processBlock_slot blockRun.processedOk
    exact .inl ⟨slot, by simp only [header, slot, atSlot]⟩

/-- Along a chain, a state after the slot of its latest block header records that header's root. -/
theorem latestBlockHeader_recorded_of_chainSteps {first last : ForkedBeaconState preset}
    -- Chain steps lead from `first` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    -- If the first state is after the slot of its header, it records the root of that header.
    (recorded : first.state.latestBlockHeader.slot < first.state.slot → ∃ root,
      -- It reads `root` at the slot before its own.
      readCircular first.state.blockRoots.elements (first.state.slot - 1) = .ok root ∧
        -- That root is the root of its latest block header.
        hashTreeRoot first.state.latestBlockHeader = .ok root)
    -- The last state is after the slot of its header, so its slot is at least 1.
    (newer : last.state.latestBlockHeader.slot < last.state.slot) :
    -- The last state reads some root `root` at the slot before its own, which does not wrap.
    ∃ root, readCircular last.state.blockRoots.elements (last.state.slot - 1) = .ok root ∧
      -- That root is the root of its latest block header.
      hashTreeRoot last.state.latestBlockHeader = .ok root := by
  obtain rfl | ⟨before, -, step⟩ := steps.cases_tail
  · exact recorded newer
  -- The last step did not keep the slot, which would leave the header at the slot of the state.
  · rcases step.latestBlockHeader_cases with ⟨-, same⟩ | ⟨-, recorded⟩
    · rw [same] at newer
      exact absurd newer (UInt64.lt_irrefl _)
    · exact recorded

/-- A state of a run that hashes to the zero root. -/
private def ZeroPreimage (config : Config) (checks : SignatureChecks)
    (first last : ForkedBeaconState preset) : Prop :=
  ∃ forked : ForkedBeaconState preset,
    Relation.ReflTransGen (ChainStep config checks) first forked ∧
    Relation.ReflTransGen (ChainStep config checks) forked last ∧
    hashTreeRoot forked.state = .ok (Vector.replicate 32 0)

/-- The ways in which a pair of roots that a state of a run records can arise. -/
private def LinkCases (config : Config) (checks : SignatureChecks)
    (first last : ForkedBeaconState preset) (link : Root × Root) : Prop :=
  -- Two consecutive slots record the same root.
  link.1 = link.2 ∨
    -- Or they record the parent root and the root of a block step.
    (∃ (fork : Fork) (engine : ExecutionEngine preset fork) (pre post : BeaconState preset fork)
        (signed : SignedBeaconBlock preset fork) (validateResult : Bool) (stateRoot : Root),
      Relation.ReflTransGen (ChainStep config checks) first ⟨fork, pre⟩ ∧
      applySignedBlock config checks engine pre signed validateResult = .ok post ∧
      Relation.ReflTransGen (ChainStep config checks) ⟨fork, post⟩ last ∧
      signed.message.parentRoot = link.1 ∧ hashTreeRoot post = .ok stateRoot ∧
      hashTreeRoot { signed.message with stateRoot := stateRoot } = .ok link.2) ∨
    -- Or the pair is one that the first state records.
    link ∈ rootLinks first.state ∨
    -- Or it is the first pair, which is the pair that the first slot of the run adds.
    --
    -- Its second root is that of the first header, filled with the root of the first state.
    --
    -- Its first root is the root at the slot before the first state.
    --
    -- At slot zero, it is the zero root instead.
    ((if first.state.slot = 0 then link.1 = Vector.replicate 32 0 else
        readCircular first.state.blockRoots.elements (first.state.slot - 1) = .ok link.1) ∧
      ∃ stateRoot, hashTreeRoot first.state = .ok stateRoot ∧
      hashTreeRoot (if first.state.latestBlockHeader.stateRoot = Vector.replicate 32 0 then
        { first.state.latestBlockHeader with stateRoot := stateRoot }
      else first.state.latestBlockHeader) = .ok link.2) ∨
    -- Or there is a zero preimage, a state of the run that hashes to the zero root.
    ZeroPreimage config checks first last

/-- What a state of a run says about the root that the next slot records. -/
private def HeaderCases (config : Config) (checks : SignatureChecks)
    (first last forked : ForkedBeaconState preset) : Prop :=
  -- In the first case the state records the root of its latest header at the slot before it.
  --
  -- The next slot then records the same root, unless it fills the header.
  --
  -- It fills the header when its state root is zero.
  --
  -- Such a header stays unfilled through a slot only if the state before that slot hashed to zero.
  --
  -- So such a header comes only from a state of the run that hashes to zero, a zero preimage.
  (forked.state.slot = 0 ∨ ∃ root,
      readCircular forked.state.blockRoots.elements (forked.state.slot - 1) = .ok root ∧
        hashTreeRoot forked.state.latestBlockHeader = .ok root ∧
        (forked.state.latestBlockHeader.stateRoot = Vector.replicate 32 0 →
          ZeroPreimage config checks first last)) ∨
    -- In the second case the state has just taken a block.
    --
    -- Its header is that of the block.
    --
    -- The next slot fills it with the root of the state.
    --
    -- The next slot then records the root of the block, next to the root of the parent.
    (forked.state.slot ≠ 0 ∧ forked.state.latestBlockHeader.slot = forked.state.slot ∧
      forked.state.latestBlockHeader.stateRoot = Vector.replicate 32 0 ∧
      ∃ parent, readCircular forked.state.blockRoots.elements (forked.state.slot - 1) = .ok parent ∧
        ∀ stateRoot root, hashTreeRoot forked.state = .ok stateRoot →
          hashTreeRoot { forked.state.latestBlockHeader with stateRoot := stateRoot } = .ok root →
            LinkCases config checks first last (parent, root)) ∨
    -- In the third case the state is the first one.
    --
    -- Its next slot gives the first pair.
    (forked = first ∧ forked.state.slot ≠ 0 ∧
      (forked.state.latestBlockHeader.slot = forked.state.slot ∨ ∃ root,
        readCircular forked.state.blockRoots.elements (forked.state.slot - 1) = .ok root ∧
          hashTreeRoot forked.state.latestBlockHeader = .ok root))

/-- The pair that a slot adds to the roots is one of the link cases. -/
private theorem linkCases_of_headerCases {first last before : ForkedBeaconState preset}
    -- The state `before` the slot meets the header cases.
    (header : HeaderCases config checks first last before)
    -- The state `before` is past slot zero.
    (moved : before.state.slot ≠ 0)
    {parent root stateRoot : Root}
    -- The state `before` reads the root `parent` at the slot before its own.
    (read : readCircular before.state.blockRoots.elements (before.state.slot - 1) = .ok parent)
    -- The state `before` hashes to `stateRoot`.
    (hashed : hashTreeRoot before.state = .ok stateRoot)
    -- Its latest header, with a zero state root filled by `stateRoot`, hashes to `root`.
    (rooted : hashTreeRoot (if before.state.latestBlockHeader.stateRoot = Vector.replicate 32 0
      then { before.state.latestBlockHeader with stateRoot := stateRoot }
      else before.state.latestBlockHeader) = .ok root) :
    -- The pair of `parent` and `root` is one of the link cases.
    LinkCases config checks first last (parent, root) := by
  rcases header with (slot | ⟨recorded, read', rooted', empty⟩) |
    ⟨-, -, unfilled, parent', read', cases⟩ | ⟨rfl, -, -⟩
  · exact absurd slot moved
  · have same : recorded = parent := Except.ok.inj (read'.symm.trans read)
    by_cases filled : before.state.latestBlockHeader.stateRoot = Vector.replicate 32 0
    · exact .inr (.inr (.inr (.inr (empty filled))))
    · simp only [filled, ↓reduceIte] at rooted
      exact .inl (same.symm.trans (Except.ok.inj (rooted'.symm.trans rooted)))
  · have same : parent' = parent := Except.ok.inj (read'.symm.trans read)
    simp only [unfilled, ↓reduceIte] at rooted
    exact same ▸ cases stateRoot root hashed rooted
  · -- The first slot from the first state gives the first pair.
    refine .inr (.inr (.inr (.inl ⟨?_, stateRoot, hashed, rooted⟩)))
    simp only [moved, ↓reduceIte]
    exact read

/-- Along a run, each pair of roots that a state records is one of the cases. -/
private theorem rootLinks_cases_aux {first last : ForkedBeaconState preset}
    -- The first state is at slot zero, or its latest header is at its own slot.
    (recorded : first.state.slot = 0 ∨ first.state.latestBlockHeader.slot = first.state.slot ∨
      -- Or it records the root of its latest header.
      ∃ root,
        -- It reads `root` at the slot before its own.
        readCircular first.state.blockRoots.elements (first.state.slot - 1) = .ok root ∧
          -- That root is the root of its latest block header.
          hashTreeRoot first.state.latestBlockHeader = .ok root) :
    -- Each state `forked` of the run meets the facts below.
    ∀ {forked : ForkedBeaconState preset},
      -- Chain steps lead from `first` to `forked`.
      Relation.ReflTransGen (ChainStep config checks) first forked →
      -- Chain steps lead from `forked` to `last`.
      Relation.ReflTransGen (ChainStep config checks) forked last →
      -- Its slot is at least that of `first`, and at slot zero it is `first`.
      first.state.slot.toNat ≤ forked.state.slot.toNat ∧ (forked.state.slot = 0 → forked = first) ∧
        -- Each pair of roots that it records is one of the link cases.
        (∀ link ∈ rootLinks forked.state, LinkCases config checks first last link) ∧
        -- It meets the header cases.
        HeaderCases config checks first last forked := by
  intro forked reach
  induction reach with
  | refl =>
    intro _
    refine ⟨Nat.le_refl _, fun _ => rfl, fun link member => .inr (.inr (.inl member)), ?_⟩
    by_cases slot : first.state.slot = 0
    · exact .inl (.inl slot)
    · rcases recorded with zero | rest
      · exact absurd zero slot
      · exact .inr (.inr ⟨rfl, slot, rest⟩)
  | @tail before after reach step ih =>
    intro toLast
    have toBefore := Relation.ReflTransGen.head step toLast
    have toAfter := Relation.ReflTransGen.tail reach step
    obtain ⟨floor, atZero, links, header⟩ := ih toBefore
    cases step with
    | slot computed =>
      obtain ⟨sum, ⟨written, rooted, writtenRead⟩, origin, stateRoot, hashed, filled⟩ :=
        advanceSlotAcross_cases computed
      refine ⟨by omega, fun zero => ?_, ?_, ?_⟩
      · have := congrArg UInt64.toNat zero
        simp at this
        omega
      · rintro ⟨root₁, root₂⟩ (⟨slot, readA, readB⟩ | ⟨isZero, readZero⟩)
        · -- Two consecutive slots: both were recorded before, or the second is the new root.
          obtain ⟨ltA, -⟩ := getBlockRootAtSlot_read readA
          obtain ⟨ltB, -⟩ := getBlockRootAtSlot_read readB
          have ltA' := UInt64.lt_iff_toNat_lt.mp ltA
          have succ : (slot + 1).toNat = slot.toNat + 1 := by
            have := after.state.slot.toNat_lt
            rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
          rcases origin readB with ⟨olderB, readB'⟩ | ⟨sameB, rootedB⟩
          · rcases origin readA with ⟨-, readA'⟩ | ⟨sameA, -⟩
            · exact links (root₁, root₂) (.inl ⟨slot, readA', readB'⟩)
            · have := UInt64.lt_iff_toNat_lt.mp olderB
              have := congrArg UInt64.toNat sameA
              omega
          · rcases origin readA with ⟨-, readA'⟩ | ⟨sameA, -⟩
            · have moved : before.state.slot ≠ 0 := by
                intro zero
                have := congrArg UInt64.toNat sameB
                rw [succ, zero] at this
                simp at this
              have pred : before.state.slot - 1 = slot := by
                rw [← sameB]
                exact UInt64.add_sub_cancel slot 1
              rw [filled] at rootedB
              refine linkCases_of_headerCases header moved ?_ hashed rootedB
              rw [pred]
              exact (getBlockRootAtSlot_read readA').2
            · have := congrArg UInt64.toNat sameB
              have := congrArg UInt64.toNat sameA
              omega
        · -- The zero root and the root at slot zero.
          rcases origin readZero with ⟨-, read0⟩ | ⟨sameZero, rootedZero⟩
          · exact links (root₁, root₂) (.inr ⟨isZero, read0⟩)
          · -- No block comes at slot zero, so the state before is the first one.
            have zeroSlot : before.state.slot = 0 := by
              have := congrArg UInt64.toNat sameZero
              exact UInt64.toNat_inj.mp (by simpa using this.symm)
            have same : before = first := atZero zeroSlot
            have first0 : first.state.slot = 0 := same ▸ zeroSlot
            rw [same] at hashed filled
            rw [filled] at rootedZero
            refine .inr (.inr (.inr (.inl ⟨?_, stateRoot, hashed, rootedZero⟩)))
            simp only [first0, ↓reduceIte]
            exact isZero
      · -- The new header was filled by the state before it, unless the state hashed to zero.
        refine .inl (.inr ⟨written, writtenRead, rooted, fun empty => ?_⟩)
        obtain ⟨zero, -⟩ := header_unfilled_of_filled filled empty
        exact ⟨before, reach, toBefore, zero ▸ hashed⟩
    | @block fork pre post engine signed validateResult applied =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
      have blockOk := blockRun.processedOk
      have slot := processBlock_slot blockOk
      have roots := processBlock_blockRoots blockOk
      obtain ⟨atSlot, newer, parentHashed⟩ := processBlock_parentRoot blockOk
      obtain ⟨bodyRoot, bodyRooted, headerEq⟩ := latestBlockHeader_processBlock blockOk
      have moved : pre.slot ≠ 0 := by
        intro zero
        have := UInt64.lt_iff_toNat_lt.mp newer
        rw [atSlot, zero] at this
        simp at this
      -- The state before the block has not just taken a block, so it records its header's root.
      obtain ⟨parent, readParent, isParent⟩ : ∃ parent,
          readCircular pre.blockRoots.elements (pre.slot - 1) = .ok parent ∧
            signed.message.parentRoot = parent := by
        rcases header with (zero | ⟨parent, readParent, hashedHeader, -⟩) |
          ⟨-, headerSlot, -⟩ | ⟨-, -, headerSlot | ⟨parent, readParent, hashedHeader⟩⟩
        · exact absurd zero moved
        · exact ⟨parent, readParent, Except.ok.inj (parentHashed.symm.trans hashedHeader)⟩
        · rw [headerSlot, atSlot] at newer
          exact absurd newer (UInt64.lt_irrefl _)
        · rw [headerSlot, atSlot] at newer
          exact absurd newer (UInt64.lt_irrefl _)
        · exact ⟨parent, readParent, Except.ok.inj (parentHashed.symm.trans hashedHeader)⟩
      refine ⟨by rw [slot]; exact floor, fun zero => ?_, fun link member => ?_,
        .inr (.inl ⟨?_, ?_, ?_, parent, ?_, ?_⟩)⟩
      · rw [slot] at zero
        exact absurd zero moved
      · rw [rootLinks_congr slot roots] at member
        exact links link member
      · rw [slot]
        exact moved
      · rw [headerEq, slot]
        exact atSlot
      · rw [headerEq]
      · rw [roots, slot]
        exact readParent
      · intro stateRoot root hashed rooted
        rw [headerEq] at rooted
        have block := BeaconBlock.hashTreeRoot_header
          (block := { signed.message with stateRoot := stateRoot }) bodyRooted
        exact .inr (.inl ⟨fork, engine, pre, _, signed, validateResult, stateRoot, reach,
          applied, toLast, isParent, hashed, block.symm.trans rooted⟩)

/-- The roots that a state records at consecutive slots, along a run of a chain. -/
theorem rootLinks_cases_of_chainSteps {first last : ForkedBeaconState preset}
    -- Chain steps lead from `first` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    -- The first state is at slot zero, or its latest header is at its own slot, as after a block.
    (recorded : first.state.slot = 0 ∨ first.state.latestBlockHeader.slot = first.state.slot ∨
      -- Or it records the root of its latest header, as after a slot.
      ∃ root,
        -- It reads `root` at the slot before its own; else a block could name an unrecorded parent.
        readCircular first.state.blockRoots.elements (first.state.slot - 1) = .ok root ∧
          -- That root is the root of its latest block header.
          hashTreeRoot first.state.latestBlockHeader = .ok root)
    -- The last state records `root₁` and `root₂` at two consecutive slots.
    {root₁ root₂ : Root} (member : (root₁, root₂) ∈ rootLinks last.state) :
    -- Two consecutive slots record the same root.
    root₁ = root₂ ∨
      -- Or they record the parent root and the root of a block step on the run.
      (∃ (fork : Fork) (engine : ExecutionEngine preset fork) (pre post : BeaconState preset fork)
          (signed : SignedBeaconBlock preset fork) (validateResult : Bool) (stateRoot : Root),
        -- Chain steps lead from `first` to the state `pre` of the block step.
        Relation.ReflTransGen (ChainStep config checks) first ⟨fork, pre⟩ ∧
        -- The block step takes `pre` to `post`, and it may skip the check of the state root.
        applySignedBlock config checks engine pre signed validateResult = .ok post ∧
        -- Chain steps lead from `post` to `last`.
        Relation.ReflTransGen (ChainStep config checks) ⟨fork, post⟩ last ∧
        -- The first root is the parent root of the block, and `post` hashes to `stateRoot`.
        signed.message.parentRoot = root₁ ∧ hashTreeRoot post = .ok stateRoot ∧
        -- The second root is that of the block with that state root, which a checked block has.
        hashTreeRoot { signed.message with stateRoot := stateRoot } = .ok root₂) ∨
      -- The pair may also be one that the first state records.
      (root₁, root₂) ∈ rootLinks first.state ∨
      -- It may be the pair of the first slot of the run, whose first root at slot zero is zero.
      ((if first.state.slot = 0 then root₁ = Vector.replicate 32 0 else
          -- After slot zero, its first root is the root at the slot before the first state.
          readCircular first.state.blockRoots.elements (first.state.slot - 1) = .ok root₁) ∧
        -- The first state hashes to `stateRoot`.
        ∃ stateRoot, hashTreeRoot first.state = .ok stateRoot ∧
          -- Its second root is that of the first header, its zero state root filled by `stateRoot`.
          hashTreeRoot (if first.state.latestBlockHeader.stateRoot = Vector.replicate 32 0 then
            { first.state.latestBlockHeader with stateRoot := stateRoot }
          else first.state.latestBlockHeader) = .ok root₂) ∨
      -- Or a state `forked` of the run hashes to the zero root, which leaves a header unfilled.
      ∃ forked : ForkedBeaconState preset,
        -- Chain steps lead from `first` to `forked`.
        Relation.ReflTransGen (ChainStep config checks) first forked ∧
        -- Chain steps lead from `forked` to `last`.
        Relation.ReflTransGen (ChainStep config checks) forked last ∧
        -- The state `forked` hashes to the zero root.
        hashTreeRoot forked.state = .ok (Vector.replicate 32 0) :=
  (rootLinks_cases_aux recorded steps Relation.ReflTransGen.refl).2.2.1 (root₁, root₂) member

/-- Along a run, a root order kept by each block orders the links, or a state hashes to zero. -/
theorem zeroPreimage_or_rootLinks_le_of_chainSteps {β : Type*} [Preorder β] {block : Root → β}
    {first last : ForkedBeaconState preset}
    -- Chain steps lead from `first` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    -- The first state is at slot zero, or its latest header is at its own slot, as after a block.
    (recorded : first.state.slot = 0 ∨ first.state.latestBlockHeader.slot = first.state.slot ∨
      -- Or it records the root of its latest header, as after a slot.
      ∃ root,
        -- It reads `root` at the slot before its own.
        readCircular first.state.blockRoots.elements (first.state.slot - 1) = .ok root ∧
          -- That root is the root of its latest block header.
          hashTreeRoot first.state.latestBlockHeader = .ok root)
    -- The map `block`, into a preorder, must order the pairs of the first state.
    (start : ∀ link ∈ rootLinks first.state, block link.1 ≤ block link.2)
    -- It must also order the first pair.
    (opening : ∀ before stateRoot root : Root,
      (if first.state.slot = 0 then before = Vector.replicate 32 0 else
        readCircular first.state.blockRoots.elements (first.state.slot - 1) = .ok before) →
      hashTreeRoot first.state = .ok stateRoot →
      hashTreeRoot (if first.state.latestBlockHeader.stateRoot = Vector.replicate 32 0 then
        { first.state.latestBlockHeader with stateRoot := stateRoot }
      else first.state.latestBlockHeader) = .ok root → block before ≤ block root)
    -- It must also order the parent root of each block step before the root of its block.
    (ordered : ∀ (fork : Fork) (engine : ExecutionEngine preset fork)
      (pre post : BeaconState preset fork) (signed : SignedBeaconBlock preset fork)
      (validateResult : Bool) (stateRoot root : Root),
      -- The step is on any run from the first state to the last: steps lead to its state `pre`.
      Relation.ReflTransGen (ChainStep config checks) first ⟨fork, pre⟩ →
      -- The block step takes `pre` to `post`.
      applySignedBlock config checks engine pre signed validateResult = .ok post →
      -- Chain steps lead from `post` to `last`.
      Relation.ReflTransGen (ChainStep config checks) ⟨fork, post⟩ last →
      -- The state `post` after the step hashes to `stateRoot`.
      hashTreeRoot post = .ok stateRoot →
      -- The root of its block, with `stateRoot` as its state root, is `root`.
      hashTreeRoot { signed.message with stateRoot := stateRoot } = .ok root →
      -- The map orders the parent root of the block before `root`.
      block signed.message.parentRoot ≤ block root) :
    -- Either some state `forked` of the run hashes to the zero root.
    (∃ forked : ForkedBeaconState preset,
      -- Chain steps lead from `first` to `forked`.
      Relation.ReflTransGen (ChainStep config checks) first forked ∧
      -- Chain steps lead from `forked` to `last`.
      Relation.ReflTransGen (ChainStep config checks) forked last ∧
      -- The state `forked` hashes to the zero root.
      hashTreeRoot forked.state = .ok (Vector.replicate 32 0)) ∨
    -- Or the map orders each link of the last state, as a step of the justified roots asks.
    ∀ link ∈ rootLinks last.state, block link.1 ≤ block link.2 := by
  -- Each state of the run is the last state of a shorter run, which gives the order at every step.
  by_cases zero : ∃ forked : ForkedBeaconState preset,
    Relation.ReflTransGen (ChainStep config checks) first forked ∧
    Relation.ReflTransGen (ChainStep config checks) forked last ∧
    hashTreeRoot forked.state = .ok (Vector.replicate 32 0)
  · exact .inl zero
  · refine .inr fun link member => ?_
    rcases rootLinks_cases_of_chainSteps steps recorded (root₁ := link.1) (root₂ := link.2)
      member with
      same | ⟨fork, engine, pre, post, signed, validateResult, stateRoot, before, applied, after,
        parent, hashed, rooted⟩ | recorded' | ⟨opened, stateRoot, hashed, rooted⟩ | found
    · exact (congrArg block same).le
    · rw [← parent]
      exact ordered fork engine pre post signed validateResult stateRoot link.2 before applied after
        hashed rooted
    · exact start link recorded'
    · exact opening link.1 stateRoot link.2 opened hashed rooted
    · exact absurd found zero

/-! ## The slots along a chain -/

/-- A signed block that applies has a slot above that of the latest block header.

The header after it has that slot. -/
theorem applySignedBlock_latestBlockHeader_slot {fork : Fork} {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool}
    (computed : applySignedBlock config checks engine state signed validateResult = .ok after) :
    state.latestBlockHeader.slot < signed.message.slot ∧
      after.latestBlockHeader.slot = signed.message.slot := by
  obtain ⟨run, rfl⟩ := applySignedBlock_steps computed
  have blockOk := run.processedOk
  obtain ⟨_, -, stored⟩ := latestBlockHeader_processBlock blockOk
  obtain ⟨-, newer, -⟩ := processBlock_parentRoot blockOk
  refine ⟨newer, ?_⟩
  simp only [ApplySignedBlockRun.result, stored]

/-- A step of a chain never lowers the slot of the latest block header. -/
theorem ChainStep.latestBlockHeader_slot_le {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) :
    forked.state.latestBlockHeader.slot.toNat ≤ after.state.latestBlockHeader.slot.toNat := by
  cases step with
  | slot computed =>
    obtain ⟨-, -, -, root, -, header⟩ := advanceSlotAcross_cases computed
    rw [header]
    split <;> exact Nat.le_refl _
  | block engine signed _ computed =>
    obtain ⟨newer, same⟩ := applySignedBlock_latestBlockHeader_slot computed
    rw [same]
    exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp newer)

/-- Steps of a chain never lower the slot of the latest block header. -/
theorem latestBlockHeader_slot_le_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last) :
    first.state.latestBlockHeader.slot.toNat ≤ last.state.latestBlockHeader.slot.toNat := by
  induction steps with
  | refl => exact Nat.le_refl _
  | tail _ step more => exact Nat.le_trans more step.latestBlockHeader_slot_le

/-- A step of a chain never lowers the slot. -/
theorem ChainStep.slot_le {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) :
    forked.state.slot.toNat ≤ after.state.slot.toNat := by
  rcases step.latestBlockHeader_cases with ⟨same, -⟩ | ⟨moved, -⟩
  · rw [same]
  · omega

/-- Steps of a chain never lower the slot. -/
theorem slot_le_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last) :
    first.state.slot.toNat ≤ last.state.slot.toNat := by
  induction steps with
  | refl => exact Nat.le_refl _
  | tail _ step more => exact Nat.le_trans more step.slot_le

/-- A block step leaves the latest block header at the slot of the state it reaches. -/
theorem headerSlot_of_applySignedBlock {fork : Fork} {before after : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    {validate : Bool}
    (ok : applySignedBlock config checks engine before signed validate = .ok after) :
    after.latestBlockHeader.slot = after.slot := by
  obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
  have processed := run.processedOk
  obtain ⟨atSlot, -, -⟩ := processBlock_parentRoot processed
  obtain ⟨_, -, header⟩ := latestBlockHeader_processBlock processed
  rw [header, (frame_processBlock processed).slot, ← atSlot]

/-- A slot step keeps the slot of the latest block header and moves the slot on by one. -/
theorem headerSlot_of_advanceSlotAcross {forked after : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks forked = .ok after) :
    after.state.latestBlockHeader.slot = forked.state.latestBlockHeader.slot ∧
      after.state.slot.toNat = forked.state.slot.toNat + 1 := by
  obtain ⟨moved, -, -, _, -, header⟩ := advanceSlotAcross_cases ok
  refine ⟨?_, moved⟩
  rw [header]
  split <;> rfl

/-- A step of a chain raises the slot plus the slot of the latest block header. -/
private theorem ChainStep.slot_add_headerSlot_lt {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) :
    forked.state.slot.toNat + forked.state.latestBlockHeader.slot.toNat <
      after.state.slot.toNat + after.state.latestBlockHeader.slot.toNat := by
  have up := step.slot_le
  cases step with
  | slot computed =>
    obtain ⟨header, moved⟩ := headerSlot_of_advanceSlotAcross computed
    rw [header]
    omega
  | block _ _ _ computed =>
    -- A block lifts the slot of the latest block header to its own slot.
    obtain ⟨newer, same⟩ := applySignedBlock_latestBlockHeader_slot computed
    have lifted := UInt64.lt_iff_toNat_lt.mp newer
    dsimp only at up ⊢
    rw [same]
    omega

/-- Two states that steps of a chain lead between both ways are equal. -/
theorem chainSteps_antisymm {first last : ForkedBeaconState preset}
    -- Chain steps lead from `first` to `last`.
    (forward : Relation.ReflTransGen (ChainStep config checks) first last)
    -- Chain steps lead from `last` back to `first`.
    (back : Relation.ReflTransGen (ChainStep config checks) last first) :
    -- The two states are equal.
    first = last := by
  rcases forward.cases_head with same | ⟨next, step, rest⟩
  · exact same
  -- The first step raises the sum of the two slots, and no later step lowers either.
  · have up := step.slot_add_headerSlot_lt
    have slot := slot_le_of_chainSteps (rest.trans back)
    have header := latestBlockHeader_slot_le_of_chainSteps (rest.trans back)
    omega

/-- A slot step keeps the slot of the latest block header, and the slot does not go back.

A block step puts the latest block header at the slot of the state. -/
private theorem ChainStep.latestBlockHeader_slot_cases {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) :
    (after.state.latestBlockHeader.slot = forked.state.latestBlockHeader.slot ∧
        forked.state.slot.toNat ≤ after.state.slot.toNat) ∨
      after.state.latestBlockHeader.slot = after.state.slot := by
  cases step with
  | slot computed =>
    obtain ⟨header, moved⟩ := headerSlot_of_advanceSlotAcross computed
    exact .inl ⟨header, by omega⟩
  | block _ _ _ computed => exact .inr (headerSlot_of_applySignedBlock computed)

/-- Along a chain, a measure grows by a charge per slot after the first state's latest block. -/
theorem le_of_chainSteps_of_headerCharge {first last : ForkedBeaconState preset}
    -- Chain steps lead from `first` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (measure allowance : ForkedBeaconState preset → ℕ) (charge : ℕ)
    -- Each chain step from a state that `first` reaches bounds the rise of the measure.
    (step : ∀ {x y : ForkedBeaconState preset},
      -- The state `x` is reached from `first`, and a chain step leads from `x` to `y`.
      Relation.ReflTransGen (ChainStep config checks) first x → ChainStep config checks x y →
      -- The measure rises by at most the rise of the allowance plus the term below.
      measure y + allowance x ≤ measure x + allowance y +
        -- That term is the charge times the rise of the slot of the latest block header.
        (y.state.latestBlockHeader.slot.toNat - x.state.latestBlockHeader.slot.toNat) * charge) :
    -- Overall, the measure rises by at most the rise of the allowance plus the term below.
    measure last + allowance first ≤ measure first + allowance last +
      -- That term is the charge per slot from the first header's slot to the last state's slot.
      (last.state.slot.toNat - first.state.latestBlockHeader.slot.toNat) * charge := by
  -- Along the chain, the header's slot stays that of the first state, or is at most the state's.
  have holds : ∀ {forked : ForkedBeaconState preset},
      Relation.ReflTransGen (ChainStep config checks) first forked →
        first.state.latestBlockHeader.slot.toNat ≤ forked.state.latestBlockHeader.slot.toNat ∧
        (forked.state.latestBlockHeader.slot = first.state.latestBlockHeader.slot ∨
          forked.state.latestBlockHeader.slot.toNat ≤ forked.state.slot.toNat) ∧
        measure forked + allowance first +
            first.state.latestBlockHeader.slot.toNat * charge ≤
          measure first + allowance forked +
            forked.state.latestBlockHeader.slot.toNat * charge := by
    intro forked reach
    induction reach with
    | refl => exact ⟨Nat.le_refl _, .inl rfl, Nat.le_refl _⟩
    | @tail middle after reach next more =>
      obtain ⟨headerUp, kept, grown⟩ := more
      -- Each block raises the header slot by at least one, so a slot holds at most one block.
      have rises := next.latestBlockHeader_slot_le
      have bound := step reach next
      rw [Nat.sub_mul] at bound
      have mono := Nat.mul_le_mul_right charge rises
      refine ⟨Nat.le_trans headerUp rises, ?_, by omega⟩
      rcases next.latestBlockHeader_slot_cases with ⟨header, moved⟩ | header
      · rcases kept with same | below
        · exact .inl (header.trans same)
        · exact .inr (by rw [header]; omega)
      · exact .inr (by rw [header])
  obtain ⟨headerUp, kept, grown⟩ := holds steps
  rw [Nat.sub_mul]
  rcases kept with same | below
  · rw [same] at grown
    omega
  · have later := Nat.mul_le_mul_right charge below
    have before := Nat.mul_le_mul_right charge headerUp
    omega

/-- Two signed blocks with steps of a chain between them have strictly increasing slots. -/
theorem block_slot_lt_of_chainSteps {fork₁ fork₂ : Fork}
    {engine₁ : ExecutionEngine preset fork₁} {engine₂ : ExecutionEngine preset fork₂}
    {before₁ after₁ : BeaconState preset fork₁} {before₂ after₂ : BeaconState preset fork₂}
    {signed₁ : SignedBeaconBlock preset fork₁} {signed₂ : SignedBeaconBlock preset fork₂}
    {validate₁ validate₂ : Bool}
    -- The first block takes `before₁` to `after₁`.
    (first : applySignedBlock config checks engine₁ before₁ signed₁ validate₁ = .ok after₁)
    -- Chain steps lead from the state after the first block to the state before the second.
    (between : Relation.ReflTransGen (ChainStep config checks) ⟨fork₁, after₁⟩ ⟨fork₂, before₂⟩)
    -- The second block takes `before₂` to `after₂`.
    (second : applySignedBlock config checks engine₂ before₂ signed₂ validate₂ = .ok after₂) :
    -- The slot of the first block is less than that of the second.
    signed₁.message.slot.toNat < signed₂.message.slot.toNat := by
  have kept := latestBlockHeader_slot_le_of_chainSteps between
  obtain ⟨-, same⟩ := applySignedBlock_latestBlockHeader_slot first
  obtain ⟨newer, -⟩ := applySignedBlock_latestBlockHeader_slot second
  simp only [same] at kept
  exact Nat.lt_of_le_of_lt kept (UInt64.lt_iff_toNat_lt.mp newer)

end EthLib.Consensus
