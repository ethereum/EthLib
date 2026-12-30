module

public import EthLib.Consensus.Proofs.DirectSafety.Safety
public import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
public import EthLib.Consensus.Proofs.ForkChoice.Network
public import EthLib.Consensus.Proofs.ForkChoice.StoreAgreement

/-!
# Proofs: the ancestry of the checkpoints of a store

A reachable store takes each justified or finalized checkpoint from the anchor or a held state.

Its finalized checkpoint is at or before the anchor epoch, or on its justified chain.

Otherwise runs to two held states bound the accountable stake, or show hash evidence.

Each viable leaf of the store descends from the finalized block, at every finalized epoch.

[Gasper] §4.1 pairs a block with an epoch and §8.6 measures stake from a reference block.

[Gasper]: https://arxiv.org/abs/2003.03052v3
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-! ## Checkpoint blocks on one chain -/

namespace Store

variable {store : Store preset fork}

/-- A checkpoint block is the root of the chain of a block at the first slot of the epoch. -/
private theorem getCheckpointBlock_ok_iff {root target : Root} {epoch : Epoch} :
    store.getCheckpointBlock root epoch = .ok target ↔ ∃ start,
      computeStartSlotAtEpoch preset epoch = .ok start ∧ store.ancestorRoots root start target := by
  unfold getCheckpointBlock ancestorRoots
  cases computeStartSlotAtEpoch preset epoch with
  | error e => simp [Except.mapError, bind, Except.bind]
  | ok start =>
    cases reached : store.getAncestor ⟨root, .pending⟩ start <;>
      simp [reached, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- Two checkpoint blocks of one chain, at ordered epochs, are on one chain themselves.

The earlier block is the ancestor of the later one at the first slot of the earlier epoch. -/
private theorem getCheckpointBlock_of_le
    {root early late : Root} {earlyEpoch lateEpoch : Epoch} (ordered : earlyEpoch ≤ lateEpoch)
    (earlyBlock : store.getCheckpointBlock root earlyEpoch = .ok early)
    (lateBlock : store.getCheckpointBlock root lateEpoch = .ok late) :
    store.isAncestor { root := late } { root := early } = .ok true ∧
      store.getCheckpointBlock late earlyEpoch = .ok early := by
  -- The earlier read of the root goes through the later checkpoint.
  have read : store.getCheckpointBlock late earlyEpoch = .ok early :=
    (getCheckpointBlock_trans lateBlock ordered) ▸ earlyBlock
  obtain ⟨_, _, _, _, _, descends⟩ := isAncestor_of_getCheckpointBlock read
  exact ⟨descends, read⟩

end Store

/-- An epoch after the current epoch of a state starts after the slot of that state. -/
private theorem slot_le_of_getCurrentEpoch_lt {state : BeaconState preset fork} {epoch : Epoch}
    {start : Slot} (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (later : getCurrentEpoch state < epoch)
    (startOk : computeStartSlotAtEpoch preset epoch = .ok start) : state.slot ≤ start := by
  have epochLt := UInt64.lt_iff_toNat_lt.mp later
  rw [getCurrentEpoch_toNat] at epochLt
  have next := (Nat.div_lt_iff_lt_mul positive).mp epochLt
  have eq := (mulChecked_ok_iff.mp startOk).2
  exact UInt64.le_iff_toNat_le.mpr (by omega)

/-! ## Runs of the held states -/

/-- A run that extends another hashes the last state of the one it extends. -/
private theorem state_mem_hashObjects_append {config : Config} {checks : SignatureChecks}
    {g x y : ForkedBeaconState preset} (pre : Run config checks g x)
    (tail : Run config checks x y) :
    DirectSafety.HashObject.state x ∈ (pre.append tail).hashObjects :=
  DirectSafety.hashObjects_append_subset pre tail (by
    cases pre with
    | nil => simp [Run.hashObjects]
    | snoc pre step => exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (by simp)))))

/-- A run with no block step adds no header. -/
private theorem Run.headers_eq_nil {config : Config} {checks : SignatureChecks}
    {a b : ForkedBeaconState preset} (run : Run config checks a b) (none : run.blockCount = 0) :
    run.headers = [] := by
  induction run with
  | nil => rfl
  | snoc pre step ih =>
    cases step with
    | slot ok => simpa [Run.headers, Step.headers] using ih none
    | block => simp [Run.blockCount] at none

/-- Two held blocks whose runs share their headers up to an epoch share its checkpoint block. -/
private theorem getCheckpointBlock_eq_of_checkpointPath {config : Config}
    {checks : SignatureChecks} {store other : Store preset fork}
    {anchorBlock : BeaconBlock preset fork} {g x a b : ForkedBeaconState preset}
    {pre : Run config checks g x} {left : Run config checks x a} {right : Run config checks x b}
    {extraLeft extraRight : List BeaconBlockHeader} {rootLeft rootRight : Root}
    {epoch : Epoch} {start : Slot} {checkpoint : Root}
    -- The left run adds headers `extraLeft` after those of the shared run `pre`.
    (headersLeft : (pre.append left).headers = pre.headers ++ extraLeft)
    -- The right run adds headers `extraRight` after those of `pre`.
    (headersRight : (pre.append right).headers = pre.headers ++ extraRight)
    -- From the anchor slot on, `rootLeft` reaches the last header of `extraLeft`, or the anchor.
    (lastLeft : ∀ slot : Slot, anchorBlock.slot ≤ slot → ∃ reached : Root,
      store.ancestorRoots rootLeft slot reached ∧
      (((extraLeft.filter fun header => header.slot.toNat ≤ slot.toNat).getLast? = none ∧
          SszType.hashTreeRoot anchorBlock = .ok reached) ∨
        ∃ header, (extraLeft.filter fun header => header.slot.toNat ≤ slot.toNat).getLast? =
            some header ∧ SszType.hashTreeRoot header = .ok reached))
    -- From the anchor slot on, `rootRight` reaches the last header of `extraRight`, or the anchor.
    (lastRight : ∀ slot : Slot, anchorBlock.slot ≤ slot → ∃ reached : Root,
      other.ancestorRoots rootRight slot reached ∧
      (((extraRight.filter fun header => header.slot.toNat ≤ slot.toNat).getLast? = none ∧
          SszType.hashTreeRoot anchorBlock = .ok reached) ∨
        ∃ header, (extraRight.filter fun header => header.slot.toNat ≤ slot.toNat).getLast? =
            some header ∧ SszType.hashTreeRoot header = .ok reached))
    -- The slot `start` is the first slot of the epoch.
    (startOk : computeStartSlotAtEpoch preset epoch = .ok start)
    -- It is at or after the slot of the anchor block.
    (later : anchorBlock.slot ≤ start)
    -- The two runs have the same headers up to the first slot of the epoch.
    (paths : (pre.append left).checkpointPath epoch = (pre.append right).checkpointPath epoch)
    -- In `store`, the checkpoint block of the epoch from `rootLeft` is `checkpoint`.
    (found : store.getCheckpointBlock rootLeft epoch = .ok checkpoint) :
    -- In `other`, the checkpoint block of the epoch from `rootRight` is `checkpoint` too.
    other.getCheckpointBlock rootRight epoch = .ok checkpoint := by
  have startEq := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
  -- Past the shared run to the anchor, the two runs have the same headers up to the epoch.
  have same : (extraLeft.filter fun header => header.slot.toNat ≤ start.toNat) =
      extraRight.filter fun header => header.slot.toNat ≤ start.toNat := by
    unfold Run.checkpointPath at paths
    rw [headersLeft, headersRight, List.filter_append, List.filter_append] at paths
    simpa only [startEq] using List.append_cancel_left paths
  obtain ⟨start', startOk', node, walkLeft, rfl⟩ := Store.getCheckpointBlock_ok_iff.mp found
  rw [startOk, Except.ok.injEq] at startOk'
  subst start'
  obtain ⟨reachedLeft, ⟨node', walkLeft', rfl⟩, casesLeft⟩ := lastLeft start later
  rw [walkLeft, Except.ok.injEq] at walkLeft'
  subst node'
  obtain ⟨reachedRight, walkRight, casesRight⟩ := lastRight start later
  refine Store.getCheckpointBlock_ok_iff.mpr ⟨start, startOk, ?_⟩
  suffices reachedRight = node.root from this ▸ walkRight
  rw [← same] at casesRight
  rcases casesLeft with ⟨noneLeft, hashLeft⟩ | ⟨header, lastLeft, hashLeft⟩ <;>
    rcases casesRight with ⟨noneRight, hashRight⟩ | ⟨header', lastRight, hashRight⟩
  · exact Except.ok.inj (hashRight.symm.trans hashLeft)
  · rw [noneLeft] at lastRight
    cases lastRight
  · rw [lastLeft] at noneRight
    cases noneRight
  · rw [lastLeft, Option.some.injEq] at lastRight
    subst lastRight
    exact Except.ok.inj (hashRight.symm.trans hashLeft)

/-- A block applied to a state extends a run to that state by the block's slots and the block. -/
private theorem exists_run_of_stateTransition {config : Config} {checks : SignatureChecks}
    {g x : ForkedBeaconState preset} {parent state : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    -- A run `pre` from `g` to `x`, and a run from `x` to the parent state.
    (pre : Run config checks g x) (tailP : Run config checks x ⟨fork, parent⟩)
    -- The transition applies the signed block to the parent state, giving `state`.
    (transitioned : stateTransition config checks engine parent signed true = .ok state)
    -- `state` is before the first slot of the next fork, so no upgrade is due up to the block.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    -- A run `tail` leads from `x` to `state`.
    ∃ tail : Run config checks x ⟨fork, state⟩,
      -- Its headers are those of the run to the parent, then the block's header if its body hashes.
      (pre.append tail).headers =
        (pre.append tailP).headers ++ (DirectSafety.blockHeader signed.message).toList ∧
      -- The rest holds for each count `k` of slots below the gap from the parent to the block.
      ∀ k < signed.message.slot.toNat - parent.slot.toNat, ∀ {mid : BeaconState preset fork},
        -- Let `k` slot steps from the parent give `mid`.
        advanceSlots config checks k parent = .ok mid →
        -- Then the run `tail` contains the slot step from `mid`.
        ∃ (stepped : ForkedBeaconState preset)
          (across : advanceSlotAcross config checks ⟨fork, mid⟩ = .ok stepped),
          tail.Contains (.slot across) := by
  have bounds := stateTransition_slot transitioned
  -- The slots up to the block extend the run of the parent with no header, and the block follows.
  obtain ⟨advanced, slots, due, applied, none, walk⟩ := run_of_stateTransition transitioned
    fun next scheduled => bounds.2 ▸ early next scheduled
  refine ⟨(tailP.append slots).snoc (.block engine signed due applied), ?_,
    fun k below mid reached => ?_⟩
  · show (pre.append (tailP.append slots)).headers ++
      (DirectSafety.blockHeader signed.message).toList = _
    rw [Run.append_assoc, Run.headers_append, Run.headers_eq_nil slots none, List.append_nil]
  · obtain ⟨stepped, across, member⟩ := walk k below reached
    exact ⟨stepped, across, .earlier ((Run.contains_append tailP slots _).mpr (.inr member)) _⟩

/-- A held state follows from the anchor state by a run, with the store's setting of the checks. -/
theorem Store.Reachable.nonempty_run_of_blockState {config : Config}
    {checks : SignatureChecks} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- Each block of the store was imported with the signature checks `checks`.
    (imported : store.BlockStatesFromParents config (· = checks) anchorState anchorBlock)
    -- Each held state is before the first slot of the next fork, so the transitions are runs.
    (early : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄,
      store.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    {root : Root} {state : BeaconState preset fork}
    -- The store holds `state` at `root`.
    (held : store.blockStates[root]? = some state) :
    -- A run with the checks `checks` leads from the anchor state to `state`.
    Nonempty (Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩) := by
  refine reachable.blockState_induction imported
    (fun _ state => Nonempty (Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩))
    (fun _ _ => ⟨.nil⟩) (fun _ _ _ _ _ _ _ _ held _ ok _ _ transitioned previous => ?_) held
  subst ok
  obtain ⟨tailP⟩ := previous
  obtain ⟨tail, -⟩ := exists_run_of_stateTransition .nil tailP transitioned
    fun next scheduled => early next scheduled held
  exact ⟨tail⟩

/-- A run from a starting state adds the headers the store reads on a chain from a first block. -/
private def Store.HasChainRun {config : Config} {checks : SignatureChecks}
    {g : ForkedBeaconState preset} {start : BeaconState preset fork}
    (store : Store preset fork) (base : BeaconBlock preset fork)
    (pre : Run config checks g ⟨fork, start⟩) (root : Root) (state : BeaconState preset fork) :
    Prop :=
    -- A run `tail` leads from the starting state to `state`, with headers `extra`.
    ∃ (tail : Run config checks ⟨fork, start⟩ ⟨fork, state⟩)
      (extra : List BeaconBlockHeader),
      -- The run adds the headers of the blocks on the chain to those of the shared run.
      (pre.append tail).headers = pre.headers ++ extra ∧
      -- At each slot from the first block on, `reached` ends the chain of `root` at or below it.
      ∀ slot : Slot, base.slot ≤ slot → ∃ reached : Root,
        store.ancestorRoots root slot reached ∧
        -- It is the first block's root when no header of `extra` is at or before that slot.
        (((extra.filter fun header => header.slot.toNat ≤ slot.toNat).getLast? = none ∧
            SszType.hashTreeRoot base = .ok reached) ∨
          -- Otherwise it is the root of the last header of `extra` at or before that slot.
          ∃ header, (extra.filter fun header => header.slot.toNat ≤ slot.toNat).getLast? =
              some header ∧ SszType.hashTreeRoot header = .ok reached)

/-- The empty run adds no header to the chain of a held block. -/
private theorem Store.HasChainRun.nil {config : Config} {checks : SignatureChecks}
    {g : ForkedBeaconState preset} {start anchorState : BeaconState preset fork}
    {base anchorBlock : BeaconBlock preset fork} {store : Store preset fork} {root : Root}
    {pre : Run config checks g ⟨fork, start⟩}
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The store holds the block `base` at `root`.
    (found : store.blocks[root]? = some base) :
    -- The empty run follows the chain of `root` from `base`.
    store.HasChainRun base pre root start :=
  ⟨.nil, [], by simp [Run.append], fun _ later =>
    ⟨root, ⟨_, Store.getAncestor_of_le found later, rfl⟩, .inl ⟨by simp, reachable.root found⟩⟩⟩

/-- A transition extends the run of the parent and adds the child's header to the chain. -/
private theorem Store.HasChainRun.step {config : Config} {checks : SignatureChecks}
    {g : ForkedBeaconState preset} {start parent state : BeaconState preset fork}
    {base anchorBlock parentBlock : BeaconBlock preset fork} {anchorState : BeaconState preset fork}
    {store : Store preset fork} {root : Root} {pre : Run config checks g ⟨fork, start⟩}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The store holds the block of `signed` at `root`.
    (found : store.blocks[root]? = some signed.message)
    -- It also holds the parent.
    (parentFound : store.blocks[signed.message.parentRoot]? = some parentBlock)
    -- The parent precedes the block.
    (lower : parentBlock.slot < signed.message.slot)
    -- The block takes the parent state to the child state.
    (transitioned : stateTransition config checks engine parent signed true = .ok state)
    -- The child state is before the first slot of the next fork.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The run to the parent follows its chain from the starting block.
    (previous : store.HasChainRun base pre signed.message.parentRoot parent) :
    -- The run to the child follows its chain from the same block.
    store.HasChainRun base pre root state := by
  obtain ⟨tailP, extraP, headersP, lastP⟩ := previous
  obtain ⟨run, -⟩ := stateTransition_steps transitioned
  obtain ⟨bodyRoot, bodyHashed, -⟩ := latestBlockHeader_processBlock run.block.processedOk
  obtain ⟨tail, headersT, -⟩ :=
    exists_run_of_stateTransition pre tailP transitioned early
  let header : BeaconBlockHeader := ⟨signed.message.slot, signed.message.proposerIndex,
    signed.message.parentRoot, signed.message.stateRoot, bodyRoot⟩
  have headerOk : DirectSafety.blockHeader signed.message = some header := by
    simp [DirectSafety.blockHeader, bodyHashed, Except.toOption, header]
  have headerRoot : SszType.hashTreeRoot header = .ok root :=
    (BeaconBlock.hashTreeRoot_header bodyHashed).trans (reachable.root found)
  refine ⟨tail, extraP ++ [header], ?_, fun slot later => ?_⟩
  · rw [headersT, headersP, headerOk]
    simp
  · by_cases above : signed.message.slot ≤ slot
    · refine ⟨root, ⟨_, Store.getAncestor_of_le found above, rfl⟩, .inr ⟨header, ?_, headerRoot⟩⟩
      have : header.slot.toNat ≤ slot.toNat := UInt64.le_iff_toNat_le.mp above
      simp [List.filter_append, this]
    · obtain ⟨reached, walk, cases⟩ := lastP slot later
      refine ⟨reached, Store.ancestorRoots_of_parent found parentFound lower
        (UInt64.not_le.mp above) walk, ?_⟩
      have : ¬ header.slot.toNat ≤ slot.toNat := fun le =>
        above (UInt64.le_iff_toNat_le.mpr le)
      simpa [List.filter_append, this] using cases

/-- A held state follows from the anchor state by a run whose blocks are those of its chain. -/
private theorem Store.Reachable.exists_run_of_blockState {config : Config}
    {checks : SignatureChecks} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    {g : ForkedBeaconState preset}
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- No state precedes its block, parents are earlier, and only the anchor's parent is unknown.
    (linked : store.Linked anchorBlock.parentRoot)
    -- Every block of the store was imported with the signature checks of the run.
    (imported : store.BlockStatesFromParents config (· = checks) anchorState anchorBlock)
    -- No upgrade is due at any held slot, so the in-fork transition of the store is a run of steps.
    (early : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄,
      store.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    (pre : Run config checks g ⟨fork, anchorState⟩)
    {root : Root} {state : BeaconState preset fork}
    -- The store holds `state` at `root`.
    (held : store.blockStates[root]? = some state) :
    -- A run from the anchor to the state follows the chain of the block.
    store.HasChainRun anchorBlock pre root state := by
  refine reachable.blockState_induction imported (store.HasChainRun anchorBlock pre)
    (fun root found => ?_) (fun _ _ _ _ _ _ _ found held _ ok message
      parentHeld transitioned previous => ?_) held
  · exact .nil reachable found
  subst ok message
  obtain ⟨parentBlock, parentFound, -⟩ := linked.stateAfter _ _ parentHeld
  exact previous.step reachable found parentFound (linked.parentsBelow _ _ _ found parentFound)
    transitioned fun next scheduled => early next scheduled held

/-- A walk to a held ancestor gives a run from its state, with the headers of the walk. -/
private theorem Store.Reachable.hasChainRun_of_isAncestor {config : Config}
    {checks : SignatureChecks} {anchorState start state : BeaconState preset fork}
    {anchorBlock base : BeaconBlock preset fork} {store : Store preset fork}
    {g : ForkedBeaconState preset} {common root : Root}
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor state is at or after its block.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent of the anchor is absent.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- Each block was imported with the checks of the run.
    (imported : store.BlockStatesFromParents config (· = checks) anchorState anchorBlock)
    -- No held state reaches the next fork.
    (early : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄, store.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The shared run ends at the state of the common block.
    (pre : Run config checks g ⟨fork, start⟩)
    -- The store holds the common block.
    (found : store.blocks[common]? = some base)
    -- Its state is the last state of the shared run.
    (initial : store.blockStates[common]? = some start)
    -- The store holds the final state.
    (held : store.blockStates[root]? = some state)
    -- Its block descends from the common block.
    (descends : store.isAncestor { root } { root := common } = .ok true) :
    -- The run follows the chain from the common block.
    store.HasChainRun base pre root state := by
  obtain ⟨node, walk, rooted⟩ := Store.getAncestor_of_isAncestor found descends
  -- Carry the held state as a premise so each child supplies its own fork bound.
  refine reachable.getAncestor_induction
    (fun r s => store.blockStates[r]? = some s → store.HasChainRun base pre r s)
    ?_ anchorSlot imported walk held (ancestorState := start) (by rw [rooted]; exact initial)
    ?_ held
  · intro r parent s t c engine signed child parentFound parentHeld _ ok transition ih kept
    subst ok
    exact (ih parentHeld).step reachable child parentFound
      (reachable.parentsBelow anchorSlot unknown _ _ _ child parentFound) transition
      fun next scheduled => early next scheduled kept
  · rw [rooted]
    exact fun _ => .nil reachable found

/-- A store checkpoint is the anchor checkpoint or a field of a terminal view of a run. -/
theorem Store.Reachable.checkpoint_terminalView {config : Config}
    {checks : SignatureChecks} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    {g : ForkedBeaconState preset}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store does not hold the parent of the anchor block.
    (unknownParent : store.blocks[anchorBlock.parentRoot]? = none)
    -- Each block of the store was imported with the signature checks `checks`.
    (imported : store.BlockStatesFromParents config (· = checks) anchorState anchorBlock)
    -- Each held state is before the first slot of the next fork, so no upgrade is due.
    (early : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄,
      store.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- A run leads from the state `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- A checkpoint field of a state, and a checkpoint.
    (field : BeaconState preset fork → Checkpoint) (checkpoint : Checkpoint)
    -- The field reads justification or finality, as the store's realized or unrealized checkpoint.
    (selected : (field = (·.currentJustifiedCheckpoint) ∧
        (checkpoint = store.justifiedCheckpoint ∨
          checkpoint = store.unrealizedJustifiedCheckpoint)) ∨
      (field = (·.finalizedCheckpoint) ∧
        (checkpoint = store.finalizedCheckpoint ∨
          checkpoint = store.unrealizedFinalizedCheckpoint))) :
    -- Either the anchor block hashes to a root `root`.
    (∃ root, SszType.hashTreeRoot anchorBlock = .ok root ∧
      -- The checkpoint is then the anchor one, which need not be a field of the anchor state.
      checkpoint = ({ epoch := getCurrentEpoch anchorState, root } : Checkpoint)) ∨
    -- Or a run `tail` leads from the anchor state to a state `state`, with a terminal view `view`.
    ∃ (root : Root) (state : BeaconState preset fork)
      (tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩)
      (view : DirectSafety.TerminalView ⟨fork, state⟩),
      -- The store holds `state` at `root`.
      store.blockStates[root]? = some state ∧
      -- The checkpoint is the field of the view.
      checkpoint = field view.state ∧
      -- The run through `tail` adds headers `extra` after those of `pre`.
      ∃ extra : List BeaconBlockHeader,
        (pre.append tail).headers = pre.headers ++ extra ∧
        -- At each slot from the anchor block on, `reached` ends the chain of `root` at or below it.
        ∀ slot : Slot, anchorBlock.slot ≤ slot → ∃ reached : Root,
          store.ancestorRoots root slot reached ∧
          -- It is the anchor block's root when no header of `extra` is at or before that slot.
          (((extra.filter fun header => header.slot.toNat ≤ slot.toNat).getLast? = none ∧
              SszType.hashTreeRoot anchorBlock = .ok reached) ∨
            -- Otherwise it is the root of the last header of `extra` at or before that slot.
            ∃ header, (extra.filter fun header => header.slot.toNat ≤ slot.toNat).getLast? =
                some header ∧ SszType.hashTreeRoot header = .ok reached) := by
  have origin :
      (∃ root, SszType.hashTreeRoot anchorBlock = .ok root ∧
        checkpoint = (⟨getCurrentEpoch anchorState, root⟩ : Checkpoint)) ∨
      (∃ (root : Root) (state : BeaconState preset fork),
        store.blockStates[root]? = some state ∧ checkpoint = field state) ∨
      ∃ (root : Root) (state pulled : BeaconState preset fork),
        store.blockStates[root]? = some state ∧
        processJustificationAndFinalization state = .ok pulled ∧ checkpoint = field pulled := by
    rcases selected with ⟨rfl, selected⟩ | ⟨rfl, selected⟩
    · exact reachable.justified_origins checkpoint selected
    · exact reachable.finalized_origins checkpoint selected
  rcases origin with anchor | origin
  · exact .inl anchor
  · have viewed : ∃ (root : Root) (state : BeaconState preset fork)
        (view : DirectSafety.TerminalView ⟨fork, state⟩),
        store.blockStates[root]? = some state ∧ checkpoint = field view.state := by
      -- The held state gives the checkpoint in one of two ways.
      rcases origin with ⟨root, state, held, eq⟩ | ⟨root, state, pulled, held, ok, eq⟩
      · -- It gives it directly.
        exact ⟨root, state, .realized, held, eq⟩
      · -- Or it gives it after justification and finalization, as a pull-up.
        exact ⟨root, state, .pulled pulled ok, held, eq⟩
    obtain ⟨root, state, view, held, eq⟩ := viewed
    obtain ⟨tail, extra, headers, last⟩ := reachable.exists_run_of_blockState
      (reachable.linked_of_unknown anchorSlot unknownParent) imported early pre held
    exact .inr ⟨root, state, tail, view, held, eq, extra, headers, last⟩

/-- The public keys of the registry of each held state are distinct. -/
theorem Store.ForwardReachableWith.pubkeysDistinct_of_blockState {config : Config}
    {checks : SignatureChecks} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    {g : ForkedBeaconState preset}
    -- The handlers build the store from the anchor with the checks `checks`, and no tick goes back.
    (forward : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store does not hold the parent of the anchor block.
    (unknownParent : store.blocks[anchorBlock.parentRoot]? = none)
    -- Each held state is before the first slot of the next fork, so no upgrade is due.
    (early : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄,
      store.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- A run leads from the state `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The state `g` is a genesis built from deposits.
    (genesis : Genesis config checks g)
    {root : Root} {state : BeaconState preset fork}
    -- The store holds `state` at `root`.
    (held : store.blockStates[root]? = some state) :
    -- No two validators of the registry of `state` have the same public key.
    PubkeysDistinct state := by
  have reachable := forward.reachable
  obtain ⟨tail, -⟩ := reachable.exists_run_of_blockState
    (reachable.linked_of_unknown anchorSlot unknownParent) forward.blockStatesFromParents early
    pre held
  exact (pre.append tail).pubkeysDistinct genesis

/-- With distinct keys, the stake of the active keys is the stake of the active indices.

Each active index names a validator, and no two validators share a key.

So each active key weighs the effective balance of the one validator that has it. -/
theorem stake_activeKeys_eq {fork : Fork} {state : BeaconState preset fork}
    (unique : PubkeysDistinct state) :
    Models.stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state) =
      Models.stake (fun index => balanceAt state index.toNat)
        (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset :=
  DirectSafety.keys_weight state _ unique fun _ member =>
    lt_size_of_mem_getActiveValidatorIndices member

/-- The active indices of a state counted at an epoch boundary carry enough stake. -/
theorem Store.ForwardReachableWith.countedRun_enoughStake {config : Config}
    {checks : SignatureChecks} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    {g : ForkedBeaconState preset} {high : Nat}
    -- The store is built from the anchor with the checks `checks`, and no tick sets time back.
    (forward : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store does not hold the parent of the anchor.
    (unknownParent : store.blocks[anchorBlock.parentRoot]? = none)
    -- Each state that the store holds is before the epoch of the next fork.
    (early : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄,
      store.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- A run of steps leads from `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- Each run from the anchor to a held state has the stake floor up to one epoch past `high`.
    (enough : ∀ (root : Root) (state : BeaconState preset fork),
      store.blockStates[root]? = some state →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
      DirectSafety.EnoughStake (pre.append tail) high)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    {root childRoot : Root} {base state counted : BeaconState preset fork}
    {child : BeaconBlock preset fork}
    -- The store holds the state `base` at `root`.
    (held : store.blockStates[root]? = some base)
    -- The store holds the block `child` at `childRoot`.
    (childFound : store.blocks[childRoot]? = some child)
    -- The parent of `child` is the block `root`.
    (parent : child.parentRoot = root)
    -- The state `state` is before the slot of `child`.
    (before : state.slot < child.slot)
    -- The state `state` is `base`, or `base` advanced through empty slots.
    (path : state = base ∨ ∃ slot, processSlots config checks base slot = .ok state)
    -- The state is at the last slot of an epoch.
    (boundary : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The state `counted` is the state after caching the slot.
    (countedOk : processSlot state = .ok counted)
    -- The current epoch of `counted` is after epoch 1.
    (later : GENESIS_EPOCH + 1 < getCurrentEpoch counted)
    -- The current epoch of `counted` is at most one past `high`.
    (upper : (getCurrentEpoch counted).toNat ≤ high + 1) :
    -- Twice the active effective stake of `counted` exceeds three effective balance increments.
    3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      2 * Models.stake (fun index => balanceAt counted index.toNat)
        (getActiveValidatorIndices counted (getCurrentEpoch counted)).toFinset := by
  have reachable := forward.reachable
  have linked := reachable.linked_of_unknown anchorSlot unknownParent
  have imported := forward.blockStatesFromParents
  -- The child is not the anchor block, whose parent the store does not hold.
  have notAnchor : child ≠ anchorBlock := by
    rintro rfl
    obtain ⟨_, parentFound⟩ := reachable.known_of_blockState held
    rw [← parent, unknownParent] at parentFound
    cases parentFound
  obtain ⟨post, childHeld, -, step⟩ := imported childFound
  obtain ⟨parentState, used, engine, signed, sameChecks, message, parentHeld, transitioned⟩ :=
    step notAnchor
  subst used message
  rw [parent, held, Option.some.injEq] at parentHeld
  subst parentHeld
  obtain ⟨tailP, -⟩ := reachable.exists_run_of_blockState linked imported early pre held
  have bounds := stateTransition_slot transitioned
  have bound : ∀ next ∈ config.nextConsensusFork fork,
      signed.message.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat :=
    fun next scheduled => bounds.2 ▸ early next scheduled childHeld
  -- The child's state extends the run to the anchor by the slots up to the child and the child.
  obtain ⟨tail, -, slots⟩ :=
    exists_run_of_stateTransition pre tailP transitioned fun next scheduled =>
      early next scheduled childHeld
  -- `state` is on the slot walk from `base` to the block, some count of slots in.
  have onPath : ∃ k, k < signed.message.slot.toNat - base.slot.toNat ∧
      advanceSlots config checks k base = .ok state := by
    have beforeNat := UInt64.lt_iff_toNat_lt.mp before
    rcases path with rfl | ⟨slot, reached⟩
    · exact ⟨0, by omega, rfl⟩
    · have reachedSlot := processSlots_slot reached
      simp only [processSlots, bind_ok_iff, ensure_ok_iff] at reached
      obtain ⟨-, -, walk⟩ := reached
      have := UInt64.lt_iff_toNat_lt.mp reachedSlot.1
      have := congrArg UInt64.toNat reachedSlot.2
      rw [← reachedSlot.2] at walk
      exact ⟨_, by omega, walk⟩
  obtain ⟨k, below, reached⟩ := onPath
  -- The slot step from the state is one of the slot steps of that extended run.
  obtain ⟨stepped, across, member⟩ := slots k below reached
  -- No upgrade is due, so the slot step from `state` is the plain slot transition.
  have stateSlot : state.slot.toNat < signed.message.slot.toNat :=
    UInt64.lt_iff_toNat_lt.mp before
  have plain := across
  rw [advanceSlotAcross_of_before fun next scheduled => by
    have := bound next scheduled
    omega] at plain
  cases slotOk : advanceSlot config checks state with
  | error e => simp [slotOk, Except.map] at plain
  | ok slotAfter =>
  obtain ⟨run, -⟩ := advanceSlot_steps slotOk
  have cachedOk := run.cachedOk
  rw [countedOk, Except.ok.injEq] at cachedOk
  have epochOk := run.epochedOk
  rw [← cachedOk] at epochOk
  -- The next slot starts an epoch, so the slot step ran the epoch transition on `counted`.
  --
  -- That transition runs justification on `counted`.
  have starts : run.next % preset.SLOTS_PER_EPOCH = 0 :=
    UInt64.toNat_inj.mp (by rw [UInt64.toNat_mod, run.next_toNat]; simpa using boundary)
  rw [processEpochIfLastSlot_of_boundary starts] at epochOk
  obtain ⟨weighed, weighedOk, -⟩ := processEpoch_frame epochOk
  -- So the step is an epoch call of the extended run.
  --
  -- The stake floor at such calls holds at `counted`.
  let call : DirectSafety.EpochCall (pre.append tail) :=
    { before := ⟨fork, state⟩, after := stepped, advanced := across,
      member := (pre.contains_append tail _).mpr (.inr member),
      boundary, cached := counted, weighed, cachedOk := countedOk, weighedOk, later }
  have floor : 3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      2 * Models.stake (DirectSafety.effectiveWeight counted) (DirectSafety.activeKeys counted) :=
    enough childRoot _ childHeld tail call upper
  -- The keys of a run from a genesis built from deposits are distinct.
  --
  -- With distinct keys, the stake of the active keys is that of the active indices.
  have unique := call.pubkeysDistinct genesis
  rwa [stake_activeKeys_eq unique] at floor

/-- After the anchor epoch, a store checkpoint is a field of a terminal view of a held state. -/
private theorem Store.Reachable.terminalView_of_after {config : Config}
    {checks : SignatureChecks} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    {g : ForkedBeaconState preset} {high : Nat}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store does not hold the parent of the anchor block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- Each block of the store was imported with the signature checks `checks`.
    (imported : store.BlockStatesFromParents config (· = checks) anchorState anchorBlock)
    -- Each held state is before the first slot of the next fork, so no upgrade is due.
    (early : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄,
      store.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- A run leads from the state `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- A stake floor holds at each held state after epoch 1, up to one epoch past `high`.
    (heldEnough : ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      store.blockStates[root]? = some state →
      (getCurrentEpoch state).toNat ≤ high + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * Models.stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state))
    -- A checkpoint field of a state, and a checkpoint.
    (field : BeaconState preset fork → Checkpoint) (checkpoint : Checkpoint)
    -- The checkpoint is after the epoch of the anchor state.
    (after : getCurrentEpoch anchorState < checkpoint.epoch)
    -- The field reads justification or finality, as the store's realized or unrealized checkpoint.
    (selected : (field = (·.currentJustifiedCheckpoint) ∧
        (checkpoint = store.justifiedCheckpoint ∨
          checkpoint = store.unrealizedJustifiedCheckpoint)) ∨
      (field = (·.finalizedCheckpoint) ∧
        (checkpoint = store.finalizedCheckpoint ∨
          checkpoint = store.unrealizedFinalizedCheckpoint))) :
    -- A run `tail` leads from the anchor state to a state `state`, with a terminal view `view`.
    ∃ (root : Root) (state : BeaconState preset fork)
      (tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩)
      (view : DirectSafety.TerminalView ⟨fork, state⟩),
      -- The store holds `state` at `root`.
      store.blockStates[root]? = some state ∧
      -- The checkpoint is the field of the view.
      checkpoint = field view.state ∧
      -- The view is `state`, or the justification step that fork choice runs on it.
      (view.state = state ∨ processJustificationAndFinalization state = .ok view.state) ∧
      -- If the view runs the step, `state` after epoch 1 and to one past `high` has the floor.
      view.enough high ∧
      -- The run through `tail` adds headers `extra` after those of `pre`.
      ∃ extra : List BeaconBlockHeader,
        (pre.append tail).headers = pre.headers ++ extra ∧
        -- At each slot from the anchor block on, `reached` ends the chain of `root` at or below it.
        ∀ slot : Slot, anchorBlock.slot ≤ slot → ∃ reached : Root,
          store.ancestorRoots root slot reached ∧
          -- It is the anchor block's root when no header of `extra` is at or before that slot.
          (((extra.filter fun header => header.slot.toNat ≤ slot.toNat).getLast? = none ∧
              SszType.hashTreeRoot anchorBlock = .ok reached) ∨
            -- Otherwise it is the root of the last header of `extra` at or before that slot.
            ∃ header, (extra.filter fun header => header.slot.toNat ≤ slot.toNat).getLast? =
                some header ∧ SszType.hashTreeRoot header = .ok reached) := by
  rcases reachable.checkpoint_terminalView anchorSlot unknown imported early pre
      field checkpoint selected with ⟨root, -, rfl⟩ |
    ⟨root, state, tail, view, held, eq, headers⟩
  · exact absurd (UInt64.lt_iff_toNat_lt.mp after) (Nat.lt_irrefl _)
  · cases view with
    | realized => exact ⟨root, state, tail, .realized, held, eq, .inl rfl, trivial, headers⟩
    | pulled pulled ok => exact ⟨root, state, tail, .pulled pulled ok, held, eq, .inr ok,
        (fun horizon later => heldEnough held horizon later), headers⟩

/-- A justified or finalized field of a state or of its justification step is a checkpoint there. -/
private theorem mem_checkpoints_of_view {state view : BeaconState preset fork}
    {checkpoint : Checkpoint}
    -- The view is the state or the result of the justification step.
    (selected : view = state ∨ processJustificationAndFinalization state = .ok view)
    -- The checkpoint is the justified or finalized field of the view.
    (field : checkpoint = view.currentJustifiedCheckpoint ∨
      checkpoint = view.finalizedCheckpoint) :
    -- It belongs to the checkpoints of the state or of that step.
    checkpoint ∈ [state.currentJustifiedCheckpoint, state.previousJustifiedCheckpoint,
        state.finalizedCheckpoint] ∨
      ∃ pulled, processJustificationAndFinalization state = .ok pulled ∧
        checkpoint ∈ [pulled.currentJustifiedCheckpoint, pulled.previousJustifiedCheckpoint,
          pulled.finalizedCheckpoint] := by
  rcases selected with rfl | ok
  · exact .inl (by rcases field with rfl | rfl <;> simp)
  · exact .inr ⟨view, ok, by rcases field with rfl | rfl <;> simp⟩

/-- After the anchor epoch, one finalized checkpoint is on a justified chain, or evidence holds. -/
private theorem Store.Reachable.finalized_ancestor_or_accountable_of_view {config : Config}
    {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store earlier : Store preset fork} {g : ForkedBeaconState preset}
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The first store `earlier` is reachable from the same anchor.
    (reachableEarlier : Store.Reachable config anchorState anchorBlock earlier)
    -- The preset meets the parameters of direct safety.
    (parameters : DirectSafety.Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- A run of steps leads from `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The first store does not hold the parent of the anchor.
    (unknownEarlier : earlier.blocks[anchorBlock.parentRoot]? = none)
    -- Every block of the first store was imported with the signature checks of that run.
    (importedEarlier : earlier.BlockStatesFromParents config (· = checks) anchorState anchorBlock)
    -- Each state that the first store holds is before the epoch of the next fork.
    (earlyEarlier : ∀ next ∈ config.nextConsensusFork fork,
      ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      earlier.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    {j : Checkpoint}
    -- The finalized epoch of the first store is after the epoch of the anchor state.
    (afterF : getCurrentEpoch anchorState < earlier.finalizedCheckpoint.epoch)
    -- The justified checkpoint `j` is at the finalized epoch or later.
    (ordered : earlier.finalizedCheckpoint.epoch ≤ j.epoch)
    {rootB : Root} {stateB : BeaconState preset fork}
    {right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩}
    {vb : DirectSafety.TerminalView ⟨fork, stateB⟩}
    -- The store holds the state `stateB` at `rootB`.
    (heldB : store.blockStates[rootB]? = some stateB)
    -- `j` is the current justified field of the terminal view `vb` of that state.
    (fieldB : j = vb.state.currentJustifiedCheckpoint)
    -- The view is `stateB`, or the justification step that fork choice runs on it.
    (selectedB : vb.state = stateB ∨ processJustificationAndFinalization stateB = .ok vb.state)
    -- If the view runs the step, `stateB` after epoch 1 and to one past `j`'s epoch has the floor.
    (terminalB : vb.enough j.epoch.toNat)
    -- The run through `right` adds headers `extra` after those of `pre`.
    (pathB : ∃ extra : List BeaconBlockHeader,
      (pre.append right).headers = pre.headers ++ extra ∧
      -- At each slot from the anchor block on, `reached` ends the chain of `rootB` at or below it.
      ∀ slot : Slot, anchorBlock.slot ≤ slot → ∃ reached : Root,
        store.ancestorRoots rootB slot reached ∧
        -- It is the anchor block's root when no header of `extra` is at or before that slot.
        (((extra.filter fun header => header.slot.toNat ≤ slot.toNat).getLast? = none ∧
            SszType.hashTreeRoot anchorBlock = .ok reached) ∨
          -- Otherwise it is the root of the last header of `extra` at or before that slot.
          ∃ header, (extra.filter fun header => header.slot.toNat ≤ slot.toNat).getLast? =
              some header ∧ SszType.hashTreeRoot header = .ok reached))
    -- Each run from the anchor to a state of either store has the floor up to one epoch past `j`.
    (enough : ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      (earlier.blockStates[root]? = some state ∨ store.blockStates[root]? = some state) →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
        DirectSafety.EnoughStake (pre.append tail) j.epoch.toNat)
    -- Each state of the first store, after epoch 1 and up to one epoch past `j`, has the floor.
    (heldEnough : ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      earlier.blockStates[root]? = some state →
      (getCurrentEpoch state).toNat ≤ j.epoch.toNat + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * Models.stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state)) :
    -- The block of `j` descends from the finalized block of the first store.
    (store.isAncestor { root := j.root } { root := earlier.finalizedCheckpoint.root } = .ok true ∧
      -- That finalized block is the checkpoint block of `j` at the finalized epoch.
      store.getCheckpointBlock j.root earlier.finalizedCheckpoint.epoch =
        .ok earlier.finalizedCheckpoint.root) ∨
    -- Or a run `left` leads from the anchor state to a state `stateA`, with a terminal view `va`.
    ∃ (stateA : BeaconState preset fork)
      (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
      (va : DirectSafety.TerminalView ⟨fork, stateA⟩),
      -- The first store holds `stateA`.
      (∃ rootA : Root, earlier.blockStates[rootA]? = some stateA) ∧
      -- The finalized checkpoint of the first store is the finalized field of the view.
      va.state.finalizedCheckpoint = earlier.finalizedCheckpoint ∧
      -- The runs `left` and `right` bound the accountable stake, or show hash evidence.
      DirectSafety.AccountableOrHashEvidence pre left right j.epoch.toNat := by
  -- The run from genesis gives the anchor its invariant, and the parameters give the window.
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by have := parameters.slots; omega
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := parameters.roots
    omega
  have afterJ : getCurrentEpoch anchorState < j.epoch :=
    UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp afterF)
      (UInt64.le_iff_toNat_le.mp ordered))
  obtain ⟨extraB, headersB, lastB⟩ := pathB
  obtain ⟨rootA, stateA, left, va, heldA, fieldA, selectedA, terminalA,
    extraA, headersA, lastA⟩ :=
    reachableEarlier.terminalView_of_after anchorSlot unknownEarlier importedEarlier earlyEarlier
      pre heldEnough (·.finalizedCheckpoint) _ afterF (.inr ⟨rfl, .inl rfl⟩)
  -- An anchor state that hashes to zero is hash evidence of the run through it.
  have evidence (zero : SszType.hashTreeRoot anchorState = .ok (Vector.replicate 32 0)) :
      DirectSafety.HashEvidence ((pre.append left).hashObjects ++
        (pre.append right).hashObjects) :=
    DirectSafety.hashEvidence_iff.mpr (.inr ⟨_,
      List.mem_append_left _ (state_mem_hashObjects_append pre left),
      by simp [DirectSafety.HashObject.root, zero, Except.toOption]⟩)
  -- The two runs may take one path to the first slot of the finalized epoch.
  by_cases paths : (pre.append left).checkpointPath earlier.finalizedCheckpoint.epoch =
      (pre.append right).checkpointPath earlier.finalizedCheckpoint.epoch
  · -- Then equal paths put the finalized block of the left chain on the justified chain.
    --
    -- After the anchor epoch, a checkpoint of a held state names an ancestor of its block.
    --
    -- It is the latest block of that chain at or before the first slot of the checkpoint's epoch.
    --
    -- The one exception is an anchor state that hashes to the zero root.
    rcases reachableEarlier.getCheckpointBlock_of_blockState sound anchorSlot positive window heldA
        (mem_checkpoints_of_view selectedA (.inr fieldA)) afterF with ⟨blockA, -⟩ | zero
    · rcases reachable.getCheckpointBlock_of_blockState sound anchorSlot positive window heldB
          (mem_checkpoints_of_view selectedB (.inl fieldB)) afterJ with ⟨blockB, -⟩ | zero
      · obtain ⟨start, startOk, -⟩ := Store.getCheckpointBlock_ok_iff.mp blockA
        have later : anchorBlock.slot ≤ start :=
          UInt64.le_trans anchorSlot (slot_le_of_getCurrentEpoch_lt positive afterF startOk)
        have blockBF := getCheckpointBlock_eq_of_checkpointPath headersA headersB lastA lastB
          startOk later paths blockA
        exact .inl (Store.getCheckpointBlock_of_le ordered blockBF blockB)
      · exact .inr ⟨stateA, left, va, ⟨rootA, heldA⟩, fieldA.symm, .inr (evidence zero)⟩
    · exact .inr ⟨stateA, left, va, ⟨rootA, heldA⟩, fieldA.symm, .inr (evidence zero)⟩
  · -- Otherwise the two fields conflict, and direct accountable safety covers the two views.
    --
    -- It bounds the accountable stake.
    have conflict : DirectSafety.Conflict (pre.append left) (pre.append right)
        va.state.finalizedCheckpoint j := by
      rw [← fieldA]
      simpa only [DirectSafety.Conflict, UInt64.min_def, ite_eq_left ordered] using paths
    exact .inr ⟨stateA, left, va, ⟨rootA, heldA⟩, fieldA.symm,
      DirectSafety.accountable_safety_justified_terminal pre left right va vb parameters genesis j
        (enough (.inl heldA) left) (enough (.inr heldB) right) terminalA terminalB (.inr fieldB)
        (fieldA ▸ ordered) conflict⟩


/-- One store's finalized checkpoint is early, or on the justified chain of another store. -/
private theorem Store.Reachable.finalized_ancestor_or_accountable_between {config : Config}
    {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store earlier : Store preset fork} {g : ForkedBeaconState preset}
    {j : Checkpoint}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The handlers build `earlier` from the same anchor.
    (reachableEarlier : Store.Reachable config anchorState anchorBlock earlier)
    -- The preset meets the parameters of direct safety.
    (parameters : DirectSafety.Parameters preset)
    -- The state `g` is a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- A run leads from the state `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store does not hold the parent of the anchor block.
    (unknownParent : store.blocks[anchorBlock.parentRoot]? = none)
    -- Nor does `earlier`.
    (unknownEarlier : earlier.blocks[anchorBlock.parentRoot]? = none)
    -- Each block of the store was imported with the signature checks `checks`.
    (imported : store.BlockStatesFromParents config (· = checks) anchorState anchorBlock)
    -- So was each block of `earlier`.
    (importedEarlier : earlier.BlockStatesFromParents config (· = checks) anchorState anchorBlock)
    -- Each state held by the store is before the first slot of the next fork.
    (early : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄,
      store.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- So is each state held by `earlier`.
    (earlyEarlier : ∀ next ∈ config.nextConsensusFork fork,
      ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      earlier.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The checkpoint `j` is the justified or unrealized justified checkpoint of the store.
    (selected : j = store.justifiedCheckpoint ∨ j = store.unrealizedJustifiedCheckpoint)
    -- The finalized epoch of `earlier` is at most the epoch of `j`.
    (ordered : earlier.finalizedCheckpoint.epoch ≤ j.epoch)
    -- Every run to a held state of either store has a stake floor to one epoch past `j`.
    (enough : ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      (earlier.blockStates[root]? = some state ∨ store.blockStates[root]? = some state) →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
        DirectSafety.EnoughStake (pre.append tail) j.epoch.toNat)
    -- So does each held state of either store after epoch 1, to one epoch past `j`.
    (heldEnough : ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      (earlier.blockStates[root]? = some state ∨ store.blockStates[root]? = some state) →
      (getCurrentEpoch state).toNat ≤ j.epoch.toNat + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * Models.stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state)) :
    -- Either the finalized epoch of `earlier` is at most the epoch of the anchor state.
    earlier.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState ∨
    -- Or the finalized checkpoint of `earlier` is an ancestor of `j` in the store.
    (store.isAncestor { root := j.root }
        { root := earlier.finalizedCheckpoint.root } = .ok true ∧
      -- It is also the checkpoint block of its epoch from `j`.
      store.getCheckpointBlock j.root
        earlier.finalizedCheckpoint.epoch = .ok earlier.finalizedCheckpoint.root) ∨
    -- Or runs `left` and `right` from the anchor reach states with terminal views `va` and `vb`.
    ∃ (stateA stateB : BeaconState preset fork)
      (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
      (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
      (va : DirectSafety.TerminalView ⟨fork, stateA⟩)
      (vb : DirectSafety.TerminalView ⟨fork, stateB⟩),
      -- `earlier` holds `stateA`.
      (∃ rootA : Root, earlier.blockStates[rootA]? = some stateA) ∧
      -- The store holds `stateB`.
      (∃ rootB : Root, store.blockStates[rootB]? = some stateB) ∧
      -- The view `va` has the finalized checkpoint of `earlier`.
      va.state.finalizedCheckpoint = earlier.finalizedCheckpoint ∧
      -- The view `vb` has `j` as current justified checkpoint.
      vb.state.currentJustifiedCheckpoint = j ∧
      -- The tails bound accountable stake, with drift to one epoch past `j`, or show hash evidence.
      DirectSafety.AccountableOrHashEvidence pre left right
        j.epoch.toNat := by
  by_cases atAnchor : earlier.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState
  · exact .inl atAnchor
  have afterF : getCurrentEpoch anchorState < earlier.finalizedCheckpoint.epoch :=
    UInt64.not_le.mp atAnchor
  have afterJ : getCurrentEpoch anchorState < j.epoch :=
    UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp afterF)
      (UInt64.le_iff_toNat_le.mp ordered))
  -- The justified checkpoint is the field of a view of a held state of the store.
  obtain ⟨rootB, stateB, right, vb, heldB, fieldB, selectedB, terminalB, pathB⟩ :=
    reachable.terminalView_of_after anchorSlot unknownParent imported early pre
      (fun _ _ held => heldEnough (.inr held)) (·.currentJustifiedCheckpoint) _ afterJ
      (.inl ⟨rfl, selected⟩)
  rcases reachable.finalized_ancestor_or_accountable_of_view reachableEarlier parameters genesis
      pre anchorSlot unknownEarlier importedEarlier earlyEarlier afterF ordered
      heldB fieldB selectedB terminalB pathB enough (fun _ _ held => heldEnough (.inl held)) with
    read | ⟨stateA, left, va, heldA, fieldA, bound⟩
  · exact .inr (.inl read)
  · exact .inr (.inr ⟨stateA, stateB, left, right, va, vb, heldA, ⟨rootB, heldB⟩, fieldA,
      fieldB.symm, bound⟩)

/-- A store's finalized checkpoint is early, or on its justified chain, or evidence holds. -/
theorem Store.Reachable.finalized_ancestor_or_accountable {config : Config}
    {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork} {g : ForkedBeaconState preset}
    -- The store is reachable from an anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The preset meets the parameters.
    (parameters : DirectSafety.Parameters preset)
    -- We assume a run from a genesis built from deposits to the anchor state.
    (genesis : Genesis config checks g)
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store does not hold the parent of the anchor.
    (unknownParent : store.blocks[anchorBlock.parentRoot]? = none)
    -- We assume that every block of the store was imported with the signature checks of that run.
    (imported : store.BlockStatesFromParents config (· = checks) anchorState anchorBlock)
    -- We assume no upgrade is due at a held slot, so the store's transitions are steps of a run.
    (early : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄,
      store.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- We assume a stake floor at the epoch calls of every run from the anchor to a held state.
    (enough : ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      store.blockStates[root]? = some state →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
        DirectSafety.EnoughStake (pre.append tail) store.justifiedCheckpoint.epoch.toNat)
    -- Held states after epoch 1 and to one past the justified epoch have the floor the step needs.
    (heldEnough : ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      store.blockStates[root]? = some state →
      (getCurrentEpoch state).toNat ≤ store.justifiedCheckpoint.epoch.toNat + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * Models.stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state)) :
    -- The first alternative puts the finalized epoch at or before the epoch of the anchor state.
    store.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState ∨
    -- The second alternative puts the finalized checkpoint on the justified chain.
    (store.isAncestor { root := store.justifiedCheckpoint.root }
        { root := store.finalizedCheckpoint.root } = .ok true ∧
      -- It is the ancestor of the justified block at the first slot of the finalized epoch.
      store.getCheckpointBlock store.justifiedCheckpoint.root
        store.finalizedCheckpoint.epoch = .ok store.finalizedCheckpoint.root) ∨
    -- The third alternative gives runs from the anchor to two held states, with terminal views.
    ∃ (stateA stateB : BeaconState preset fork)
      (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
      (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
      (va : DirectSafety.TerminalView ⟨fork, stateA⟩)
      (vb : DirectSafety.TerminalView ⟨fork, stateB⟩),
      -- The store holds `stateA`.
      (∃ rootA : Root, store.blockStates[rootA]? = some stateA) ∧
      -- The store holds `stateB`.
      (∃ rootB : Root, store.blockStates[rootB]? = some stateB) ∧
      -- The finalized checkpoint is the field of `stateA`, or of the fork choice step run on it.
      va.state.finalizedCheckpoint = store.finalizedCheckpoint ∧
      -- The justified checkpoint is the field of `stateB`, or of the step run on it.
      vb.state.currentJustifiedCheckpoint = store.justifiedCheckpoint ∧
      -- Unslashed anchor stake is at most 3 accountable stakes plus 2 drifts, or a hash fails.
      DirectSafety.AccountableOrHashEvidence pre left right
        -- The drift counts from the anchor to one epoch past the justified epoch.
        store.justifiedCheckpoint.epoch.toNat := by
  exact reachable.finalized_ancestor_or_accountable_between reachable parameters genesis pre
    anchorSlot unknownParent unknownParent imported imported early early (.inl rfl)
    (Store.Reachable.ordered (DirectSafety.run_justified_separated pre genesis).1 reachable).1.1
    (fun _ _ held => enough (held.elim id id))
    (fun _ _ held => heldEnough (held.elim id id))

/-- In a reachable store, a known block at or below the slot of the anchor block is that block. -/
private theorem Store.Reachable.eq_anchor_of_slot_le {config : Config}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store does not hold the parent of the anchor block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The store knows `block` at `root`.
    {root : Root} {block : BeaconBlock preset fork} (held : store.blocks[root]? = some block)
    -- The block is at or before the slot of the anchor block.
    (below : block.slot ≤ anchorBlock.slot) :
    -- It is the anchor block.
    block = anchorBlock := by
  -- Every other known block has a known parent at a lower slot, and none is below the anchor.
  by_contra different
  obtain ⟨_, -, anchorFound⟩ := reachable.anchor_known
  obtain ⟨state, stateHeld, -, provenance⟩ := reachable.blockStatesFromParents held
  obtain ⟨parent, checks, engine, signed, -, message, parentHeld, transition⟩ :=
    provenance different
  obtain ⟨parentBlock, parentFound⟩ := reachable.known_of_blockState parentHeld
  have parentLower := reachable.parentsBelow anchorSlot unknown _ _ _ held parentFound
  have anchorLower := reachable.orphans_le anchorSlot anchorFound unknown parentFound
  have lo := UInt64.le_iff_toNat_le.mp anchorLower
  have hi := UInt64.le_iff_toNat_le.mp below
  have strict := UInt64.lt_iff_toNat_lt.mp parentLower
  omega

/-- From any known block, the checkpoint block of the anchor epoch is the anchor block. -/
theorem Store.Reachable.getCheckpointBlock_anchor {config : Config}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block is at the first slot of an epoch.
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- The store does not hold the parent of the anchor block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    {root anchorRoot : Root} {block : BeaconBlock preset fork}
    -- The store knows a block at `root`.
    (found : store.blocks[root]? = some block)
    -- The anchor block hashes to `anchorRoot`.
    (hashed : SszType.hashTreeRoot anchorBlock = .ok anchorRoot) :
    -- The checkpoint block of the anchor epoch from `root` is the anchor block.
    store.getCheckpointBlock root (getCurrentEpoch anchorState) = .ok anchorRoot := by
  obtain ⟨knownRoot, knownHash, anchorFound⟩ := reachable.anchor_known
  have sameRoot := Except.ok.inj (knownHash.symm.trans hashed)
  subst knownRoot
  have lower := reachable.parentsBelow (UInt64.le_of_eq anchorSlot) unknown
  obtain ⟨node, walk⟩ := Store.getAncestor_ok_of_orphans_le lower
    (fun _ _ held orphan => reachable.orphans_le (UInt64.le_of_eq anchorSlot)
      held orphan anchorFound) (node := ⟨root, .pending⟩) found
  obtain ⟨reached, held, below⟩ := Store.getAncestor_le walk
  have eq := reachable.eq_anchor_of_slot_le (UInt64.le_of_eq anchorSlot) unknown held below
  have rooted : node.root = anchorRoot := by
    have roots := reachable.root held
    rw [eq, hashed, Except.ok.injEq] at roots
    exact roots.symm
  have floor := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) anchorState.slot
  have value := (computeStartSlotAtEpoch_ok_iff.mp floor).2
  simp only [computeEpochAtSlot, UInt64.toNat_div] at value
  have rounded := UInt64.le_antisymm
    (UInt64.le_iff_toNat_le.mpr (by rw [value, anchorSlot]; exact Nat.div_mul_le_self _ _))
    (le_computeStartSlotAtEpoch_of_isStartSlotAtEpoch boundary
      (UInt64.le_of_eq anchorSlot) floor)
  rw [rounded] at floor
  exact Store.getCheckpointBlock_ok_iff.mpr ⟨anchorBlock.slot, floor, node, walk, rooted⟩

/-- One store's finalized checkpoint is on another's held justified chain, or evidence holds. -/
private theorem Store.Reachable.held_finalized_read_or_accountable {config : Config}
    {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store earlier : Store preset fork} {g : ForkedBeaconState preset}
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The first store `earlier` is reachable from the same anchor.
    (reachableEarlier : Store.Reachable config anchorState anchorBlock earlier)
    -- The preset meets the parameters of direct safety.
    (parameters : DirectSafety.Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- A run of steps leads from `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- That slot is the first slot of an epoch.
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- The state root of the anchor block is not zero.
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    -- The store does not hold the parent of the anchor.
    (unknownParent : store.blocks[anchorBlock.parentRoot]? = none)
    -- The first store does not hold the parent of the anchor.
    (unknownEarlier : earlier.blocks[anchorBlock.parentRoot]? = none)
    -- Every block of the store was imported with the signature checks of that run.
    (imported : store.BlockStatesFromParents config (· = checks) anchorState anchorBlock)
    -- Every block of the first store was imported with the signature checks of that run.
    (importedEarlier : earlier.BlockStatesFromParents config (· = checks) anchorState anchorBlock)
    -- Each state that the store holds is before the epoch of the next fork.
    (early : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄,
      store.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Each state that the first store holds is before the epoch of the next fork.
    (earlyEarlier : ∀ next ∈ config.nextConsensusFork fork,
      ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      earlier.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    {root : Root} {st : BeaconState preset fork}
    -- The store holds the state `st` at `root`.
    (held : store.blockStates[root]? = some st)
    -- The held state's realized justified checkpoint is after the anchor epoch.
    (after : getCurrentEpoch anchorState < st.currentJustifiedCheckpoint.epoch)
    -- That checkpoint is at the finalized epoch or later.
    (ordered : earlier.finalizedCheckpoint.epoch ≤ st.currentJustifiedCheckpoint.epoch)
    -- Each run from the anchor to a state of either store has the floor up to that epoch plus one.
    (enough : ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      (earlier.blockStates[root]? = some state ∨ store.blockStates[root]? = some state) →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
        DirectSafety.EnoughStake (pre.append tail) st.currentJustifiedCheckpoint.epoch.toNat)
    -- Each state of either store, after epoch 1 and up to that epoch plus one, has the floor.
    (heldEnough : ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      (earlier.blockStates[root]? = some state ∨ store.blockStates[root]? = some state) →
      (getCurrentEpoch state).toNat ≤ st.currentJustifiedCheckpoint.epoch.toNat + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * Models.stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state)) :
    -- The justified chain of `st` holds the first store's finalized root at that finalized epoch.
    store.getCheckpointBlock st.currentJustifiedCheckpoint.root
        earlier.finalizedCheckpoint.epoch = .ok earlier.finalizedCheckpoint.root ∨
    -- Or runs `left` and `right` lead from the anchor state to states with terminal views.
    ∃ (stateA stateB : BeaconState preset fork)
      (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
      (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
      (va : DirectSafety.TerminalView ⟨fork, stateA⟩)
      (vb : DirectSafety.TerminalView ⟨fork, stateB⟩),
      -- The first store holds `stateA`.
      (∃ rootA : Root, earlier.blockStates[rootA]? = some stateA) ∧
      -- The store holds `stateB`.
      (∃ rootB : Root, store.blockStates[rootB]? = some stateB) ∧
      -- The finalized checkpoint of the first store is the finalized field of the view `va`.
      va.state.finalizedCheckpoint = earlier.finalizedCheckpoint ∧
      -- The view `vb` has the realized justified checkpoint of `stateB`.
      vb.state.currentJustifiedCheckpoint = stateB.currentJustifiedCheckpoint ∧
      -- That checkpoint is at the finalized epoch of the first store or later.
      earlier.finalizedCheckpoint.epoch ≤ stateB.currentJustifiedCheckpoint.epoch ∧
      -- Its checkpoint block at that finalized epoch is not the first store's finalized block.
      store.getCheckpointBlock stateB.currentJustifiedCheckpoint.root
        earlier.finalizedCheckpoint.epoch ≠ .ok earlier.finalizedCheckpoint.root ∧
      -- The two runs bound the accountable stake, or show hash evidence.
      DirectSafety.AccountableOrHashEvidence pre left right
        stateB.currentJustifiedCheckpoint.epoch.toNat := by
  by_cases readOk : store.getCheckpointBlock st.currentJustifiedCheckpoint.root
      earlier.finalizedCheckpoint.epoch = .ok earlier.finalizedCheckpoint.root
  · exact .inl readOk
  by_cases atAnchor : earlier.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState
  · -- At or before the anchor epoch, the finalized checkpoint is the anchor's.
    --
    -- The justified root is a known block.
    have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
    have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by have := parameters.slots; omega
    have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
      have := parameters.roots
      omega
    have notZero : SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0) := by
      rw [reachable.anchorState_root]
      exact fun eq => nonzero (Except.ok.inj eq)
    obtain ⟨epoch, hashed⟩ := reachableEarlier.finalized_eq_anchor_of_epoch_le atAnchor
    rcases reachable.getCheckpointBlock_of_blockState sound (UInt64.le_of_eq anchorSlot) positive
        window held (.inl (by simp)) after with ⟨-, known⟩ | zero
    · rw [Std.TreeMap.contains_eq_isSome_getElem?] at known
      obtain ⟨block, found⟩ := Option.isSome_iff_exists.mp known
      -- Every known block reads the anchor's checkpoint at the anchor epoch.
      exact .inl (epoch ▸ reachable.getCheckpointBlock_anchor anchorSlot boundary unknownParent
        found hashed)
    · exact absurd zero notZero
  · -- After the anchor epoch, the justified side is the held state itself.
    --
    -- The held state is a realized view on its run from the anchor.
    obtain ⟨tail, path⟩ := reachable.exists_run_of_blockState
      (reachable.linked_of_unknown (UInt64.le_of_eq anchorSlot) unknownParent) imported early pre
      held
    rcases reachable.finalized_ancestor_or_accountable_of_view reachableEarlier parameters genesis
        pre (UInt64.le_of_eq anchorSlot) unknownEarlier importedEarlier earlyEarlier
        (UInt64.not_le.mp atAnchor) ordered (vb := .realized) held rfl (.inl rfl) trivial path
        enough (fun _ _ found => heldEnough (.inl found)) with
      ⟨-, read⟩ | ⟨stateA, left, va, heldA, fieldA, bound⟩
    · exact .inl read
    · exact .inr ⟨stateA, st, left, tail, va, .realized, heldA, ⟨root, held⟩, fieldA, rfl,
        ordered, readOk, bound⟩

/-- An ordered earlier finality is on the justified chain, or the two stores give evidence. -/
theorem Store.Reachable.finalized_prefix_or_accountable {config : Config}
    {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store earlier : Store preset fork} {g : ForkedBeaconState preset}
    {j : Checkpoint}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The handlers build `earlier` from the same anchor.
    (reachableEarlier : Store.Reachable config anchorState anchorBlock earlier)
    -- The preset meets the parameters of direct safety.
    (parameters : DirectSafety.Parameters preset)
    -- The state `g` is a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- A run leads from the state `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block is at the first slot of an epoch.
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- The anchor block has a nonzero state root.
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    -- The store does not hold the parent of the anchor block.
    (unknownParent : store.blocks[anchorBlock.parentRoot]? = none)
    -- Nor does `earlier`.
    (unknownEarlier : earlier.blocks[anchorBlock.parentRoot]? = none)
    -- Each block of the store was imported with the signature checks `checks`.
    (imported : store.BlockStatesFromParents config (· = checks) anchorState anchorBlock)
    -- So was each block of `earlier`.
    (importedEarlier : earlier.BlockStatesFromParents config (· = checks) anchorState anchorBlock)
    -- Each state held by the store is before the first slot of the next fork.
    (early : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄,
      store.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- So is each state held by `earlier`.
    (earlyEarlier : ∀ next ∈ config.nextConsensusFork fork,
      ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      earlier.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The checkpoint `j` is the justified or unrealized justified checkpoint of the store.
    (selected : j = store.justifiedCheckpoint ∨ j = store.unrealizedJustifiedCheckpoint)
    -- The finalized epoch of `earlier` is at most the epoch of `j`.
    (ordered : earlier.finalizedCheckpoint.epoch ≤ j.epoch)
    -- Every run to a held state of either store has a stake floor to one epoch past `j`.
    (enough : ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      (earlier.blockStates[root]? = some state ∨ store.blockStates[root]? = some state) →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
        DirectSafety.EnoughStake (pre.append tail) j.epoch.toNat)
    -- So does each held state of either store after epoch 1, to one epoch past `j`.
    (heldEnough : ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      (earlier.blockStates[root]? = some state ∨ store.blockStates[root]? = some state) →
      (getCurrentEpoch state).toNat ≤ j.epoch.toNat + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * Models.stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state)) :
    -- Either the finalized checkpoint of `earlier` is the checkpoint block of its epoch from `j`.
    store.getCheckpointBlock j.root
      earlier.finalizedCheckpoint.epoch = .ok earlier.finalizedCheckpoint.root ∨
    -- Or runs `left` and `right` from the anchor reach states with terminal views `va` and `vb`.
    ∃ (stateA stateB : BeaconState preset fork)
      (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
      (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
      (va : DirectSafety.TerminalView ⟨fork, stateA⟩)
      (vb : DirectSafety.TerminalView ⟨fork, stateB⟩),
      -- `earlier` holds `stateA`.
      (∃ rootA : Root, earlier.blockStates[rootA]? = some stateA) ∧
      -- The store holds `stateB`.
      (∃ rootB : Root, store.blockStates[rootB]? = some stateB) ∧
      -- The view `va` has the finalized checkpoint of `earlier`.
      va.state.finalizedCheckpoint = earlier.finalizedCheckpoint ∧
      -- The view `vb` has `j` as current justified checkpoint.
      vb.state.currentJustifiedCheckpoint = j ∧
      -- The tails bound accountable stake, with drift to one epoch past `j`, or show hash evidence.
      DirectSafety.AccountableOrHashEvidence pre left right
        j.epoch.toNat := by
  rcases reachable.finalized_ancestor_or_accountable_between reachableEarlier parameters genesis
      pre (UInt64.le_of_eq anchorSlot) unknownParent unknownEarlier imported importedEarlier
      early earlyEarlier selected ordered enough heldEnough with atAnchor | ⟨-, read⟩ | evidence
  · have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
    have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by have := parameters.slots; omega
    have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
      have := parameters.roots
      omega
    obtain ⟨epoch, hashed⟩ := reachableEarlier.finalized_eq_anchor_of_epoch_le atAnchor
    obtain ⟨block, found⟩ := reachable.checkpoint_held sound (UInt64.le_of_eq anchorSlot) positive
      window nonzero (checkpoint := j) (by rcases selected with rfl | rfl <;> simp)
    exact .inl (epoch ▸ reachable.getCheckpointBlock_anchor anchorSlot boundary unknownParent
      found hashed)
  · exact .inl read
  · exact .inr evidence

/-- Earlier finality is on the justified chain, or a common block gives evidence or a collision. -/
theorem Store.Reachable.finalized_prefix_or_accountable_of_common_block
    -- The SSZ laws of blocks and states need these preset lengths to be positive.
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero ((preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)]
    [NeZero preset.PTC_SIZE.toNat] [NeZero (2 * preset.SLOTS_PER_EPOCH.toNat)]
    [NeZero ((preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)]
    [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    {config : Config} {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store earlier : Store preset fork} {g : ForkedBeaconState preset}
    {j : Checkpoint} {common : Root} {base : BeaconBlock preset fork}
    {start : BeaconState preset fork}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The handlers build `earlier` from the same anchor.
    (reachableEarlier : Store.Reachable config anchorState anchorBlock earlier)
    -- The preset meets the parameters of direct safety.
    (parameters : DirectSafety.Parameters preset)
    -- The state `g` is a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- A run leads from the state `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The anchor state is at or after its block.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block has a nonzero state root.
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    -- The store does not hold the parent of the anchor block.
    (unknownParent : store.blocks[anchorBlock.parentRoot]? = none)
    -- Nor does `earlier`.
    (unknownEarlier : earlier.blocks[anchorBlock.parentRoot]? = none)
    -- Each block of the store was imported with the signature checks `checks`.
    (imported : store.BlockStatesFromParents config (· = checks) anchorState anchorBlock)
    -- So was each block of `earlier`.
    (importedEarlier : earlier.BlockStatesFromParents config (· = checks) anchorState anchorBlock)
    -- Each state held by the store is before the first slot of the next fork.
    (early : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄,
      store.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- So is each state held by `earlier`.
    (earlyEarlier : ∀ next ∈ config.nextConsensusFork fork,
      ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      earlier.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The checkpoint `j` is the justified or unrealized justified checkpoint of the store.
    (selected : j = store.justifiedCheckpoint ∨ j = store.unrealizedJustifiedCheckpoint)
    -- The finalized epoch of `earlier` is at most the epoch of `j`.
    (ordered : earlier.finalizedCheckpoint.epoch ≤ j.epoch)
    -- The common block is at a slot after the anchor block.
    (later : anchorBlock.slot < base.slot)
    -- `earlier` holds the common block `base` at the root `common`.
    (foundA : earlier.blocks[common]? = some base)
    -- `earlier` holds the common state `start` at that root.
    (initialA : earlier.blockStates[common]? = some start)
    -- The finalized block of `earlier` descends from the common block.
    (fromA : earlier.isAncestor { root := earlier.finalizedCheckpoint.root }
      { root := common } = .ok true)
    -- The block of `j` descends from it too.
    (fromB : store.isAncestor { root := j.root } { root := common } = .ok true)
    -- Every run to a held state of either store has a stake floor to one epoch past `j`.
    (enough : ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      (earlier.blockStates[root]? = some state ∨ store.blockStates[root]? = some state) →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
        DirectSafety.EnoughStake (pre.append tail) j.epoch.toNat)
    -- So does each held state of either store after epoch 1, to one epoch past `j`.
    (heldEnough : ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      (earlier.blockStates[root]? = some state ∨ store.blockStates[root]? = some state) →
      (getCurrentEpoch state).toNat ≤ j.epoch.toNat + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * Models.stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state)) :
    -- Either the finalized checkpoint of `earlier` is the checkpoint block of its epoch from `j`.
    store.getCheckpointBlock j.root
      earlier.finalizedCheckpoint.epoch = .ok earlier.finalizedCheckpoint.root ∨
    -- Or the shared run continues from the anchor to the common state.
    (∃ (toCommon : Run config checks ⟨fork, anchorState⟩ ⟨fork, start⟩)
      -- Two tails then lead to the states that supplied the checkpoints.
      (stateA stateB : BeaconState preset fork)
      (left : Run config checks ⟨fork, start⟩ ⟨fork, stateA⟩)
      (right : Run config checks ⟨fork, start⟩ ⟨fork, stateB⟩)
      (va : DirectSafety.TerminalView ⟨fork, stateA⟩)
      (vb : DirectSafety.TerminalView ⟨fork, stateB⟩),
      -- The last step of the shared run applies the common block itself.
      (∃ (before : BeaconState preset fork)
        (prefixRun : Run config checks ⟨fork, anchorState⟩ ⟨fork, before⟩)
        (engine : ExecutionEngine preset fork) (signed : SignedBeaconBlock preset fork)
        (due : upgradeDue config ⟨fork, before⟩ = false)
        (ok : applySignedBlock config checks engine before signed true = .ok start),
        signed.message = base ∧ toCommon = prefixRun.snoc (.block engine signed due ok)) ∧
      -- `earlier` holds `stateA` at a block that descends from the common block.
      (∃ r, earlier.blockStates[r]? = some stateA ∧
        earlier.isAncestor { root := r } { root := common } = .ok true) ∧
      -- The store holds `stateB` at such a block.
      (∃ r, store.blockStates[r]? = some stateB ∧
        store.isAncestor { root := r } { root := common } = .ok true) ∧
      -- The view `va` has the finalized checkpoint of `earlier`.
      va.state.finalizedCheckpoint = earlier.finalizedCheckpoint ∧
      -- The view `vb` has `j` as current justified checkpoint.
      vb.state.currentJustifiedCheckpoint = j ∧
      -- Stake and drift start at the common state, with votes and hashes from the full runs.
      DirectSafety.AccountableOrHashEvidence (pre.append toCommon) left right j.epoch.toNat) ∨
    -- Or the two stores give a SHA-256 collision at the common root.
    Store.TreeCollisionAt earlier store common := by
  -- The justified walk reads the common block, so the store holds a state at its root.
  obtain ⟨_, knownCommon⟩ : ∃ block, store.blocks[common]? = some block := by
    cases known : store.blocks[common]? with
    | some block => exact ⟨block, rfl⟩
    | none => simp [Store.isAncestor, Store.block, known, bind, Except.bind] at fromB
  obtain ⟨_, initialB, -⟩ := imported knownCommon
  -- Both stores hold one block and one state at the common root, or SHA-256 collides there.
  rcases reachableEarlier.blockStates_eq_or_collision reachable initialA initialB with
    ⟨sameBlock, rfl⟩ | collision
  swap
  · exact .inr (.inr collision)
  have foundB : store.blocks[common]? = some base := sameBlock ▸ foundA
  -- A block after the anchor cannot be an ancestor of the anchor itself.
  obtain ⟨finalBlock, finalHeld, baseLe⟩ := Store.slot_le_of_isAncestor foundA fromA
  have afterF : getCurrentEpoch anchorState < earlier.finalizedCheckpoint.epoch := by
    apply UInt64.not_le.mp
    intro low
    obtain ⟨_, hashed, anchorHeld⟩ := reachableEarlier.anchor_known
    have same := Except.ok.inj (hashed.symm.trans
      (reachableEarlier.finalized_eq_anchor_of_epoch_le low).2)
    rw [same, finalHeld, Option.some.injEq] at anchorHeld
    exact UInt64.not_le.mpr later (anchorHeld ▸ baseLe)
  have afterJ := UInt64.lt_of_lt_of_le afterF ordered
  -- Retain the views and their stake floors, including a pull-up on either side.
  obtain ⟨rootA, stateA, _, va, heldA, fieldA, selectedA, terminalA, -⟩ :=
    reachableEarlier.terminalView_of_after anchorSlot unknownEarlier importedEarlier earlyEarlier
      pre (fun _ _ held => heldEnough (.inl held)) (·.finalizedCheckpoint) _ afterF
      (.inr ⟨rfl, .inl rfl⟩)
  obtain ⟨rootB, stateB, _, vb, heldB, fieldB, selectedB, terminalB, -⟩ :=
    reachable.terminalView_of_after anchorSlot unknownParent imported early pre
      (fun _ _ held => heldEnough (.inr held)) (·.currentJustifiedCheckpoint) j afterJ
      (.inl ⟨rfl, selected⟩)
  -- Each checkpoint lies on the chain of the block that supplied its view.
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by have := parameters.slots; omega
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := parameters.roots
    omega
  have notZero : SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0) := by
    rw [reachable.anchorState_root]
    exact fun eq => nonzero (Except.ok.inj eq)
  obtain ⟨readA, -⟩ := (reachableEarlier.getCheckpointBlock_of_blockState sound anchorSlot
    positive window heldA (mem_checkpoints_of_view selectedA (.inr fieldA)) afterF).resolve_right
      notZero
  obtain ⟨readB, -⟩ := (reachable.getCheckpointBlock_of_blockState sound anchorSlot positive
    window heldB (mem_checkpoints_of_view selectedB (.inl fieldB)) afterJ).resolve_right notZero
  -- Follow each chain through its checkpoint to the common block.
  obtain ⟨slot, block, slotOk, knownA, le, upA⟩ := Store.isAncestor_of_getCheckpointBlock readA
  obtain ⟨_, _, _, knownB, _, upB⟩ := Store.isAncestor_of_getCheckpointBlock readB
  have walkA := Store.isAncestor_trans knownA foundA upA fromA
  have walkB := Store.isAncestor_trans knownB foundB upB fromB
  -- Recover the actual import of the common block in the first store.
  obtain ⟨kept, keptAt, _, origin⟩ := importedEarlier foundA
  rw [initialA, Option.some.injEq] at keptAt
  subst kept
  have different : base ≠ anchorBlock := by
    rintro rfl
    exact UInt64.lt_irrefl _ later
  obtain ⟨parent, c, engine, signed, ok, message, parentHeld, transition⟩ := origin different
  subst c
  -- Keep all votes through that import, including votes in the common block.
  obtain ⟨toParent⟩ := reachableEarlier.nonempty_run_of_blockState importedEarlier earlyEarlier
    parentHeld
  obtain ⟨before, slots, due, applied, -⟩ := run_of_stateTransition transition
    fun next scheduled => (stateTransition_slot transition).2 ▸ earlyEarlier next scheduled initialA
  let toCommon := (toParent.append slots).snoc (.block engine signed due applied)
  let shared := pre.append toCommon
  obtain ⟨left, _, headersA, lastA⟩ := reachableEarlier.hasChainRun_of_isAncestor anchorSlot
    unknownEarlier importedEarlier earlyEarlier shared foundA initialA heldA walkA
  obtain ⟨right, _, headersB, lastB⟩ := reachable.hasChainRun_of_isAncestor anchorSlot
    unknownParent imported early shared foundB initialB heldB walkB
  by_cases paths : (shared.append left).checkpointPath earlier.finalizedCheckpoint.epoch =
      (shared.append right).checkpointPath earlier.finalizedCheckpoint.epoch
  · -- If both tails skip the boundary, the last header can be that of the common block.
    rw [finalHeld, Option.some.injEq] at knownA
    have within : base.slot ≤ slot := UInt64.le_trans baseLe (knownA ▸ le)
    have read := getCheckpointBlock_eq_of_checkpointPath headersA headersB lastA lastB
      slotOk within paths readA
    exact .inl (Store.getCheckpointBlock_of_le ordered read readB).2
  · -- The full runs disagree by the finalized boundary.
    have conflict : DirectSafety.Conflict (shared.append left) (shared.append right)
        va.state.finalizedCheckpoint j := by
      rw [← fieldA]
      simpa only [DirectSafety.Conflict, UInt64.min_def, ite_eq_left ordered] using paths
    refine .inr (.inl ⟨toCommon, stateA, stateB, left, right, va, vb,
      ⟨before, toParent.append slots, engine, signed, due, applied, message, rfl⟩,
      ⟨rootA, heldA, walkA⟩, ⟨rootB, heldB, walkB⟩, fieldA.symm, fieldB.symm, ?_⟩)
    -- Reassociate the runs so the original floors still cover every call from genesis.
    exact DirectSafety.accountable_safety_justified_terminal shared left right va vb parameters
      genesis j (by unfold shared; rw [← Run.append_assoc]; exact enough (.inl heldA) _)
      (by unfold shared; rw [← Run.append_assoc]; exact enough (.inr heldB) _)
      terminalA terminalB (.inr fieldB) (fieldA ▸ ordered) conflict

/-- Two stores' justified checkpoints of one epoch are equal, or the two stores give evidence. -/
theorem Store.Reachable.justified_eq_or_accountable {config : Config}
    {checks : SignatureChecks}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store other : Store preset fork} {g : ForkedBeaconState preset}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The handlers build `other` from the same anchor.
    (reachableOther : Store.Reachable config anchorState anchorBlock other)
    -- The preset meets the parameters of direct safety.
    (parameters : DirectSafety.Parameters preset)
    -- The state `g` is a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- A run leads from the state `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block has a nonzero state root.
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    -- The store does not hold the parent of the anchor block.
    (unknownParent : store.blocks[anchorBlock.parentRoot]? = none)
    -- Nor does `other`.
    (unknownOther : other.blocks[anchorBlock.parentRoot]? = none)
    -- Each block of the store was imported with the signature checks `checks`.
    (imported : store.BlockStatesFromParents config (· = checks) anchorState anchorBlock)
    -- So was each block of `other`.
    (importedOther : other.BlockStatesFromParents config (· = checks) anchorState anchorBlock)
    -- Each state held by the store is before the first slot of the next fork.
    (early : ∀ next ∈ config.nextConsensusFork fork, ∀ ⦃root : Root⦄
      ⦃state : BeaconState preset fork⦄,
      store.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- So is each state held by `other`.
    (earlyOther : ∀ next ∈ config.nextConsensusFork fork,
      ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      other.blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    {first second : Checkpoint}
    -- The checkpoint `first` is the justified or unrealized justified checkpoint of the store.
    (selectedFirst : first = store.justifiedCheckpoint ∨
      first = store.unrealizedJustifiedCheckpoint)
    -- The checkpoint `second` is the justified or unrealized justified one of `other`.
    (selectedSecond : second = other.justifiedCheckpoint ∨
      second = other.unrealizedJustifiedCheckpoint)
    -- The two checkpoints have the same epoch.
    (epoch : first.epoch = second.epoch)
    -- Every run to a held state of either store has a stake floor to one epoch past `first`.
    (enough : ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      (store.blockStates[root]? = some state ∨ other.blockStates[root]? = some state) →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
        DirectSafety.EnoughStake (pre.append tail) first.epoch.toNat)
    -- So does each held state of either store after epoch 1, to one epoch past `first`.
    (heldEnough : ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      (store.blockStates[root]? = some state ∨ other.blockStates[root]? = some state) →
      (getCurrentEpoch state).toNat ≤ first.epoch.toNat + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * Models.stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state)) :
    -- Either the two checkpoints are equal.
    first = second ∨
    -- Or runs `left` and `right` from the anchor reach states with terminal views `va` and `vb`.
    ∃ (stateA stateB : BeaconState preset fork)
      (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
      (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
      (va : DirectSafety.TerminalView ⟨fork, stateA⟩)
      (vb : DirectSafety.TerminalView ⟨fork, stateB⟩),
      -- The store holds `stateA`.
      (∃ rootA : Root, store.blockStates[rootA]? = some stateA) ∧
      -- `other` holds `stateB`.
      (∃ rootB : Root, other.blockStates[rootB]? = some stateB) ∧
      -- The view `va` has `first` as current justified checkpoint.
      va.state.currentJustifiedCheckpoint = first ∧
      -- The view `vb` has `second` as current justified checkpoint.
      vb.state.currentJustifiedCheckpoint = second ∧
      -- The tails bound accountable stake, with drift to one past `first`, or show hash evidence.
      DirectSafety.AccountableOrHashEvidence pre left right first.epoch.toNat := by
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by have := parameters.slots; omega
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := parameters.roots
    omega
  have notZero : SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0) := by
    rw [reachable.anchorState_root]
    exact fun eq => nonzero (Except.ok.inj eq)
  -- Each checkpoint is the anchor checkpoint at the anchor epoch, or after that epoch.
  have known {selected : Store preset fork}
      (selectedReachable : Store.Reachable config anchorState anchorBlock selected)
      {checkpoint : Checkpoint}
      (member : checkpoint = selected.justifiedCheckpoint ∨
        checkpoint = selected.unrealizedJustifiedCheckpoint) :
      (checkpoint.epoch = getCurrentEpoch anchorState ∧
          SszType.hashTreeRoot anchorBlock = .ok checkpoint.root) ∨
        getCurrentEpoch anchorState < checkpoint.epoch := by
    rcases selectedReachable.checkpoints_known sound (UInt64.le_of_eq anchorSlot) positive window
        (checkpoint := checkpoint) (by rcases member with rfl | rfl <;> simp) with
      ⟨same, hashed, -⟩ | ⟨later, -⟩ | zero
    · exact .inl ⟨same, hashed⟩
    · exact .inr later
    · exact absurd zero notZero
  rcases known reachable selectedFirst with ⟨sameA, hashedA⟩ | afterA <;>
    rcases known reachableOther selectedSecond with ⟨sameB, hashedB⟩ | afterB
  · exact .inl (by
      cases first
      cases second
      simp only at sameA sameB hashedA hashedB
      rw [hashedA, Except.ok.injEq] at hashedB
      rw [sameA, sameB, hashedB])
  · rw [← epoch, sameA] at afterB
    exact absurd afterB (UInt64.lt_irrefl _)
  · rw [epoch, sameB] at afterA
    exact absurd afterA (UInt64.lt_irrefl _)
  -- After the anchor epoch, each checkpoint is a field of a view, and the views agree or conflict.
  obtain ⟨rootA, stateA, left, va, heldA, fieldA, -, terminalA, -⟩ :=
    reachable.terminalView_of_after (UInt64.le_of_eq anchorSlot) unknownParent imported early
      pre (fun _ _ held => heldEnough (.inl held)) (·.currentJustifiedCheckpoint) first afterA
      (.inl ⟨rfl, selectedFirst⟩)
  obtain ⟨rootB, stateB, right, vb, heldB, fieldB, -, terminalB, -⟩ :=
    reachableOther.terminalView_of_after (UInt64.le_of_eq anchorSlot) unknownOther
      importedOther earlyOther pre (fun _ _ held => heldEnough (.inr held))
      (·.currentJustifiedCheckpoint) second afterB (.inl ⟨rfl, selectedSecond⟩)
  -- The anchor state ends before the first slot of the common epoch.
  have starts : anchorState.slot.toNat ≤ first.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat := by
    have epochLt := UInt64.lt_iff_toNat_lt.mp afterA
    rw [getCurrentEpoch_toNat] at epochLt
    exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul positive).mp epochLt)
  rcases DirectSafety.accountable_justified_unique_terminal pre left right va vb parameters
      genesis first second (enough (.inl heldA) left) (enough (.inr heldB) right) terminalA
      terminalB (.inr fieldA) (.inr fieldB) epoch starts with
    same | bound
  · exact .inl same
  · exact .inr ⟨stateA, stateB, left, right, va, vb, ⟨rootA, heldA⟩, ⟨rootB, heldB⟩,
      fieldA.symm, fieldB.symm, bound⟩

/-- A viable leaf of a reachable store descends from the finalized block, genesis epoch included. -/
theorem Store.Reachable.isViableLeaf_finalized {config : Config}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is not after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor block names no known block.
    (unknownParent : store.blocks[anchorBlock.parentRoot]? = none)
    {node : ForkChoiceNode}
    -- The node `node` is a viable leaf of the store.
    (viable : store.isViableLeaf config node = .ok true) :
    -- Its checkpoint block at the finalized epoch is the finalized block.
    store.getCheckpointBlock node.root store.finalizedCheckpoint.epoch =
      .ok store.finalizedCheckpoint.root := by
  obtain ⟨checkpointBlock, checkpointOk, genesis | same⟩ :=
    Store.isViableLeaf_checkpointBlock viable
  · -- The viability check passes at a genesis finalized epoch whatever the root.
    --
    -- Then the finalized checkpoint is the anchor one.
    --
    -- The chain of the leaf ends at the anchor.
    obtain ⟨-, hashed⟩ := reachable.finalized_eq_anchor_of_epoch_le
      (UInt64.le_iff_toNat_le.mpr (by simp [genesis, GENESIS_EPOCH]))
    obtain ⟨start, startOk, reachedNode, walk, rfl⟩ :=
      Store.getCheckpointBlock_ok_iff.mp checkpointOk
    -- The walk ends at slot 0, which only the anchor block can hold.
    obtain ⟨reached, held, below⟩ := Store.getAncestor_le walk
    have zero := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
    rw [genesis] at zero
    have atAnchor : reached.slot ≤ anchorBlock.slot := by
      have := UInt64.le_iff_toNat_le.mp below
      exact UInt64.le_iff_toNat_le.mpr (by simp [GENESIS_EPOCH] at zero; omega)
    have roots := reachable.root held
    rw [reachable.eq_anchor_of_slot_le anchorSlot unknownParent held atAnchor, hashed] at roots
    rw [checkpointOk, Except.ok.inj roots]
  · rw [checkpointOk, same]

namespace Models.Network

/-- The stake floors of the held states of two honest stores, read at an epoch up to the horizon. -/
private theorem Execution.held_floors {ν κ : Type*} [DecidableEq ν]
    {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    {anchorState : BeaconState preset fork} {g : ForkedBeaconState preset} {time : ℕ}
    {horizon high : Epoch} {pre : Run config checks g ⟨fork, anchorState⟩}
    -- Up to `time`, runs to states honest stores hold have a stake floor to one past the horizon.
    (enough : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some state →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
      DirectSafety.EnoughStake (pre.append tail) horizon.toNat)
    -- So does each such held state after epoch 1, up to one epoch past the horizon.
    (heldEnough : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some state →
      (getCurrentEpoch state).toNat ≤ horizon.toNat + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * Models.stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state))
    -- The holder `a` is honest.
    {a b : ν} (honestA : a ∈ J)
    -- The holder `b` is honest.
    (honestB : b ∈ J) {i j : ℕ}
    -- The time after `i` events is at most `time`.
    (timeA : (e.world i).time ≤ time)
    -- The time after `j` events is at most `time`.
    (timeB : (e.world j).time ≤ time)
    -- The epoch `high` is at most the horizon.
    (le : high ≤ horizon) :
    -- Runs to states of `a` after `i` or of `b` after `j` events have a floor to one past `high`.
    (∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      (((e.world i).state a).blockStates[root]? = some state ∨
        ((e.world j).state b).blockStates[root]? = some state) →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
        DirectSafety.EnoughStake (pre.append tail) high.toNat) ∧
    -- So does each such held state after epoch 1, up to one epoch past `high`.
    (∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
      (((e.world i).state a).blockStates[root]? = some state ∨
        ((e.world j).state b).blockStates[root]? = some state) →
      (getCurrentEpoch state).toNat ≤ high.toNat + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * Models.stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state)) := by
  have below := UInt64.le_iff_toNat_le.mp le
  -- At an earlier epoch they are the same floors over fewer epoch calls.
  constructor
  · intro root state held tail call before
    have upper : (getCurrentEpoch call.cached).toNat ≤ horizon.toNat + 1 := by omega
    rcases held with held | held
    · exact enough a honestA i timeA root state held tail call upper
    · exact enough b honestB j timeB root state held tail call upper
  · intro root state held before after
    have upper : (getCurrentEpoch state).toNat ≤ horizon.toNat + 1 := by omega
    rcases held with held | held
    · exact heldEnough a honestA i timeA root state held upper after
    · exact heldEnough b honestB j timeB root state held upper after

/-- One honest node's finalized checkpoint is on another's justified chain, or there is evidence. -/
theorem Execution.finalized_read_or_accountable {ν κ : Type*} [DecidableEq ν]
    {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {anchor : Store preset fork} {g : ForkedBeaconState preset} {time : ℕ} {horizon : Epoch}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest node starts from the anchor's store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The preset meets the parameters of direct safety.
    (parameters : DirectSafety.Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- A run of steps leads from `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- That slot is the first slot of an epoch.
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- The state root of the anchor block is not zero.
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    -- Up to `time`, no honest store holds the parent of the anchor.
    (unknown : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ((e.world k).state w).blocks[anchorBlock.parentRoot]? = none)
    -- Up to `time`, each state that an honest store holds is before the epoch of the next fork.
    (early : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ next ∈ config.nextConsensusFork fork, ∀ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Up to `time`, runs to states honest stores hold have a stake floor to one past the horizon.
    (enough : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some state →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
      DirectSafety.EnoughStake (pre.append tail) horizon.toNat)
    -- So does each such held state after epoch 1, up to one epoch past the horizon.
    (heldEnough : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some state →
      (getCurrentEpoch state).toNat ≤ horizon.toNat + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * Models.stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state))
    -- The node `a` is honest.
    {a b : ν} (honestA : a ∈ J)
    -- The node `b` is honest.
    (honestB : b ∈ J) {i j : ℕ}
    -- The time after `i` events is at most `time`.
    (timeA : (e.world i).time ≤ time)
    -- The time after `j` events is at most `time`.
    (timeB : (e.world j).time ≤ time)
    {second : Checkpoint}
    -- The second checkpoint is the justified or unrealized justified one of the second node.
    (selected : second = ((e.world j).state b).justifiedCheckpoint ∨
      second = ((e.world j).state b).unrealizedJustifiedCheckpoint)
    -- Its epoch is at most the horizon.
    (inHorizon : second.epoch ≤ horizon)
    -- Its epoch is at or after the first node's finalized epoch.
    (ordered : ((e.world i).state a).finalizedCheckpoint.epoch ≤ second.epoch) :
    -- The second root reads the first node's finalized root at the finalized epoch.
    ((e.world j).state b).getCheckpointBlock second.root
        ((e.world i).state a).finalizedCheckpoint.epoch =
      .ok ((e.world i).state a).finalizedCheckpoint.root ∨
    -- Or the second checkpoint is at or after the first node's finalized epoch.
    ((e.world i).state a).finalizedCheckpoint.epoch ≤ second.epoch ∧
      -- The second root does not read the first finalized root at that epoch.
      ((e.world j).state b).getCheckpointBlock second.root
        ((e.world i).state a).finalizedCheckpoint.epoch ≠
          .ok ((e.world i).state a).finalizedCheckpoint.root ∧
      -- Runs lead from the anchor to states `stateA` and `stateB`, with terminal views.
      ∃ (stateA stateB : BeaconState preset fork)
        (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
        (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
        (va : DirectSafety.TerminalView ⟨fork, stateA⟩)
        (vb : DirectSafety.TerminalView ⟨fork, stateB⟩),
        -- The first node's store holds `stateA`.
        (∃ rootA : Root, ((e.world i).state a).blockStates[rootA]? = some stateA) ∧
        -- The second node's store holds `stateB`.
        (∃ rootB : Root, ((e.world j).state b).blockStates[rootB]? = some stateB) ∧
        -- A view of the first store holds the finalized checkpoint.
        va.state.finalizedCheckpoint = ((e.world i).state a).finalizedCheckpoint ∧
        -- A view of the second store holds the second checkpoint.
        vb.state.currentJustifiedCheckpoint = second ∧
        -- The runs bound the accountable stake, or show hash evidence.
        DirectSafety.AccountableOrHashEvidence pre left right
          -- The drift counts from the anchor, up to one epoch past the epoch of `second`.
          second.epoch.toNat := by
  by_cases readOk : ((e.world j).state b).getCheckpointBlock second.root
      ((e.world i).state a).finalizedCheckpoint.epoch =
        .ok ((e.world i).state a).finalizedCheckpoint.root
  · exact .inl readOk
  have forward (n : ℕ) (w : ν) (honest : w ∈ J) := e.forwardReachableWith
    (fun u hu => (start u hu) ▸ Store.ForwardReachableWith.anchor anchored) n w honest
  obtain ⟨calls, terminal⟩ := e.held_floors enough heldEnough honestA honestB timeA timeB
    inHorizon
  rcases (forward j b honestB).reachable.finalized_prefix_or_accountable
      (forward i a honestA).reachable parameters genesis pre anchorSlot boundary nonzero
      (unknown b honestB j timeB) (unknown a honestA i timeA)
      (forward j b honestB).blockStatesFromParents (forward i a honestA).blockStatesFromParents
      (early b honestB j timeB) (early a honestA i timeA) selected ordered calls terminal with
    read | ⟨stateA, stateB, left, right, va, vb, heldA, heldB, fieldA, fieldB, evidence⟩
  · exact absurd read readOk
  · exact .inr ⟨ordered, readOk, stateA, stateB, left, right, va, vb, heldA, heldB, fieldA, fieldB,
      evidence⟩

/-- The earlier finalized checkpoint is on the later honest justified chain, or evidence holds. -/
theorem Execution.finalized_prefix_or_accountable {ν κ : Type*} [DecidableEq ν]
    {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {anchor : Store preset fork} {g : ForkedBeaconState preset} {time : ℕ} {horizon : Epoch}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest node starts from the anchor's store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The preset meets the parameters of direct safety.
    (parameters : DirectSafety.Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- A run of steps leads from `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- That slot is the first slot of an epoch.
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- The state root of the anchor block is not zero.
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    -- Up to `time`, no honest store holds the parent of the anchor.
    (unknown : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ((e.world k).state w).blocks[anchorBlock.parentRoot]? = none)
    -- Up to `time`, the justified epoch of each honest store is at most the horizon.
    (bounded : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ((e.world k).state w).justifiedCheckpoint.epoch ≤ horizon)
    -- Up to `time`, each state that an honest store holds is before the epoch of the next fork.
    (early : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ next ∈ config.nextConsensusFork fork, ∀ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Up to `time`, runs to states honest stores hold have a stake floor to one past the horizon.
    (enough : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some state →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
      DirectSafety.EnoughStake (pre.append tail) horizon.toNat)
    -- So does each such held state after epoch 1, up to one epoch past the horizon.
    (heldEnough : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some state →
      (getCurrentEpoch state).toNat ≤ horizon.toNat + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * Models.stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state)) :
    -- Take an honest node `w` and events `i` at most `k`, with the time after `k` at most `time`.
    (∀ w ∈ J, ∀ i k, i ≤ k → (e.world k).time ≤ time →
      -- The justified root after `k` reads the finalized root after `i`, at its epoch.
      ((e.world k).state w).getCheckpointBlock ((e.world k).state w).justifiedCheckpoint.root
        ((e.world i).state w).finalizedCheckpoint.epoch =
          .ok ((e.world i).state w).finalizedCheckpoint.root) ∨
    -- Otherwise an honest node `w` and such events `i` and `k` give evidence from held states.
    ∃ w ∈ J, ∃ i k, i ≤ k ∧ (e.world k).time ≤ time ∧
      -- The finalized epoch after `i` is at most the justified epoch after `k`.
      ((e.world i).state w).finalizedCheckpoint.epoch ≤
        ((e.world k).state w).justifiedCheckpoint.epoch ∧
      -- At those events the later justified root does not read the earlier finalized root.
      ((e.world k).state w).getCheckpointBlock ((e.world k).state w).justifiedCheckpoint.root
        ((e.world i).state w).finalizedCheckpoint.epoch ≠
          .ok ((e.world i).state w).finalizedCheckpoint.root ∧
      -- Runs lead from the anchor to states `stateA` and `stateB`, with terminal views.
      ∃ (stateA stateB : BeaconState preset fork)
        (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
        (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
        (va : DirectSafety.TerminalView ⟨fork, stateA⟩)
        (vb : DirectSafety.TerminalView ⟨fork, stateB⟩),
        -- The store after `i` holds `stateA`.
        (∃ rootA : Root, ((e.world i).state w).blockStates[rootA]? = some stateA) ∧
        -- The store after `k` holds `stateB`.
        (∃ rootB : Root, ((e.world k).state w).blockStates[rootB]? = some stateB) ∧
        -- The finalized checkpoint after `i` is the finalized field of the view `va`.
        va.state.finalizedCheckpoint = ((e.world i).state w).finalizedCheckpoint ∧
        -- The justified checkpoint after `k` is the current justified field of the view `vb`.
        vb.state.currentJustifiedCheckpoint = ((e.world k).state w).justifiedCheckpoint ∧
        -- Unslashed anchor stake is at most 3 accountable stakes plus 2 drifts, or a hash fails.
        DirectSafety.AccountableOrHashEvidence pre left right
          -- The drift counts from the anchor, so with enough churn no key need be accountable.
          ((e.world k).state w).justifiedCheckpoint.epoch.toNat := by
  classical
  by_cases family : ∀ w ∈ J, ∀ i k, i ≤ k → (e.world k).time ≤ time →
      ((e.world k).state w).getCheckpointBlock ((e.world k).state w).justifiedCheckpoint.root
        ((e.world i).state w).finalizedCheckpoint.epoch =
          .ok ((e.world i).state w).finalizedCheckpoint.root
  · exact .inl family
  push Not at family
  obtain ⟨w, honest, i, k, later, inTime, failed⟩ := family
  have earlyTime := (e.monotone_time later).trans inTime
  have forward := e.forwardReachableWith
    (fun u hu => (start u hu) ▸ Store.ForwardReachableWith.anchor anchored) k w honest
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  have ordered := UInt64.le_trans (e.checkpointsAdvance_of_le w later).2.epoch_le
    (forward.reachable.finalized_le_justified sound)
  rcases e.finalized_read_or_accountable anchored start parameters genesis pre anchorSlot boundary
      nonzero unknown early enough heldEnough honest honest earlyTime inTime (.inl rfl)
      (bounded w honest k inTime) ordered with
    read | ⟨-, -, evidence⟩
  · exact absurd read failed
  · exact .inr ⟨w, honest, i, k, later, inTime, ordered, failed, evidence⟩

/-- Justified checkpoints of one epoch agree at honest nodes, or two held states give evidence. -/
theorem Execution.justified_eq_or_accountable {ν κ : Type*} [DecidableEq ν]
    {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {anchor : Store preset fork} {g : ForkedBeaconState preset} {time : ℕ} {horizon : Epoch}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest node starts from the anchor's store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The preset meets the parameters of direct safety.
    (parameters : DirectSafety.Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- A run of steps leads from `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The state root of the anchor block is not zero.
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    -- Up to `time`, no honest store holds the parent of the anchor.
    (unknown : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ((e.world k).state w).blocks[anchorBlock.parentRoot]? = none)
    -- Up to `time`, each state that an honest store holds is before the epoch of the next fork.
    (early : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ next ∈ config.nextConsensusFork fork, ∀ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Up to `time`, runs to states honest stores hold have a stake floor to one past the horizon.
    (enough : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some state →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
      DirectSafety.EnoughStake (pre.append tail) horizon.toNat)
    -- So does each such held state after epoch 1, up to one epoch past the horizon.
    (heldEnough : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some state →
      (getCurrentEpoch state).toNat ≤ horizon.toNat + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * Models.stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state))
    -- The node `a` is honest.
    {a b : ν} (honestA : a ∈ J)
    -- The node `b` is honest.
    (honestB : b ∈ J) {i j : ℕ}
    -- The time after `i` events is at most `time`.
    (timeA : (e.world i).time ≤ time)
    -- The time after `j` events is at most `time`.
    (timeB : (e.world j).time ≤ time)
    {first second : Checkpoint}
    -- The checkpoint `first` is the justified or unrealized justified one of the store of `a`.
    (selectedFirst : first = ((e.world i).state a).justifiedCheckpoint ∨
      first = ((e.world i).state a).unrealizedJustifiedCheckpoint)
    -- The checkpoint `second` is the justified or unrealized justified one of the store of `b`.
    (selectedSecond : second = ((e.world j).state b).justifiedCheckpoint ∨
      second = ((e.world j).state b).unrealizedJustifiedCheckpoint)
    -- The two checkpoints have the same epoch.
    (epoch : first.epoch = second.epoch)
    -- The common epoch is at most the horizon of the stake floors.
    (inHorizon : first.epoch ≤ horizon) :
    -- The two checkpoints are equal.
    first = second ∨
    -- Or runs lead from the anchor to states `stateA` and `stateB`, with terminal views.
    ∃ (stateA stateB : BeaconState preset fork)
      (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
      (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
      (va : DirectSafety.TerminalView ⟨fork, stateA⟩)
      (vb : DirectSafety.TerminalView ⟨fork, stateB⟩),
      -- The store of `a` holds `stateA`.
      (∃ rootA : Root, ((e.world i).state a).blockStates[rootA]? = some stateA) ∧
      -- The store of `b` holds `stateB`.
      (∃ rootB : Root, ((e.world j).state b).blockStates[rootB]? = some stateB) ∧
      -- The checkpoint `first` is the current justified field of the view `va`.
      va.state.currentJustifiedCheckpoint = first ∧
      -- The checkpoint `second` is the current justified field of the view `vb`.
      vb.state.currentJustifiedCheckpoint = second ∧
      -- Unslashed anchor stake is at most 3 accountable stakes plus 2 drifts, or a hash fails.
      DirectSafety.AccountableOrHashEvidence pre left right
        -- The drift counts from the anchor, up to one epoch past the common epoch.
        first.epoch.toNat := by
  have forward (n : ℕ) (w : ν) (honest : w ∈ J) := e.forwardReachableWith
    (fun u hu => (start u hu) ▸ Store.ForwardReachableWith.anchor anchored) n w honest
  obtain ⟨calls, terminal⟩ := e.held_floors enough heldEnough honestA honestB timeA timeB
    inHorizon
  exact (forward i a honestA).reachable.justified_eq_or_accountable
    (forward j b honestB).reachable parameters genesis pre anchorSlot nonzero
    (unknown a honestA i timeA) (unknown b honestB j timeB)
    (forward i a honestA).blockStatesFromParents (forward j b honestB).blockStatesFromParents
    (early a honestA i timeA) (early b honestB j timeB) selectedFirst selectedSecond epoch
    calls terminal

/-- An honest finalized checkpoint is on another node's held justified chain, or evidence holds. -/
theorem Execution.held_finalized_read_or_accountable {ν κ : Type*} [DecidableEq ν]
    {config : Config} {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    {J : Set ν} (e : Execution (forkChoice config checks sources signed sends) J)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {anchor : Store preset fork} {g : ForkedBeaconState preset} {time : ℕ} {horizon : Epoch}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest node starts from the anchor's store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The preset meets the parameters of direct safety.
    (parameters : DirectSafety.Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- A run of steps leads from `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- That slot is the first slot of an epoch.
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- The state root of the anchor block is not zero.
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    -- Up to `time`, no honest store holds the parent of the anchor.
    (unknown : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ((e.world k).state w).blocks[anchorBlock.parentRoot]? = none)
    -- Up to `time`, each state that an honest store holds is before the epoch of the next fork.
    (early : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ next ∈ config.nextConsensusFork fork, ∀ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some state →
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Up to `time`, runs to states honest stores hold have a stake floor to one past the horizon.
    (enough : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some state →
      ∀ tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩,
      DirectSafety.EnoughStake (pre.append tail) horizon.toNat)
    -- So does each such held state after epoch 1, up to one epoch past the horizon.
    (heldEnough : ∀ w ∈ J, ∀ k, (e.world k).time ≤ time →
      ∀ (root : Root) (state : BeaconState preset fork),
      ((e.world k).state w).blockStates[root]? = some state →
      (getCurrentEpoch state).toNat ≤ horizon.toNat + 1 →
      GENESIS_EPOCH + 1 < getCurrentEpoch state →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * Models.stake (DirectSafety.effectiveWeight state) (DirectSafety.activeKeys state))
    -- The node `a` is honest.
    {a b : ν} (honestA : a ∈ J)
    -- The node `b` is honest.
    (honestB : b ∈ J) {i j : ℕ}
    -- The time after `i` events is at most `time`.
    (timeA : (e.world i).time ≤ time)
    -- The time after `j` events is at most `time`.
    (timeB : (e.world j).time ≤ time)
    {root : Root} {st : BeaconState preset fork}
    -- The store of `b` holds the state `st` at `root`.
    (held : ((e.world j).state b).blockStates[root]? = some st)
    -- The held state's realized justified checkpoint is after the anchor epoch.
    (after : getCurrentEpoch anchorState < st.currentJustifiedCheckpoint.epoch)
    -- That checkpoint is at the finalized epoch or later.
    (ordered : ((e.world i).state a).finalizedCheckpoint.epoch ≤
      st.currentJustifiedCheckpoint.epoch)
    -- That checkpoint is at most the horizon of the stake floors.
    (inHorizon : st.currentJustifiedCheckpoint.epoch ≤ horizon) :
    -- That checkpoint's root reads the finalized root of `a` at the finalized epoch.
    ((e.world j).state b).getCheckpointBlock st.currentJustifiedCheckpoint.root
        ((e.world i).state a).finalizedCheckpoint.epoch =
      .ok ((e.world i).state a).finalizedCheckpoint.root ∨
    -- Otherwise runs lead from the anchor to held states of the two stores, with terminal views.
    ∃ (stateA stateB : BeaconState preset fork)
      (left : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateA⟩)
      (right : Run config checks ⟨fork, anchorState⟩ ⟨fork, stateB⟩)
      (va : DirectSafety.TerminalView ⟨fork, stateA⟩)
      (vb : DirectSafety.TerminalView ⟨fork, stateB⟩),
      -- The store of `a` holds `stateA`.
      (∃ rootA : Root, ((e.world i).state a).blockStates[rootA]? = some stateA) ∧
      -- The store of `b` holds `stateB`.
      (∃ rootB : Root, ((e.world j).state b).blockStates[rootB]? = some stateB) ∧
      -- The finalized checkpoint of `a` is the finalized field of the view `va`.
      va.state.finalizedCheckpoint = ((e.world i).state a).finalizedCheckpoint ∧
      -- The view `vb` has the realized justified checkpoint of `stateB`.
      vb.state.currentJustifiedCheckpoint = stateB.currentJustifiedCheckpoint ∧
      -- That checkpoint is at the finalized epoch of `a` or later.
      ((e.world i).state a).finalizedCheckpoint.epoch ≤ stateB.currentJustifiedCheckpoint.epoch ∧
      -- Its root does not read the finalized root of `a` at that epoch.
      ((e.world j).state b).getCheckpointBlock stateB.currentJustifiedCheckpoint.root
        ((e.world i).state a).finalizedCheckpoint.epoch ≠
          .ok ((e.world i).state a).finalizedCheckpoint.root ∧
      -- Unslashed anchor stake is at most 3 accountable stakes plus 2 drifts, or a hash fails.
      DirectSafety.AccountableOrHashEvidence pre left right
        -- The drift counts from the anchor, up to one epoch past the held justified epoch.
        stateB.currentJustifiedCheckpoint.epoch.toNat := by
  have forward (n : ℕ) (w : ν) (honest : w ∈ J) := e.forwardReachableWith
    (fun u hu => (start u hu) ▸ Store.ForwardReachableWith.anchor anchored) n w honest
  obtain ⟨calls, terminal⟩ := e.held_floors enough heldEnough honestA honestB timeA timeB
    inHorizon
  exact (forward j b honestB).reachable.held_finalized_read_or_accountable
    (forward i a honestA).reachable parameters genesis pre anchorSlot boundary nonzero
    (unknown b honestB j timeB) (unknown a honestA i timeA)
    (forward j b honestB).blockStatesFromParents (forward i a honestA).blockStatesFromParents
    (early b honestB j timeB) (early a honestA i timeA) held after ordered calls terminal

end Models.Network

end EthLib.Consensus
