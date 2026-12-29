module

public import EthLib.Consensus.ForkChoice.FastConfirmation
public import EthLib.Consensus.Proofs.ForkChoice.InvalidPayloadRuns
public import EthLib.Consensus.Proofs.ReqResp.Serving
import Mathlib.Data.List.TakeWhile

/-!
# Proofs: the ancestor chain of a reachable fork-choice store

Even after invalid payload removals, each known block connects to the anchor by parent links.

Along that chain the slots increase.

The anchor block must not be after the anchor state.

Without removals, range answers agree through the start of the finalized epoch.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.Serving

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.Store EthLib.Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- In a reachable store, the walk from a known block back to the anchor gives a chain.

With the anchor in front, each block of the walk names the one before as parent, at a higher slot.

The same chain precedes any roots that the walk has already gathered. -/
private theorem walkToAnchor {store : Store preset fork} {anchorRoot : Root}
    -- The handlers may remove invalid payloads between imports.
    (reachable : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    -- The anchor block slot does not exceed the anchor state slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block hashes to `anchorRoot`.
    (anchorRooted : SszType.hashTreeRoot anchorBlock = .ok anchorRoot)
    -- A known block guarantees that the anchor block survived.
    (kept : store.blocks[anchorRoot]? = some anchorBlock) :
    -- Every known block other than the anchor, at a slot up to `n`, has a walk to the anchor.
    ∀ (n : Nat) (root : Root) (block : BeaconBlock preset fork),
      block.slot.toNat ≤ n → root ≠ anchorRoot → store.blocks[root]? = some block →
      let anchorEntry : ResponseBlock :=
        { slot := anchorBlock.slot, parentRoot := anchorBlock.parentRoot, root := anchorRoot }
      ∃ above : List ResponseBlock,
        -- The walk lists the roots of `above`, oldest first, before the roots in `acc`.
        (∀ acc, store.getAncestorRoots root anchorRoot acc =
          .ok (above.map ResponseBlock.root ++ acc)) ∧
        -- Each of them reads a known block that hashes to its root, with its slot and parent root.
        (∀ b ∈ above, ∃ value : BeaconBlock preset fork,
          store.block b.root = .ok value ∧
          SszType.hashTreeRoot value = .ok b.root ∧ b.slot = value.slot ∧
          b.parentRoot = value.parentRoot) ∧
        -- With the anchor in front, the chain ends at the block.
        (∃ init, anchorEntry :: above =
          init ++ [{ slot := block.slot, parentRoot := block.parentRoot, root := root }]) ∧
        -- From the anchor up, each block names the one before it as parent.
        ResponseBlock.parentsLinked (anchorEntry :: above) = true ∧
        -- From the anchor up, the slots increase.
        ResponseBlock.slotsAscending (anchorEntry :: above) = true := by
  have rooted {r : Root} {b : BeaconBlock preset fork} (found : store.blocks[r]? = some b) :
      SszType.hashTreeRoot b = .ok r :=
    (reachable.exists_blockState found).choose_spec.2.1
  -- Each known block at a root other than the anchor's is not the anchor block.
  have notAnchor : ∀ {r : Root} {b : BeaconBlock preset fork}, store.blocks[r]? = some b →
      r ≠ anchorRoot → b ≠ anchorBlock := fun found ne same =>
    ne (Except.ok.inj ((rooted found).symm.trans (same ▸ anchorRooted)))
  -- So it has a known parent below it.
  have parentBelow : ∀ {r : Root} {b : BeaconBlock preset fork}, store.blocks[r]? = some b →
      r ≠ anchorRoot → ∃ p, store.blocks[b.parentRoot]? = some p ∧ p.slot < b.slot :=
    fun found ne => by
      obtain ⟨parent, held, lower, -⟩ :=
        reachable.parent_of_ne_anchor anchorSlot found (notAnchor found ne)
      exact ⟨parent, held, lower⟩
  -- And it sits above the anchor slot.
  have higher : ∀ (r : Root) (b : BeaconBlock preset fork), store.blocks[r]? = some b →
      r ≠ anchorRoot → anchorBlock.slot < b.slot := fun _ _ found ne => by
    obtain ⟨_, pFound, lower⟩ := parentBelow found ne
    exact UInt64.lt_of_le_of_lt (reachable.anchor_of_known anchorSlot pFound).1 lower
  -- Each known block hashes to its own key in the store.
  have elem : ∀ (r : Root) (b : BeaconBlock preset fork), store.blocks[r]? = some b →
      ∃ value : BeaconBlock preset fork, store.block r = .ok value ∧
        SszType.hashTreeRoot value = .ok r ∧ b.slot = value.slot ∧
        b.parentRoot = value.parentRoot := by
    intro r b found
    exact ⟨b, block_ok_iff.mpr found, rooted found, rfl, rfl⟩
  have terminal : store.block anchorRoot = .ok anchorBlock := block_ok_iff.mpr kept
  intro n
  induction n with
  | zero =>
    intro root block small ne found
    have := UInt64.lt_iff_toNat_lt.mp (higher root block found ne)
    omega
  | succ n ih =>
    intro root block small ne found
    have up := higher root block found ne
    have notLe : ¬ block.slot ≤ anchorBlock.slot := UInt64.not_le.mpr up
    obtain ⟨value, blockOk, hashed, slotEq, parentEq⟩ := elem root block found
    by_cases stop : block.parentRoot = anchorRoot
    · refine ⟨[{ slot := block.slot, parentRoot := block.parentRoot, root := root }], ?_, ?_,
        ⟨[_], rfl⟩, ?_, ?_⟩
      · intro acc
        rw [Store.getAncestorRoots]
        generalize hb : store.blocks[root]? = o
        rw [found] at hb
        subst hb
        simp [terminal, notLe, stop, bind, Except.bind, pure, Except.pure]
      · simp only [List.mem_singleton, forall_eq]
        exact ⟨value, blockOk, hashed, slotEq, parentEq⟩
      · simp [ResponseBlock.parentsLinked, stop]
      · simp [ResponseBlock.slotsAscending, up]
    · obtain ⟨p, pFound, lt⟩ := parentBelow found ne
      obtain ⟨above, walked, elems, ⟨init, shape⟩, lk, asc⟩ :=
        ih block.parentRoot p
          (by have := UInt64.lt_iff_toNat_lt.mp lt; omega) stop pFound
      refine ⟨above ++ [{ slot := block.slot, parentRoot := block.parentRoot, root := root }],
        ?_, ?_, ⟨_, by rw [← List.cons_append, shape, List.append_assoc]⟩, ?_, ?_⟩
      · intro acc
        rw [Store.getAncestorRoots]
        generalize hb : store.blocks[root]? = o
        rw [found] at hb
        subst hb
        simp only [terminal, stop, bind, Except.bind, pure, Except.pure, ↓reduceIte]
        generalize hp : store.blocks[block.parentRoot]? = o
        rw [pFound] at hp
        subst hp
        simp [lt, walked, up]
      · intro b mem
        rcases List.mem_append.mp mem with mem | mem
        · exact elems b mem
        · rw [List.mem_singleton.mp mem]
          exact ⟨value, blockOk, hashed, slotEq, parentEq⟩
      · rw [← List.cons_append, shape, List.append_assoc]
        unfold ResponseBlock.parentsLinked at lk ⊢
        rw [shape] at lk
        exact isChain_append_pair lk (by simp)
      · rw [← List.cons_append, shape, List.append_assoc]
        unfold ResponseBlock.slotsAscending at asc ⊢
        rw [shape] at asc
        exact isChain_append_pair asc (by simpa using lt)

/-- After removals the walk from each known block to the anchor succeeds.

From the anchor up, each block names the previous block as parent and has a later slot.

The starting block can be on any branch. -/
theorem _root_.EthLib.Consensus.Store.ReachableWithInvalidPayloads.getAncestorRoots_chain
    {store : Store preset fork} {anchorRoot root : Root}
    {block : BeaconBlock preset fork}
    -- The anchor block slot does not exceed the anchor state slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The handlers may remove invalid payloads between imports.
    (reachable : Store.ReachableWithInvalidPayloads config anchorState anchorBlock store)
    -- The anchor block hashes to `anchorRoot`.
    (anchorRooted : SszType.hashTreeRoot anchorBlock = .ok anchorRoot)
    -- The store knows the block at `root`.
    (found : store.blocks[root]? = some block) :
    -- The walk lists the roots of the blocks `above`, oldest first.
    ∃ above : List ResponseBlock,
      store.getAncestorRoots root anchorRoot = .ok (above.map ResponseBlock.root) ∧
      -- Each of them reads a known block that hashes to its root, with its slot and parent root.
      (∀ b ∈ above, ∃ value : BeaconBlock preset fork, store.block b.root = .ok value ∧
        SszType.hashTreeRoot value = .ok b.root ∧ b.slot = value.slot ∧
        b.parentRoot = value.parentRoot) ∧
      -- From the anchor block up, each block names the one before it as parent.
      ResponseBlock.parentsLinked
        ({ slot := anchorBlock.slot, parentRoot := anchorBlock.parentRoot, root := anchorRoot } ::
          above) = true ∧
      -- From the anchor block up, the slots increase.
      ResponseBlock.slotsAscending
        ({ slot := anchorBlock.slot, parentRoot := anchorBlock.parentRoot, root := anchorRoot } ::
          above) = true ∧
      -- The chain ends at the block.
      ({ slot := anchorBlock.slot, parentRoot := anchorBlock.parentRoot, root := anchorRoot } ::
          above).getLast? =
        some { slot := block.slot, parentRoot := block.parentRoot, root := root } := by
  obtain ⟨-, anchorRootOf, anchorHashed, anchorFound⟩ := reachable.anchor_of_known anchorSlot found
  rw [anchorRooted, Except.ok.injEq] at anchorHashed
  subst anchorHashed
  by_cases atAnchor : root = anchorRoot
  · -- The block is the anchor block, so the walk lists no root.
    subst atAnchor
    have kept : store.blocks[root]? = some block := found
    refine ⟨[], ?_, by simp, by simp [ResponseBlock.parentsLinked],
      by simp [ResponseBlock.slotsAscending], ?_⟩
    · rw [Store.getAncestorRoots]
      generalize hb : store.blocks[root]? = o
      rw [kept] at hb
      subst hb
      simp [block_ok_iff.mpr kept, bind, Except.bind, pure, Except.pure]
    · rw [anchorFound, Option.some.injEq] at kept
      subst kept
      rfl
  · obtain ⟨above, walked, elems, ⟨init, shape⟩, lk, asc⟩ :=
      walkToAnchor reachable anchorSlot anchorRooted anchorFound _ root block (Nat.le_refl _)
        atAnchor found
    exact ⟨above, by simpa using walked [], elems, lk, asc, by rw [shape]; simp⟩

/-- In a reachable store, the walk from each known block back to the anchor block succeeds.

With the anchor in front, it lists a chain: each block names the one before as parent.

Their slots increase.

The block may be on any branch: the head block is one case, and nothing here picks it out. -/
theorem _root_.EthLib.Consensus.Store.Reachable.getAncestorRoots_chain
    {store : Store preset fork} {anchorRoot root : Root}
    {block : BeaconBlock preset fork}
    -- The anchor block slot does not exceed the anchor state slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is reachable from the anchor state and anchor block.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block hashes to `anchorRoot`.
    (anchorRooted : SszType.hashTreeRoot anchorBlock = .ok anchorRoot)
    -- The store knows the block at `root`.
    (found : store.blocks[root]? = some block) :
    -- The walk lists the roots of the blocks `above`, oldest first.
    ∃ above : List ResponseBlock,
      store.getAncestorRoots root anchorRoot = .ok (above.map ResponseBlock.root) ∧
      -- Each of them reads a known block that hashes to its root, with its slot and parent root.
      (∀ b ∈ above, ∃ value : BeaconBlock preset fork, store.block b.root = .ok value ∧
        SszType.hashTreeRoot value = .ok b.root ∧ b.slot = value.slot ∧
        b.parentRoot = value.parentRoot) ∧
      -- From the anchor block up, each block names the one before it as parent.
      ResponseBlock.parentsLinked
        ({ slot := anchorBlock.slot, parentRoot := anchorBlock.parentRoot, root := anchorRoot } ::
          above) = true ∧
      -- From the anchor block up, the slots increase.
      ResponseBlock.slotsAscending
        ({ slot := anchorBlock.slot, parentRoot := anchorBlock.parentRoot, root := anchorRoot } ::
          above) = true ∧
      -- The chain ends at the block.
      ({ slot := anchorBlock.slot, parentRoot := anchorBlock.parentRoot, root := anchorRoot } ::
          above).getLast? =
        some { slot := block.slot, parentRoot := block.parentRoot, root := root } :=
  reachable.reachableWithInvalidPayloads.getAncestorRoots_chain
    anchorSlot anchorRooted found

/-- The walk to the anchor adds the blocks above a slot after the walk from its ancestor. -/
private theorem getAncestorRoots_eq_append_of_getAncestor
    {store : Store preset fork} {anchorRoot : Root} {node ancestor : ForkChoiceNode} {slot : Slot}
    {roots : List Root}
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The walk stops at the root of the anchor block.
    (anchorRooted : SszType.hashTreeRoot anchorBlock = .ok anchorRoot)
    -- The walk from the node to the slot reaches the ancestor.
    (walk : store.getAncestor node slot = .ok ancestor)
    -- From there the walk to the anchor gives the older roots.
    (first : store.getAncestorRoots ancestor.root anchorRoot = .ok roots) :
    -- The walk from the node to the anchor appends the later blocks in order.
    ∃ later : List ResponseBlock,
      store.getAncestorRoots node.root anchorRoot = .ok (roots ++ later.map ResponseBlock.root) ∧
      -- Each added entry reads a block above the slot that hashes to its root.
      ∀ b ∈ later, slot < b.slot ∧ ∃ block, store.block b.root = .ok block ∧
        SszType.hashTreeRoot block = .ok b.root ∧ b.slot = block.slot ∧
        b.parentRoot = block.parentRoot := by
  induction walk using getAncestor_ok_induction with
  | stop node block found le =>
    exact ⟨[], by simpa using first, by simp⟩
  | step node ancestor block parent found above parentFound lower walk ih =>
    obtain ⟨later, earlier, entries⟩ := ih first
    refine ⟨later ++ [{ slot := block.slot, parentRoot := block.parentRoot, root := node.root }],
      ?_, ?_⟩
    · -- When the parent is the anchor, the parent walk lists no roots.
      obtain ⟨r, hashed, known⟩ := reachable.anchor_known
      rw [anchorRooted, Except.ok.injEq] at hashed
      subst r
      have higher := UInt64.lt_of_le_of_lt (reachable.anchorSlot_le anchorSlot parentFound) lower
      rw [Store.getAncestorRoots]
      generalize hb : store.blocks[node.root]? = o
      rw [found] at hb
      subst hb
      simp only [block_ok_iff.mpr known, UInt64.not_le.mpr higher, bind, Except.bind,
        pure, Except.pure, ↓reduceIte, List.map_append, List.map_singleton]
      change store.getAncestorRoots block.parentRoot anchorRoot = _ at earlier
      by_cases stop : block.parentRoot = anchorRoot
      · rw [stop, Store.getAncestorRoots] at earlier
        generalize ha : store.blocks[anchorRoot]? = a at earlier
        rw [known] at ha
        subst ha
        have empty : roots ++ later.map ResponseBlock.root = [] := by
          simpa [block_ok_iff.mpr known, bind, Except.bind, pure, Except.pure] using earlier.symm
        simp [stop, ← List.append_assoc, empty]
      · -- Carry the child root along the same parent walk.
        obtain ⟨_, append, -⟩ := walkToAnchor reachable.reachableWithInvalidPayloads
          anchorSlot anchorRooted known _ block.parentRoot parent (Nat.le_refl _) stop parentFound
        have same := Except.ok.inj ((append []).symm.trans earlier)
        rw [List.append_nil] at same
        rw [ite_eq_right stop]
        generalize hp : store.blocks[block.parentRoot]? = o
        rw [parentFound] at hp
        subst hp
        simp [lower, append, same]
    · intro b mem
      rcases List.mem_append.mp mem with mem | mem
      · exact entries b mem
      · rw [List.mem_singleton.mp mem]
        exact ⟨UInt64.not_le.mp above, block, block_ok_iff.mpr found, reachable.root found, rfl,
          rfl⟩

/-- Cutting a list at a slot keeps exactly its first part when all later blocks are above it. -/
private theorem takeWhile_slot_append {first later : List ResponseBlock} {slot : Slot}
    (low : ∀ b ∈ first, b.slot ≤ slot) (high : ∀ b ∈ later, slot < b.slot) :
    (first ++ later).takeWhile (fun b => decide (b.slot ≤ slot)) = first :=
  List.takeWhile_append_of_head? (fun b mem => decide_eq_true (low b mem))
    (fun b mem => by simpa using UInt64.not_le.mpr (high b (List.mem_of_mem_head? mem)))

/-- Taking the blocks through a slot commutes with serving a range up to its limit. -/
private theorem takeWhile_itemsInRange {first later : List ResponseBlock} {slot : Slot}
    (low : ∀ b ∈ first, b.slot ≤ slot) (high : ∀ b ∈ later, slot < b.slot)
    (start : Slot) (count : UInt64) (limit : Nat) :
    (itemsInRange ResponseBlock.slot start count limit (first ++ later)).takeWhile
      (fun b => decide (b.slot ≤ slot)) =
        itemsInRange ResponseBlock.slot start count limit first := by
  let skip := fun b : ResponseBlock => decide (b.slot < start)
  let keep := fun b : ResponseBlock => decide (b.slot ≤ slot)
  -- Dropping the blocks before the request may skip the entire first part.
  have drop : ((first ++ later).dropWhile skip).takeWhile keep = first.dropWhile skip := by
    rw [List.dropWhile_append]
    split
    · rename_i empty
      rw [List.isEmpty_iff.mp empty]
      simpa [keep] using takeWhile_slot_append (first := []) (by simp)
        (fun b mem => high b ((List.dropWhile_sublist skip).subset mem))
    · exact takeWhile_slot_append (fun b mem => low b ((List.dropWhile_sublist skip).subset mem))
        high
  -- Either upper bound can stop the range first.
  have commute (p : ResponseBlock → Bool) (xs : List ResponseBlock) :
      (xs.takeWhile p).takeWhile keep = (xs.takeWhile keep).takeWhile p := by
    simp only [List.takeWhile_takeWhile, and_comm]
  unfold itemsInRange
  dsimp only
  rw [← List.take_takeWhile, commute, drop]

/-- The finalized history and its answers are prefixes of the head history and its answers. -/
theorem _root_.EthLib.Consensus.Store.Reachable.serveBlocksByRange_finalized_prefix
    {store : Store preset fork} {anchorRoot : Root} {head : ForkChoiceNode}
    {status : Status fork} {checks : SignatureChecks} {backfilled : List ResponseBlock}
    {signedBlocks : List ((blockFork : Fork) × SignedBeaconBlock preset blockFork)}
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- Fork choice selects the head in this store.
    (selected : store.getHead config = .ok head)
    -- Some leaf is viable, so the head must agree with the finalized checkpoint.
    (viable : store.getFilteredNodeTree config ≠ .ok [])
    -- The node still has the finalized epoch it sent in its status.
    (epochMatches : status.finalizedEpoch = store.finalizedCheckpoint.epoch)
    -- The root it sent is still the finalized root.
    (rootMatches : status.finalizedRoot = store.finalizedCheckpoint.root)
    -- At the genesis epoch fork choice does not check the finalized checkpoint.
    (afterGenesis : status.finalizedEpoch ≠ GENESIS_EPOCH)
    -- The anchor block hashes to the root where both walks stop.
    (anchorRooted : SszType.hashTreeRoot anchorBlock = .ok anchorRoot)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- It has the slot of the latest block header of that state.
    (atSlot : anchorBlock.slot = anchorState.latestBlockHeader.slot)
    -- It also has the parent root of that header.
    (named : anchorBlock.parentRoot = anchorState.latestBlockHeader.parentRoot)
    -- The node accepts the backfill below the anchor.
    (computed : backfillFromAnchor config checks anchorState signedBlocks = .ok backfilled) :
    -- The boundary is the first slot of the finalized epoch, even when that slot is empty.
    ∃ (boundary : Slot) (above finalized : List ResponseBlock),
      computeStartSlotAtEpoch preset status.finalizedEpoch = .ok boundary ∧
      -- One walk starts at the selected head.
      store.getAncestorRoots head.root anchorRoot = .ok (above.map ResponseBlock.root) ∧
      -- The other starts at the block the node reported as finalized.
      store.getAncestorRoots status.finalizedRoot anchorRoot =
        .ok (finalized.map ResponseBlock.root) ∧
      -- Each entry above the anchor reads a known block that hashes to its root.
      (∀ b ∈ above, ∃ block, store.block b.root = .ok block ∧
        SszType.hashTreeRoot block = .ok b.root ∧ b.slot = block.slot ∧
        b.parentRoot = block.parentRoot) ∧
      -- Both histories start with the same backfill and anchor.
      let anchor : ResponseBlock :=
        { slot := anchorBlock.slot, parentRoot := anchorBlock.parentRoot, root := anchorRoot }
      let blocks := backfilled ++ anchor :: above
      let through := backfilled ++ anchor :: finalized
      let keep := fun b : ResponseBlock => decide (b.slot ≤ boundary)
      -- The history through the boundary is exactly the history to the finalized block.
      blocks.takeWhile keep = through ∧
      -- Each block of that history names the one before it as its parent.
      ResponseBlock.parentsLinked through = true ∧
      -- Its last root is the advertised root, even when the anchor is finalized.
      through.getLast?.map ResponseBlock.root = some status.finalizedRoot ∧
      -- Use the same fork, earliest available slot and request for both histories.
      ∀ (servedFork : Fork) (earliest : Slot) (request : BeaconBlocksByRangeRequest)
        (answer : List ResponseBlock),
        -- The request on the head history gives a list of blocks.
        serveBlocksByRange config servedFork
          { earliestAvailableSlot := earliest, blocks } request = .blocks answer →
        -- The finalized history gives exactly the prefix of that answer through the boundary.
        serveBlocksByRange config servedFork
          { earliestAvailableSlot := earliest, blocks := through } request =
            .blocks (answer.takeWhile keep) := by
  have read : store.getCheckpointBlock head.root status.finalizedEpoch =
      .ok status.finalizedRoot := by
    rw [epochMatches, rootMatches]
    exact (getHead_finalized selected viable).resolve_left (epochMatches ▸ afterGenesis)
  obtain ⟨boundary, ancestor, start, walk, reported⟩ := getCheckpointBlock_walk_root read
  obtain ⟨block, found, low⟩ := getAncestor_le walk
  obtain ⟨finalized, walked, entries, linked, ascending, last⟩ :=
    reachable.getAncestorRoots_chain anchorSlot anchorRooted found
  obtain ⟨later, combined, high⟩ :=
    getAncestorRoots_eq_append_of_getAncestor reachable anchorSlot anchorRooted walk walked
  refine ⟨boundary, finalized ++ later, finalized, start, ?_, reported ▸ walked, ?_, ?_⟩
  · rw [List.map_append]
    exact combined
  · intro b mem
    rcases List.mem_append.mp mem with mem | mem
    · exact entries b mem
    · exact (high b mem).2
  intro anchor blocks through keep
  have ends : through.getLast? =
      some { slot := block.slot, parentRoot := block.parentRoot, root := ancestor.root } := by
    simp only [through, anchor, List.getLast?_append, last]
    rfl
  have backfillChain := chain_backfillFromAnchor (anchor := anchor) computed named atSlot
  -- Every block through the finalized block is at or below the epoch boundary.
  have before : ∀ b ∈ through, b.slot ≤ boundary := by
    have ordered : ResponseBlock.slotsAscending through = true :=
      isChain_append_cons backfillChain.2 ascending
    obtain ⟨init, shape⟩ := List.getLast?_eq_some_iff.mp ends
    have pairs := Validity.pairwise_of_slotsAscending ordered
    rw [shape] at pairs ⊢
    intro b mem
    rcases List.mem_append.mp mem with mem | mem
    · exact UInt64.le_trans (UInt64.le_of_lt
        ((List.pairwise_append.mp pairs).2.2 b mem _ List.mem_cons_self)) low
    · rw [List.mem_singleton.mp mem]
      exact low
  have laterSlots := fun b mem => (high b mem).1
  have splitBlocks : blocks = through ++ later := by simp [blocks, through]
  rw [splitBlocks]
  refine ⟨takeWhile_slot_append before laterSlots, isChain_append_cons backfillChain.1 linked,
    ?_, ?_⟩
  · rw [ends]
    exact congrArg some reported
  intro servedFork earliest request answer served
  unfold serveBlocksByRange at served ⊢
  dsimp only at served ⊢
  split at served
  · cases served
  · rename_i available
    rw [ite_eq_right available]
    cases served
    rw [takeWhile_itemsInRange before laterSlots]

end EthLib.Consensus.Proofs.ReqResp.Serving
