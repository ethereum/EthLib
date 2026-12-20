module

public import EthLib.Consensus.Proofs.ForkChoice.AncestorRoots
public import EthLib.Consensus.Proofs.ForkChoice.Reachable
public import EthLib.Consensus.Proofs.ReqResp.Serving

/-!
# Proofs: by-range serving from a reachable fork-choice store

In a reachable store, every known block connects back to the anchor block by parent links.

A node whose history combines a valid backfill with that chain serves valid by-range responses.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.Serving

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.Store EthLib.Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

private theorem anchorKept {store : Store preset fork} {anchorRoot : Root}
    (reachable : Reachable config anchorState anchorBlock store)
    (anchorRooted : SszType.hashTreeRoot anchorBlock = .ok anchorRoot) :
    store.blocks[anchorRoot]? = some anchorBlock ∧
      ∀ (root : Root) (block : BeaconBlock preset fork), store.blocks[root]? = some block →
        root = anchorRoot ∨ ∃ parent, store.blocks[block.parentRoot]? = some parent := by
  induction reachable with
  | anchor made =>
    obtain ⟨anchorRoot', hashed, blocks, -⟩ := getForkchoiceStore_maps made
    have same : anchorRoot' = anchorRoot := by
      rw [anchorRooted] at hashed
      exact (Except.ok.inj hashed).symm
    subst same
    refine ⟨by simp [blocks], fun root block found => .inl ?_⟩
    rw [blocks, getElem?_insert_root] at found
    by_cases hit : anchorRoot' = root
    · exact hit.symm
    · simp [hit] at found
  | tick _ ticked holds => exact (onTick_frame ticked).2.2.1 ▸ holds
  | attestation _ attested holds => exact (onAttestation_frame attested).2.1 ▸ holds
  | attesterSlashing _ slashed holds => exact (onAttesterSlashing_frame slashed).2.1 ▸ holds
  | payloadAttestation _ voted holds =>
    exact (onPayloadAttestationMessage_onlyPtcVotes voted).frame.2.1 ▸ holds
  | envelope _ accepted holds => exact (onExecutionPayloadEnvelope_frame accepted).2.1 ▸ holds
  | @block before after checks sources signed earlier added holds =>
    obtain ⟨kept, linked⟩ := holds
    rcases onBlock_same_or_insert added with
      same | ⟨blockRoot, -, new, blocks, pre, state, parentState, -, -⟩
    · subst same
      exact ⟨kept, linked⟩
    obtain ⟨parent, parentKnown⟩ := earlier.known_of_blockState parentState
    have grows : ∀ (r : Root) (b : BeaconBlock preset fork),
        before.blocks[r]? = some b → after.blocks[r]? = some b := by
      intro r b found
      rw [blocks, getElem?_insert_root]
      by_cases hit : blockRoot = r
      · subst hit
        rw [new] at found
        cases found
      · simp [hit, found]
    refine ⟨grows _ _ kept, fun root block found => ?_⟩
    rw [blocks, getElem?_insert_root] at found
    by_cases isNew : blockRoot = root
    · simp only [isNew, ↓reduceIte, Option.some.injEq] at found
      subst found
      exact .inr ⟨parent, grows _ _ parentKnown⟩
    · simp only [isNew, ↓reduceIte] at found
      rcases linked root block found with hit | ⟨p, pFound⟩
      · exact .inl hit
      · exact .inr ⟨p, grows _ _ pFound⟩

private theorem walkToAnchor {store : Store preset fork} {anchorRoot : Root}
    -- The store is reachable from the anchor state and anchor block.
    (reachable : Reachable config anchorState anchorBlock store)
    -- The anchor block slot does not exceed the anchor state slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block hashes to anchorRoot.
    (anchorRooted : SszType.hashTreeRoot anchorBlock = .ok anchorRoot)
    -- The anchor parent is absent from the store.
    (orphan : store.blocks[anchorBlock.parentRoot]? = none) :
    -- Every known block above the anchor has a parent-linked, slot-ascending ancestor walk.
    ∀ (n : Nat) (root : Root) (block : BeaconBlock preset fork) (acc : List Root),
      block.slot.toNat ≤ n → root ≠ anchorRoot → store.blocks[root]? = some block →
      let anchorEntry : ResponseBlock :=
        { slot := anchorBlock.slot, parentRoot := anchorBlock.parentRoot, root := anchorRoot }
      ∃ above : List ResponseBlock,
        store.getAncestorRoots root anchorRoot acc = .ok (above.map ResponseBlock.root ++ acc) ∧
        (∀ b ∈ above, ∃ value : BeaconBlock preset fork,
          store.block b.root = .ok value ∧
          SszType.hashTreeRoot value = .ok b.root ∧ b.slot = value.slot ∧
          b.parentRoot = value.parentRoot) ∧
        (∃ init, anchorEntry :: above =
          init ++ [{ slot := block.slot, parentRoot := block.parentRoot, root := root }]) ∧
        ResponseBlock.parentsLinked (anchorEntry :: above) = true ∧
        ResponseBlock.slotsAscending (anchorEntry :: above) = true := by
  obtain ⟨kept, linked⟩ := anchorKept reachable anchorRooted
  have below := reachable.parentsBelow anchorSlot orphan
  -- Each known block other than the anchor sits above the anchor slot.
  have higher : ∀ (r : Root) (b : BeaconBlock preset fork), store.blocks[r]? = some b →
      r ≠ anchorRoot → anchorBlock.slot < b.slot := by
    intro r b found ne
    rcases linked r b found with hit | ⟨p, pFound⟩
    · exact absurd hit ne
    exact UInt64.lt_of_le_of_lt (reachable.orphans_le anchorSlot kept orphan pFound)
      (below r b p found pFound)
  -- Each known block hashes to its own key in the store.
  have elem : ∀ (r : Root) (b : BeaconBlock preset fork), store.blocks[r]? = some b →
      ∃ value : BeaconBlock preset fork, store.block r = .ok value ∧
        SszType.hashTreeRoot value = .ok r ∧ b.slot = value.slot ∧
        b.parentRoot = value.parentRoot := by
    intro r b found
    exact ⟨b, block_ok_iff.mpr found, reachable.root found, rfl, rfl⟩
  have terminal : store.block anchorRoot = .ok anchorBlock := block_ok_iff.mpr kept
  intro n
  induction n with
  | zero =>
    intro root block acc small ne found
    have := UInt64.lt_iff_toNat_lt.mp (higher root block found ne)
    omega
  | succ n ih =>
    intro root block acc small ne found
    have up := higher root block found ne
    have notLe : ¬ block.slot ≤ anchorBlock.slot := UInt64.not_le.mpr up
    obtain ⟨value, blockOk, hashed, slotEq, parentEq⟩ := elem root block found
    by_cases stop : block.parentRoot = anchorRoot
    · refine ⟨[{ slot := block.slot, parentRoot := block.parentRoot, root := root }], ?_, ?_,
        ⟨[_], rfl⟩, ?_, ?_⟩
      · rw [Store.getAncestorRoots]
        generalize hb : store.blocks[root]? = o
        rw [found] at hb
        subst hb
        simp [terminal, notLe, stop, bind, Except.bind, pure, Except.pure]
      · simp only [List.mem_singleton, forall_eq]
        exact ⟨value, blockOk, hashed, slotEq, parentEq⟩
      · simp [ResponseBlock.parentsLinked, allAdjacent, stop]
      · simp [ResponseBlock.slotsAscending, allAdjacent, up]
    · rcases linked root block found with hit | ⟨p, pFound⟩
      · exact absurd hit ne
      have lt := below root block p found pFound
      obtain ⟨above, walked, elems, ⟨init, shape⟩, lk, asc⟩ :=
        ih block.parentRoot p (root :: acc)
          (by have := UInt64.lt_iff_toNat_lt.mp lt; omega) stop pFound
      refine ⟨above ++ [{ slot := block.slot, parentRoot := block.parentRoot, root := root }],
        ?_, ?_, ⟨_, by rw [← List.cons_append, shape, List.append_assoc]⟩, ?_, ?_⟩
      · rw [Store.getAncestorRoots]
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
        exact allAdjacent_append_pair lk (by simp)
      · rw [← List.cons_append, shape, List.append_assoc]
        unfold ResponseBlock.slotsAscending at asc ⊢
        rw [shape] at asc
        exact allAdjacent_append_pair asc (by simpa using lt)

/-- A reachable store holds a linked, slot-ascending chain from its anchor to every known block.

Combining that chain with a valid backfill yields valid by-range responses. -/
theorem servedChain_of_reachable {config : Config}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork} {anchorRoot root : Root} {block : BeaconBlock preset fork}
    -- The store is reachable from the anchor state and anchor block.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block slot does not exceed the anchor state slot.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block hashes to anchorRoot.
    (anchorRooted : SszType.hashTreeRoot anchorBlock = .ok anchorRoot)
    -- The anchor parent is absent from the store.
    (orphan : store.blocks.contains anchorBlock.parentRoot = false)
    -- The target block is known in the store at root.
    (found : store.block root = .ok block) :
    -- The ancestor walk yields a valid, linked, slot-ascending chain for by-range serving.
    let anchorEntry : ResponseBlock :=
      { slot := anchorBlock.slot, parentRoot := anchorBlock.parentRoot, root := anchorRoot }
    ∃ above : List ResponseBlock,
      store.getAncestorRoots root anchorRoot = .ok (above.map ResponseBlock.root) ∧
      (∀ b ∈ above, ∃ value : BeaconBlock preset fork, store.block b.root = .ok value ∧
        SszType.hashTreeRoot value = .ok b.root ∧ b.slot = value.slot ∧
        b.parentRoot = value.parentRoot) ∧
      ResponseBlock.parentsLinked (anchorEntry :: above) = true ∧
      ResponseBlock.slotsAscending (anchorEntry :: above) = true ∧
      (anchorEntry :: above).getLast? =
        some { slot := block.slot, parentRoot := block.parentRoot, root := root } ∧
      ∀ {checks : SignatureChecks}
        {signedBlocks : List ((blockFork : Fork) × SignedBeaconBlock preset blockFork)}
        {backfilled answer : List ResponseBlock} {servedFork : Fork} {history : BlockHistory}
        {request : BeaconBlocksByRangeRequest},
        backfillFromAnchor config checks anchorState signedBlocks = .ok backfilled →
        anchorBlock.parentRoot = anchorState.latestBlockHeader.parentRoot →
        anchorBlock.slot = anchorState.latestBlockHeader.slot →
        history.blocks = backfilled ++ anchorEntry :: above →
        serveBlocksByRange config servedFork history request = .blocks answer →
        isValidBlocksByRangeResponse config servedFork request answer = true ∧
          (history.earliestAvailableSlot ≤ request.startSlot →
            answer = (history.blocks.filter (fun b => request.containsSlot b.slot)).take
              (min request.count.toNat (config.maxRequestBlocks servedFork).toNat)) := by
  have orphan' : store.blocks[anchorBlock.parentRoot]? = none := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at orphan
    exact Option.not_isSome_iff_eq_none.mp (by simp [orphan])
  have found' : store.blocks[root]? = some block := block_ok_iff.mp found
  obtain ⟨kept, -⟩ := anchorKept reachable anchorRooted
  let anchorEntry : ResponseBlock :=
    { slot := anchorBlock.slot, parentRoot := anchorBlock.parentRoot, root := anchorRoot }
  -- The chain from the anchor block to the block.
  obtain ⟨above, walked, elems, lk, asc, last⟩ : ∃ above : List ResponseBlock,
      store.getAncestorRoots root anchorRoot = .ok (above.map ResponseBlock.root) ∧
      (∀ b ∈ above, ∃ value : BeaconBlock preset fork, store.block b.root = .ok value ∧
        SszType.hashTreeRoot value = .ok b.root ∧ b.slot = value.slot ∧
        b.parentRoot = value.parentRoot) ∧
      ResponseBlock.parentsLinked (anchorEntry :: above) = true ∧
      ResponseBlock.slotsAscending (anchorEntry :: above) = true ∧
      (anchorEntry :: above).getLast? =
        some { slot := block.slot, parentRoot := block.parentRoot, root := root } := by
    by_cases atAnchor : root = anchorRoot
    · -- The block is the anchor block, so the walk lists no root.
      subst atAnchor
      rw [kept] at found'
      cases found'
      refine ⟨[], ?_, by simp, by simp [ResponseBlock.parentsLinked, allAdjacent],
        by simp [ResponseBlock.slotsAscending, allAdjacent], rfl⟩
      rw [Store.getAncestorRoots]
      generalize hb : store.blocks[root]? = o
      rw [kept] at hb
      subst hb
      simp [block_ok_iff.mpr kept, bind, Except.bind, pure, Except.pure]
    · obtain ⟨above, walked, elems, ⟨init, shape⟩, lk, asc⟩ :=
        walkToAnchor reachable anchorSlot anchorRooted orphan' _ root block [] (Nat.le_refl _)
          atAnchor found'
      refine ⟨above, by simpa using walked, elems, lk, asc, by rw [shape]; simp⟩
  refine ⟨above, walked, elems, lk, asc, last, ?_⟩
  intro checks signedBlocks backfilled answer servedFork history request computed named atSlot
    held served
  refine ⟨isValidBlocksByRangeResponse_of_backfillFromAnchor computed named atSlot lk asc held
    served, fun notBelow => ?_⟩
  -- The whole history ascends in slot, so serving takes the blocks of the range in order.
  have ascending : ResponseBlock.slotsAscending history.blocks = true := by
    rw [held]
    exact allAdjacent_append_cons (chain_backfillFromAnchor computed named atSlot).2 asc
  rw [serveBlocksByRange_eq_filter ascending notBelow] at served
  cases served
  rfl

end EthLib.Consensus.Proofs.ReqResp.Serving
