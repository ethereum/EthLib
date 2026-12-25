module

public import EthLib.Consensus.BeaconApi.Blocks
public import EthLib.Consensus.ForkChoice.FastConfirmation
public import EthLib.Consensus.Proofs.ForkChoice.ReachableRules
public import EthLib.Consensus.ReqResp.ColumnServing
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.ReqResp.ColumnJoin
import EthLib.Consensus.Proofs.ReqResp.EnvelopeServingReachable
import EthLib.Consensus.Proofs.ReqResp.Serving

/-!
# Proofs: the data columns that a node can serve from its fork choice store

Each block with blobs that passed the data check got a valid sidecar of each column that it sampled.

So the sources of a node returned each sidecar that it serves, as for the chain of its head.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.ColumnServing

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.Store EthLib.Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset} {allowed : BlockSources preset fork → Prop}

/-- A payload that a reachable store has verified is that of a known block. -/
theorem _root_.EthLib.Consensus.Store.ReachableAt.known_of_isPayloadVerified
    -- The store is reachable from the anchor state and anchor block.
    (reachable : Store.ReachableAt config anchorState anchorBlock store) {root : Root}
    -- The store has verified the payload of the block at `root`.
    (verified : store.isPayloadVerified root = true) :
    -- The store knows a block at `root`.
    ∃ block, store.blocks[root]? = some block := by
  -- The fact passes through each step that keeps the blocks and the payloads.
  have kept {previous next : Store preset} (step : QuietStep previous next)
      (same : next.payloads = previous.payloads)
      (verified : next.isPayloadVerified root = true)
      (holds : previous.isPayloadVerified root = true →
        ∃ block, previous.blocks[root]? = some block) :
      ∃ block, next.blocks[root]? = some block :=
    step.blocks ▸ holds (by simpa only [isPayloadVerified, same] using verified)
  induction reachable with
  | anchor made =>
    obtain ⟨_, -, -, -, fields⟩ := getForkchoiceStore_fields made
    simp [isPayloadVerified, fields.2.1] at verified
  | tick _ ticked holds =>
    exact kept (.of_onTick ticked) (onTick_payloads ticked) verified holds
  | block _ added holds =>
    obtain ⟨block, found⟩ :=
      holds (by simpa only [isPayloadVerified, onBlock_payloads added] using verified)
    exact ⟨block, onBlock_blocks_of_found added found⟩
  | attestation _ attested holds =>
    exact kept (.of_onAttestation attested) (onAttestation_payloads attested) verified holds
  | attesterSlashing _ slashed holds =>
    exact kept (.of_onAttesterSlashing slashed) (onAttesterSlashing_payloads slashed)
      verified holds
  | payloadAttestation _ voted holds =>
    obtain ⟨_, _, same⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
    exact kept (.of_onPayloadAttestationMessage voted) (by rw [same]) verified holds
  | envelope earlier accepted holds =>
    rw [(QuietStep.of_onExecutionPayloadEnvelope accepted).blocks]
    rcases (onExecutionPayloadEnvelope_isPayloadVerified_iff accepted root).mp verified with
      old | rfl
    · exact holds old
    · obtain ⟨_, held, -⟩ := onExecutionPayloadEnvelope_ok accepted
      exact earlier.known_of_blockState held

/-- From Fulu, each block of the store with blobs, but the anchor block, has valid sampled columns.

From Gloas the store must also have verified its payload.

At Fulu the handler of blocks runs the data check, and from Gloas the handler of envelopes. -/
theorem _root_.EthLib.Consensus.Store.ReachableWithSources.sampled_of_block {root : Root}
    {block : BeaconBlock preset fork}
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    -- The handlers build the store from the anchor, with allowed sources.
    (reached : Store.ReachableWithSources config allowed anchorState anchorBlock store)
    -- The store knows `block` at `root`.
    (found : store.blocks[root]? = some ⟨fork, block⟩)
    -- The block is not the anchor block.
    --
    -- At Fulu no handler checks the columns of that block.
    --
    -- From Gloas nothing ties the bid in its state to it.
    (other : block ≠ anchorBlock)
    -- The block has at least one blob.
    (blobs : BeaconApi.blockCommitments block ≠ [])
    -- From Gloas, the store has verified the payload of the block.
    (verified : .glamsterdam ≤ fork → store.isPayloadVerified root = true) :
    -- Some allowed sources return columns for the block.
    ∃ sources, allowed sources ∧ ∃ sidecars, sources.columns root = some sidecars ∧
      -- Each sampled index has a returned column that is valid for the block.
      ∀ column ∈ sources.sampled root, ∃ sidecar ∈ sidecars, sidecar.index = column ∧
        columnsValid config sources.setup root #[sidecar] block.bidCommitments = true := by
  -- A sidecar is valid when it passes the three checks against the commitments of the block.
  have valid {sources : BlockSources preset fork} {sidecar : DataColumnSidecar preset fork}
      {commitments : Since .glamsterdam fork (BlobKZGCommitments preset fork)}
      (same : commitments = block.bidCommitments)
      (checks : isDataColumnSidecarOfBlock preset sidecar root = true ∧
        verifyDataColumnSidecar preset config sidecar commitments = true ∧
          verifyDataColumnSidecarKzgProofs sources.setup sidecar commitments = true) :
      columnsValid config sources.setup root #[sidecar] block.bidCommitments = true :=
    columnsValid_iff.mpr (by simpa [← same] using checks)
  -- The premises pass back through each step that keeps the blocks and the payloads.
  have kept {previous next : Store preset} (step : QuietStep previous next)
      (same : next.payloads = previous.payloads)
      (found : next.blocks[root]? = some ⟨fork, block⟩)
      (verified : .glamsterdam ≤ fork → next.isPayloadVerified root = true) :
      previous.blocks[root]? = some ⟨fork, block⟩ ∧
        (.glamsterdam ≤ fork → previous.isPayloadVerified root = true) :=
    ⟨step.blocks ▸ found, fun gloas => by
      simpa only [isPayloadVerified, same] using verified gloas⟩
  induction reached with
  | anchor made =>
    -- A new store knows only the anchor block.
    obtain ⟨_, -, blocks, -⟩ := getForkchoiceStore_maps made
    rw [blocks, getElem?_insert_root] at found
    split at found
    · simp only [Option.some.injEq, Forked.mk.injEq, heq_eq_eq, true_and] at found
      exact absurd found.symm other
    · simp at found
  | tick _ ticked holds =>
    exact (kept (.of_onTick ticked) (onTick_payloads ticked) found verified).elim holds
  | block earlier allow added holds =>
    have verified := fun gloas => by
      simpa only [isPayloadVerified, onBlock_payloads added] using verified gloas
    rcases onBlock_same_or_insert added with same | ⟨blockRoot, rooted, fresh, blocks, -⟩
    · exact holds (same ▸ found) verified
    rw [blocks, getElem?_insert_root] at found
    by_cases same : blockRoot = root
    · simp only [same, ↓reduceIte, Option.some.injEq, Forked.mk.injEq, heq_eq_eq, true_and]
        at found
      subst same found
      by_cases gloas : .glamsterdam ≤ fork
      · -- From Gloas, the store has no verified payload of a new block.
        obtain ⟨_, known⟩ := earlier.reachable.known_of_isPayloadVerified (verified gloas)
        exact absurd (fresh.symm.trans known) (by simp)
      · -- At Fulu, the handler checked the columns against the commitments of the body.
        have deneb : .dencun ≤ fork := Nat.le_trans (by decide) fulu
        obtain ⟨sidecars, returned, all⟩ := onBlock_sampled fulu (Nat.lt_of_not_le gloas) rooted
          (by simp [Std.TreeMap.contains_eq_isSome_getElem?, fresh])
          (by simpa [BeaconApi.blockCommitments, gloas, deneb] using blobs) added
        exact ⟨_, allow (Nat.lt_of_not_le gloas), sidecars, returned, fun column sampled =>
          (all column sampled).imp fun _ ⟨member, same, checks⟩ =>
            ⟨member, same, valid (funext fun after => absurd after gloas) checks⟩⟩
    · simp only [same, ↓reduceIte] at found
      exact holds found verified
  | attestation _ attested holds =>
    exact (kept (.of_onAttestation attested) (onAttestation_payloads attested) found
      verified).elim holds
  | attesterSlashing _ slashed holds =>
    exact (kept (.of_onAttesterSlashing slashed) (onAttesterSlashing_payloads slashed) found
      verified).elim holds
  | payloadAttestation _ voted holds =>
    obtain ⟨_, _, same⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
    exact (kept (.of_onPayloadAttestationMessage voted) (by rw [same]) found
      verified).elim holds
  | @envelope _ _ _ _ gloas _ earlier allow accepted holds =>
    have found := (QuietStep.of_onExecutionPayloadEnvelope accepted).blocks ▸ found
    rcases (onExecutionPayloadEnvelope_isPayloadVerified_iff accepted root).mp (verified gloas) with
      old | rfl
    · exact holds found fun _ => old
    · -- The handler checked the columns against the bid in the state, which is that of the block.
      obtain ⟨_, held, -⟩ := onExecutionPayloadEnvelope_ok accepted
      have bid := earlier.reachable.blockState_latestBid found held other gloas
      obtain ⟨sidecars, returned, all⟩ := onExecutionPayloadEnvelope_sampled held
        (by simpa [BeaconApi.blockCommitments, BeaconBlock.bidCommitments, gloas, bid] using blobs)
        accepted
      rw [bid] at all
      exact ⟨_, allow, sidecars, returned, fun column sampled =>
        (all column sampled).imp fun _ ⟨member, same, checks⟩ => ⟨member, same, valid rfl checks⟩⟩

/-- **For each item that a node serves, its sources returned a valid sidecar of that column.**

Each listed block in the range must be a known block at its slot, with blobs, not the anchor.

From Gloas the store must also have verified its payload.

Each allowed source with columns for it must sample each requested column that the node holds. -/
theorem _root_.EthLib.Consensus.Store.ReachableWithSources.sampled_of_serveColumnsByRange
    {history : ColumnHistory} {request : DataColumnSidecarsByRangeRequest preset}
    {items : List ResponseSidecar}
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    -- The handlers build the store from the anchor, with allowed sources.
    (reached : Store.ReachableWithSources config allowed anchorState anchorBlock store)
    -- The store knows each listed block in the range of the request, at the listed slot.
    --
    -- The block is not the anchor block, it has blobs, and from Gloas its payload is verified.
    (listed : ∀ entry ∈ history.blocks, InCountRange request.startSlot request.count entry.1 →
      ∃ block, store.blocks[entry.2]? = some ⟨fork, block⟩ ∧ block.slot = entry.1 ∧
        block ≠ anchorBlock ∧ BeaconApi.blockCommitments block ≠ [] ∧
          (.glamsterdam ≤ fork → store.isPayloadVerified entry.2 = true))
    -- Take allowed sources that return columns for such a block.
    --
    -- They sample for it each requested column that the node holds.
    (covers : ∀ entry ∈ history.blocks, InCountRange request.startSlot request.count entry.1 →
      ∀ sources, allowed sources → ∀ sidecars, sources.columns entry.2 = some sidecars →
        ∀ column ∈ request.columns.data, column ∈ history.columns →
          column ∈ sources.sampled entry.2)
    -- The node answers the request with these items.
    (served : serveColumnsByRange config history request = .sidecars items) :
    -- The store knows the block of each item, at the slot of the item.
    ∀ item ∈ items, ∃ block, store.blocks[item.blockRoot]? = some ⟨fork, block⟩ ∧
      block.slot = item.slot ∧
      -- Some allowed sources return columns for that block.
      ∃ sources, allowed sources ∧ ∃ sidecars, sources.columns item.blockRoot = some sidecars ∧
        -- One of these has the index of the item, and is valid for the block.
        ∃ sidecar ∈ sidecars, sidecar.index = item.index ∧
          columnsValid config sources.setup item.blockRoot #[sidecar] block.bidCommitments =
            true := by
  intro item member
  unfold serveColumnsByRange at served
  split at served
  · cases served
  cases served
  -- The item names a listed block in the range, and a requested column that the node holds.
  obtain ⟨joined, held⟩ := List.mem_filter.mp member
  obtain ⟨inRange, requested⟩ := ColumnJoin.mem_joinColumnSidecars.mp joined
  have entry := Serving.itemsInRange_sublist.subset inRange
  have inside := Serving.inCountRange_of_mem_itemsInRange inRange
  obtain ⟨block, found, slot, other, blobs, verified⟩ := listed _ entry inside
  obtain ⟨sources, allow, sidecars, returned, all⟩ :=
    reached.sampled_of_block fulu found other blobs verified
  exact ⟨block, found, slot, sources, allow, sidecars, returned,
    all _ (covers _ entry inside sources allow sidecars returned _ requested
      (of_decide_eq_true held))⟩

/-- The chain of a fork choice node gives a list of blocks to serve columns from.

The list has the blocks of the chain above the anchor block that have blobs.

From Gloas it leaves out a block whose payload the chain skipped, which a caller may still list. -/
theorem _root_.EthLib.Consensus.Store.ReachableAt.getAncestorRoots_columnBlocks
    {node : ForkChoiceNode} {anchorRoot : Root} {head : BeaconBlock preset fork}
    -- The anchor block slot does not exceed the anchor state slot.
    --
    -- The theorems on the chain of a store need this premise, and this theorem passes it on.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is reachable from the anchor state and anchor block.
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    -- The anchor block hashes to `anchorRoot`.
    (anchorRooted : SszType.hashTreeRoot anchorBlock = .ok anchorRoot)
    -- The store knows the block of the node.
    (found : store.blocks[node.root]? = some ⟨fork, head⟩)
    -- From Gloas, when the node is full, the store has verified the payload of its block.
    (full : .glamsterdam ≤ fork → node.payloadStatus = .full →
      store.isPayloadVerified node.root = true) :
    -- The walk from the node back to the anchor block lists the roots `above`, oldest first.
    ∃ (above : List Root) (blocks : List (Slot × Root)),
      store.getAncestorRoots node.root anchorRoot = .ok above ∧
      -- The slots increase along the list `blocks`.
      blocks.Pairwise (fun a b => a.1 < b.1) ∧
      -- The list has a slot and a root exactly when the walk passes the root and two facts hold.
      (∀ slot root, (slot, root) ∈ blocks ↔ root ∈ above ∧
        -- The block at that root has the slot, and it has at least one blob.
        (∃ block, store.blocks[root]? = some ⟨fork, block⟩ ∧ block.slot = slot ∧
          BeaconApi.blockCommitments block ≠ []) ∧
        -- From Gloas, the payload of that block is part of the chain of the node.
        (.glamsterdam ≤ fork →
          store.isAncestor fork node { root, payloadStatus := .full } = .ok true)) ∧
      -- The store knows each listed block at its slot, and the block is not the anchor block.
      ∀ entry ∈ blocks, ∃ block, store.blocks[entry.2]? = some ⟨fork, block⟩ ∧
        block.slot = entry.1 ∧ block ≠ anchorBlock ∧
          -- The block has at least one blob, and from Gloas the store has verified its payload.
          BeaconApi.blockCommitments block ≠ [] ∧
            (.glamsterdam ≤ fork → store.isPayloadVerified entry.2 = true) := by
  classical
  obtain ⟨above, walked, elems, -, ascending, -⟩ :=
    reachable.getAncestorRoots_chain anchorSlot anchorRooted found
  obtain ⟨higher, slots⟩ := List.pairwise_cons.mp (Validity.pairwise_of_slotsAscending ascending)
  let listed : ResponseBlock → Prop := fun b =>
    (∃ block, store.blocks[b.root]? = some ⟨fork, block⟩ ∧
      BeaconApi.blockCommitments block ≠ []) ∧
      (.glamsterdam ≤ fork →
        store.isAncestor fork node { root := b.root, payloadStatus := .full } = .ok true)
  have listedIff : ∀ slot root,
      (slot, root) ∈ (above.filter listed).map (fun b => (b.slot, b.root)) ↔
      root ∈ above.map ResponseBlock.root ∧
        (∃ block, store.blocks[root]? = some ⟨fork, block⟩ ∧ block.slot = slot ∧
          BeaconApi.blockCommitments block ≠ []) ∧
        (.glamsterdam ≤ fork →
          store.isAncestor fork node { root, payloadStatus := .full } = .ok true) := by
    intro slot root
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨b, ⟨mem, ⟨block, known, blobs⟩, onChain⟩, rfl, rfl⟩
      obtain ⟨_, held, -, slot, -⟩ := elems b mem
      obtain rfl := eq_of_heq (Forked.mk.inj (Option.some.inj
        ((blockAt_ok_iff.mp held).symm.trans known))).2
      exact ⟨⟨b, mem, rfl⟩, ⟨_, known, slot.symm, blobs⟩, onChain⟩
    · rintro ⟨⟨b, mem, rfl⟩, ⟨block, known, rfl, blobs⟩, onChain⟩
      obtain ⟨_, held, -, slot, -⟩ := elems b mem
      obtain rfl := eq_of_heq (Forked.mk.inj (Option.some.inj
        ((blockAt_ok_iff.mp held).symm.trans known))).2
      exact ⟨b, ⟨mem, ⟨_, known, blobs⟩, onChain⟩, slot, rfl⟩
  refine ⟨above.map ResponseBlock.root, (above.filter listed).map (fun b => (b.slot, b.root)),
    walked, List.pairwise_map.mpr (slots.filter _), listedIff, ?_⟩
  rintro ⟨slot, root⟩ member
  obtain ⟨passed, ⟨block, known, rfl, blobs⟩, onChain⟩ := (listedIff slot root).mp member
  obtain ⟨b, mem, rfl⟩ := List.mem_map.mp passed
  obtain ⟨_, held, -, slot, -⟩ := elems b mem
  obtain rfl := eq_of_heq (Forked.mk.inj (Option.some.inj
    ((blockAt_ok_iff.mp held).symm.trans known))).2
  refine ⟨_, known, rfl, fun same => ?_, blobs, fun gloas => ?_⟩
  · -- The blocks of the walk are at higher slots than the anchor block.
    exact UInt64.lt_irrefl _ (same ▸ slot ▸ higher b mem)
  · -- The store has verified the payload of each full ancestor below the node.
    by_cases itself : node = { root := b.root, payloadStatus := .full }
    · subst itself
      exact full gloas rfl
    · exact reachable.isPayloadVerified_of_isAncestor_full gloas anchorSlot (onChain gloas) itself

end EthLib.Consensus.Proofs.ReqResp.ColumnServing
