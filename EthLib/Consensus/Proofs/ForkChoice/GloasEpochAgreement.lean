module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestHeads
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SourceWindowMargin
import EthLib.Consensus.Proofs.ForkChoice.HonestEquivocators
import EthLib.Consensus.Proofs.ForkChoice.HonestProposalHead
import EthLib.Consensus.Proofs.HonestAggregation

/-!
# Proofs: from Gloas, one slot of agreement fixes the epoch

From Gloas, take honest heads that agree on a block at the attestation deadline of its slot.

That slot starts an epoch, and the block stays viable in honest stores.

Opposing votes and the boost also stay lighter than the honest votes of recent duties.

Then honest heads stay on the block for the epoch, and the epoch's honest finality votes target it.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Execution

open EthLib EthLib.Consensus EthLib.Consensus.Models.Network Base Uint64
  Serialization.Ssz

section Support

variable {preset : Preset} {fork : Fork} {config : Config}

/-- From Gloas, counted votes that outweigh the opposing votes and the boost keep the head below. -/
private theorem isAncestor_getHead_of_support {store : Store preset} (lower : store.ParentsBelow)
    {state : BeaconState preset fork} {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    {root : Root}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The registry of the justified state can be indexed.
    (indexable : state.RegistryIndexable)
    -- The justified state decides which votes count.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, state⟩)
    -- The store computes its viable nodes.
    (tree : store.getFilteredNodeTree config fork = .ok nodes)
    -- The pending node of the block at `root` is viable.
    (viable : ({ root } : ForkChoiceNode) ∈ nodes)
    -- The store holds that block.
    {block : ForkedBeaconBlock preset} (known : store.blocks[root]? = some block)
    -- The store's current slot is `current`.
    {current : Slot} (currentOk : store.getCurrentSlot config = .ok current)
    -- The block is from a slot before the current one.
    (early : block.slot < current) (S : Finset ValidatorIndex)
    -- Each validator of `S` supports that pending node.
    (counted : ∀ v ∈ S, v ∈ store.supportersOf fork state { root })
    -- Their stake outweighs the boost and the conflicting votes of the validators outside `S`.
    (light : Models.stake (balanceAt state)
        (Models.ForkChoice.conflicting (Store.nodeTree lower fork) (Store.voters state)
          (store.latestNode fork ·.toUInt64) (some root, none) \ S.image UInt64.toNat) +
        store.boostScoreOfGloas config fork <
      Models.stake (fun v => balanceAt state v.toNat) S)
    -- The store's head is `head`.
    (found : store.getHead config fork = .ok head) :
    -- The head descends from that pending node.
    store.isAncestor fork head { root } = .ok true := by
  classical
  have image : Models.stake (fun v => balanceAt state v.toNat) S =
      Models.stake (balanceAt state) (S.image UInt64.toNat) := by
    unfold Models.stake
    rw [Finset.sum_image fun a _ b _ eq => UInt64.toNat_inj.mp eq]
  -- A counted validator is an active voter whose latest node is at or below the pending node.
  have each : ∀ v ∈ S, v.toNat ∈ Store.voters state ∧ ∃ node,
      store.latestNode fork v.toNat.toUInt64 = some node ∧
        (Store.nodeTree lower fork).Ancestor (some root, none) node := by
    intro v inS
    have supports := counted v inS
    obtain ⟨message, supportedNode, latest, honest, supportedOk, descends⟩ :=
      store.exists_of_voteCountsFor (Store.voteCountsFor_of_mem_supportersOf supports)
    simp only [Store.supportersOf, List.mem_toFinset, List.mem_map, List.mem_filter] at supports
    obtain ⟨entry, ⟨inside, -⟩, same⟩ := supports
    obtain ⟨validator, foundV, active, slashed⟩ :=
      (mem_unslashedActiveBalances_iff indexable).mp
        (List.mem_map.mpr ⟨entry, inside, same⟩)
    refine ⟨?_, supportedNode.toModel, ?_,
      (Store.isAncestor_iff_of_gloas (lower := lower) gloas known descends).mp rfl⟩
    · simp only [Store.voters, Finset.mem_filter, Finset.mem_range]
      exact ⟨(Array.getElem?_eq_some_iff.mp foundV).1, by
        simp [Store.counts, foundV, active, slashed]⟩
    · have same : v.toNat.toUInt64 = v := UInt64.ofNat_toNat
      rw [same]
      simpa [Store.latestNode, latest, supportedOk, Except.toOption] using honest
  -- No validator of `S` votes against the block, so all conflicting votes come from outside.
  have against : store.stakeAgainstNode fork lower state root = Models.stake (balanceAt state)
      (Models.ForkChoice.conflicting (Store.nodeTree lower fork) (Store.voters state)
        (store.latestNode fork ·.toUInt64) (some root, none) \ S.image UInt64.toNat) := by
    unfold Store.stakeAgainstNode
    rw [Finset.sdiff_eq_self_of_disjoint]
    refine Finset.disjoint_right.mpr fun i member conflict => ?_
    obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨-, node, latest, below⟩ := each v inS
    obtain ⟨-, m, found, -, notBelow⟩ := Finset.mem_filter.mp conflict
    simp only [latest, Option.some.injEq] at found
    exact notBelow (found ▸ below)
  exact Store.isAncestor_getHead_of_stakeAgainstNode_add_lt_of_gloas lower gloas stateOk tree
    viable known currentOk early
    (fun i member => by obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp member; exact (each v inS).1)
    (fun i member => by obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp member; exact (each v inS).2)
    (image ▸ against ▸ light) found

end Support

section Agreement

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- The latest vote of an honest validator counts for a block that its heads descend from.

Only the heads at the attestation deadlines of its own votes are read. -/
private theorem counted_of_latest {anchor : Store preset}
    -- The anchor state and block build the anchor store.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts from the anchor store.
    (start : ∀ u ∈ J, e.start u = anchor) {last : ℕ}
    -- The voter `v` and the receiver `w` are honest.
    {v w : ValidatorIndex} (honest : v ∈ J) (receiver : w ∈ J) {k : ℕ}
    {message : LatestMessage fork}
    -- At event `k`, the receiver holds `message` as the latest one of `v`.
    (latest : ((e.world k).state w).latestMessages[v]? = some ⟨fork, message⟩)
    -- The receiver does not mark `v` as equivocating.
    (counted : v ∉ ((e.world k).state w).equivocatingIndices)
    -- The receiver's store is up to date at event `k`.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- Event `k` happens by `last`.
    (bounded : (e.world k).time ≤ last)
    -- The fork's attestation deadline is `due` into the slot.
    {due : UInt64} (dueOk : getAttestationDueMs config fork = .ok due)
    -- That deadline is before the end of the slot.
    (inSlot : due < config.SLOT_DURATION_MS)
    {slot : Slot}
    -- Each signed origin of the message is of `slot` or later.
    (fresh : ∀ (attestation : Attestation preset fork) (signedIn : Message preset fork),
      message = LatestMessage.ofAttestation attestation → signedIn ∈ (e.world k).view w →
      (v, attestation.data) ∈ statements config checks anchorState anchorBlock signedIn →
      slot ≤ attestation.data.slot) {root : Root}
    -- At each deadline from `slot` until before event `k`, the voter's head is on `root`.
    (safe : ∀ s, slot ≤ s → ∀ n head,
      IsAttestationDeadline fork config genesisTimeMs s (e.world n).time →
      (e.world n).time < (e.world k).time →
      UpToDate config checks sources (e.world n).time ((e.world n).view v)
        ((e.world n).state v) →
      ((e.world n).state v).getHead config fork = .ok head →
      ((e.world n).state v).isAncestor fork head { root } = .ok true)
    {rootBlock : ForkedBeaconBlock preset}
    -- The receiver holds the block at `root`.
    (known : ((e.world k).state w).blocks[root]? = some rootBlock)
    -- That block is at or after the anchor block's slot.
    (aboveAnchor : anchorBlock.slot ≤ rootBlock.slot) {state : BeaconState preset fork}
    -- The voter is active and unslashed in `state`.
    (active : v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset)
    -- By `last`, honest stores hold the same block at each root.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
      ∀ (r : Root) (left right : ForkedBeaconBlock preset),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right) :
    -- The receiver counts `v` among the supporters of the pending node of `root`.
    v ∈ ((e.world k).state w).supportersOf fork state { root } := by
  obtain ⟨attestation, m, seen, originEq, signed, origin⟩ :=
    e.exists_signed_origin_of_latestMessages anchored start receiver latest
  obtain rfl : message = LatestMessage.ofAttestation attestation :=
    eq_of_heq (Forked.mk.inj originEq).2
  obtain ⟨n, earlier, duty⟩ :=
    e.exists_maySign_of_signed (e.view_subset_sent k w seen) signed honest
  obtain ⟨committee, _, deadline, genesis, current, honestData, _⟩ := duty
  obtain ⟨startTime, due', startOk, dueOk', timeEq⟩ := deadline
  have dueEq := Except.ok.inj (dueOk'.symm.trans dueOk)
  subst due'
  obtain ⟨head, block, headState, headState', headOk, _, _, _, made⟩ := honestData
  have before : (e.world n).time < (e.world k).time := by
    apply lt_of_le_of_ne (e.monotone_time earlier.le)
    intro sameTime
    have genesisEq := e.genesisTimeMs_eq_of_honest start honest genesis receiver k
    have sameClock : ((e.world k).state w).timeMs = ((e.world n).state v).timeMs :=
      UInt64.toNat_inj.mp (upToDate.1.trans (sameTime.symm.trans current.1.symm))
    have slotOk : ((e.world k).state w).getCurrentSlot config =
        .ok attestation.data.slot := by
      unfold Store.getCurrentSlot
      rw [genesisEq, sameClock]
      exact mapError_ok_iff.mpr (computeSlotAtTimeMs_inside startOk
        (current.1.trans timeEq) inSlot)
    obtain ⟨slot, slotOk', past⟩ := origin.past
    have eq := Except.ok.inj (slotOk'.symm.trans slotOk)
    subst slot
    exact UInt64.lt_irrefl _ past
  obtain ⟨_, _, _, dataRoot, _, _⟩ := getAttestationData_eq_ok_iff.mp made
  -- The honest signer then chose its head inside the safe interval.
  have supported := safe _ (fresh attestation m rfl seen signed) n head
    ⟨startTime, due, startOk, dueOk, timeEq⟩ before current headOk
  obtain ⟨sourceBlock, sourceKnown⟩ :
      ∃ b, ((e.world n).state v).blocks[root]? = some b := by
    unfold Store.isAncestor at supported
    simp only [bind_ok_iff] at supported
    obtain ⟨b, found, _⟩ := supported
    exact ⟨b, Store.block_ok_iff.mp found⟩
  have sameBlock := agree v honest w receiver n k
    ((e.monotone_time earlier.le).trans bounded) bounded root sourceBlock rootBlock sourceKnown
    known
  subst sourceBlock
  have reached := e.reachable
    (fun u hu => (start u hu) ▸ Store.ReachableAt.anchor anchored) k w receiver
  obtain ⟨tip, tipKnown, _⟩ := origin.voted
  have descends := Store.isAncestor_of_same_blocks reached
    (agree v honest w receiver n k ((e.monotone_time earlier.le).trans bounded) bounded)
    sourceKnown aboveAnchor ⟨tip, dataRoot ▸ tipKnown⟩ supported
  -- The voter's head is the voted block; from Gloas only its root counts toward a pending node.
  have votedDescends : ((e.world k).state w).isAncestor fork
      { root := attestation.data.beaconBlockRoot } { root } = .ok true := by
    by_cases gloas : .glamsterdam ≤ fork
    · rw [Store.isAncestor_head_pending gloas] at descends
      simpa [dataRoot] using descends
    · have pending := Store.getHead_pending (Nat.lt_of_not_le gloas) headOk
      have headEq : head = { root := attestation.data.beaconBlockRoot } := by
        cases head
        simp_all
      rwa [headEq] at descends
  obtain ⟨supported, supportedOk⟩ := Store.getSupportedNode_exists (fork := fork)
    (message := ⟨fork, LatestMessage.ofAttestation attestation⟩) tipKnown
  have check : ((e.world k).state w).voteCountsFor fork { root } v = true := by
    apply Store.voteCountsFor_of_check _ latest (by simpa using counted)
    simp only [supportedOk, bind, Except.bind]
    rw [Store.isAncestor_getSupportedNode supportedOk]
    exact votedDescends
  simp only [List.mem_toFinset, List.mem_map] at active
  obtain ⟨entry, member, eq⟩ := active
  simp only [Store.supportersOf, List.mem_toFinset, List.mem_map, List.mem_filter]
  exact ⟨entry, ⟨member, eq ▸ check⟩, eq⟩

/-- From Gloas, one agreed deadline fixes the chain and the honest votes of an epoch.

It assumes that the block stays viable and that the boost and opposing votes stay lighter.

The second is a condition on each store at each time, not a bound on Byzantine stake.

Otherwise two honest stores collide on a root, or direct-safety evidence appears. -/
theorem gloas_epoch_agreement {Δ last : ℕ}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- Synchrony `Δ`, timely votes, positive slots, and block and prompt assumptions up to `last`.
    (dutyCtx : DutyCtx (e := e) Δ last)
    -- Honest duties due by `last` produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) last) {anchor : Store preset}
    -- Every honest store starts at the anchor store, whose block starts an epoch.
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- Up to `last`, up-to-date honest justified checkpoints after the anchor's have honest signers.
    (signed : JustifiedHonestlySigned (e := e) anchor.justifiedCheckpoint.epoch 0 last)
    -- Up to `last`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) last)
    -- Up to `last`, honest stores do not hold the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) last)
    -- Up to `last`, the current epoch of each honest store is at most the horizon.
    {horizon : Epoch} (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- The preset meets the conditions of the direct-safety proof.
    (parameters : DirectSafety.Parameters preset)
    -- The genesis state `g` is built from deposits.
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    -- A run reaches the anchor state from `g`.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- From PQ, no two keys that the run to the anchor deposited collide.
    (keys : .pq ≤ fork → ¬ LegacyKeyCollision pre.legacyKeys)
    -- Up to `last`, every held honest state is before the next fork.
    (heldEarly : HeldStatesBeforeUpgrade (e := e) last)
    -- Up to `last`, every run to a held honest state meets the direct-safety stake floor.
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    -- Up to `last`, every eligible held honest state meets the terminal stake floor.
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    -- The registry, the committee windows and the shuffle rounds fit their bounds.
    (fit : config.CommitteeWindowsFit preset)
    -- The registry of the anchor leaves room for the deposits up to the horizon.
    (room : AnchorRegistryRoom preset anchorState horizon)
    -- The slot `slot` is the first slot of `epoch`.
    {epoch : Epoch} {slot : Slot} (firstSlot : computeStartSlotAtEpoch preset epoch = .ok slot)
    -- That slot is after the anchor block.
    (afterAnchor : anchorBlock.slot < slot)
    -- The execution has started by `voteTime`.
    {voteTime : ℕ} (started : e.startTime ≤ voteTime)
    -- The time `voteTime` is the attestation deadline of `slot`.
    (deadline : IsAttestationDeadline fork config genesisTimeMs slot voteTime)
    -- The next slot is `next`.
    {next : Slot} {nextStart : UInt64} (nextOk : addChecked slot 1 = .ok next)
    -- The next slot starts at `nextStart`.
    (nextStartOk : computeTimeAtSlotMs config genesisTimeMs next = .ok nextStart)
    -- The period ends at `final`, by `last`.
    {final : ℕ} (inside : final ≤ last)
    -- Each attestation deadline of the epoch is by `final`.
    (whole : ∀ s time, computeEpochAtSlot preset s = epoch →
      IsAttestationDeadline fork config genesisTimeMs s time → time ≤ final)
    -- At that one deadline, each up-to-date honest head descends from `root`.
    {root : Root} (voted : HonestHeadsCover (e := e) root voteTime (voteTime + 1))
    -- By `last`, an honest store holds the block at `root`, and that block is of `slot`.
    (atFirst : ∃ u ∈ J, ∃ j block, (e.world j).time ≤ last ∧
      ((e.world j).state u).blocks[root]? = some ⟨fork, block⟩ ∧ block.slot = slot)
    -- From the next slot to `final`, the block is viable or below the justified block.
    (viable : RootViable (e := e) root nextStart.toNat final)
    -- In each up-to-date honest store of the period, some honest voters outweigh all others.
    (light : ∀ w ∈ J, ∀ k, nextStart.toNat ≤ (e.world k).time → (e.world k).time ≤ final →
      UpToDate config checks sources (e.world k).time ((e.world k).view w)
        ((e.world k).state w) →
      ∀ (state : BeaconState preset fork) (lower : ((e.world k).state w).ParentsBelow),
        ((e.world k).state w).checkpointState ((e.world k).state w).justifiedCheckpoint =
          .ok ⟨fork, state⟩ →
        ∃ voters : Finset ValidatorIndex,
          -- Each voter is honest, active and unslashed, and its duty's slot has ended.
          (∀ v ∈ voters, v ∈ J ∧ v ∈ (unslashedActiveBalances state).map (·.1) ∧
            ∃ duty after committee afterStart, slot ≤ duty ∧
              assignment.committee v duty = some committee ∧ addChecked duty 1 = .ok after ∧
              computeTimeAtSlotMs config genesisTimeMs after = .ok afterStart ∧
              afterStart.toNat ≤ (e.world k).time) ∧
          -- The votes against the block from outside `voters`, plus the boost, weigh less.
          Models.stake (balanceAt state)
              (Models.ForkChoice.conflicting (Store.nodeTree lower fork) (Store.voters state)
                (((e.world k).state w).latestNode fork ·.toUInt64) (some root, none) \
                voters.image UInt64.toNat) +
              ((e.world k).state w).boostScoreOfGloas config fork <
            Models.stake (fun v => balanceAt state v.toNat) voters) :
    -- From the next slot to `final`, each up-to-date honest head descends from `root`.
    (HonestHeadsCover (e := e) root nextStart.toNat (final + 1) ∧
      -- Each honest finality vote of the epoch targets the block, sourced from the block's state.
      (∀ v ∈ J, ∀ i, (e.world i).time ≤ last → ∀ message ∈ (e.world i).sent, ∀ data,
        (v, data) ∈ statements config checks anchorState anchorBlock message →
        computeEpochAtSlot preset data.slot = epoch →
        data.target = { epoch := epoch, root := root } ∧
        -- The signer holds the state of the block by `last`.
        (∃ j rootState, (e.world j).time ≤ last ∧
          ((e.world j).state v).blockStates[root]? = some ⟨fork, rootState⟩) ∧
        -- Each honest copy of that state has the vote's source as its justified checkpoint.
        ∀ u ∈ J, ∀ j rootState, (e.world j).time ≤ last →
          ((e.world j).state u).blockStates[root]? = some ⟨fork, rootState⟩ →
          data.source = rootState.currentJustifiedCheckpoint) ∧
      -- By `last`, no up-to-date honest justified checkpoint is another one of the epoch.
      ∀ w ∈ J, ∀ k, (e.world k).time ≤ last →
        UpToDate config checks sources (e.world k).time ((e.world k).view w)
          ((e.world k).state w) →
        ((e.world k).state w).justifiedCheckpoint.epoch = epoch →
        ((e.world k).state w).justifiedCheckpoint = { epoch := epoch, root := root }) ∨
    -- Or two honest stores collide on a root by `last`.
    HonestCollision (e := e) last ∨
    -- Or an honest store has two runs from the anchor that give direct-safety evidence.
    HistoricalDirectSafetyEvidence (e := e) pre last := by
  have ⟨anchored, anchorEq, anchorBoundary, start⟩ := anchorCtx
  have anchorSlot : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq anchorEq
  have ⟨sync, slots, admitted, fits, prompt⟩ := dutyCtx
  have noKeys : ¬ LegacyKeyCollision pre.legacyKeys := by
    by_cases pq : .pq ≤ fork
    · exact keys pq
    · exact pre.not_legacyKeyCollision_of_lt_pq (Nat.lt_of_not_le pq)
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  rcases e.justifiedState_or_evidence (keys := noKeys) dutyCtx votes anchorCtx signed roots absent
      bounded parameters genesis pre heldEarly enough terminal with states | rest
  swap
  · exact .inr rest
  rcases e.blocksAgree_or_collision last with agree | collision
  swap
  · exact .inr (.inl collision)
  by_cases clash : HonestCollision (e := e) last
  · exact .inr (.inl clash)
  by_cases evidence : HistoricalDirectSafetyEvidence (e := e) pre last
  · exact .inr (.inr evidence)
  have dutyCtxUpTo : ∀ t ≤ last, DutyCtx (e := e) Δ t := fun t le =>
    ⟨sync, slots, fun a ha b hb i j lt => admitted a ha b hb i j (lt.trans le), fits,
      fun w hw s st ok from' to' => prompt w hw s st ok from' (to'.trans le)⟩
  have ⟨slotStart, due, slotStartOk, dueOk, voteEq⟩ := deadline
  have dueLt : due < config.SLOT_DURATION_MS :=
    fits.due_lt_slot nextOk slotStartOk nextStartOk dueOk
  have nextVal : next.toNat = slot.toNat + 1 := by simpa using (addChecked_ok_iff.mp nextOk).2
  have anchorEmpty := Store.getForkchoiceStore_equivocatingIndices anchored
  -- By induction on time, each up-to-date honest head of the period is on the block.
  have main : ∀ t, ∀ w ∈ J, ∀ k, (e.world k).time = t → nextStart.toNat ≤ (e.world k).time →
      (e.world k).time ≤ final →
      UpToDate config checks sources (e.world k).time ((e.world k).view w)
        ((e.world k).state w) →
      ∀ head, ((e.world k).state w).getHead config fork = .ok head →
        ((e.world k).state w).isAncestor fork head { root } = .ok true := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
    intro w receiver k atTime from' finalK ready head headOk
    have lastK := finalK.trans inside
    have ⟨justified, justifiedOk⟩ := states w receiver k lastK ready
    have unknown := absent w receiver k lastK
    have fw := e.forwardReachable
      (fun u hu => (start u hu) ▸ Store.ForwardReachable.anchor anchored) k w receiver
    have reach := fw.reachable
    have lower := reach.parentsBelow anchorSlot unknown
    obtain ⟨-, nodes, tree⟩ := e.filteredTree_of_justifiedState anchored start sound slots
      anchorSlot anchorBoundary fit.seeds (by have := parameters.lookahead; omega) receiver k
      unknown justifiedOk
    have coverage := viable w receiver k nodes from' finalK ready tree
    by_cases covered : ((e.world k).state w).isAncestor fork
        { root := ((e.world k).state w).justifiedCheckpoint.root } { root } = .ok true
    · have read := covered
      unfold Store.isAncestor at read
      simp only [bind_ok_iff] at read
      obtain ⟨b, held, -⟩ := read
      have held := Store.block_ok_iff.mp held
      obtain ⟨_, justifiedHeld, _⟩ := Store.slot_le_of_isAncestor held covered
      exact Store.isAncestor_trans justifiedHeld held (Store.isAncestor_getHead headOk) covered
    have inTree := coverage.resolve_left covered
    obtain ⟨-, ⟨rootBlock, known⟩, -⟩ := Store.filterNodeTree_mem tree _ inTree
    have chain := (e.finalizedFamily_or_historical_evidence anchored start sound anchorEq
      anchorBoundary slots bounded roots absent parameters genesis pre noKeys heldEarly enough
      terminal receiver lastK).resolve_right evidence
    have rootFinal := (rootFinal_or_justified_covers anchored start anchorEq
      chain receiver lastK lower known tree coverage).resolve_left covered
    have indexable := ((e.honestRegistries_of_room slots gloas anchored start anchorSlot sound
      bounded room) w receiver k lastK).2 justified justifiedOk |>.indexable
    obtain ⟨S, duties, weigh⟩ := light w receiver k from' finalK ready justified lower justifiedOk
    -- An honest head at a deadline since `slot` and before this event is on the block.
    have safe : ∀ v ∈ J, ∀ s, slot ≤ s → ∀ n head,
        IsAttestationDeadline fork config genesisTimeMs s (e.world n).time →
        (e.world n).time < (e.world k).time →
        UpToDate config checks sources (e.world n).time ((e.world n).view v)
          ((e.world n).state v) →
        ((e.world n).state v).getHead config fork = .ok head →
        ((e.world n).state v).isAncestor fork head { root } = .ok true := by
      intro v honest s le n head ⟨st, d, stOk, dOk, eq⟩ lt readyN headN
      cases dueOk.symm.trans dOk
      by_cases same : s = slot
      · subst same
        cases slotStartOk.symm.trans stOk
        exact voted voteTime (Nat.le_refl _) (Nat.lt_succ_self _) v honest n head (by omega) readyN
          headN
      · have above : next ≤ s := by
          rw [UInt64.le_iff_toNat_le] at le ⊢
          have : s.toNat ≠ slot.toNat := fun h => same (UInt64.toNat_inj.mp h)
          omega
        obtain ⟨st', stOk', -, stLe⟩ := exists_timeAtSlotMs_of_le above stOk
        cases nextStartOk.symm.trans stOk'
        have := UInt64.le_iff_toNat_le.mp stLe
        exact ih _ (by omega) v honest n rfl (by omega) (by omega) readyN head headN
    obtain ⟨now, nowOk, early⟩ : ∃ now, ((e.world k).state w).getCurrentSlot config = .ok now ∧
        rootBlock.slot < now := by
      obtain ⟨v, inS⟩ : S.Nonempty := by
        rcases S.eq_empty_or_nonempty with empty | some
        · subst empty
          simp [Models.stake] at weigh
        · exact some
      obtain ⟨honest, -, duty, after, committee, afterStart, dutyLe, assigned, afterOk,
        afterStartOk, ended⟩ := duties v inS
      have dutyLt : duty.toNat + 1 = after.toNat := by
        simpa using (addChecked_ok_iff.mp afterOk).2.symm
      obtain ⟨dutyStart, dutyStartOk, -, -⟩ := exists_timeAtSlotMs_of_le
        (UInt64.le_iff_toNat_le.mpr (by omega : duty.toNat ≤ after.toNat)) afterStartOk
      obtain ⟨slotStart', slotStartOk', -, startLe⟩ :=
        exists_timeAtSlotMs_of_le dutyLe dutyStartOk
      cases slotStartOk.symm.trans slotStartOk'
      have startLe := UInt64.le_iff_toNat_le.mp startLe
      have arrives := fits.2 duty after dutyStart due afterStart afterOk dutyStartOk dueOk
        afterStartOk
      have dutyDeadline : IsAttestationDeadline fork config genesisTimeMs duty
          (dutyStart.toNat + due.toNat) := ⟨dutyStart, due, dutyStartOk, dueOk, rfl⟩
      obtain ⟨n, attestation, indexed, vote, -⟩ := votes v honest duty committee _ assigned
        dutyDeadline (by omega) (by omega)
      have voteTimeEq := vote.atTime
      obtain ⟨-, -, head', block', headOk', blockHeld, -, blockLe⟩ :=
        vote.data_head anchored anchorSlot start honest dutyDeadline dueOk dueLt
      have onRoot := safe v honest duty dutyLe n head' (voteTimeEq ▸ dutyDeadline) (by omega)
        (voteTimeEq.symm ▸ vote.upToDate) headOk'
      obtain ⟨sourceBlock, sourceKnown⟩ :
          ∃ b, ((e.world n).state v).blocks[root]? = some b := by
        unfold Store.isAncestor at onRoot
        simp only [bind_ok_iff] at onRoot
        obtain ⟨b, held, _⟩ := onRoot
        exact ⟨b, Store.block_ok_iff.mp held⟩
      cases agree v honest w receiver n k (by omega) lastK root sourceBlock rootBlock sourceKnown
        known
      obtain ⟨headBlock, headHeld, rootLe⟩ := Store.slot_le_of_isAncestor sourceKnown onRoot
      cases blockHeld.symm.trans headHeld
      obtain ⟨now, nowOk, afterLe⟩ : ∃ now, ((e.world k).state w).getCurrentSlot config =
          .ok now ∧ after ≤ now := by
        have afterSlot : computeSlotAtTimeMs config genesisTimeMs afterStart = .ok after :=
          computeSlotAtTimeMs_computeTimeAtSlotMs slots afterStartOk
        have clock : afterStart ≤ ((e.world k).state w).timeMs := by
          rw [UInt64.le_iff_toNat_le, ready.1]
          exact ended
        obtain ⟨now, nowOk, le⟩ := exists_computeSlotAtTimeMs_of_le clock afterSlot
        refine ⟨now, ?_, le⟩
        unfold Store.getCurrentSlot
        rw [e.genesisTimeMs_eq_of_honest start honest vote.genesis receiver k]
        exact mapError_ok_iff.mpr nowOk
      refine ⟨now, nowOk, UInt64.lt_iff_toNat_lt.mpr ?_⟩
      have := UInt64.le_iff_toNat_le.mp rootLe
      have := UInt64.le_iff_toNat_le.mp blockLe
      have := UInt64.le_iff_toNat_le.mp afterLe
      omega
    refine isAncestor_getHead_of_support lower gloas indexable justifiedOk tree inTree known
      nowOk early S (fun v inS => ?_) weigh headOk
    obtain ⟨honest, active, duty, after, committee, afterStart, dutyLe, assigned, afterOk,
      afterStartOk, ended⟩ := duties v inS
    have dutyBelow : duty ≤ after := by
      rw [UInt64.le_iff_toNat_le]
      have := (addChecked_ok_iff.mp afterOk).2
      simp only [UInt64.toNat_one] at this
      omega
    obtain ⟨dutyStart, dutyStartOk, -, -⟩ := exists_timeAtSlotMs_of_le dutyBelow afterStartOk
    obtain ⟨slotStart', slotStartOk', -, startLe⟩ :=
      exists_timeAtSlotMs_of_le dutyLe dutyStartOk
    cases slotStartOk.symm.trans slotStartOk'
    have startLe := UInt64.le_iff_toNat_le.mp startLe
    have arrives := fits.2 duty after dutyStart due afterStart afterOk dutyStartOk dueOk
      afterStartOk
    have dutyDeadline : IsAttestationDeadline fork config genesisTimeMs duty
        (dutyStart.toNat + due.toNat) := ⟨dutyStart, due, dutyStartOk, dueOk, rfl⟩
    obtain ⟨n, attestation, indexed, vote, committees⟩ := votes v honest duty committee _ assigned
      dutyDeadline (by omega) (by omega)
    have voteTimeEq := vote.atTime
    obtain ⟨dataSlot, dataEpoch, -⟩ :=
      vote.data_head anchored anchorSlot start honest dutyDeadline dueOk dueLt
    rcases e.latest_rank_of_voteAt (dutyCtxUpTo _ lastK) anchorCtx
        (fun a ha i j le lt => (e.finalizedFamily_or_historical_evidence anchored start sound
          anchorEq anchorBoundary slots bounded roots absent parameters genesis pre noKeys heldEarly
          enough terminal ha (n := k) lastK).resolve_right evidence a ha i j le (lt.trans lastK))
        (fun a ha j lt => roots a ha j (lt.trans lastK)) honest receiver vote committees
        afterOk dutyStartOk afterStartOk dutyDeadline (by omega) ended rfl ready known
        (fun head headN => safe v honest duty dutyLe n head (voteTimeEq ▸ dutyDeadline) (by omega)
          (voteTimeEq.symm ▸ vote.upToDate) headN)
        (fun k' le _ _ => .inl (.inl (rootFinal k' le))) with
      (⟨latest, latestOk, rank⟩ | ⟨onIt, -⟩) | ⟨a, ha, b, hb, i, j, hi, hj, found⟩
    · refine counted_of_latest anchored start honest receiver latestOk (fun member =>
        e.equivocatingIndices_honest slots
          (fun u hu v hv => by simp [start u hu, anchorEmpty] at hv) k receiver v member honest)
        ready lastK dueOk dueLt (fun other signedIn eq seen signedOther => UInt64.le_trans dutyLe
          (vote.slot_le_of_latest_rank slots anchored start honest receiver dataSlot dataEpoch
            latestOk rank seen signedOther eq)) (safe v honest) known
        (reach.anchorSlot_le anchorSlot known) (List.mem_toFinset.mpr active) agree
    · exact absurd onIt covered
    · exact absurd ⟨a, ha, b, hb, i, j, hi.trans lastK, hj.trans lastK, found⟩ clash
  have stay : ∀ w ∈ J, ∀ k, nextStart.toNat ≤ (e.world k).time → (e.world k).time ≤ final →
      UpToDate config checks sources (e.world k).time ((e.world k).view w)
        ((e.world k).state w) →
      ∀ head, ((e.world k).state w).getHead config fork = .ok head →
        ((e.world k).state w).isAncestor fork head { root } = .ok true :=
    fun w receiver k from' finalK ready head headOk =>
      main _ w receiver k rfl from' finalK ready head headOk
  obtain ⟨first, firstHonest, firstK, firstBlock, firstBound, firstHeld, firstAt⟩ := atFirst
  -- Each honest vote of the epoch is cast from a head above the block.
  have linked : ∀ v ∈ J, ∀ i, (e.world i).time ≤ last → ∀ message ∈ (e.world i).sent, ∀ data,
      (v, data) ∈ statements config checks anchorState anchorBlock message →
      computeEpochAtSlot preset data.slot = epoch →
      data.target = ⟨epoch, root⟩ ∧ ∃ k rootState, (e.world k).time ≤ last ∧
        ((e.world k).state v).blockStates[root]? = some ⟨fork, rootState⟩ ∧
        data.source = rootState.currentJustifiedCheckpoint := by
    intro v honest i inTime message sent data signs inEpoch
    obtain ⟨k, earlier, duty⟩ := e.exists_maySign_of_signed sent signs honest
    have bound : (e.world k).time ≤ last := (e.monotone_time earlier.le).trans inTime
    obtain ⟨-, -, due, -⟩ := id duty
    have cover : HonestHeadsCover (e := e) root (e.world k).time ((e.world k).time + 1) := by
      intro time low high a member j head atTime ready headOk
      have same : (e.world j).time = (e.world k).time := by omega
      by_cases first : data.slot = slot
      · obtain ⟨s, d, sOk, dOk, eq⟩ := deadline
        obtain ⟨s', d', sOk', dOk', eq'⟩ := due
        rw [first] at sOk'
        cases sOk.symm.trans sOk'
        cases dOk.symm.trans dOk'
        exact voted voteTime (Nat.le_refl _) (Nat.lt_succ_self _) a member j head (by omega) ready
          headOk
      · have above : next ≤ data.slot := by
          have low := (computeStartSlotAtEpoch_ok_iff.mp firstSlot).2
          have ne : data.slot.toNat ≠ slot.toNat := fun h => first (UInt64.toNat_inj.mp h)
          rw [← inEpoch] at low
          simp only [computeEpochAtSlot, UInt64.toNat_div] at low
          have := Nat.div_mul_le_self data.slot.toNat preset.SLOTS_PER_EPOCH.toNat
          rw [UInt64.le_iff_toNat_le]
          omega
        obtain ⟨s', d', sOk', dOk', eq'⟩ := id due
        obtain ⟨st, stOk, -, stLe⟩ := exists_timeAtSlotMs_of_le above sOk'
        cases nextStartOk.symm.trans stOk
        have := UInt64.le_iff_toNat_le.mp stLe
        exact stay a member j (by omega) (same ▸ whole _ _ inEpoch due) ready head headOk
    obtain ⟨target, rootState, stored, source⟩ := link_of_anchored_duty anchored start anchorEq
      roots cover honest duty (Nat.le_refl _) (Nat.lt_succ_self _) bound inEpoch firstSlot
      afterAnchor (fun block held => by
        cases agree v honest first firstHonest k firstK bound firstBound root _ _ held firstHeld
        exact firstAt)
    exact ⟨target, k, rootState, bound, stored, source⟩
  refine .inl ⟨fun time low high w receiver k head at' ready headOk =>
    stay w receiver k (by omega) (by omega) ready head headOk, ?_,
    fun w receiver k lastK ready sameEpoch => ?_⟩
  · intro v honest i inTime message sent data signs inEpoch
    obtain ⟨target, k', other, bound', stored', source⟩ :=
      linked v honest i inTime message sent data signs inEpoch
    refine ⟨target, ⟨k', other, bound', stored'⟩, fun u member k rootState bound stored => ?_⟩
    have same := e.blockStates_eq anchored (start v honest) (start u member)
      (fun r => agree v honest u member k' k bound' bound r) stored' stored
    exact same ▸ source
  · -- The anchor's justified epoch is before the epoch.
    have newer : anchor.justifiedCheckpoint.epoch < epoch := by
      obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchored
      rw [anchorRun.justifiedCheckpointOk, UInt64.lt_iff_toNat_lt]
      have slotNat := (computeStartSlotAtEpoch_ok_iff.mp firstSlot).2
      have before := UInt64.lt_iff_toNat_lt.mp afterAnchor
      rw [anchorEq] at before
      simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div]
      have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := Nat.pos_of_ne_zero fun zero => by
        rw [zero, Nat.mul_zero] at slotNat
        omega
      exact (Nat.div_lt_iff_lt_mul positive).mpr (slotNat ▸ before)
    have fw := e.forwardReachable
      (fun u hu => (start u hu) ▸ Store.ForwardReachable.anchor anchored) k w receiver
    obtain ⟨now, nowOk, -⟩ := fw.slots_le_current slots anchorSlot
    obtain ⟨v, honest, i, le, message, sent, data, signs, target, -⟩ :=
      signed w receiver k now (Nat.zero_le _) lastK ready nowOk (sameEpoch ▸ newer)
    obtain ⟨j, earlier, duty⟩ := e.exists_maySign_of_signed sent signs honest
    obtain ⟨_, -, -, -, -, honestData, -⟩ := duty
    obtain ⟨head, block, headState, state, -, -, -, -, made⟩ := honestData
    obtain ⟨-, -, dataSlot, -, -, targetEpoch⟩ := getAttestationData_eq_ok_iff.mp made
    have inEpoch : computeEpochAtSlot preset data.slot = epoch := by
      rw [← sameEpoch, ← target, targetEpoch, dataSlot]
      rfl
    rw [← target]
    exact (linked v honest i (le.trans lastK) message sent data signs inEpoch).1

end Agreement

end EthLib.Consensus.Models.Network.Execution
