module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.DutySupport
public import EthLib.Consensus.Proofs.ForkChoice.HonestEquivocators
public import EthLib.Consensus.Proofs.ForkChoice.ProposalDelivery
public import EthLib.Consensus.Proofs.ForkChoice.ProposerBoost
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalReads
import EthLib.Consensus.Proofs.ForkChoice.SiblingCap

/-!
# Proofs: a block under all honest heads at one deadline stays under them

Before Gloas, a block under every up-to-date honest head at one attestation deadline stays there.

That holds up to a time bound, while the block stays viable and recent honest votes weigh more.

The exceptions are a collision of honest stores and direct-safety evidence from a store.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Execution

open EthLib EthLib.Consensus EthLib.Consensus.Models.Network Base Uint64
  Serialization.Ssz

section Support

section Weights

open EthLib.Consensus.Models EthLib.Consensus.Models.ForkChoice

variable {ν β ρ : Type*} [DecidableEq ν] [DecidableEq β] [LinearOrder ρ] {T : BlockTree β}

omit [DecidableEq ν] [DecidableEq β] in
/-- Votes for a block that outweigh the opposing votes and any boost keep the walk on it. -/
private theorem ancestor_ghost_of_support {V : Finset ν} {w : ν → ℕ} {G : View ν β T} {root : β → ρ}
    {a b : β} (boosted : Option β) {score : ℕ} (hb : b ∈ G.blocks) (hab : T.Ancestor a b)
    (heavier : Models.stake w (conflicting T V G.latest b) + score < weight V w G b) :
    T.Ancestor b (ghost V.insertNone (boostStake w score) (G.withBoost boosted) root a) := by
  refine ancestor_ghost_of_heavier _ _ _ root hb hab fun c hac hcb hca c' hc' hne => ?_
  have hc := hac.isChild_parent hca
  have hsib := (mem_children.mp hc').2
  rw [weight_withBoost, weight_withBoost]
  have towards : weight V w G b ≤ weight V w G c := weight_mono hcb
  have sibling : weight V w G c' ≤ Models.stake w (conflicting T V G.latest b) := by
    classical
    refine stake_mono fun v hv => ?_
    simp only [supporters, conflicting, Finset.mem_filter] at hv ⊢
    obtain ⟨hv, m, hm, hm'⟩ := hv
    exact ⟨hv, m, hm, fun hmb => hc.disjoint hsib hne.symm hcb (hm'.trans hmb),
      fun hbm => hc.disjoint hsib hne.symm (hcb.trans hbm) hm'⟩
  split_ifs <;> omega

end Weights

variable {preset : Preset} {fork : Fork} {config : Config}

/-- Counted votes that outweigh other conflicting votes and the boost keep the head on a block. -/
private theorem isAncestor_getHead_of_support {store : Store preset fork}
    (lower : store.ParentsBelow)
    -- The justified state, the viable nodes and the head.
    {state : BeaconState preset fork} {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    -- The fork is before Gloas, and the registry of the justified state fits its indices.
    {root : Root} (before : fork < .glamsterdam) (indexable : state.RegistryIndexable)
    -- The state of the store's justified checkpoint is `state`.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- The store computes its viable nodes.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The pending node of `root` is viable.
    (viable : ({ root := root, payloadStatus := .pending } : ForkChoiceNode) ∈ nodes)
    (S : Finset ValidatorIndex)
    -- The store counts each validator of `S` among the supporters of `root`.
    (counted : ∀ v ∈ S,
      v ∈ store.supportersOf state { root := root, payloadStatus := .pending })
    -- They outweigh the conflicting votes of validators outside `S`, plus the boost.
    (heavier : Models.stake (balanceAt state)
        ((Models.ForkChoice.conflicting (Store.blockTree lower) (Store.voters state)
          (fun i => store.latestVote i.toUInt64) (some root)).filter (· ∉ S.image UInt64.toNat)) +
        store.boostScore config <
      Models.stake (fun v => balanceAt state v.toNat) S)
    -- The head walk succeeds.
    (found : store.getHead config = .ok head) :
    -- The head descends from `root`.
    store.isAncestor head { root := root, payloadStatus := .pending } = .ok true := by
  classical
  obtain ⟨belowJustified, ⟨block, held⟩, -⟩ := Store.filterNodeTree_ancestor
    (lower := lower) before tree _ viable |>.imp id
      fun _ => Store.filterNodeTree_mem tree _ viable |>.2
  have inView : some root ∈ (Store.view lower nodes).blocks := by
    simp only [Store.view, Models.ForkChoice.View.mem_ofBlocks, List.mem_toFinset, List.mem_map]
    exact ⟨_, ⟨_, viable, rfl⟩, .refl _⟩
  -- Each counted vote is in the subtree of `root` in the model view.
  have members : ∀ i ∈ S.image UInt64.toNat,
      i ∈ Models.ForkChoice.supporters (Store.voters state) (Store.view lower nodes)
        (some root) := by
    intro i member
    obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp member
    have supports := counted v inS
    have counts := Store.voteCountsFor_of_mem_supportersOf supports
    simp only [Store.supportersOf, List.mem_toFinset, List.mem_map, List.mem_filter] at supports
    obtain ⟨entry, ⟨inside, -⟩, same⟩ := supports
    obtain ⟨validator, foundV, active, slashed⟩ :=
      (mem_unslashedActiveBalances_iff indexable).mp
        (List.mem_map.mpr ⟨entry, inside, same⟩)
    simp only [Models.ForkChoice.supporters, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · simp only [Store.voters, Finset.mem_filter, Finset.mem_range]
      exact ⟨(Array.getElem?_eq_some_iff.mp foundV).1, by
        simp [Store.counts, foundV, active, slashed]⟩
    · unfold Store.voteCountsFor at counts
      cases latest : store.latestMessages[v]? with
      | none => simp [latest] at counts
      | some message =>
        cases equivocates : store.equivocatingIndices.contains v with
        | true => simp only [latest, equivocates] at counts; simp at counts
        | false =>
          simp only [latest, equivocates, Store.getSupportedNode_of_lt before, bind, Except.bind,
            Bool.false_eq_true, ↓reduceIte] at counts
          refine ⟨some message.root, ?_, ?_⟩
          · simp only [Store.view, Models.ForkChoice.View.ofBlocks, UInt64.ofNat_toNat,
              Nat.toUInt64, Store.latestVote, equivocates, latest, Bool.false_eq_true, ↓reduceIte,
              Option.map_some]
          · cases check : store.isAncestor ⟨message.root, .pending⟩ ⟨root, .pending⟩ with
            | error _ => simp [check] at counts
            | ok b =>
              simp only [check] at counts
              exact (Store.isAncestor_iff (lower := lower) held rfl check).mp counts
  have support : Models.stake (fun v => balanceAt state v.toNat) S ≤
      Models.ForkChoice.weight (Store.voters state) (balanceAt state) (Store.view lower nodes)
        (some root) := by
    have image : Models.stake (fun v => balanceAt state v.toNat) S =
        Models.stake (balanceAt state) (S.image UInt64.toNat) := by
      unfold Models.stake
      rw [Finset.sum_image fun a _ b _ eq => UInt64.toNat_inj.mp eq]
    rw [image]
    exact Models.stake_mono members
  -- So no counted vote conflicts with `root`, and the conflicting votes all come from outside.
  have outside : store.stakeAgainst lower state root = Models.stake (balanceAt state)
      ((Models.ForkChoice.conflicting (Store.blockTree lower) (Store.voters state)
        (fun i => store.latestVote i.toUInt64) (some root)).filter (· ∉ S.image UInt64.toNat)) := by
    have apart : ∀ i ∈ Models.ForkChoice.conflicting (Store.blockTree lower) (Store.voters state)
        (fun i => store.latestVote i.toUInt64) (some root), i ∉ S.image UInt64.toNat := by
      intro i conflict inImage
      obtain ⟨-, m, latest, -, notBelow⟩ := Finset.mem_filter.mp conflict
      obtain ⟨-, m', latest', below⟩ := Finset.mem_filter.mp (members i inImage)
      have same : m' = m := Option.some.inj (latest'.symm.trans latest)
      exact notBelow (same ▸ below)
    unfold Store.stakeAgainst
    rw [Finset.filter_true_of_mem apart]
  have light : store.stakeAgainst lower state root + store.boostScore config <
      Models.stake (fun v => balanceAt state v.toNat) S := by
    rw [outside]
    exact heavier
  have model := ancestor_ghost_of_support (V := Store.voters state) (w := balanceAt state)
    (root := Store.rootValue) store.boostedRoot (score := store.boostScore config) inView
    belowJustified (Nat.lt_of_lt_of_le light support)
  rw [Store.getHead_eq_ghost_withBoost lower before stateOk tree found] at model
  have pending := Store.getHead_pending before found
  obtain ⟨headRoot, status⟩ := head
  simp only at pending
  subst pending
  obtain ⟨headBlock, headHeld⟩ := Store.getHead_known found
  exact Store.isAncestor_of_blockTree_ancestor headHeld held model

end Support

section Persistence

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- Over a time window, honest voters with duties since a slot outweigh the votes against a root.

In each up-to-date honest store, their stake beats the other conflicting votes plus the boost.

Each voter is active and unslashed in the justified checkpoint state, and its duty has ended. -/
def HonestVotersOutweigh (root : Root) (slot : Slot) (first last : ℕ) : Prop :=
  ∀ w ∈ J, ∀ k, first ≤ (e.world k).time → (e.world k).time ≤ last →
    UpToDate config checks sources (e.world k).time ((e.world k).view w) ((e.world k).state w) →
    ∀ state : BeaconState preset fork,
      ((e.world k).state w).checkpointState ((e.world k).state w).justifiedCheckpoint = .ok state →
      ∀ lower : ((e.world k).state w).ParentsBelow, ∃ voters : Finset ValidatorIndex,
        -- Each voter is honest, active and unslashed, and its duty since `slot` has ended.
        (∀ v ∈ voters, v ∈ J ∧ v ∈ (unslashedActiveBalances state).map (·.1) ∧
          ∃ duty after committee afterStart, slot ≤ duty ∧
            assignment.committee v duty = some committee ∧ addChecked duty 1 = .ok after ∧
            computeTimeAtSlotMs config genesisTimeMs after = .ok afterStart ∧
            afterStart.toNat ≤ (e.world k).time) ∧
        -- The votes against `root` from outside `voters`, plus the boost, weigh less.
        Models.stake (balanceAt state)
            ((Models.ForkChoice.conflicting (Store.blockTree lower) (Store.voters state)
              (fun i => ((e.world k).state w).latestVote i.toUInt64) (some root)).filter
                (· ∉ voters.image UInt64.toNat)) +
            ((e.world k).state w).boostScore config <
          Models.stake (fun v => balanceAt state v.toNat) voters

/-- Before Gloas, a block under every up-to-date honest head at one deadline stays under them.

So do the parents of honest proposals, while the block stays viable and recent honest votes win.

Otherwise honest stores collide, or a store gives direct-safety evidence. -/
theorem honestHeadsCover_of_agreed_or_evidence {Δ last : ℕ}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- Messages arrive within `Δ`, a slot lasts a positive time, and votes arrive in their slot.
    (sync : e.Synchronous Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to `last`, honest stores are up to date at each slot start and just before it.
    (prompt : Prompt e last)
    -- Honest duties due by `last` produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) last) {anchor : Store preset fork}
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
    -- A run reaches the anchor state from a genesis state `g` built from deposits.
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- Up to `last`, every held honest state is before the next fork.
    (heldEarly : HeldStatesBeforeUpgrade (e := e) last)
    -- Up to `last`, runs to held honest states and eligible held states meet the stake floors.
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    -- Up to `last`, honest checkpoint states have active stake at most `2 * 10^17` Gwei.
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) last)
    -- The proposer score of such a stake fits in 64 bits.
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- The epoch of the latest 64-bit time plus the history of mixes fits in 64 bits.
    (seeds : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The time `voteTime`, no earlier than the start, is the attestation deadline of `slot`.
    {slot next : Slot} {voteTime : ℕ} {nextStart : UInt64} (started : e.startTime ≤ voteTime)
    (deadline : IsAttestationDeadline fork config genesisTimeMs slot voteTime)
    -- The slot `next` follows `slot`.
    (nextOk : addChecked slot 1 = .ok next)
    -- The slot `next` starts at `nextStart`.
    (nextStartOk : computeTimeAtSlotMs config genesisTimeMs next = .ok nextStart)
    -- At that one deadline, each up-to-date honest head descends from `root`.
    {root : Root} (voted : HonestHeadsCover (e := e) root voteTime (voteTime + 1))
    -- From the next slot to `last`, the justified block is on `root`, or `root` is a viable node.
    (viable : RootViable (e := e) root nextStart.toNat last)
    -- Up to `last`, honest voters with ended duties since `slot` outweigh others' conflicts.
    (honestHeavier : HonestVotersOutweigh (e := e) root slot nextStart.toNat last) :
    -- From the next slot to `last`, each up-to-date honest head descends from `root`.
    (HonestHeadsCover (e := e) root nextStart.toNat (last + 1) ∧
      -- Each block that an honest validator proposes in that time has its parent on `root`.
      ∀ v ∈ J, ∀ later time n (signedBlock : SignedBeaconBlock preset fork),
        ProposalAt e v later time n signedBlock → nextStart.toNat ≤ time → time ≤ last →
        ((e.world n).state v).isAncestor
          { root := signedBlock.message.parentRoot, payloadStatus := .pending }
          { root := root, payloadStatus := .pending } = .ok true) ∨
    -- Or two honest stores hold different blocks at one root, by `last`.
    HonestCollision (e := e) last ∨
    -- Or an honest store has two runs from the anchor that give direct-safety evidence.
    HistoricalDirectSafetyEvidence (e := e) pre last := by
  have ⟨anchored, anchorEq, anchorBoundary, start⟩ := anchorCtx
  have anchorSlot : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq anchorEq
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  rcases e.honestHeadsExist_and_blocksAdmitted_or_evidence before sync slots fits
      prompt votes anchorCtx signed roots absent bounded parameters genesis pre heldEarly enough
      terminal ceiling scoreFits seeds with ⟨-, admitted⟩ | rest
  swap
  · exact .inr rest
  rcases e.justifiedState_or_evidence_of_prior sync slots fits prompt votes anchorCtx
      signed roots absent bounded parameters genesis pre heldEarly
      enough terminal with states | rest
  swap
  · exact .inr rest
  rcases e.blocksAgree_or_collision last with agree | collision
  swap
  · exact .inr (.inl collision)
  by_cases clash : HonestCollision (e := e) last
  · exact .inr (.inl clash)
  by_cases evidence : HistoricalDirectSafetyEvidence (e := e) pre last
  · exact .inr (.inr evidence)
  have dutyCtx : ∀ t ≤ last, DutyCtx (e := e) Δ t := fun t le =>
    ⟨sync, slots, fun a ha b hb i j lt => admitted a ha b hb i j (lt.trans le), fits,
      fun w hw s st ok from' to' => prompt w hw s st ok from' (to'.trans le)⟩
  obtain ⟨slotStart, due, slotStartOk, dueOk, voteEq⟩ := deadline
  have dueLt : due < config.SLOT_DURATION_MS :=
    fits.due_lt_slot nextOk slotStartOk nextStartOk dueOk
  have nextVal : next.toNat = slot.toNat + 1 := by simpa using (addChecked_ok_iff.mp nextOk).2
  have anchorEmpty := Store.getForkchoiceStore_equivocatingIndices anchored
  have main : ∀ t, ∀ w ∈ J, ∀ k, (e.world k).time = t → nextStart.toNat ≤ (e.world k).time →
      (e.world k).time ≤ last →
      UpToDate config checks sources (e.world k).time ((e.world k).view w)
        ((e.world k).state w) →
      ∀ head, ((e.world k).state w).getHead config = .ok head →
        ((e.world k).state w).isAncestor head ⟨root, .pending⟩ = .ok true := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
    intro w receiver k atTime from' lastK ready head headOk
    have ⟨justified, justifiedOk⟩ := states w receiver k lastK
      (fun t lt a ha b hb i j le => admitted a ha b hb i j (by omega)) ready
    have unknown := absent w receiver k lastK
    have fw := e.forwardReachable
      (fun u hu => (start u hu) ▸ Store.ForwardReachable.anchor anchored) k w receiver
    have reach := fw.reachable
    have lower := reach.parentsBelow anchorSlot unknown
    obtain ⟨-, nodes, tree⟩ := e.filteredTree_of_justifiedState anchored start sound slots
      anchorSlot anchorBoundary seeds (by have := parameters.lookahead; omega) receiver k unknown
      justifiedOk
    have coverage := viable w receiver k nodes from' lastK ready tree
    by_cases covered : ((e.world k).state w).isAncestor
        ⟨((e.world k).state w).justifiedCheckpoint.root, .pending⟩ ⟨root, .pending⟩ = .ok true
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
      anchorBoundary slots bounded roots absent parameters genesis pre heldEarly enough
      terminal receiver lastK).resolve_right evidence
    have rootFinal := (rootFinal_or_justified_covers anchored start anchorEq
      chain receiver lastK lower known tree coverage).resolve_left covered
    have indexable := (BeaconState.registryWithinLimit_of_lt before justified).indexable
    obtain ⟨S, duties, weigh⟩ :=
      honestHeavier w receiver k from' lastK ready justified justifiedOk lower
    -- An honest head at a deadline since `slot` and before this event is on the block.
    have safe : ∀ v ∈ J, ∀ s, slot ≤ s → ∀ n head,
        IsAttestationDeadline fork config genesisTimeMs s (e.world n).time →
        (e.world n).time < (e.world k).time →
        UpToDate config checks sources (e.world n).time ((e.world n).view v)
          ((e.world n).state v) →
        ((e.world n).state v).getHead config = .ok head →
        ((e.world n).state v).isAncestor head ⟨root, .pending⟩ = .ok true := by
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
    refine isAncestor_getHead_of_support lower before indexable justifiedOk tree inTree S
      (fun v inS => ?_) weigh headOk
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
    rcases e.latest_rank_of_voteAt (dutyCtx _ lastK) anchorCtx
        (fun a ha i j le lt => (e.finalizedFamily_or_historical_evidence anchored start sound
          anchorEq anchorBoundary slots bounded roots absent parameters genesis pre heldEarly
          enough terminal ha (n := k) lastK).resolve_right evidence a ha i j le (lt.trans lastK))
        (fun a ha j lt => roots a ha j (lt.trans lastK)) honest receiver vote committees
        afterOk dutyStartOk afterStartOk dutyDeadline (by omega) ended rfl ready known
        (fun head headN => safe v honest duty dutyLe n head (voteTimeEq ▸ dutyDeadline) (by omega)
          (voteTimeEq.symm ▸ vote.upToDate) headN)
        (fun k' le _ _ => .inl (.inl (rootFinal k' le))) with
      (⟨latest, latestOk, rank⟩ | ⟨onIt, -⟩) | ⟨a, ha, b, hb, i, j, hi, hj, found⟩
    · refine e.mem_supportersOf_of_latest_of_agree anchored start honest receiver latestOk
        (fun member => e.equivocatingIndices_honest slots
          (fun u hu v hv => by simp [start u hu, anchorEmpty] at hv) k receiver v member honest)
        ready lastK dueOk dueLt (fun other signedIn n head eq seen signedOther deadline before
          current headOk => safe v honest _ (UInt64.le_trans dutyLe
            (vote.slot_le_of_latest_rank slots anchored start honest receiver dataSlot dataEpoch
              latestOk rank seen signedOther eq)) n head deadline before current headOk) known
        (reach.anchorSlot_le anchorSlot known) (List.mem_toFinset.mpr active) agree
    · exact absurd onIt covered
    · exact absurd ⟨a, ha, b, hb, i, j, hi.trans lastK, hj.trans lastK, found⟩ clash
  refine .inl ⟨fun time low high w receiver k head at' ready headOk =>
      main _ w receiver k rfl (by omega) (by omega) ready head headOk,
    fun v honest later time n block proposal from' inTime => ?_⟩
  -- An honest proposal builds on the head of its proposer.
  obtain ⟨head, parent, headOk, same, -, -⟩ := proposal.onHead
  have atTime := proposal.atTime
  have onIt := main _ v honest n rfl (by omega) (by omega) (atTime.symm ▸ proposal.upToDate) head
    headOk
  rwa [Store.isAncestor_getHead_root headOk, same] at onIt

end Persistence

end EthLib.Consensus.Models.Network.Execution
