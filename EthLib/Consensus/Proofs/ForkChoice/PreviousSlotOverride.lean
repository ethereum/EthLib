-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Consensus.Proofs.ForkChoice.ProposerBoost

/-!
# Proofs: previous-slot payload override of boosted LMD-GHOST

From Gloas, with parents below children, the store head is the boosted LMD-GHOST head.

The exception is a contested block of the previous slot on that model path; at most one lies there.

There the payload decision of [EIP-7732][eip-7732] picks the full or the empty node.

The model restarted from that node returns the store head.

[eip-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.Models.ForkChoice
open Store BlockTree

variable {p : Preset} {jf f : Fork} {cfg : Config} {s : Store p} {j : BeaconState p jf}
  {ns : List ForkChoiceNode} {lower : s.ParentsBelow}

-- A common checked successor slot fixes the height without a monotone clock assumption.
private theorem same_height (lower : s.ParentsBelow) (f : Fork) {r t : Root}
    -- The block r is from the previous slot.
    (hr : s.isPreviousSlotPayloadDecision cfg { root := r, payloadStatus := .full } = .ok true)
    -- So is the block t.
    (ht : s.isPreviousSlotPayloadDecision cfg { root := t, payloadStatus := .full } = .ok true) :
    -- Their pending nodes have the same height.
    (nodeTree lower f).height (some r, none) = (nodeTree lower f).height (some t, none) := by
  obtain ⟨_, a, _, ha, sa, ca⟩ := isPreviousSlotPayloadDecision_eq_true hr
  obtain ⟨_, b, _, hb, sb, cb⟩ := isPreviousSlotPayloadDecision_eq_true ht
  rw [ca, Except.ok.injEq] at cb
  rw [← cb] at sb
  have slots := Nat.add_right_cancel
    ((Uint64.addChecked_ok_iff.mp sa).2.symm.trans (Uint64.addChecked_ok_iff.mp sb).2)
  change 2 * (blockTree lower).height (some r) = 2 * (blockTree lower).height (some t)
  rw [blockTree_height_of ha, blockTree_height_of hb, slots]

-- Only a comparison with a distinct sibling needs the ordinary weight and status code.
private theorem ordinary_key (lower : s.ParentsBelow) (gloas : .glamsterdam ≤ f)
    -- The justified state supplies the balances.
    (justified : s.checkpointState s.justifiedCheckpoint = .ok ⟨jf, j⟩)
    -- Filtering returns the viable nodes.
    (tree : s.getFilteredNodeTree cfg f = .ok ns) {x c d : ForkChoiceNode}
    -- The store lists the children of x.
    {cs : List ForkChoiceNode} (read : s.getNodeChildren f x = .ok cs)
    -- Two distinct siblings survive filtering.
    (hc : c ∈ cs.filter (· ∈ ns)) (hd : d ∈ cs.filter (· ∈ ns)) (ne : c ≠ d)
    -- The parent is not a pending node with both previous-slot alternatives.
    (free : ∀ r, x.toModel = (some r, none) →
      { root := r, payloadStatus := .empty } ∈ ns →
      { root := r, payloadStatus := .full } ∈ ns →
      s.isPreviousSlotPayloadDecision cfg { root := r, payloadStatus := .full } ≠ .ok true)
    -- The store weighs c successfully.
    {y : WeightedNode} (ok : s.weighNode cfg f (s.justifiedTally f) c = .ok y) :
    -- Its comparison key agrees with the boosted model.
    let G := (nodeView lower f ns).withBoost (s.boostedNode cfg f)
    let w := boostStake (balanceAt j) (s.boostScoreOfGloas cfg f)
    toLex (y.weight.toNat, toLex (rootValue (some y.node.root), y.tiebreaker.toNat)) =
      toLex (weight (voters j).insertNone w G c.toModel, nodeOrder c.toModel) := by
  simp only [List.mem_filter, decide_eq_true_eq] at hc hd
  obtain ⟨same, computed, tie⟩ := weighNode_ok_iff.mp ok
  rw [tiebreaker, ite_eq_left gloas] at tie
  have ordinary : s.isPreviousSlotPayloadDecision cfg c = .ok false := by
    unfold getPayloadStatusTiebreaker at tie
    obtain ⟨_ | _, test, _⟩ := bind_ok_iff.mp tie
    · exact test
    obtain ⟨status, block, next, held, succ, now⟩ := isPreviousSlotPayloadDecision_eq_true test
    have pending : x.payloadStatus = .pending := by
      by_contra h
      exact status ((mem_getNodeChildren_of_gloas gloas h read).mp hc.1).1
    rw [getNodeChildren_of_pending gloas pending, Except.ok.injEq] at read
    subst cs
    have pair : ∀ n ∈ ({ root := x.root, payloadStatus := .empty } ::
        if s.isPayloadVerified x.root then [{ root := x.root, payloadStatus := .full }] else []
        : List ForkChoiceNode),
        n = { root := x.root, payloadStatus := .empty } ∨
          n = { root := x.root, payloadStatus := .full } := by
      cases s.isPayloadVerified x.root <;> simp
    have full := isPreviousSlotPayloadDecision_of_previous (status := .full) held succ now
      (by decide)
    have atRoot : x.toModel = (some x.root, none) := by
      rw [ForkChoiceNode.toModel, pending]
      rfl
    exfalso
    rcases pair c hc.1 with rfl | rfl <;> rcases pair d hd.1 with rfl | rfl
    · exact ne rfl
    · exact free _ atRoot hc.2 hd.2 full
    · exact free _ atRoot hd.2 hc.2 full
    · exact ne rfl
  obtain ⟨_, ⟨_, held⟩, _⟩ := filterNodeTree_mem tree c hc.2
  rw [getPayloadStatusTiebreaker_of_not_decision ordinary, Except.ok.injEq] at tie
  rw [← tie, same, PayloadStatus.code_toNat, getWeight_eq_weight_withBoost_of_gloas
    (lower := lower) gloas ordinary (justifiedTally_of_state f justified) held ns computed]
  rfl

-- In the model the two statuses compete on weight, with full winning equality.
private theorem model_choice {ν : Type} (V : Finset ν) (w : ν → ℕ)
    (G : View ν (Option Root × Status) (nodeTree lower f)) {r : Root}
    -- Both statuses of r are children of its pending node.
    (both : ∀ b : Bool, (some r, some b) ∈ children G (some r, none)) (b : Bool) :
    -- The walk through status b ends where the walk from the pending node does iff b wins.
    ghost V w G nodeOrder (some r, some b) = ghost V w G nodeOrder (some r, none) ↔
      (b = true ↔ weight V w G (some r, some false) ≤ weight V w G (some r, some true)) := by
  have nonempty : (children G (some r, none)).Nonempty := ⟨_, both true⟩
  obtain ⟨mem, best⟩ := heaviestChild_spec V w G nodeOrder _ nonempty
  rw [ghost_of_nonempty V w G nodeOrder nonempty]
  generalize Models.ForkChoice.heaviestChild V w G nodeOrder _ nonempty = k at mem best ⊢
  obtain ⟨t, _ | a⟩ := k
  · exact absurd (mem_children.mp mem).2 not_payloadTree_isChild_none_none
  obtain rfl : some r = t := (Prod.mk.inj (payloadTree_isChild_some.mp (mem_children.mp mem).2)).1
  -- Different choices cannot lead to the same terminal node.
  have eq : ghost V w G nodeOrder (some r, some b) = ghost V w G nodeOrder (some r, some a) ↔
      b = a := by
    refine ⟨fun h => ?_, fun e => by rw [e]⟩
    by_contra ne
    have anc := ancestor_ghost V w G nodeOrder (some r, some b)
    rw [h] at anc
    exact (mem_children.mp (both b)).2.disjoint (mem_children.mp mem).2
      (fun e => ne (Option.some.inj (Prod.mk.inj e).2)) anc (ancestor_ghost _ _ _ _ _)
  rw [eq]
  have cmp := best _ (both (!a))
  rw [Prod.Lex.toLex_le_toLex] at cmp
  cases a <;> simp only [Bool.not_false, Bool.not_true] at cmp
  · have lt := cmp.resolve_right fun h => (by decide : ¬ (1 : ℕ) ≤ 0)
      ((Prod.Lex.toLex_le_toLex.mp h.2).resolve_left (lt_irrefl _)).2
    rw [iff_false_intro (Nat.not_le.mpr lt)]
    cases b <;> decide
  · rw [iff_true_intro (le_of_lt_or_eq (cmp.imp_right And.left))]
    cases b <;> decide

-- The full child in a successful comparison forces the payload read to succeed.
private theorem store_choice (gloas : .glamsterdam ≤ f) {r : Root} {y : ForkChoiceNode}
    -- The empty alternative survives.
    (empty : { root := r, payloadStatus := .empty } ∈ ns)
    -- The block is from the previous slot.
    (prev : s.isPreviousSlotPayloadDecision cfg { root := r, payloadStatus := .full } = .ok true)
    -- The walk chose y from the pending node of r.
    (pick : s.heaviestChild cfg f (s.justifiedTally f) ns { root := r, payloadStatus := .pending } =
      .ok (some y))
    {cs : List ForkChoiceNode} {ws : List WeightedNode}
    -- These are its children.
    (read : s.getNodeChildren f { root := r, payloadStatus := .pending } = .ok cs)
    -- All viable children were weighed.
    (mapped : (cs.filter (· ∈ ns)).mapM (s.weighNode cfg f (s.justifiedTally f)) = .ok ws)
    -- The full child is among them.
    (mem : { root := r, payloadStatus := .full } ∈ cs.filter (· ∈ ns)) :
    -- The payload decision gives exactly the status of y.
    ∃ b : Bool, s.shouldExtendPayload cfg f r = .ok b ∧ y.toModel = (some r, some b) := by
  obtain ⟨_, _, ok⟩ := exists_mem_of_mapM_ok mapped mem
  have tie := (weighNode_ok_iff.mp ok).2.2
  rw [tiebreaker, ite_eq_left gloas, getPayloadStatusTiebreaker, prev] at tie
  have verified : s.isPayloadVerified r = true := by
    have inside := (List.mem_filter.mp mem).1
    rw [getNodeChildren_of_pending gloas rfl, Except.ok.injEq] at read
    rw [← read] at inside
    cases v : s.isPayloadVerified r
    · simp only [v, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at inside
      cases inside
    · rfl
  obtain ⟨_, _, _, held, succ, now⟩ := isPreviousSlotPayloadDecision_eq_true prev
  cases ext : s.shouldExtendPayload cfg f r with
  | error e =>
    simp only [bind, Except.bind, ↓reduceIte, reduceCtorEq, ext] at tie
  | ok b =>
    have full := of_decide_eq_true (List.mem_filter.mp mem).2
    rw [heaviestChild_of_previousSlot gloas held succ now verified empty full ext,
      Except.ok.injEq, Option.some.injEq] at pick
    refine ⟨b, rfl, ?_⟩
    rw [← pick]
    cases b <;> rfl

/-- From Gloas, at most one contested previous-slot block on the model path can move the head.

Without one, the head is the boosted model head; with one, the model restarts at the chosen node.

That head is the model head exactly when the chosen node is the heavier one, full on a tie. -/
theorem Store.exists_previousSlot_override {p : Preset} {jf f : Fork} {cfg : Config}
    {s : Store p} {j : BeaconState p jf} {ns : List ForkChoiceNode} {h : ForkChoiceNode}
    -- Known parents have earlier slots than their children.
    (lower : s.ParentsBelow)
    -- The head query uses Gloas or a later fork.
    (gloas : .glamsterdam ≤ f)
    -- The store has the justified state.
    (justified : s.checkpointState s.justifiedCheckpoint = .ok ⟨jf, j⟩)
    -- The nodes from the justified block that lead to a viable leaf are `ns`.
    (tree : s.getFilteredNodeTree cfg f = .ok ns)
    -- At least one node survives filtering.
    (nonempty : ns ≠ [])
    -- The head computation succeeds.
    (headOk : s.getHead cfg f = .ok h) :
    -- Run ordinary GHOST with the effective boost, including at previous-slot nodes.
    let G := (Store.nodeView lower f ns).withBoost (s.boostedNode cfg f)
    let V := (Store.voters j).insertNone
    let w := boostStake (balanceAt j) (s.boostScoreOfGloas cfg f)
    let g := ghost V w G Store.nodeOrder
    let m := g (some s.justifiedCheckpoint.root, none)
    ∃ pivot : Option Root,
      -- The pivot is the block on the model path with both statuses kept, from the previous slot.
      (∀ r : Root, pivot = some r ↔
        ({ root := r, payloadStatus := .empty } : ForkChoiceNode) ∈ ns ∧
        ({ root := r, payloadStatus := .full } : ForkChoiceNode) ∈ ns ∧
        s.isPreviousSlotPayloadDecision cfg { root := r, payloadStatus := .full } = .ok true ∧
        (Store.nodeTree lower f).Ancestor (some r, none) m) ∧
      -- With no such choice, the model returns the store head.
      (pivot = none → h.toModel = m) ∧
      ∀ r : Root, pivot = some r →
        -- Otherwise the payload decision selects a status.
        ∃ b : Bool, s.shouldExtendPayload cfg f r = .ok b ∧
          -- The model restarted at that status returns the store head.
          h.toModel = g (some r, some b) ∧
          -- That head is the model head iff the status wins on weight, full on a tie.
          (h.toModel = m ↔ (b = true ↔
            weight V w G (some r, some false) ≤ weight V w G (some r, some true))) := by
  let T := nodeTree lower f
  let G := (nodeView lower f ns).withBoost (s.boostedNode cfg f)
  let V := (voters j).insertNone
  let w := boostStake (balanceAt j) (s.boostScoreOfGloas cfg f)
  let g := ghost V w G nodeOrder
  let contested := fun r : Root =>
    ({ root := r, payloadStatus := .empty } : ForkChoiceNode) ∈ ns ∧
    ({ root := r, payloadStatus := .full } : ForkChoiceNode) ∈ ns ∧
    s.isPreviousSlotPayloadDecision cfg { root := r, payloadStatus := .full } = .ok true
  have closed := filterNodeTree_closed (T := T) (·.toModel) tree
    fun _ _ _ ok _ mem => isChild_of_mem_getNodeChildren gloas ok mem
  have both (r : Root) (c : contested r) (b : Bool) :
      (some r, some b) ∈ children G (some r, none) := by
    refine mem_children.mpr ⟨View.mem_ofBlocks.mpr ⟨_, List.mem_toFinset.mpr ?_, .refl _⟩,
      payloadTree_isChild_some.mpr rfl⟩
    cases b
    · exact List.mem_map.mpr ⟨_, c.1, rfl⟩
    · exact List.mem_map.mpr ⟨_, c.2.1, rfl⟩
  -- Restrict the pivot to the part of the path still ahead of the walk.
  have path : ∀ x : ForkChoiceNode,
      T.Ancestor (some s.justifiedCheckpoint.root, none) x.toModel →
      s.getHeadFrom cfg f (s.justifiedTally f) ns x = .ok h →
      ∃ pivot : Option Root,
        (∀ r, pivot = some r ↔ contested r ∧ T.Ancestor x.toModel (some r, none) ∧
          T.Ancestor (some r, none) (g x.toModel)) ∧
        (pivot = none → h.toModel = g x.toModel) ∧
        ∀ r, pivot = some r → ∃ b, s.shouldExtendPayload cfg f r = .ok b ∧
          h.toModel = g (some r, some b) ∧ (h.toModel = g x.toModel ↔ (b = true ↔
            weight V w G (some r, some false) ≤ weight V w G (some r, some true))) := by
    intro x
    induction hn : G.blocks.sup T.height - T.height x.toModel using Nat.strongRecOn
        generalizing x with
    | ind n ih =>
    intro below walk
    unfold getHeadFrom at walk
    obtain ⟨q, pick, tail⟩ := bind_ok_iff.mp walk
    obtain ⟨cs, ws, read, mapped, choice⟩ := Store.heaviestChild_eq pick
    have visible {y : ForkChoiceNode} : y.toModel ∈ children G x.toModel ↔
        y ∈ cs.filter (· ∈ ns) := mem_children_nodeView gloas tree below read
    -- Closure recovers concrete children even though the view also contains ancestors.
    have liftChild : ∀ a ∈ children G x.toModel,
        ∃ y ∈ cs.filter (· ∈ ns), a = y.toModel := by
      intro a mem
      obtain ⟨inside, edge⟩ := mem_children.mp mem
      obtain ⟨_, src, above⟩ := View.mem_ofBlocks.mp inside
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp src)
      obtain ⟨y, _, rfl⟩ := (closed z hz).2 _ (below.trans edge.ancestor) above
      exact ⟨y, visible.mp mem, rfl⟩
    cases q with
    | none =>
      have stop : ¬ (children G x.toModel).Nonempty := by
        rw [chooseHeaviest_eq_none] at choice
        subst ws
        have nil := List.length_eq_zero_iff.mp (mapM_ok_length mapped).symm
        rintro ⟨a, ha⟩
        obtain ⟨_, mem, _⟩ := liftChild a ha
        rw [nil] at mem
        cases mem
      have leaf : g x.toModel = x.toModel := ghost_of_not_nonempty _ _ _ _ stop
      have done : x = h := Except.ok.inj tail
      refine ⟨none, fun r => ⟨nofun, ?_⟩, fun _ => (congrArg _ done.symm).trans leaf.symm,
        fun _ => nofun⟩
      rintro ⟨c, down, up⟩
      rw [leaf] at up
      apply stop.elim
      rw [down.antisymm up]
      exact ⟨_, both r c true⟩
    | some y =>
    obtain ⟨_, _, chosen, best⟩ := chooseHeaviest_some choice
    obtain ⟨u, um, ok⟩ := mapM_ok_mem mapped _ chosen
    obtain rfl : y = u := (weighNode_ok_iff.mp ok).1
    have mem := visible.mpr um
    have edge := (mem_children.mp mem).2
    have next : s.getHeadFrom cfg f (s.justifiedTally f) ns y = .ok h := by
      change (if _ : s.nodeRank y < s.nodeRank x then
        s.getHeadFrom cfg f (s.justifiedTally f) ns y
        else throw (.parentSlotNotLower y.root)) = .ok h at tail
      by_cases lt : s.nodeRank y < s.nodeRank x
      · rwa [dite_eq_left lt] at tail
      · rw [dite_eq_right lt] at tail
        cases tail
    obtain ⟨piv, spec, plain, restart⟩ := ih _ (hn ▸ height_lt_of_mem_children mem) y rfl
      (below.trans edge.ancestor) next
    by_cases here : ∃ r, x.toModel = (some r, none) ∧ contested r
    · obtain ⟨r, atRoot, c⟩ := here
      obtain rfl : x = { root := r, payloadStatus := .pending } :=
        ForkChoiceNode.toModel_injective atRoot
      have full := (visible (y := { root := r, payloadStatus := .full })).mp (both r c true)
      obtain ⟨b, ext, selected⟩ := store_choice gloas c.1 c.2.2 pick read mapped full
      -- All contests have the same height. The selected child already exceeds it.
      have noneLeft : piv = none := by
        cases e : piv with
        | none => rfl
        | some t =>
          obtain ⟨d, down, _⟩ := (spec t).mp e
          exact ((edge.height_lt.trans_le down.height_le).ne
            (same_height lower f c.2.2 d.2.2)).elim
      have suffix := plain noneLeft
      rw [selected] at suffix
      refine ⟨some r, fun t => ⟨?_, ?_⟩, nofun, ?_⟩
      · intro hrt
        obtain rfl := Option.some.inj hrt
        exact ⟨c, .refl _, ancestor_ghost _ _ _ _ _⟩
      · rintro ⟨d, down, _⟩
        by_contra ne
        exact (down.height_lt (fun e => ne (Prod.mk.inj e).1)).ne
          (same_height lower f c.2.2 d.2.2)
      · intro t ht
        obtain rfl := Option.some.inj ht
        refine ⟨b, ext, suffix, ?_⟩
        rw [suffix]
        exact model_choice V w G (both _ c) b
    -- With only one viable child there is no comparison, even if its weight was zeroed.
    have step : g x.toModel = g y.toModel := by
      unfold g
      rw [ghost_of_nonempty _ _ _ _ ⟨_, mem⟩]
      congr 1
      refine Models.ForkChoice.heaviestChild_eq mem ?_ ?_
      · intro a ha
        obtain ⟨z, zm, rfl⟩ := liftChild a ha
        by_cases same : z = y
        · rw [same]
        obtain ⟨_, win, scored⟩ := exists_mem_of_mapM_ok mapped zm
        have le := toLex_le_of_compareWeighted_tiebreaker (best _ win)
        have free := fun r e he hf prev => here ⟨r, e, he, hf, prev⟩
        rwa [ordinary_key lower gloas justified tree read zm um same free scored,
          ordinary_key lower gloas justified tree read um zm (Ne.symm same) free ok] at le
      · intro a ha b hb eq
        obtain ⟨_, _, rfl⟩ := liftChild a ha
        obtain ⟨_, _, rfl⟩ := liftChild b hb
        exact nodeKey_eq_of_fst eq (congrArg some
          (rootValue_some_injective (Prod.ext_iff.mp (toLex.injective eq)).1))
    -- The only node removed from the model path by this step is x itself.
    rw [step]
    refine ⟨piv, fun r => ?_, plain, restart⟩
    rw [spec]
    refine ⟨fun ⟨c, down, up⟩ => ⟨c, edge.ancestor.trans down, up⟩, ?_⟩
    rintro ⟨c, down, up⟩
    refine ⟨c, ?_, up⟩
    rcases up.total (ancestor_ghost V w G nodeOrder y.toModel) with before | after
    · rcases before.eq_or_parent with eq | prior
      · exact eq ▸ Ancestor.refl _
      rw [edge.2] at prior
      exact (here ⟨r, down.antisymm prior, c⟩).elim
    · exact after
  have valid : ¬ (.glamsterdam ≤ f ∧ ns.isEmpty = true) :=
    fun h => nonempty (List.isEmpty_iff.mp h.2)
  simp only [getHead, tree, bind, Except.bind, valid, ↓reduceIte] at headOk
  obtain ⟨pivot, spec, plain, restart⟩ := path _ (.refl _) headOk
  refine ⟨pivot, fun r => ?_, plain, restart⟩
  rw [spec]
  refine ⟨fun ⟨⟨e, a, d⟩, _, up⟩ => ⟨e, a, d, up⟩, ?_⟩
  rintro ⟨e, a, d, up⟩
  refine ⟨⟨e, a, d⟩, ?_, up⟩
  -- A viable full node lies below justification, so its pending parent does too.
  rcases (closed _ a).1.eq_or_parent with eq | above
  · cases ForkChoiceNode.toModel_injective eq
  · exact above

end EthLib.Consensus
