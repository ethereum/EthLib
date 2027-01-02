module

public import EthLib.Consensus.Proofs.ForkChoice.SlashingPivot
import EthLib.Consensus.Proofs.ForkChoice.ProposerBoost
import all EthLib.Consensus.Proofs.ForkChoice.SlashingPivot

/-!
# Proofs: why two Gloas heads differ

The stores share the block map, viable nodes, current slot, justified root and state.

They also agree on payload verification and the boost root.

Votes for different payload statuses at the same root can change both winning margins.

A split with two zero margins needs a boosted block on the empty node of the previous slot.

It also needs both payload committee majorities in one store and not in the other, under [EIP-7732].

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice-changes
-/

@[expose] public section

namespace EthLib.Consensus.Store

open EthLib EthLib.Base EthLib.Consensus

section
variable {p : Preset} {f : Base.Fork} {s t : Store p f} {c : Config}
  {J : BeaconState p f} {h h' x y q : ForkChoiceNode}

/-- Active unslashed stake with a supported node in exactly one store. -/
def oneSidedNodeStake (s t : Store p f) (J : BeaconState p f) : ℕ :=
  ((unslashedActiveBalances J).map fun (i, bal) =>
    if (s.latestNode i).isSome != (t.latestNode i).isSome then bal.toNat else 0).sum

/-- Active unslashed stake with supported nodes in both stores that differ, even at one root. -/
def differentNodeStake (s t : Store p f) (J : BeaconState p f) : ℕ :=
  ((unslashedActiveBalances J).map fun (i, bal) =>
    if (s.latestNode i).isSome && (t.latestNode i).isSome && s.latestNode i != t.latestNode i
    then bal.toNat else 0).sum

/-- Support in just the first store needs a vote there and a different vote or none in the other. -/
private theorem latestNode_ne_of_support (blocks : s.blocks = t.blocks) {i : ValidatorIndex}
    (yes : s.voteCountsFor x i = true) (no : t.voteCountsFor x i = false) :
    (s.latestNode i).isSome = true ∧ s.latestNode i ≠ t.latestNode i := by
  obtain ⟨m, n, msg, included, node, anc⟩ := s.exists_of_voteCountsFor yes
  have vote : s.latestNode i = some n.toModel := by
    rw [latestNode, included, msg]
    simp [node, Except.toOption]
  rw [vote]
  refine ⟨rfl, fun same => ?_⟩
  -- An equal supported node has the same ancestry in the common block map.
  have other := same.symm
  unfold latestNode at other
  split at other
  · contradiction
  next kept =>
    obtain ⟨k, found, read⟩ := Option.bind_eq_some_iff.mp other
    obtain ⟨r, ok, eq⟩ := Option.map_eq_some_iff.mp read
    cases ForkChoiceNode.toModel_injective eq
    cases result : t.getSupportedNode k with
    | error _ => simp [result, Except.toOption] at ok
    | ok supported =>
      simp only [result, Except.toOption, Option.some.injEq] at ok
      subst supported
      have counts := t.voteCountsFor_of_check (node := x) (descends := true) found
        (Bool.eq_false_iff.mpr kept) (by
          rw [result]
          exact (isAncestor_congr_blocks blocks _ _).symm.trans anc)
      simp [counts] at no

/-- The two winning tallies exceed the two rival tallies by a bounded amount.

That amount is the one-sided stake plus twice the different-node stake. -/
private theorem voteSum_bound (blocks : s.blocks = t.blocks) (J : BeaconState p f)
    (x y : ForkChoiceNode) :
    let entries := unslashedActiveBalances J
    voteSum entries (s.voteCountsFor x) + voteSum entries (t.voteCountsFor y) ≤
      voteSum entries (t.voteCountsFor x) + voteSum entries (s.voteCountsFor y) +
      s.oneSidedNodeStake t J + 2 * s.differentNodeStake t J := by
  -- Work in registry order as the tally does, without converting indices to a set.
  simp only [oneSidedNodeStake, differentNodeStake, voteSum]
  induction unslashedActiveBalances J with
  | nil => simp
  | cons entry rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have left := latestNode_ne_of_support (x := x) (i := entry.1) blocks
    have right := latestNode_ne_of_support (x := y) (i := entry.1) blocks.symm
    have step :
        (if s.voteCountsFor x entry.1 then entry.2.toNat else 0) +
        (if t.voteCountsFor y entry.1 then entry.2.toNat else 0) ≤
        (if t.voteCountsFor x entry.1 then entry.2.toNat else 0) +
        (if s.voteCountsFor y entry.1 then entry.2.toNat else 0) +
        (if (s.latestNode entry.1).isSome != (t.latestNode entry.1).isSome then
          entry.2.toNat else 0) +
        2 * (if (s.latestNode entry.1).isSome && (t.latestNode entry.1).isSome &&
          s.latestNode entry.1 != t.latestNode entry.1 then entry.2.toNat else 0) := by
      simp only [Bool.and_eq_true, bne_iff_ne]
      grind
    omega

/-- A common boost root can change the margin sum by at most the difference of the boost scores. -/
private theorem boostBonus_bound (gl : .glamsterdam ≤ f) (blocks : s.blocks = t.blocks)
    (boost : s.proposerBoostRoot = t.proposerBoostRoot) (c : Config) (x y : ForkChoiceNode) :
    let a := s.boostScoreOfGloas c gl
    let b := t.boostScoreOfGloas c gl
    boostBonus s c x + boostBonus t c y ≤
      boostBonus t c x + boostBonus s c y + (max a b - min a b) := by
  simp only [boostBonus, boost, isAncestor_congr_blocks blocks, gl, ↓reduceDIte]
  split_ifs <;> omega

/-! ## A tie on the previous slot's payload -/

/-- With a boosted child on the empty node, only the first store has both committee majorities. -/
def PayloadTie (s t : Store p f) (c : Config) (gl : .glamsterdam ≤ f) (r : Root) : Prop :=
  ∃ parent child next ta da tb db,
    -- The parent is from the previous slot and its payload is verified.
    s.blocks[r]? = some parent ∧ Uint64.addChecked parent.slot 1 = .ok next ∧
    s.getCurrentSlot c = .ok next ∧ s.isPayloadVerified gl r = true ∧
    t.isPayloadVerified gl r = true ∧
    -- The boosted child builds on the empty node, even if the weight boost is off.
    s.proposerBoostRoot ≠ Vector.replicate 32 0 ∧
    s.blocks[s.proposerBoostRoot]? = some child ∧ child.parentRoot = r ∧
    parentPayloadStatus child parent = .empty ∧
    -- Both stores read both vote vectors.
    (s.payloadTimelinessVote gl)[r]? = some ta ∧ (s.payloadDataAvailabilityVote gl)[r]? = some da ∧
    (t.payloadTimelinessVote gl)[r]? = some tb ∧ (t.payloadDataAvailabilityVote gl)[r]? = some db ∧
    -- Both counts exceed half the seats in the first store.
    ptcThreshold p < ta.toList.countP (· == some true) ∧
    ptcThreshold p < da.toList.countP (· == some true) ∧
    -- At least one count falls at or below half in the second.
    (tb.toList.countP (· == some true) ≤ ptcThreshold p ∨
      db.toList.countP (· == some true) ≤ ptcThreshold p) ∧
    s.shouldExtendPayload c gl r = .ok true ∧ t.shouldExtendPayload c gl r = .ok false

/-- A successful decision on a verified payload reads both vectors. -/
private theorem votes_of_extend {gl : .glamsterdam ≤ f} {r : Root}
    {parent : BeaconBlock p f} {next : Slot} {answer : Bool}
    (found : s.blocks[r]? = some parent) (slot : Uint64.addChecked parent.slot 1 = .ok next)
    (now : s.getCurrentSlot c = .ok next) (verified : s.isPayloadVerified gl r = true)
    (read : s.shouldExtendPayload c gl r = .ok answer) :
    ∃ time data, (s.payloadTimelinessVote gl)[r]? = some time ∧
      (s.payloadDataAvailabilityVote gl)[r]? = some data := by
  cases time : (s.payloadTimelinessVote gl)[r]? with
  | none =>
    rw [shouldExtendPayload_of_unknown_timeliness found slot now verified time] at read
    contradiction
  | some ta =>
    cases data : (s.payloadDataAvailabilityVote gl)[r]? with
    | none =>
      rw [shouldExtendPayload_of_unknown_availability found slot now verified time data] at read
      contradiction
    | some da => exact ⟨ta, da, rfl, rfl⟩

/-- Opposite decisions force a boosted child on empty and a change of strict majority. -/
private theorem payloadTie_of_extend {gl : .glamsterdam ≤ f} {r : Root}
    -- Both stores hold the same blocks and boost the same root.
    (blocks : s.blocks = t.blocks) (boost : s.proposerBoostRoot = t.proposerBoostRoot)
    -- The first store holds the parent at this root.
    {parent : BeaconBlock p f} {next : Slot} (found : s.blocks[r]? = some parent)
    -- The next slot fits.
    (slot : Uint64.addChecked parent.slot 1 = .ok next)
    -- Both clocks read that slot.
    (now : s.getCurrentSlot c = .ok next) (now' : t.getCurrentSlot c = .ok next)
    -- Both verified the payload.
    (verified : s.isPayloadVerified gl r = true) (verified' : t.isPayloadVerified gl r = true)
    -- The first store extends the payload.
    (yes : s.shouldExtendPayload c gl r = .ok true)
    -- The second does not.
    (no : t.shouldExtendPayload c gl r = .ok false) :
    -- The two sets of votes straddle a threshold.
    s.PayloadTie t c gl r := by
  have found' : t.blocks[r]? = some parent := by rw [← blocks, found]
  obtain ⟨ta, da, time, data⟩ := votes_of_extend found slot now verified yes
  obtain ⟨tb, db, time', data'⟩ := votes_of_extend found' slot now' verified' no
  have decisions := And.intro yes no
  rw [shouldExtendPayload_of_votes found slot now verified
    (payloadTimeliness_of_verified time verified)
    (payloadDataAvailability_of_verified data verified)] at yes
  rw [shouldExtendPayload_of_votes found' slot now' verified'
    (payloadTimeliness_of_verified time' verified')
    (payloadDataAvailability_of_verified data' verified'), ← boost] at no
  -- A negative answer excludes both a joint majority and the zero boost root.
  split at no
  · cases no
  next failed =>
    obtain ⟨miss, nonzero⟩ := not_or.mp failed
    simp only [bind_ok_iff, block_ok_iff, ← blocks] at no
    obtain ⟨child, held, onParent⟩ := no
    split at onParent
    · cases onParent
    next same =>
      have link := of_not_not same
      simp only [isParentNodeFull, getParentPayloadStatus, link, block_ok_iff.mpr found',
        bind, Except.bind, pure, Except.pure, Except.ok.injEq, beq_eq_false_iff_ne] at onParent
      have empty : parentPayloadStatus child parent = .empty := by
        have nonpending := parentPayloadStatus_ne_pending (block := child) (parent := parent) gl
        cases status : parentPayloadStatus child parent with
        | empty => rfl
        | full => exact (onParent status).elim
        | pending => exact (nonpending status).elim
      -- The fallback is the same in both stores, so only both majorities can give full.
      split at yes
      next passed =>
        have both := passed.resolve_right nonzero
        simp only [Bool.and_eq_true, ptcMajority, decide_eq_true_eq] at both miss
        exact ⟨parent, child, next, ta, da, tb, db, found, slot, now, verified, verified',
          nonzero, held, link, empty, time, data, time', data', both.1, both.2, by omega, decisions⟩
      next =>
        simp [block_ok_iff.mpr held, link, isParentNodeFull, getParentPayloadStatus,
          block_ok_iff.mpr found, empty, bind, Except.bind, pure, Except.pure] at yes

/-- With both variants viable, a successful choice reads the extension decision. -/
private theorem choice_of_previous {gl : .glamsterdam ≤ f} {r : Root}
    -- The store holds this block.
    {parent : BeaconBlock p f} {next : Slot} (found : s.blocks[r]? = some parent)
    -- The next slot is the current one.
    (slot : Uint64.addChecked parent.slot 1 = .ok next) (now : s.getCurrentSlot c = .ok next)
    -- The store has verified its payload.
    (verified : s.isPayloadVerified gl r = true) {nodes : List ForkChoiceNode}
    -- The empty node is viable.
    (empty : { root := r, payloadStatus := .empty } ∈ nodes)
    -- The full node is viable too.
    (full : { root := r, payloadStatus := .full } ∈ nodes)
    -- The walk chooses a child.
    (pick : s.heaviestChild c s.justifiedTally nodes { root := r } = .ok (some x)) :
    -- The child is full exactly when the payload extends.
    ∃ b, s.shouldExtendPayload c gl r = .ok b ∧
      x = { root := r, payloadStatus := if b then .full else .empty } := by
  -- Weighing the full child must have produced its tiebreaker, even if empty won.
  have kids := getNodeChildren_of_pending (store := s) (node := { root := r }) gl rfl
  obtain ⟨_, high⟩ := heaviestChild_wins kids pick
  obtain ⟨_, _, _, _, _, _, _, tie, _⟩ := high { root := r, payloadStatus := .full }
    (by simp [verified, full])
  have prev := isPreviousSlotPayloadDecision_of_previous (status := .full) found slot now
    (by decide)
  cases ext : s.shouldExtendPayload c gl r with
  | error _ =>
    simp [tiebreaker, gl, getPayloadStatusTiebreaker, prev, ext, bind, Except.bind] at tie
  | ok b =>
    exact ⟨b, rfl, Option.some.inj (Except.ok.inj (pick.symm.trans
      (heaviestChild_of_previousSlot found slot now verified empty full ext)))⟩

/-- Two different choices on a previous-slot payload put the majorities on the full side. -/
private theorem payloadTie_of_split (gl : .glamsterdam ≤ f)
    -- Both stores hold the same blocks and read the same slot.
    (blocks : s.blocks = t.blocks) (clock : s.getCurrentSlot c = t.getCurrentSlot c)
    -- They agree on local verification.
    (verified : ∀ r, s.isPayloadVerified gl r = t.isPayloadVerified gl r)
    -- They boost the same root.
    (boost : s.proposerBoostRoot = t.proposerBoostRoot)
    -- The viable tree is common.
    {nodes : List ForkChoiceNode}
    -- The first walk chooses x.
    (pick : s.heaviestChild c s.justifiedTally nodes q = .ok (some x))
    -- The second chooses y.
    (pick' : t.heaviestChild c t.justifiedTally nodes q = .ok (some y))
    -- The choices differ.
    (ne : x ≠ y)
    -- The first store lists these children of the pivot.
    {kids : List ForkChoiceNode} (read : s.getNodeChildren q = .ok kids)
    -- Both choices are among them and x decides a previous-slot payload.
    (mx : x ∈ kids) (my : y ∈ kids) (prev : s.isPreviousSlotPayloadDecision c x = .ok true) :
    -- The parent is pending and the children have its root.
    q.payloadStatus = .pending ∧ x.root = q.root ∧ y.root = q.root ∧
    -- The full child wins only in the store with both majorities.
    ((x.payloadStatus = .full ∧ y.payloadStatus = .empty ∧ s.PayloadTie t c gl q.root) ∨
     (y.payloadStatus = .full ∧ x.payloadStatus = .empty ∧ t.PayloadTie s c gl q.root)) := by
  obtain ⟨decided, parent, next, found, slot, now⟩ := isPreviousSlotPayloadDecision_eq_true prev
  have pending : q.payloadStatus = .pending := by
    by_contra other
    exact decided ((mem_getNodeChildren_of_gloas gl other read).mp mx).1
  obtain ⟨r, status⟩ := q
  change status = .pending at pending
  subst status
  cases Except.ok.inj (read.symm.trans (getNodeChildren_of_pending gl rfl))
  -- Two distinct choices require both children of the pending node.
  have checked : s.isPayloadVerified gl r = true := by
    by_contra fail
    simp [fail] at mx my
    exact ne (mx.trans my.symm)
  simp only [checked, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at mx my
  have root : x.root = r := by rcases mx with rfl | rfl <;> rfl
  rw [root] at found
  have variants : ({ root := r, payloadStatus := .empty } : ForkChoiceNode) ∈ nodes ∧
      ({ root := r, payloadStatus := .full } : ForkChoiceNode) ∈ nodes := by
    have inX := mem_nodes_of_heaviestChild pick
    have inY := mem_nodes_of_heaviestChild pick'
    grind
  have other : t.blocks[r]? = some parent := by rw [← blocks, found]
  have now' := clock.symm.trans now
  have checked' := (verified r).symm.trans checked
  obtain ⟨a, first, rfl⟩ :=
    choice_of_previous found slot now checked variants.1 variants.2 pick
  obtain ⟨b, second, rfl⟩ :=
    choice_of_previous other slot now' checked' variants.1 variants.2 pick'
  refine ⟨rfl, rfl, rfl, ?_⟩
  cases a <;> cases b
  · exact (ne rfl).elim
  · exact Or.inr ⟨rfl, rfl, payloadTie_of_extend blocks.symm boost.symm other slot now' now
      checked' checked second first⟩
  · exact Or.inl ⟨rfl, rfl, payloadTie_of_extend blocks boost found slot now now'
      checked checked' first second⟩
  · exact (ne rfl).elim

/-! ## The split of the two walks -/

/-- Outside a previous-slot payload decision, the status alone gives the tiebreaker. -/
private theorem tie_of_ordinary (gl : .glamsterdam ≤ f) {rank : UInt8}
    (ordinary : s.isPreviousSlotPayloadDecision c x ≠ .ok true)
    (read : s.tiebreaker c x = .ok rank) : rank = x.payloadStatus.code := by
  simp only [tiebreaker, gl, ↓reduceDIte] at read
  cases prev : s.isPreviousSlotPayloadDecision c x with
  | error _ => simp [getPayloadStatusTiebreaker, prev, bind, Except.bind] at read
  | ok b =>
    cases b
    · exact Except.ok.inj (read.symm.trans (getPayloadStatusTiebreaker_of_not_decision prev))
    · exact (ordinary prev).elim

/-- From Gloas, different heads require a bounded positive margin sum or a payload tie. -/
theorem exists_pivot_with_vote_bound_of_getHead_ne_of_gloas
    -- The fork is Gloas or later.
    (gl : .glamsterdam ≤ f)
    -- The stores hold the same blocks.
    (blocks : s.blocks = t.blocks)
    -- They compute the same viable nodes.
    (tree : s.getFilteredNodeTree c = t.getFilteredNodeTree c)
    -- Both read the same current slot.
    (clock : s.getCurrentSlot c = t.getCurrentSlot c)
    -- The walks start at the same justified root.
    (justified : s.justifiedCheckpoint.root = t.justifiedCheckpoint.root)
    -- The first store reads the justified state J.
    (stateS : s.checkpointState s.justifiedCheckpoint = .ok J)
    -- The second reads the same state.
    (stateT : t.checkpointState t.justifiedCheckpoint = .ok J)
    -- Both stores have verified the same payloads.
    (verified : ∀ r, s.isPayloadVerified gl r = t.isPayloadVerified gl r)
    -- The boost root is common, but the decision to apply the boost can differ.
    (boost : s.proposerBoostRoot = t.proposerBoostRoot)
    -- Both head reads succeed.
    (first : s.getHead c = .ok h) (second : t.getHead c = .ok h')
    -- The results differ in root or payload status.
    (diff : h ≠ h') :
    -- The stores share a viable pivot.
    ∃ (nodes : List ForkChoiceNode) (q x y : ForkChoiceNode) (w z u v : Gwei),
      s.getFilteredNodeTree c = .ok nodes ∧ t.getFilteredNodeTree c = .ok nodes ∧ q ∈ nodes ∧
      -- Both walks reach their respective heads from the pivot.
      s.getHeadFrom c s.justifiedTally nodes q = .ok h ∧
      t.getHeadFrom c t.justifiedTally nodes q = .ok h' ∧
      -- They choose distinct children there.
      s.heaviestChild c s.justifiedTally nodes q = .ok (some x) ∧
      t.heaviestChild c t.justifiedTally nodes q = .ok (some y) ∧ x ≠ y ∧
      -- Each store weighs both children.
      s.getWeight c s.justifiedTally x = .ok w ∧ s.getWeight c s.justifiedTally y = .ok z ∧
      t.getWeight c t.justifiedTally x = .ok u ∧ t.getWeight c t.justifiedTally y = .ok v ∧
      -- Each winner weighs at least as much as its rival.
      z ≤ w ∧ u ≤ v ∧
      -- Sum the two winning margins.
      let swing := (w.toNat - z.toNat) + (v.toNat - u.toNat)
      -- Each store decides separately whether to apply the boost.
      let a := s.boostScoreOfGloas c gl
      let b := t.boostScoreOfGloas c gl
      -- A vote in one store can add to one margin, a vote for different nodes to both.
      (0 < swing ∧ swing ≤ s.oneSidedNodeStake t J + 2 * s.differentNodeStake t J +
        -- Only the difference between the applicable boost scores can add to that bound.
        (max a b - min a b)) ∨
      -- Otherwise all four weights are zero at a pending node of the previous slot.
      (w = 0 ∧ z = 0 ∧ u = 0 ∧ v = 0 ∧
        q.payloadStatus = .pending ∧ x.root = q.root ∧ y.root = q.root ∧
        -- Only the store with both strict majorities chooses full.
        ((x.payloadStatus = .full ∧ y.payloadStatus = .empty ∧ s.PayloadTie t c gl q.root) ∨
         (y.payloadStatus = .full ∧ x.payloadStatus = .empty ∧ t.PayloadTie s c gl q.root))) := by
  have children (n : ForkChoiceNode) : s.getNodeChildren n = t.getNodeChildren n := by
    simp only [getNodeChildren, block, blocks, verified]
  have decision (n : ForkChoiceNode) :
      s.isPreviousSlotPayloadDecision c n = t.isPreviousSlotPayloadDecision c n := by
    simp only [isPreviousSlotPayloadDecision, block, blocks, clock]
  -- An empty viable tree would give both stores the empty node of the justified root.
  rw [getHead, ← tree, ← justified] at second
  rw [getHead] at first
  cases read : s.getFilteredNodeTree c with
  | error _ => simp [read, bind, Except.bind] at first
  | ok nodes =>
    simp only [read, bind, Except.bind] at first second
    split at first
    next empty =>
      rw [ite_eq_left empty] at second
      exact (diff (Except.ok.inj (first.symm.trans second))).elim
    next nonempty =>
      rw [ite_eq_right nonempty] at second
      obtain ⟨q, x, y, -, mem, left, right, pick, pick', ne⟩ :=
        exists_pivot_of_getHeadFrom_ne (s := s) (t := t) (inside := fun _ => True)
          trivial (fun n _ => children n) (by intros; trivial)
          (filterNodeTree_self read) first second diff
      -- Compare the same two children under each store's own weights and tie rules.
      obtain ⟨kids, _, listed, _⟩ := heaviestChild_eq pick
      obtain ⟨mx, high⟩ := heaviestChild_wins listed pick
      obtain ⟨my, high'⟩ := heaviestChild_wins ((children q).symm.trans listed) pick'
      obtain ⟨w, z, tx, ty, wx, wy, hx, hy, ge⟩ := high y my
      obtain ⟨v, u, ty', tx', vy, vx, hy', hx', ge'⟩ := high' x mx
      obtain ⟨keys, same⟩ := tiebreaker_ne_of_siblings listed (List.mem_filter.mp mx).1
        (List.mem_filter.mp my).1 ne hx hy
      refine ⟨nodes, q, x, y, w, z, u, v, rfl, tree.symm.trans read, mem, left, right,
        pick, pick', ne, wx, wy, vx, vy, ?_⟩
      by_cases prev : s.isPreviousSlotPayloadDecision c x = .ok true
      · -- Neither votes nor boost enter a previous-slot decision.
        have prevY := (same gl).mp prev
        have zeroW := Except.ok.inj (wx.symm.trans (getWeight_of_payloadDecision gl prev))
        have zeroZ := Except.ok.inj (wy.symm.trans (getWeight_of_payloadDecision gl prevY))
        have zeroU := Except.ok.inj (vx.symm.trans
          (getWeight_of_payloadDecision gl ((decision x).symm.trans prev)))
        have zeroV := Except.ok.inj (vy.symm.trans
          (getWeight_of_payloadDecision gl ((decision y).symm.trans prevY)))
        exact ⟨by simp [zeroW, zeroZ], by simp [zeroU, zeroV], Or.inr ⟨zeroW, zeroZ, zeroU, zeroV,
          payloadTie_of_split gl blocks clock verified boost pick pick' ne listed
            (List.mem_filter.mp mx).1 (List.mem_filter.mp my).1 prev⟩⟩
      -- The two rankings now use identical tiebreakers, so at least one margin is positive.
      have offY := mt (same gl).mpr prev
      have offX' := (decision x) ▸ prev
      have offY' := (decision y) ▸ offY
      rw [(tie_of_ordinary gl offX' hx').trans (tie_of_ordinary gl prev hx).symm,
          (tie_of_ordinary gl offY' hy').trans (tie_of_ordinary gl offY hy).symm] at ge'
      obtain ⟨wins, wins', pos⟩ := swing_pos_of_compareWeighted_isGE keys ge ge'
      refine ⟨wins, wins', Or.inl ⟨pos, ?_⟩⟩
      -- Separate the four tallies from the boost before taking differences.
      have one := getWeight_eq_sum_add_bonus stateS (fun _ => prev) wx
      have two := getWeight_eq_sum_add_bonus stateS (fun _ => offY) wy
      have three := getWeight_eq_sum_add_bonus stateT (fun _ => offX') vx
      have four := getWeight_eq_sum_add_bonus stateT (fun _ => offY') vy
      have stake := voteSum_bound blocks J x y
      have bonus := boostBonus_bound gl blocks boost c x y
      dsimp only at stake bonus ⊢
      rw [UInt64.le_iff_toNat_le] at wins wins'
      omega

end

end EthLib.Consensus.Store
