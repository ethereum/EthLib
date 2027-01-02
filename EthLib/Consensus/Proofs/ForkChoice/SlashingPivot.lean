module

public import EthLib.Consensus.Proofs.ForkChoice.Handlers
public import EthLib.Consensus.Proofs.ForkChoice.PayloadGhost
public import EthLib.Consensus.Proofs.ForkChoice.Supporters

/-!
# Proofs: stake and boost at a split in two LMD-GHOST walks

After one accepted attester slashing, lost stake and boost explain the two winning margins.

At a split in two pre-Gloas walks, a vote in just one store adds its stake to one margin at most.

A voter whose stores hold votes for different roots can add its stake to both.

With the same tree, boost and shared votes, the stake excluded on just one side bounds the margins.

If that stake is zero, the two stores choose the same head.
-/

@[expose] public section

namespace EthLib.Consensus.Store

open EthLib EthLib.Base EthLib.Consensus
open EthLib.Consensus.Models (stake)

section
variable {p : Preset} {f : Base.Fork} {s : Store p f} {c : Config}
  {J : BeaconState p f} {x : ForkChoiceNode} {w : Gwei}

/-- Adding equivocators does not change `filterNodeTree`. -/
private theorem filterNodeTree_addEquivocators (s : Store p f) (d : AttesterSlashing p f)
    (c : Config) (n : ForkChoiceNode) :
    (s.addEquivocators d).filterNodeTree c n = s.filterNodeTree c n := by
  have leaf (n : ForkChoiceNode) : (s.addEquivocators d).isViableLeaf c n =
      s.isViableLeaf c n := by
    have same : (s.addEquivocators d).blocks = s.blocks := rfl
    simp only [Store.isViableLeaf, Store.getCheckpointBlock, getAncestor_congr_blocks same]
    rfl
  induction eq : s.nodeRank n using Nat.strongRecOn generalizing n with
  | _ rank ih =>
    rw [Store.filterNodeTree, Store.filterNodeTree]
    have kids : (s.addEquivocators d).getNodeChildren n = s.getNodeChildren n := rfl
    have smaller (m : ForkChoiceNode) : (s.addEquivocators d).nodeRank m = s.nodeRank m := rfl
    rw [kids]
    apply congrArg (fun k => s.getNodeChildren n >>= k)
    funext cs
    simp only [leaf, smaller]
    split
    next => rfl
    next =>
      congr 2
      funext m
      split
      next less =>
        exact ih _ (by rwa [← eq]) m rfl
      next => rfl

/-- The validators named in both attestations of a slashing. -/
private def jointSigners (d : AttesterSlashing p f) : Finset ValidatorIndex :=
  d.attestation1.attestingIndices.data.toList.toFinset ∩
    d.attestation2.attestingIndices.data.toList.toFinset

/-- Total stake supporting a fork-choice node in the store. -/
private def nodeSupport (s : Store p f) (J : BeaconState p f) (x : ForkChoiceNode) : Nat :=
  stake (fun i => balanceAt J i.toNat) (s.supportersOf J x)

/-- Stake lost by a fork-choice node from the joint signers of a slashing. -/
private def lostStake (s : Store p f) (d : AttesterSlashing p f) (J : BeaconState p f)
    (x : ForkChoiceNode) : Nat :=
  stake (fun i => balanceAt J i.toNat) (s.supportersOf J x ∩ jointSigners d)

/-- Adding equivocators removes exactly the stake of joint signers who supported the node. -/
private theorem support_addEquivocators (s : Store p f) (d : AttesterSlashing p f)
    (J : BeaconState p f) (x : ForkChoiceNode) :
    nodeSupport (s.addEquivocators d) J x + lostStake s d J x = nodeSupport s J x := by
  have vote (i : ValidatorIndex) : (s.addEquivocators d).voteCountsFor x i = true ↔
      s.voteCountsFor x i = true ∧ i ∉ jointSigners d := by
    have leaf (m : LatestMessage f) : (s.addEquivocators d).getSupportedNode m =
        s.getSupportedNode m := rfl
    have eq : (s.addEquivocators d).latestMessages = s.latestMessages := rfl
    have same : (s.addEquivocators d).blocks = s.blocks := rfl
    simp only [Store.voteCountsFor, eq, isAncestor_congr_blocks same, leaf, List.contains_iff_mem,
      Store.mem_addEquivocators, jointSigners, Finset.mem_inter, List.mem_toFinset]
    by_cases already : i ∈ s.equivocatingIndices
    all_goals
      by_cases joint : i ∈ d.attestation1.attestingIndices.data ∧
        i ∈ d.attestation2.attestingIndices.data
    all_goals
      simp only [Array.mem_def] at joint
      cases s.latestMessages[i]?
    all_goals
      simp only [Array.mem_def, already, joint, or_true, or_false,
        reduceIte, Bool.false_eq_true, not_true_eq_false, not_false_eq_true,
        and_true, and_false, iff_self]
  have sets : (s.addEquivocators d).supportersOf J x = s.supportersOf J x \ jointSigners d := by
    ext i
    simp only [Store.supportersOf, Finset.mem_sdiff, List.mem_toFinset, List.mem_map,
      List.mem_filter, vote, Prod.exists]
    grind
  unfold nodeSupport lostStake stake
  rw [sets, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]

/-- Proposer boost contribution to a fork-choice node. -/
private def boostBonus (s : Store p f) (c : Config) (n : ForkChoiceNode) : Nat :=
  if (s.isAncestor { root := s.proposerBoostRoot, payloadStatus := .pending } n).toOption =
      some true then
    if gl : .glamsterdam ≤ f then s.boostScoreOfGloas c gl else s.boostScore c
  else 0

/-- Adding equivocators keeps the boost contribution when the boost decision is unchanged. -/
private theorem boostBonus_addEquivocators (d : AttesterSlashing p f)
    (stable : ∀ gl : .glamsterdam ≤ f,
      s.shouldApplyProposerBoost c gl = (s.addEquivocators d).shouldApplyProposerBoost c gl)
    (n : ForkChoiceNode) :
    boostBonus (s.addEquivocators d) c n = boostBonus s c n := by
  have root : (s.addEquivocators d).proposerBoostRoot = s.proposerBoostRoot := rfl
  have same : (s.addEquivocators d).blocks = s.blocks := rfl
  simp only [boostBonus, root, isAncestor_congr_blocks same]
  by_cases gl : .glamsterdam ≤ f
  next =>
    simp only [gl, reduceDIte, Store.boostScoreOfGloas, ← stable gl]
    rfl
  next =>
    simp only [gl, reduceDIte]
    rfl

/-- Sum the effective balances of the entries selected by a vote test. -/
private def voteSum (entries : List (ValidatorIndex × Gwei)) (test : ValidatorIndex → Bool) : ℕ :=
  (entries.map fun entry => if test entry.1 then entry.2.toNat else 0).sum

/-- Outside a previous-slot payload decision the weight adds the boost to the tally. -/
private theorem getWeight_eq_sum_add_bonus
    (source : s.checkpointState s.justifiedCheckpoint = .ok J)
    (no : .glamsterdam ≤ f → s.isPreviousSlotPayloadDecision c x ≠ .ok true)
    (hw : s.getWeight c s.justifiedTally x = .ok w) :
    w.toNat = voteSum (unslashedActiveBalances J) (s.voteCountsFor x) + boostBonus s c x := by
  have plain : (if .glamsterdam ≤ f then s.isPreviousSlotPayloadDecision c x
      else pure false) = .ok false := by
    split
    next hf =>
      cases r : s.isPreviousSlotPayloadDecision c x with
      | error _ => simp [Store.getWeight, hf, r, bind, Except.bind] at hw
      | ok val =>
        cases val with
        | false => rfl
        | true => exact (no hf r).elim
    next => rfl
  have form : s.getWeight c s.justifiedTally x =
      (s.scoreFromTally (s.tallyVotes J) x >>= fun a =>
        (if gl : .glamsterdam ≤ f then s.shouldApplyProposerBoost c gl
          else pure (decide (s.proposerBoostRoot ≠ Vector.replicate 32 0))) >>= fun b => do
        if !b then return a else
        let boosted : ForkChoiceNode := { root := s.proposerBoostRoot, payloadStatus := .pending }
        let q ← if ← s.isAncestor boosted x then s.getProposerScore c else pure 0
        (Uint64.addChecked a q).mapError .arith) := by
    rw [Store.getWeight, Store.justifiedTally_of_state source]
    split at plain
    next hf =>
      simp only [hf, reduceIte, reduceDIte, plain, bind, Except.bind, Bool.false_eq_true]
    next hf =>
      simp only [hf, reduceIte, reduceDIte, bind, Except.bind, pure, Except.pure,
        Bool.false_eq_true]
  rw [form] at hw
  cases score : s.scoreFromTally (s.tallyVotes J) x with
  | error _ => simp [score, bind, Except.bind] at hw
  | ok a =>
    rw [score] at hw
    have step : voteSum (unslashedActiveBalances J) (s.voteCountsFor x) = a.toNat :=
      (s.getAttestationScore_toNat_eq_sum (state := J) score).symm
    rw [step]
    generalize hb : (if gl : .glamsterdam ≤ f then s.shouldApplyProposerBoost c gl
      else (pure (decide (s.proposerBoostRoot ≠ Vector.replicate 32 0)) :
        Except ForkChoiceError Bool)) = ctrl at hw
    simp only [bind, Except.bind] at hw
    cases ctrl with
    | error _ => cases hw
    | ok b =>
      cases b with
      | false =>
        have h : a = w := Except.ok.inj hw
        rw [h, boostBonus]
        split
        next =>
          split at hb
          next later =>
            simp [later, Store.boostScoreOfGloas, hb]
          next earlier =>
            simp [pure, Except.pure] at hb
            simp [earlier, Store.boostScore, hb]
        next => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, reduceIte] at hw
        cases anc : s.isAncestor { root := s.proposerBoostRoot, payloadStatus := .pending } x with
        | error _ => simp [anc] at hw
        | ok ancVal =>
          cases ancVal
          next =>
            simp [anc, pure, Except.pure, Except.mapError] at hw
            cases add : Uint64.addChecked a 0 with
            | error _ => simp [add] at hw
            | ok sum =>
              simp only [add, Except.ok.injEq] at hw
              subst w
              simp [boostBonus, anc, Except.toOption, (Uint64.addChecked_ok_iff.mp add).2]
          next =>
            simp [anc, Except.mapError] at hw
            cases prop : s.getProposerScore c with
            | error _ => simp [prop] at hw
            | ok q =>
              cases add : Uint64.addChecked a q with
              | error _ => simp [prop, add] at hw
              | ok sum =>
                simp only [prop, add, Except.ok.injEq] at hw
                subst w
                rw [(Uint64.addChecked_ok_iff.mp add).2]
                split at hb
                next later =>
                  simp [boostBonus, anc, Except.toOption, later, Store.boostScoreOfGloas, hb, prop]
                next earlier =>
                  simp [pure, Except.pure] at hb
                  simp [boostBonus, anc, Except.toOption, earlier, Store.boostScore, hb, prop]

/-- Outside a previous-slot payload decision, node weight is supporter stake plus proposer boost. -/
private theorem getWeight_eq_support_add_bonus
    (source : s.checkpointState s.justifiedCheckpoint = .ok J)
    (fits : J.RegistryIndexable)
    (no : .glamsterdam ≤ f → s.isPreviousSlotPayloadDecision c x ≠ .ok true)
    (hw : s.getWeight c s.justifiedTally x = .ok w) :
    w.toNat = nodeSupport s J x + boostBonus s c x := by
  rw [getWeight_eq_sum_add_bonus source no hw, nodeSupport, stake_supportersOf_eq_sum fits]
  rfl

end

section
variable {p : Preset} {f : Base.Fork} {s t : Store p f} {c : Config}
  {x y parent h h' : ForkChoiceNode} {w z u v : Gwei}
  {nodes kids : List ForkChoiceNode} {a b : Except ForkChoiceError VoteTally}

/-- Unfold one step of a successful `getHeadFrom` walk. -/
private theorem getHeadFrom_step (walk : s.getHeadFrom c a nodes parent = .ok h) :
    ∃ opt, s.heaviestChild c a nodes parent = .ok opt ∧
      match opt with
      | none => parent = h
      | some x => s.nodeRank x < s.nodeRank parent ∧ s.getHeadFrom c a nodes x = .ok h := by
  rw [Store.getHeadFrom] at walk
  cases read : s.heaviestChild c a nodes parent with
  | error _ => simp [read, bind, Except.bind] at walk
  | ok o =>
    refine ⟨o, rfl, ?_⟩
    cases o with
    | none => simpa [read, bind, Except.bind, pure, Except.pure] using walk
    | some x =>
      simp only [read, bind, Except.bind] at walk
      split at walk
      next lt => exact ⟨lt, walk⟩
      next => cases walk

/-- Two stores with the same node children stop at the same parents. -/
private theorem heaviestChild_eq_none_iff_of_children_eq {l r : Option ForkChoiceNode}
    (same : s.getNodeChildren parent = t.getNodeChildren parent)
    (one : s.heaviestChild c a nodes parent = .ok l)
    (two : t.heaviestChild c b nodes parent = .ok r) : l = none ↔ r = none := by
  obtain ⟨cs, xs, hc, hx, hl⟩ := heaviestChild_eq one
  obtain ⟨cs', ys, hc', hy, hr⟩ := heaviestChild_eq two
  subst l r
  cases Except.ok.inj (hc.symm.trans (same.trans hc'))
  rw [chooseHeaviest_eq_none, chooseHeaviest_eq_none, ← List.length_eq_zero_iff,
    ← List.length_eq_zero_iff, mapM_ok_length hx, mapM_ok_length hy]

/-- A chosen heaviest child is viable and ranks at least as high as every viable sibling. -/
private theorem heaviestChild_wins
    -- The store lists these children of the parent.
    (children : s.getNodeChildren parent = .ok kids)
    -- The walk selects the child `x`.
    (win : s.heaviestChild c a nodes parent = .ok (some x)) :
    -- The winner and each rival occur in the same list of viable children.
    let viable := kids.filter (fun n => decide (n ∈ nodes))
    x ∈ viable ∧ ∀ y, y ∈ viable →
      -- Both weights and both tie breakers are available.
      ∃ w z tx ty, s.getWeight c a x = .ok w ∧ s.getWeight c a y = .ok z ∧
        s.tiebreaker c x = .ok tx ∧ s.tiebreaker c y = .ok ty ∧
        -- The winner ranks at least as high as the rival.
        (compareWeighted { node := x, weight := w, tiebreaker := tx }
          { node := y, weight := z, tiebreaker := ty }).isGE := by
  obtain ⟨cs, ws, hc, hw, choice⟩ := heaviestChild_eq win
  cases Except.ok.inj (hc.symm.trans children)
  obtain ⟨w, tx, mx, ge⟩ := chooseHeaviest_some choice
  obtain ⟨k, member, read⟩ := mapM_ok_mem hw _ mx
  obtain ⟨eq, wx, tieX⟩ := weighNode_ok_iff.mp read
  change x = k at eq
  subst k
  refine ⟨member, fun y mem => ?_⟩
  obtain ⟨n, mz, ok⟩ := exists_mem_of_mapM_ok hw mem
  obtain ⟨eq, wy, tieY⟩ := weighNode_ok_iff.mp ok
  subst y
  exact ⟨w, n.weight, tx, n.tiebreaker, wx, wy, tieX, tieY, ge _ mz⟩

/-- Two walks on the same tree that reach different heads split at some pivot node. -/
private theorem exists_pivot_of_getHeadFrom_ne
    -- Both walks start in the shared tree.
    {inside : Root → Prop} (initial : inside parent.root)
    -- Both walks see the same children there.
    (same : ∀ n : ForkChoiceNode, inside n.root → s.getNodeChildren n = t.getNodeChildren n)
    -- Each child of a shared node also belongs to the shared tree.
    (step : ∀ n : ForkChoiceNode, inside n.root → ∀ cs, s.getNodeChildren n = .ok cs →
      ∀ child ∈ cs, inside child.root)
    -- The starting node is viable whenever the tree is nonempty.
    (start : nodes ≠ [] → parent ∈ nodes)
    -- The first walk reaches its head from the parent.
    (left : s.getHeadFrom c a nodes parent = .ok h)
    -- The second walk reaches a different head from that parent.
    (right : t.getHeadFrom c b nodes parent = .ok h')
    -- The two heads differ.
    (moved : h ≠ h') :
    -- From some node of the shared tree the two walks reach those heads,
    ∃ q x y, inside q.root ∧ q ∈ nodes ∧
      s.getHeadFrom c a nodes q = .ok h ∧ t.getHeadFrom c b nodes q = .ok h' ∧
      -- but choose different children there.
      s.heaviestChild c a nodes q = .ok (some x) ∧
      t.heaviestChild c b nodes q = .ok (some y) ∧ x ≠ y := by
  induction parent using Store.getHeadFrom.induct s with
  | _ q ih =>
    obtain ⟨l, hl, stepL⟩ := getHeadFrom_step left
    obtain ⟨r, hr, stepR⟩ := getHeadFrom_step right
    have iff := heaviestChild_eq_none_iff_of_children_eq (same q initial) hl hr
    cases l with
    | none =>
      cases iff.mp rfl
      exact (moved (stepL.symm.trans stepR)).elim
    | some x =>
      cases r with
      | none => cases iff.mpr rfl
      | some y =>
        have mem := mem_nodes_of_heaviestChild hl
        by_cases eq : x = y
        next =>
          subst y
          obtain ⟨cs, _, read, -⟩ := heaviestChild_eq hl
          have kept := step q initial cs read x (mem_children_of_heaviestChild read hl)
          exact ih _ stepL.1 kept (fun _ => mem) stepL.2 stepR.2
        next =>
          exact ⟨q, x, y, initial, start (List.ne_nil_of_mem mem), left, right, hl, hr, eq⟩

/-- Empty and full payload children of the same block have distinct tie breakers. -/
private theorem tiebreaker_empty_ne_full {r : Root} {tx ty : UInt8} (gl : .glamsterdam ≤ f)
    (hx : s.tiebreaker c { root := r, payloadStatus := .empty } = .ok tx)
    (hy : s.tiebreaker c { root := r, payloadStatus := .full } = .ok ty) :
    tx ≠ ty := by
  have same : s.isPreviousSlotPayloadDecision c { root := r, payloadStatus := .full } =
      s.isPreviousSlotPayloadDecision c { root := r, payloadStatus := .empty } := rfl
  simp only [Store.tiebreaker, gl, reduceDIte, reduceIte, Store.getPayloadStatusTiebreaker,
    same, bind, Except.bind, pure, Except.pure] at hx hy
  cases dec : s.isPreviousSlotPayloadDecision c { root := r, payloadStatus := .empty } with
  | error _ => simp [dec] at hx
  | ok b =>
    cases ext : s.shouldExtendPayload c gl r with
    | error _ =>
      cases b
      all_goals simp [dec, ext, PayloadStatus.code] at hx hy
      subst tx ty
      decide
    | ok q =>
      cases b
      all_goals cases q
      all_goals
        simp [dec, ext, PayloadStatus.code] at hx hy
        subst tx ty
        decide

/-- Distinct siblings with one root have distinct tie breakers; siblings share payload decisions. -/
private theorem tiebreaker_ne_of_siblings {tx ty : UInt8}
    (children : s.getNodeChildren parent = .ok kids) (mx : x ∈ kids) (my : y ∈ kids) (diff : x ≠ y)
    (hx : s.tiebreaker c x = .ok tx) (hy : s.tiebreaker c y = .ok ty) :
    (x.root = y.root → tx ≠ ty) ∧ (.glamsterdam ≤ f →
      (s.isPreviousSlotPayloadDecision c x = .ok true ↔
       s.isPreviousSlotPayloadDecision c y = .ok true)) := by
  have pending (n : ForkChoiceNode) (e : n.payloadStatus = .pending) :
      s.isPreviousSlotPayloadDecision c n ≠ .ok true := by
    simp [Store.isPreviousSlotPayloadDecision, bind_ok_iff, pure, Except.pure, e]
  have both (a : x.payloadStatus = .pending) (b : y.payloadStatus = .pending) :
      x.root = y.root → tx ≠ ty := by
    intro eq
    apply (diff _).elim
    cases x
    cases y
    simp only at eq a b
    simp [eq, a, b]
  by_cases gl : .glamsterdam ≤ f
  next =>
    by_cases hp : parent.payloadStatus = .pending
    next =>
      cases Except.ok.inj (children.symm.trans (Store.getNodeChildren_of_pending gl hp))
      let empty : ForkChoiceNode := { root := parent.root, payloadStatus := .empty }
      let full : ForkChoiceNode := { root := parent.root, payloadStatus := .full }
      have member (n : ForkChoiceNode) (inKids : n ∈
          (empty :: if s.isPayloadVerified gl parent.root then [full] else [])) :
          n = empty ∨ n = full := by
        split at inKids
        all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at inKids
        all_goals tauto
      rcases member x mx with rfl | rfl
      all_goals rcases member y my with rfl | rfl
      next => exact (diff rfl).elim
      next => exact ⟨fun _ => tiebreaker_empty_ne_full gl hx hy, fun _ => Iff.rfl⟩
      next => exact ⟨fun _ => (tiebreaker_empty_ne_full gl hy hx).symm, fun _ => Iff.rfl⟩
      next => exact (diff rfl).elim
    next =>
      have a := ((mem_getNodeChildren_of_gloas gl hp children).mp mx).1
      have b := ((mem_getNodeChildren_of_gloas gl hp children).mp my).1
      exact ⟨both a b, fun _ => iff_of_false (pending x a) (pending y b)⟩
  next =>
    have lt : f < .glamsterdam := Nat.lt_of_not_ge gl
    exact ⟨both ((mem_getNodeChildren lt children).mp mx).1
      ((mem_getNodeChildren lt children).mp my).1, fun h => (gl h).elim⟩

/-- Two opposite rankings with distinct tie-breaking keys force a positive total margin. -/
private theorem swing_pos_of_compareWeighted_isGE {tx ty : UInt8}
    (diff : x.root = y.root → tx ≠ ty)
    (first : (compareWeighted { node := x, weight := w, tiebreaker := tx }
      { node := y, weight := z, tiebreaker := ty }).isGE)
    (last : (compareWeighted { node := y, weight := v, tiebreaker := ty }
      { node := x, weight := u, tiebreaker := tx }).isGE) :
    z ≤ w ∧ u ≤ v ∧ 0 < (w.toNat - z.toNat) + (v.toNat - u.toNat) := by
  have one := toLex_le_of_compareWeighted_tiebreaker first
  have two := toLex_le_of_compareWeighted_tiebreaker last
  simp only [Prod.Lex.toLex_le_toLex] at one two
  have unique : rootValue (some x.root) = rootValue (some y.root) → tx.toNat ≠ ty.toNat :=
    fun h he => diff (rootValue_some_injective h) (UInt8.toNat_inj.mp he)
  rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]
  omega

end

/-- When an attester slashing moves the head, lost stake and boost explain a positive swing. -/
theorem getHead_change_of_onAttesterSlashing {p : Preset} {f : Base.Fork}
    {c : Config} {k : SignatureChecks}
    {s t : Store p f} {d : AttesterSlashing p f} {J : BeaconState p f} {h h' : ForkChoiceNode}
    -- The handler accepts the slashing.
    (accepted : s.onAttesterSlashing c k d = .ok t)
    -- The store holds the state of its justified checkpoint.
    (source : s.checkpointState s.justifiedCheckpoint = .ok J)
    -- Each validator position fits a 64-bit index.
    (fits : J.RegistryIndexable)
    -- Fork choice succeeds before the update.
    (before : s.getHead c = .ok h)
    -- It also succeeds after the update.
    (after : t.getHead c = .ok h')
    -- The heads differ as nodes.
    (moved : h ≠ h') :
    -- The double signers are the intersection of the two attesting sets.
    let doubleSigners := d.attestation1.attestingIndices.data.toList.toFinset ∩
      d.attestation2.attestingIndices.data.toList.toFinset
    -- Their stake counts only where they supported the node before the update.
    let loss (n : ForkChoiceNode) :=
      stake (fun i => balanceAt J i.toNat) (s.supportersOf J n ∩ doubleSigners)
    -- Each store decides whether the node receives the proposer boost.
    let bonus (r : Store p f) (n : ForkChoiceNode) :=
      if (r.isAncestor { root := r.proposerBoostRoot, payloadStatus := .pending } n).toOption =
          some true then
        if gl : .glamsterdam ≤ f then r.boostScoreOfGloas c gl else r.boostScore c
      else 0
    -- Each walk uses its own tally.
    let oldTally := s.justifiedTally
    let newTally := t.justifiedTally
    -- There is a pivot parent with two different choices.
    ∃ (nodes : List ForkChoiceNode) (parent x y : ForkChoiceNode) (w z u v : Gwei),
      -- Both stores return the same list of viable nodes.
      s.getFilteredNodeTree c = .ok nodes ∧
      t.getFilteredNodeTree c = .ok nodes ∧
      parent ∈ nodes ∧
      -- Both walks from the parent return their respective heads.
      s.getHeadFrom c oldTally nodes parent = .ok h ∧
      t.getHeadFrom c newTally nodes parent = .ok h' ∧
      -- The choice changes from `x` to `y`.
      s.heaviestChild c oldTally nodes parent = .ok (some x) ∧
      t.heaviestChild c newTally nodes parent = .ok (some y) ∧
      x ≠ y ∧
      -- The first store weighs both children.
      s.getWeight c oldTally x = .ok w ∧
      s.getWeight c oldTally y = .ok z ∧
      -- The second store weighs the same two children.
      t.getWeight c newTally x = .ok u ∧
      t.getWeight c newTally y = .ok v ∧
      -- Each winner weighs at least as much as the other child.
      z ≤ w ∧
      u ≤ v ∧
      -- The swing is the sum of the two winning margins.
      let swing := (w.toNat - z.toNat) + (v.toNat - u.toNat)
      -- At least one margin is positive.
      0 < swing ∧
      -- The two losses and the four boosts account for the whole swing.
      swing + loss y + bonus t x + bonus s y = loss x + bonus s x + bonus t y ∧
      -- Before Gloas or with the same boost decision, the stake losses alone explain it.
      ((∀ gl : .glamsterdam ≤ f,
          s.shouldApplyProposerBoost c gl = t.shouldApplyProposerBoost c gl) →
        bonus t x = bonus s x ∧ bonus t y = bonus s y ∧
        swing + loss y = loss x ∧ loss y < loss x) := by
  have eq := (Store.onAttesterSlashing_eq_ok_iff.mp accepted).2.2
  subst t
  have treeEq : (s.addEquivocators d).getFilteredNodeTree c = s.getFilteredNodeTree c :=
    filterNodeTree_addEquivocators s d c _
  have rootEq : (s.addEquivocators d).justifiedCheckpoint = s.justifiedCheckpoint := rfl
  rw [Store.getHead, treeEq, rootEq] at after
  rw [Store.getHead] at before
  cases tree : s.getFilteredNodeTree c with
  | error _ => simp [tree, bind, Except.bind] at before
  | ok nodes =>
    simp only [tree, bind, Except.bind] at before after
    split at before
    next empty =>
      rw [ite_eq_left empty] at after
      exact (moved (Except.ok.inj (before.symm.trans after))).elim
    next ne =>
      rw [ite_eq_right ne] at after
      obtain ⟨q, x, y, -, mem, left, right, win, newWin, diff⟩ :=
        exists_pivot_of_getHeadFrom_ne (s := s) (t := s.addEquivocators d)
          (inside := fun _ => True) trivial (fun _ _ => rfl) (by intros; trivial)
          (filterNodeTree_self tree) before after moved
      obtain ⟨cs, _, children, _⟩ := heaviestChild_eq win
      obtain ⟨mx, high⟩ := heaviestChild_wins children win
      have children' : (s.addEquivocators d).getNodeChildren q = .ok cs := children
      obtain ⟨my, high'⟩ := heaviestChild_wins children' newWin
      obtain ⟨w, z, tx, ty, wx, wy, hx, hy, first⟩ := high y my
      obtain ⟨v, u, ty', tx', vy, vx, hy', hx', last⟩ := high' x mx
      change s.tiebreaker c y = .ok ty' at hy'
      change s.tiebreaker c x = .ok tx' at hx'
      cases Except.ok.inj (hy.symm.trans hy')
      cases Except.ok.inj (hx.symm.trans hx')
      obtain ⟨keys, decision⟩ := tiebreaker_ne_of_siblings children (List.mem_filter.mp mx).1
        (List.mem_filter.mp my).1 diff hx hy
      obtain ⟨oldLe, newLe, pos⟩ := swing_pos_of_compareWeighted_isGE keys first last
      refine ⟨nodes, q, x, y, w, z, u, v, rfl, treeEq.trans tree, mem, left, right,
        win, newWin, diff, wx, wy, vx, vy, oldLe, newLe, pos, ?_⟩
      -- A payload decision for the previous slot would give both winners zero weight.
      have noX (gl : .glamsterdam ≤ f) (yes : s.isPreviousSlotPayloadDecision c x = .ok true) :
          False := by
        have yes' : (s.addEquivocators d).isPreviousSlotPayloadDecision c y = .ok true :=
          (decision gl).mp yes
        have e1 := Except.ok.inj (wx.symm.trans (getWeight_of_payloadDecision gl yes))
        have e2 := Except.ok.inj (vy.symm.trans (getWeight_of_payloadDecision gl yes'))
        rw [e1, e2] at pos
        simp at pos
      have noY (gl : .glamsterdam ≤ f) (yes : s.isPreviousSlotPayloadDecision c y = .ok true) :
          False := noX gl ((decision gl).mpr yes)
      have src : (s.addEquivocators d).checkpointState (s.addEquivocators d).justifiedCheckpoint =
          .ok J := source
      have e1 := getWeight_eq_support_add_bonus source fits noX wx
      have e2 := getWeight_eq_support_add_bonus source fits noY wy
      have e3 := getWeight_eq_support_add_bonus src fits noX vx
      have e4 := getWeight_eq_support_add_bonus src fits noY vy
      have lx := support_addEquivocators s d J x
      have ly := support_addEquivocators s d J y
      rw [UInt64.le_iff_toNat_le] at oldLe newLe
      have total : (w.toNat - z.toNat) + (v.toNat - u.toNat) + lostStake s d J y +
          boostBonus (s.addEquivocators d) c x + boostBonus s c y =
          lostStake s d J x + boostBonus s c x +
            boostBonus (s.addEquivocators d) c y := by omega
      refine ⟨total, fun stable => ?_⟩
      have bx := boostBonus_addEquivocators d stable x
      have by' := boostBonus_addEquivocators d stable y
      rw [bx, by'] at total
      have gap : (w.toNat - z.toNat) + (v.toNat - u.toNat) + lostStake s d J y =
          lostStake s d J x := by omega
      have more : lostStake s d J y < lostStake s d J x := by omega
      exact ⟨bx, by', gap, more⟩

/-! ## Independent stores before Gloas -/

section
variable {p : Preset} {f : Base.Fork} {s t : Store p f} {c : Config}
  {J : BeaconState p f} {h h' : ForkChoiceNode}

/-- Before Gloas the stores share the supporters that neither excludes. -/
theorem supportersOf_sdiff_equivocatingIndices_eq
    -- Before Gloas a vote supports the pending node of its block.
    (before : f < .glamsterdam)
    -- The two stores read the same ancestry.
    (blocks : s.blocks = t.blocks)
    -- The latest messages agree for each active unslashed voter that neither store excludes.
    (votes : ∀ i ∈ (unslashedActiveBalances J).map (·.1),
      s.equivocatingIndices.contains i = false → t.equivocatingIndices.contains i = false →
      s.latestMessages[i]? = t.latestMessages[i]?)
    -- Compare the supporters of this node.
    (node : ForkChoiceNode) :
    -- Removing the opposite list of equivocators leaves the same set on each side.
    s.supportersOf J node \ t.equivocatingIndices.toFinset =
      t.supportersOf J node \ s.equivocatingIndices.toFinset := by
  ext i
  simp only [Finset.mem_sdiff, mem_supportersOf, List.mem_toFinset, ← List.contains_iff_mem]
  -- A store never counts a vote of a validator it excludes.
  have honest (a : Store p f) (counts : a.voteCountsFor node i = true) :
      a.equivocatingIndices.contains i = false := by
    obtain ⟨_, _, _, ok, _⟩ := a.exists_of_voteCountsFor counts
    exact ok
  -- Only an active unslashed voter that neither store excludes needs a common message.
  have same (active : i ∈ (unslashedActiveBalances J).map (·.1))
      (excludedS : s.equivocatingIndices.contains i = false)
      (excludedT : t.equivocatingIndices.contains i = false) :
      s.voteCountsFor node i = t.voteCountsFor node i := by
    simp only [voteCountsFor, votes i active excludedS excludedT, excludedS, excludedT,
      getSupportedNode_of_lt before, isAncestor_congr_blocks blocks]
  grind

/-- Before Gloas, with the same boost, each weight plus the other store's support is the same. -/
private theorem getWeight_add_nodeSupport_eq {n : ForkChoiceNode} {w u : Gwei}
    -- The fork precedes Gloas, so the boost decision uses only the boost root.
    (before : f < .glamsterdam)
    -- If a block is boosted, both stores agree on whether it descends from this node.
    (above : s.proposerBoostRoot ≠ Vector.replicate 32 0 →
      s.isAncestor { root := s.proposerBoostRoot } n =
        t.isAncestor { root := s.proposerBoostRoot } n)
    -- The same block receives the boost, if any.
    (boost : s.proposerBoostRoot = t.proposerBoostRoot)
    -- The first store reads the justified state.
    (stateS : s.checkpointState s.justifiedCheckpoint = .ok J)
    -- The second reads the same state.
    (stateT : t.checkpointState t.justifiedCheckpoint = .ok J)
    -- The first weight uses the first store's tally.
    (first : s.getWeight c s.justifiedTally n = .ok w)
    -- The second weight uses the second store's tally.
    (second : t.getWeight c t.justifiedTally n = .ok u) :
    -- Adding the other store's support to each weight gives the same total.
    w.toNat + nodeSupport t J n = u.toNat + nodeSupport s J n := by
  have early : ¬ .glamsterdam ≤ f := Nat.not_le_of_lt before
  have fits : J.RegistryIndexable := BeaconState.RegistryWithinLimit.indexable
    (J.validators.size_le before)
  have bonus : boostBonus s c n = boostBonus t c n := by
    by_cases zero : s.proposerBoostRoot = Vector.replicate 32 0
    · simp [boostBonus, early, boostScore, ← boost, zero]
    simp only [boostBonus, early, ↓reduceDIte, boostScore, ← boost, above zero,
      getProposerScore, stateS, stateT]
  rw [getWeight_eq_support_add_bonus stateS fits (fun g => (early g).elim) first,
    getWeight_eq_support_add_bonus stateT fits (fun g => (early g).elim) second, bonus]
  omega

/-- Before Gloas, the difference in weight comes from supporters that the other store excludes. -/
theorem getWeight_add_excludedSupport_eq {n : ForkChoiceNode} {w u : Gwei}
    -- The fork precedes Gloas, so the boost depends only on the boost root.
    (before : f < .glamsterdam)
    -- Both stores see the same ancestry.
    (blocks : s.blocks = t.blocks)
    -- The same block receives the boost, if any.
    (boost : s.proposerBoostRoot = t.proposerBoostRoot)
    -- The first store reads the justified state.
    (stateS : s.checkpointState s.justifiedCheckpoint = .ok J)
    -- The second reads the same state.
    (stateT : t.checkpointState t.justifiedCheckpoint = .ok J)
    -- Each active unslashed voter that neither store excludes has the same latest message in both.
    (votes : ∀ i ∈ (unslashedActiveBalances J).map (·.1),
      s.equivocatingIndices.contains i = false → t.equivocatingIndices.contains i = false →
      s.latestMessages[i]? = t.latestMessages[i]?)
    -- The first weight uses the first store's tally.
    (first : s.getWeight c s.justifiedTally n = .ok w)
    -- The second weight uses the second store's tally.
    (second : t.getWeight c t.justifiedTally n = .ok u) :
    -- Restoring the support that only the other store counts makes the weights equal.
    w.toNat + t.excludedSupport s J n = u.toNat + s.excludedSupport t J n := by
  have eq := getWeight_add_nodeSupport_eq before (fun _ => isAncestor_congr_blocks blocks _ _)
    boost stateS stateT first second
  -- Split both supporter sets into the excluded part and the same remaining set.
  have split (a b : Store p f) :
      stake (fun i => balanceAt J i.toNat)
          (a.supportersOf J n \ b.equivocatingIndices.toFinset) +
        a.excludedSupport b J n = nodeSupport a J n := by
    unfold nodeSupport excludedSupport stake
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  rw [← split s t, ← split t s, supportersOf_sdiff_equivocatingIndices_eq before blocks votes] at eq
  omega

/-- Before Gloas, a nonexcluded vote supports a node exactly when its root descends from it. -/
theorem mem_supportersOf_iff_of_lt {state : BeaconState p f} {n : ForkChoiceNode}
    {i : ValidatorIndex}
    -- The fork precedes Gloas.
    (before : f < .glamsterdam) :
    -- The store counts the validator as a supporter exactly under these conditions.
    i ∈ s.supportersOf state n ↔
      -- The validator is active and unslashed.
      i ∈ (unslashedActiveBalances state).map (·.1) ∧
      -- The store does not exclude it.
      s.equivocatingIndices.contains i = false ∧
      -- The store keeps its latest message, whose block descends from the node.
      ∃ m, s.latestMessages[i]? = some m ∧ s.isAncestor { root := m.root } n = .ok true := by
  rw [mem_supportersOf]
  constructor
  · rintro ⟨active, counts⟩
    obtain ⟨m, k, latest, included, supported, descends⟩ := s.exists_of_voteCountsFor counts
    rw [getSupportedNode_of_lt before, Except.ok.injEq] at supported
    subst k
    exact ⟨active, included, m, latest, descends⟩
  · rintro ⟨active, included, m, latest, descends⟩
    refine ⟨active, s.voteCountsFor_of_check latest included ?_⟩
    rw [getSupportedNode_of_lt before]
    exact descends

/-- Active unslashed voters with a nonexcluded latest message in exactly one store. -/
def oneSidedVoters (a b : Store p f) (state : BeaconState p f) : Finset ValidatorIndex :=
  ((unslashedActiveBalances state).map (·.1)).toFinset.filter fun i =>
    (a.latestVote i).isSome ≠ (b.latestVote i).isSome

/-- Active unslashed voters with nonexcluded latest messages for different roots. -/
def differentRootVoters (a b : Store p f) (state : BeaconState p f) : Finset ValidatorIndex :=
  ((unslashedActiveBalances state).map (·.1)).toFinset.filter fun i =>
    (a.latestVote i).isSome ∧ (b.latestVote i).isSome ∧ a.latestVote i ≠ b.latestVote i

/-- A root named by both latest messages has the same ancestry at the given node. -/
private def SameVoteAncestry (s t : Store p f) (n : ForkChoiceNode) : Prop :=
  ∀ {i : ValidatorIndex} {m k}, s.latestMessages[i]? = some m → t.latestMessages[i]? = some k →
    k.root = m.root → s.isAncestor { root := m.root } n = t.isAncestor { root := m.root } n

/-- A voter can add support on both sides only by voting for different roots. -/
private theorem stake_supportersOf_sdiff_add_le (state : BeaconState p f)
    -- The fork precedes Gloas.
    (before : f < .glamsterdam)
    -- The stores agree on the ancestry of shared votes at x and at y.
    {x y : ForkChoiceNode} (left : SameVoteAncestry s t x) (right : SameVoteAncestry t s y) :
    -- Each voter weighs its effective balance in the given state.
    let bal := fun i : ValidatorIndex => balanceAt state i.toNat
    -- Count the support unique to the first store for x and to the second for y.
    stake bal (s.supportersOf state x \ t.supportersOf state x) +
      stake bal (t.supportersOf state y \ s.supportersOf state y) ≤
      -- A single vote counts at most once and two different roots at most twice.
      stake bal (s.oneSidedVoters t state) + 2 * stake bal (s.differentRootVoters t state) := by
  intro bal
  -- Equal vote roots give the same ancestry test even if the message epochs differ.
  have side {a b : Store p f} {n : ForkChoiceNode} {i : ValidatorIndex}
      (same : SameVoteAncestry a b n)
      (mem : i ∈ a.supportersOf state n \ b.supportersOf state n) :
      i ∈ (unslashedActiveBalances state).map (·.1) ∧
        (a.latestVote i).isSome = true ∧ a.latestVote i ≠ b.latestVote i := by
    obtain ⟨left, right⟩ := Finset.mem_sdiff.mp mem
    obtain ⟨active, included, m, msg, desc⟩ := (mem_supportersOf_iff_of_lt before).mp left
    have vote : a.latestVote i = some (some m.root) := by
      rw [latestVote, included, msg]
      rfl
    rw [vote]
    refine ⟨active, rfl, fun eq => right ((mem_supportersOf_iff_of_lt before).mpr ?_)⟩
    have other := eq.symm
    unfold latestVote at other
    split at other
    · contradiction
    next excluded =>
      obtain ⟨m', msg', root⟩ := Option.map_eq_some_iff.mp other
      refine ⟨active, Bool.eq_false_iff.mpr excluded, m', msg', ?_⟩
      rwa [Option.some.inj root, ← same msg msg' (Option.some.inj root)]
  let A := s.supportersOf state x \ t.supportersOf state x
  let B := t.supportersOf state y \ s.supportersOf state y
  -- The union counts each voter once.
  have either : A ∪ B ⊆ s.oneSidedVoters t state ∪ s.differentRootVoters t state := by
    intro i mem
    simp only [Finset.mem_union, oneSidedVoters, differentRootVoters, Finset.mem_filter,
      List.mem_toFinset]
    rcases Finset.mem_union.mp mem with l | r
    · have := side left l
      grind
    · have := side right r
      grind
  -- The intersection accounts for the second copy of a balance.
  have both : A ∩ B ⊆ s.differentRootVoters t state := by
    intro i mem
    obtain ⟨l, r⟩ := Finset.mem_inter.mp mem
    obtain ⟨active, present, diff⟩ := side left l
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr active, present,
      (side right r).2.1, diff⟩
  have union := (Models.stake_mono (w := bal) either).trans (Models.stake_union_le _ _)
  have inter := Models.stake_mono (w := bal) both
  have total : stake bal (A ∪ B) + stake bal (A ∩ B) = stake bal A + stake bal B :=
    Finset.sum_union_inter
  change stake bal A + stake bal B ≤ _
  omega

/-- Two walks choose different children at a common parent, with the given margin sum. -/
def HeadSplit (s t : Store p f) (c : Config) (h h' : ForkChoiceNode) (swing : ℕ) : Prop :=
  ∃ (nodes : List ForkChoiceNode) (q x y : ForkChoiceNode) (w z u v : Gwei),
    -- Each margin compares the winner to the other store's choice.
    swing = (w.toNat - z.toNat) + (v.toNat - u.toNat) ∧
    -- Both walks use the same viable nodes.
    s.getFilteredNodeTree c = .ok nodes ∧ t.getFilteredNodeTree c = .ok nodes ∧
    -- The pivot belongs to that tree.
    q ∈ nodes ∧
    -- The walks from the pivot reach the given heads.
    s.getHeadFrom c s.justifiedTally nodes q = .ok h ∧
    t.getHeadFrom c t.justifiedTally nodes q = .ok h' ∧
    -- The first store picks x and the second picks y.
    s.heaviestChild c s.justifiedTally nodes q = .ok (some x) ∧
    t.heaviestChild c t.justifiedTally nodes q = .ok (some y) ∧
    -- The children have distinct roots.
    x.root ≠ y.root ∧
    -- The first tally gives the weights of x and y.
    s.getWeight c s.justifiedTally x = .ok w ∧ s.getWeight c s.justifiedTally y = .ok z ∧
    -- The second tally gives their weights in the same order.
    t.getWeight c t.justifiedTally x = .ok u ∧ t.getWeight c t.justifiedTally y = .ok v ∧
    -- Each winner weighs at least as much as its rival.
    z ≤ w ∧ u ≤ v ∧
    -- A tie goes to the greater root in either store.
    (w = z → rootValue (some y.root) < rootValue (some x.root)) ∧
    (u = v → rootValue (some x.root) < rootValue (some y.root))

/-- A shared tree and common ancestry tests suffice to bound the margins before Gloas. -/
private theorem exists_pivot_on_tree
    -- The fork precedes Gloas.
    (before : f < .glamsterdam)
    -- The justified root belongs to the shared tree.
    {inside : Root → Prop} (initial : inside s.justifiedCheckpoint.root)
    -- The stores list the same children there.
    (children : ∀ n : ForkChoiceNode, inside n.root → s.getNodeChildren n = t.getNodeChildren n)
    -- Each child stays in the tree.
    (step : ∀ n : ForkChoiceNode, inside n.root → ∀ cs, s.getNodeChildren n = .ok cs →
      ∀ child ∈ cs, inside child.root)
    -- Both stores see each shared vote on the same branch.
    (votes : ∀ n : ForkChoiceNode, inside n.root → SameVoteAncestry s t n)
    -- The boosted block descends from the same nodes in both stores.
    (above : ∀ n : ForkChoiceNode, inside n.root → s.proposerBoostRoot ≠ Vector.replicate 32 0 →
      s.isAncestor { root := s.proposerBoostRoot } n =
        t.isAncestor { root := s.proposerBoostRoot } n)
    -- Both stores use the same viable tree.
    (tree : s.getFilteredNodeTree c = t.getFilteredNodeTree c)
    -- They start from the same justified root.
    (justified : s.justifiedCheckpoint.root = t.justifiedCheckpoint.root)
    -- Weighing a node in both stores gives a shared justified state.
    (states : ∀ {n w u}, s.getWeight c s.justifiedTally n = .ok w →
      t.getWeight c t.justifiedTally n = .ok u →
      ∃ J, s.checkpointState s.justifiedCheckpoint = .ok J ∧
        t.checkpointState t.justifiedCheckpoint = .ok J)
    -- Both stores name the same boost root.
    (boost : s.proposerBoostRoot = t.proposerBoostRoot)
    -- The first walk succeeds.
    (first : s.getHead c = .ok h)
    -- The second walk succeeds.
    (second : t.getHead c = .ok h')
    -- The heads differ.
    (diff : h ≠ h') :
    -- Both stores read the same justified state.
    ∃ J, s.checkpointState s.justifiedCheckpoint = .ok J ∧
      t.checkpointState t.justifiedCheckpoint = .ok J ∧
      -- The two margins sum to a positive amount.
      ∃ swing, s.HeadSplit t c h h' swing ∧ 0 < swing ∧
        -- A one-sided vote can count once and a vote for different roots twice.
        swing ≤ stake (fun i => balanceAt J i.toNat) (s.oneSidedVoters t J) +
          2 * stake (fun i => balanceAt J i.toNat) (s.differentRootVoters t J) := by
  have early : ¬ .glamsterdam ≤ f := Nat.not_le_of_lt before
  -- Recover both walks from the successful head reads.
  simp only [getHead, early, false_and, ↓reduceIte, bind_ok_iff] at first second
  obtain ⟨nodes, read, walk⟩ := first
  obtain ⟨other, read', walk'⟩ := second
  cases Except.ok.inj (read.symm.trans (tree.trans read'))
  rw [← justified] at walk'
  obtain ⟨q, x, y, kept, mem, left, right, pickX, pickY, ne⟩ :=
    exists_pivot_of_getHeadFrom_ne initial children step (filterNodeTree_self read) walk walk' diff
  -- Compare the two children under each store's own tally.
  obtain ⟨cs, _, kids, _⟩ := heaviestChild_eq pickX
  obtain ⟨mx, high⟩ := heaviestChild_wins kids pickX
  obtain ⟨my, high'⟩ := heaviestChild_wins ((children q kept).symm.trans kids) pickY
  obtain ⟨w, z, _, _, wx, wy, hx, hy, ge⟩ := high y my
  obtain ⟨v, u, _, _, vy, vx, _, _, ge'⟩ := high' x mx
  -- Both payload tiebreakers are zero, so distinct siblings have distinct roots.
  have keys := (tiebreaker_ne_of_siblings kids (List.mem_filter.mp mx).1
    (List.mem_filter.mp my).1 ne hx hy).1
  simp only [tiebreaker, early, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at hx hy
  have roots : x.root ≠ y.root := fun eq => keys eq (hx.symm.trans hy)
  have ordered := toLex_le_of_compareWeighted ge
  have ordered' := toLex_le_of_compareWeighted ge'
  simp only [Prod.Lex.toLex_le_toLex] at ordered ordered'
  have distinct := mt rootValue_some_injective roots
  have winsS : z.toNat ≤ w.toNat := by omega
  have winsT : u.toNat ≤ v.toNat := by omega
  obtain ⟨J, stateS, stateT⟩ := states wx vx
  refine ⟨J, stateS, stateT, (w.toNat - z.toNat) + (v.toNat - u.toNat), ?_, by omega, ?_⟩
  · refine ⟨nodes, q, x, y, w, z, u, v, rfl, read, read', mem, left, right, pickX, pickY,
      roots, wx, wy, vx, vy, UInt64.le_iff_toNat_le.mpr winsS, UInt64.le_iff_toNat_le.mpr winsT,
      ?_, ?_⟩
    · intro eq; subst z; omega
    · intro eq; subst u; omega
  · -- Cancel the boost on each child, then cancel the supporters common to both stores.
    have ix := step q kept cs kids x (List.mem_filter.mp mx).1
    have iy := step q kept cs kids y (List.mem_filter.mp my).1
    have ex := getWeight_add_nodeSupport_eq before (above x ix) boost stateS stateT wx vx
    have ey := getWeight_add_nodeSupport_eq before (above y iy) boost stateS stateT wy vy
    unfold nodeSupport at ex ey
    let bal := fun i : ValidatorIndex => balanceAt J i.toNat
    have sx := Models.stake_add_stake_sdiff (w := bal) (s.supportersOf J x) (t.supportersOf J x)
    have sy := Models.stake_add_stake_sdiff (w := bal) (t.supportersOf J y) (s.supportersOf J y)
    have reverse : SameVoteAncestry t s y := by
      intro i m k first second same
      rw [← same]
      exact (votes y iy second first same.symm).symm
    have bound := stake_supportersOf_sdiff_add_le J before (votes x ix) reverse
    dsimp only [bal] at sx sy bound
    omega

/-- Before Gloas, one-sided votes and votes for different roots bound the winning margins. -/
theorem exists_pivot_with_vote_bound_of_getHead_ne
    -- The fork precedes Gloas.
    (before : f < .glamsterdam)
    -- The stores hold the same blocks.
    (blocks : s.blocks = t.blocks)
    -- They agree on the viable tree.
    (tree : s.getFilteredNodeTree c = t.getFilteredNodeTree c)
    -- They start from the same justified root.
    (justified : s.justifiedCheckpoint.root = t.justifiedCheckpoint.root)
    -- The first store reads the justified state.
    (stateS : s.checkpointState s.justifiedCheckpoint = .ok J)
    -- The second reads the same state.
    (stateT : t.checkpointState t.justifiedCheckpoint = .ok J)
    -- They name the same boost root, possibly zero.
    (boost : s.proposerBoostRoot = t.proposerBoostRoot)
    -- The first walk succeeds.
    (first : s.getHead c = .ok h)
    -- The second walk succeeds.
    (second : t.getHead c = .ok h')
    -- The heads differ.
    (diff : h ≠ h') :
    -- A viable node list, a pivot, its two winning children and their four weights.
    ∃ (nodes : List ForkChoiceNode) (q x y : ForkChoiceNode) (w z u v : Gwei),
      -- The swing is the sum of the two winning margins.
      let swing := (w.toNat - z.toNat) + (v.toNat - u.toNat)
      -- At least one margin is positive.
      0 < swing ∧
      -- A vote in just one store counts at most once, and votes for different roots at most twice.
      swing ≤ stake (fun i => balanceAt J i.toNat) (s.oneSidedVoters t J) +
        2 * stake (fun i => balanceAt J i.toNat) (s.differentRootVoters t J) ∧
      -- Both walks use the same viable nodes.
      s.getFilteredNodeTree c = .ok nodes ∧ t.getFilteredNodeTree c = .ok nodes ∧
      -- The pivot belongs to that tree.
      q ∈ nodes ∧
      -- The walks from the pivot reach the given heads.
      s.getHeadFrom c s.justifiedTally nodes q = .ok h ∧
      t.getHeadFrom c t.justifiedTally nodes q = .ok h' ∧
      -- The first store picks x and the second picks y.
      s.heaviestChild c s.justifiedTally nodes q = .ok (some x) ∧
      t.heaviestChild c t.justifiedTally nodes q = .ok (some y) ∧
      -- The children have distinct roots.
      x.root ≠ y.root ∧
      -- The first tally gives the weights of x and y.
      s.getWeight c s.justifiedTally x = .ok w ∧ s.getWeight c s.justifiedTally y = .ok z ∧
      -- The second tally gives their weights in the same order.
      t.getWeight c t.justifiedTally x = .ok u ∧ t.getWeight c t.justifiedTally y = .ok v ∧
      -- Each winner weighs at least as much as its rival.
      z ≤ w ∧ u ≤ v ∧
      -- A tie goes to the greater root in either store.
      (w = z → rootValue (some y.root) < rootValue (some x.root)) ∧
      (u = v → rootValue (some x.root) < rootValue (some y.root)) := by
  have early : ¬ .glamsterdam ≤ f := Nat.not_le_of_lt before
  have children (n : ForkChoiceNode) : s.getNodeChildren n = t.getNodeChildren n := by
    simp only [getNodeChildren, early, false_and, ↓reduceDIte, ↓reduceIte, blocks]
  obtain ⟨base, read, -, swing, split, pos, bound⟩ :=
    exists_pivot_on_tree (inside := fun _ => True) before trivial (fun n _ => children n)
      (by intros; trivial)
      (fun _ _ {_ _ _} _ _ _ => isAncestor_congr_blocks blocks _ _)
      (fun _ _ _ => isAncestor_congr_blocks blocks _ _) tree justified
      (fun _ _ => ⟨J, stateS, stateT⟩) boost first second diff
  cases Except.ok.inj (read.symm.trans stateS)
  obtain ⟨nodes, q, x, y, w, z, u, v, rfl, rest⟩ := split
  exact ⟨nodes, q, x, y, w, z, u, v, pos, bound, rest⟩

/-- Before Gloas, one-sided exclusions account for the winning margins at a split in the walk. -/
theorem exists_pivot_of_getHead_ne
    -- The fork precedes Gloas.
    (before : f < .glamsterdam)
    -- The stores hold the same blocks.
    (blocks : s.blocks = t.blocks)
    -- They agree on the viable tree.
    (tree : s.getFilteredNodeTree c = t.getFilteredNodeTree c)
    -- They start from the same justified root.
    (justified : s.justifiedCheckpoint.root = t.justifiedCheckpoint.root)
    -- The first store reads the justified state.
    (stateS : s.checkpointState s.justifiedCheckpoint = .ok J)
    -- The second reads the same state.
    (stateT : t.checkpointState t.justifiedCheckpoint = .ok J)
    -- They name the same boost root, possibly zero.
    (boost : s.proposerBoostRoot = t.proposerBoostRoot)
    -- The latest messages agree for each active unslashed voter that neither store excludes.
    (votes : ∀ i ∈ (unslashedActiveBalances J).map (·.1),
      s.equivocatingIndices.contains i = false → t.equivocatingIndices.contains i = false →
      s.latestMessages[i]? = t.latestMessages[i]?)
    -- The first walk succeeds.
    (first : s.getHead c = .ok h)
    -- The second walk succeeds.
    (second : t.getHead c = .ok h')
    -- The heads differ.
    (diff : h ≠ h') :
    -- A viable node list, a pivot, its two winning children and their four weights.
    ∃ (nodes : List ForkChoiceNode) (q x y : ForkChoiceNode) (w z u v : Gwei),
      -- The swing is the sum of the two winning margins.
      let swing := (w.toNat - z.toNat) + (v.toNat - u.toNat)
      -- At least one margin is positive.
      0 < swing ∧
      -- The swing is at most the stake of the active unslashed voters on exactly one list.
      swing ≤ stake (fun i => balanceAt J i.toNat) (s.disputedVoters t J) ∧
      -- The swing plus the one-sided support of the rivals equals that of the winners.
      swing + s.excludedSupport t J y + t.excludedSupport s J x =
        s.excludedSupport t J x + t.excludedSupport s J y ∧
      -- Both walks use the same viable nodes.
      s.getFilteredNodeTree c = .ok nodes ∧ t.getFilteredNodeTree c = .ok nodes ∧
      -- The pivot belongs to that tree.
      q ∈ nodes ∧
      -- The walks from the pivot reach the given heads.
      s.getHeadFrom c s.justifiedTally nodes q = .ok h ∧
      t.getHeadFrom c t.justifiedTally nodes q = .ok h' ∧
      -- The first store picks x and the second picks y.
      s.heaviestChild c s.justifiedTally nodes q = .ok (some x) ∧
      t.heaviestChild c t.justifiedTally nodes q = .ok (some y) ∧
      -- The children have distinct roots.
      x.root ≠ y.root ∧
      -- The first tally gives the weights of x and y.
      s.getWeight c s.justifiedTally x = .ok w ∧ s.getWeight c s.justifiedTally y = .ok z ∧
      -- The second tally gives their weights in the same order.
      t.getWeight c t.justifiedTally x = .ok u ∧ t.getWeight c t.justifiedTally y = .ok v ∧
      -- Each winner weighs at least as much as its rival.
      z ≤ w ∧ u ≤ v ∧
      -- A tie goes to the greater root in either store.
      (w = z → rootValue (some y.root) < rootValue (some x.root)) ∧
      (u = v → rootValue (some x.root) < rootValue (some y.root)) := by
  obtain ⟨nodes, q, x, y, w, z, u, v, pos, _, read, read', mem, left, right, pickX, pickY,
      roots, wx, wy, vx, vy, winsS, winsT, tieS, tieT⟩ :=
    exists_pivot_with_vote_bound_of_getHead_ne before blocks tree justified stateS stateT boost
      first second diff
  -- Cancel the shared support and boost separately for each child.
  have ex := getWeight_add_excludedSupport_eq before blocks boost stateS stateT votes wx vx
  have ey := getWeight_add_excludedSupport_eq before blocks boost stateS stateT votes wy vy
  have bound := excludedSupport_add_excludedSupport_le s t J x y
  refine ⟨nodes, q, x, y, w, z, u, v, pos, ?_, ?_, read, read', mem, left, right, pickX, pickY,
    roots, wx, wy, vx, vy, winsS, winsT, tieS, tieT⟩
  all_goals
    rw [UInt64.le_iff_toNat_le] at winsS winsT
    omega

/-- Before Gloas, heads agree when each active unslashed voter on one list has zero balance. -/
theorem getHead_eq_of_zero_balance_disputedVoters
    -- The fork precedes Gloas.
    (before : f < .glamsterdam)
    -- The stores hold the same blocks.
    (blocks : s.blocks = t.blocks)
    -- They agree on which nodes are viable.
    (tree : s.getFilteredNodeTree c = t.getFilteredNodeTree c)
    -- They start from the same justified root.
    (justified : s.justifiedCheckpoint.root = t.justifiedCheckpoint.root)
    -- The first store reads the justified state.
    (stateS : s.checkpointState s.justifiedCheckpoint = .ok J)
    -- The second reads the same state.
    (stateT : t.checkpointState t.justifiedCheckpoint = .ok J)
    -- They name the same boost root.
    (boost : s.proposerBoostRoot = t.proposerBoostRoot)
    -- They agree on the latest message of each active unslashed voter that neither excludes.
    (votes : ∀ i ∈ (unslashedActiveBalances J).map (·.1),
      s.equivocatingIndices.contains i = false → t.equivocatingIndices.contains i = false →
      s.latestMessages[i]? = t.latestMessages[i]?)
    -- Each active unslashed voter on just one list has zero effective balance.
    (zero : ∀ i ∈ s.disputedVoters t J, balanceAt J i.toNat = 0)
    -- The first store returns a head.
    (first : s.getHead c = .ok h)
    -- The second store returns a head.
    (second : t.getHead c = .ok h') :
    -- Both stores return the same head.
    h = h' := by
  by_contra diff
  -- Different heads require a positive swing, even if one store breaks a tie.
  obtain ⟨_, _, _, _, _, _, _, _, pos, bound, -⟩ :=
    exists_pivot_of_getHead_ne before blocks tree justified stateS stateT boost votes
      first second diff
  have none : stake (fun i => balanceAt J i.toNat) (s.disputedVoters t J) = 0 := by
    simp only [stake]
    exact Finset.sum_eq_zero zero
  omega

end

end EthLib.Consensus.Store
