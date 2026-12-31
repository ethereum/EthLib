module

public import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
public import EthLib.Consensus.Proofs.ForkChoice.VoteOrder

/-!
# Proofs: replaying a batch of execution payload envelopes

From Gloas onward, any list drawn from an accepted batch of payload envelopes is also accepted.

A replay recovers the batch head exactly when a full head is already verified or included.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

namespace Store

variable {preset : Preset} {fork : Fork} {cfg : Config} {s t : Store preset fork}

private def heaviestEntry : List WeightedNode → Option WeightedNode
  | [] => none
  | a :: l => some (l.foldl heavier a)

private theorem heaviestEntry_append (l : List WeightedNode) (a : WeightedNode) :
    heaviestEntry (l ++ [a]) = some ((heaviestEntry l).elim a (fun b => heavier b a)) := by
  cases l <;> simp [heaviestEntry, List.foldl_append]

private theorem heaviestEntry_spec {l : List WeightedNode} {w : WeightedNode}
    (h : heaviestEntry l = some w) :
    w ∈ l ∧ ∀ x ∈ l, (compareWeighted w x).isGE := by
  cases l with
  | nil => cases h
  | cons a l =>
    cases h
    exact ⟨foldl_heavier_mem a l, foldl_heavier_ge a l⟩

-- Dropping losers keeps the first maximum, even when distinct nodes tie.
private theorem heaviestEntry_filter (p : WeightedNode → Bool) {l : List WeightedNode}
    {w : WeightedNode} (win : heaviestEntry l = some w) (keep : p w) :
    heaviestEntry (l.filter p) = some w := by
  induction l using List.reverseRecOn with
  | nil => cases win
  | append_singleton l x ih =>
    rw [heaviestEntry_append] at win
    rw [List.filter_append]
    cases before : heaviestEntry l with
    | none =>
      cases l with
      | cons => cases before
      | nil => simp [heaviestEntry, (show x = w by simpa [before] using win), keep]
    | some a =>
      simp only [before, Option.elim_some, heavier, Option.some.injEq] at win
      split at win
      · rename_i beats
        subst w
        simp only [List.filter_singleton, keep, Bool.cond_true, heaviestEntry_append]
        cases short : heaviestEntry (l.filter p) with
        | none => rfl
        | some b =>
          have mem := (List.mem_filter.mp (heaviestEntry_spec short).1).1
          have ge := (heaviestEntry_spec before).2 b mem
          have lt : compareWeighted b x = .lt := by
            by_contra ne
            have step := Std.TransCmp.isGE_trans ge (Ordering.isGE_iff_ne_lt.mpr ne)
            exact Ordering.isGE_iff_ne_lt.mp step beats
          simp [heavier, lt]
      · rename_i notLt
        subst w
        have short := ih before
        cases px : p x <;> simp [px, heaviestEntry_append, short, heavier, notLt]

-- An ancestor lookup reads only blocks, including when the lookup fails.
private theorem getAncestor_setPayloads
    (ps : Since .glamsterdam fork (Std.TreeMap Root (ExecutionPayloadEnvelope preset fork)))
    (n : ForkChoiceNode) (u : Slot) :
    {s with payloads := ps}.getAncestor n u = s.getAncestor n u := by
  induction n using getAncestor.induct s u <;>
    conv_lhs => rw [getAncestor]
  all_goals conv_rhs => rw [getAncestor]
  all_goals
    dsimp only
    -- Compare the continuations of the two block lookups at the same block and parent.
    congr 1
    funext block found
    split
    · rfl
    congr 1
    funext parent known
    split
    · grind only
    · rfl

private theorem weighNode_setPayloads (gloas : .glamsterdam ≤ fork)
    (ps : Since .glamsterdam fork (Std.TreeMap Root (ExecutionPayloadEnvelope preset fork)))
    (n : ForkChoiceNode) (keep : n.payloadStatus = .full → s.isPayloadVerified gloas n.root = true)
    (more : ∀ r, s.isPayloadVerified gloas r = true →
      {s with payloads := ps}.isPayloadVerified gloas r = true) :
    {s with payloads := ps}.weighNode cfg ({s with payloads := ps}.justifiedTally) n =
      s.weighNode cfg (s.justifiedTally) n := by
  let u := {s with payloads := ps}
  have tally (a : BeaconState preset fork) : u.tallyVotes a = s.tallyVotes a := by
    rw [tallyVotes_eq, tallyVotes_eq (store := s)]
    rfl
  have anc : u.isAncestor = s.isAncestor := by
    funext a b
    simp only [isAncestor, u, getAncestor_setPayloads]
    rfl
  have score (v : VoteTally) (a : ForkChoiceNode) :
      u.scoreFromTally v a = s.scoreFromTally v a := by
    unfold scoreFromTally
    rw [anc]
  have boost (hg : .glamsterdam ≤ fork) :
      u.shouldApplyProposerBoost cfg hg = s.shouldApplyProposerBoost cfg hg := by
    simp only [shouldApplyProposerBoost, isHeadWeak, getAttestationScore, tally, score]
    rfl
  have weight : u.getWeight cfg (u.justifiedTally) n =
      s.getWeight cfg (s.justifiedTally) n := by
    simp only [getWeight, justifiedTally, tally, score, boost, anc]
    rfl
  -- Only a full node can consult payload verification to break a tie.
  have tie : u.tiebreaker cfg n = s.tiebreaker cfg n := by
    by_cases full : n.payloadStatus = .full
    · have same : u.isPayloadVerified gloas n.root = s.isPayloadVerified gloas n.root :=
        (more _ (keep full)).trans (keep full).symm
      simp only [tiebreaker, getPayloadStatusTiebreaker, shouldExtendPayload, payloadTimeliness,
        payloadDataAvailability, same]
      rfl
    · obtain ⟨r, status⟩ := n
      cases status with
      | full => exact (full rfl).elim
      | empty =>
        simp [tiebreaker, getPayloadStatusTiebreaker]
        rfl
      | pending =>
        have eq : u.isPreviousSlotPayloadDecision cfg = s.isPreviousSlotPayloadDecision cfg := rfl
        simp only [tiebreaker, getPayloadStatusTiebreaker, eq]
        cases h : s.isPreviousSlotPayloadDecision cfg ⟨r, .pending⟩ with
        | error => rfl
        | ok b =>
          cases b with
          | false => rfl
          | true => simp [isPreviousSlotPayloadDecision, bind_ok_iff, pure, Except.pure] at h
  change u.weighNode cfg (u.justifiedTally) n = _
  unfold weighNode
  rw [weight, tie]

private def retained (gloas : .glamsterdam ≤ fork) (s : Store preset fork)
    (n : ForkChoiceNode) : Bool :=
  decide (n.payloadStatus = .full → s.isPayloadVerified gloas n.root = true)

private theorem flatMapM_subset {α β ε : Type} {xs ys : List α} {zs : List β}
    {f g : α → Except ε (List β)} (sub : xs ⊆ ys) (ok : ys.flatMapM g = .ok zs)
    (each : ∀ a ∈ xs, ∀ bs, g a = .ok bs → ∃ cs, f a = .ok cs ∧ cs ⊆ bs) :
    ∃ us, xs.flatMapM f = .ok us ∧ us ⊆ zs := by
  induction xs with
  | nil => exact ⟨[], rfl, List.nil_subset _⟩
  | cons x xs ih =>
    obtain ⟨bs, b⟩ := flatMapM_ok_of_mem ok x (sub List.mem_cons_self)
    obtain ⟨cs, c, inc⟩ := each x List.mem_cons_self bs b
    obtain ⟨us, u, rest⟩ := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      fun a m => each a (List.mem_cons_of_mem _ m)
    refine ⟨cs ++ us, by simp [List.flatMapM_cons, c, u, bind, Except.bind, pure, Except.pure], ?_⟩
    intro y mem
    rcases List.mem_append.mp mem with m | m
    · exact (mem_of_flatMapM_ok ok y).mpr ⟨x, sub List.mem_cons_self, bs, b, inc m⟩
    · exact rest m

variable (gloas : .glamsterdam ≤ fork) (frame : ∃ ps, t = {s with payloads := ps})
  (more : ∀ r, s.isPayloadVerified gloas r = true → t.isPayloadVerified gloas r = true)

include frame in
private theorem nodeRank_eq : s.nodeRank = t.nodeRank := by
  obtain ⟨_, rfl⟩ := frame
  rfl

include frame in
private theorem isViableLeaf_eq : s.isViableLeaf cfg = t.isViableLeaf cfg := by
  obtain ⟨_, rfl⟩ := frame
  funext n
  simp only [isViableLeaf, getCheckpointBlock, getAncestor_setPayloads]
  rfl

-- Removing the full child cannot turn a pending node into a leaf: the empty child remains.
include frame more gloas in
private theorem getNodeChildren_filter {n : ForkChoiceNode} {cs : List ForkChoiceNode}
    (read : t.getNodeChildren n = .ok cs) :
    s.getNodeChildren n = .ok (cs.filter (retained gloas s)) ∧
      (cs ≠ [] → cs.filter (retained gloas s) ≠ []) := by
  by_cases h : n.payloadStatus = .pending
  · rw [getNodeChildren_of_pending gloas h, Except.ok.injEq] at read
    subst cs
    rw [getNodeChildren_of_pending gloas h]
    by_cases v : s.isPayloadVerified gloas n.root = true
    · simp [v, more _ v, retained]
    · cases hv : t.isPayloadVerified gloas n.root <;> simp [retained, v]
  have eq : cs.filter (retained gloas s) = cs := List.filter_eq_self.mpr fun c m => by
    simp [retained, ((mem_getNodeChildren_of_gloas gloas h read).mp m).1]
  rw [eq]
  obtain ⟨_, rfl⟩ := frame
  simp only [getNodeChildren, h, and_false] at read ⊢
  exact ⟨read, id⟩

-- Each retained gloas subtree must filter successfully, but it can lose every viable leaf.
include frame more gloas in
private theorem filterNodeTree_subset {n : ForkChoiceNode} {ys : List ForkChoiceNode}
    (tree : t.filterNodeTree cfg n = .ok ys) :
    ∃ xs, s.filterNodeTree cfg n = .ok xs ∧ xs ⊆ ys := by
  induction rank : t.nodeRank n using Nat.strong_induction_on generalizing n ys with
  | ind k ih =>
  rw [filterNodeTree, bind_ok_iff] at tree
  obtain ⟨cs, read, tree⟩ := tree
  obtain ⟨csOk, nonempty⟩ := getNodeChildren_filter gloas frame more read
  rw [filterNodeTree, csOk]
  have red {α β : Type} (a : α) (f : α → Except ForkChoiceError β) :
      (Except.ok a >>= f) = f a := rfl
  simp only [red]
  by_cases nil : cs = []
  · subst cs
    refine ⟨ys, ?_, List.Subset.refl _⟩
    simpa only [List.filter_nil, List.isEmpty_nil, ↓reduceIte, isViableLeaf_eq frame] using tree
  simp only [List.isEmpty_iff, nil, nonempty nil, ↓reduceIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq, nodeRank_eq frame] at tree ⊢
  obtain ⟨zs, ok, rfl⟩ := tree
  obtain ⟨us, computed, sub⟩ := flatMapM_subset (f := fun c =>
    if _lt : t.nodeRank c < t.nodeRank n then s.filterNodeTree cfg c
    else throw (.parentSlotNotLower c.root)) List.filter_sublist.subset ok
    (xs := cs.filter (retained gloas s)) (by
      intro c _ bs hc
      split at hc
      · rename_i lt
        simp only [lt, ↓reduceDIte]
        exact ih _ (rank ▸ lt) hc rfl
      · cases hc)
  refine ⟨_, ⟨us, computed, rfl⟩, ?_⟩
  by_cases empty : us = []
  · simp [empty]
  have nz : zs ≠ [] := fun eq => empty (List.eq_nil_of_subset_nil (eq ▸ sub))
  simp only [empty, nz, ↓reduceIte]
  exact fun _ m => List.mem_append.mpr ((List.mem_append.mp m).imp_left fun k => sub k)

include frame more gloas in
private theorem weighNode_filter {xs cs : List ForkChoiceNode} {ws : List WeightedNode}
    (weighed : cs.mapM (t.weighNode cfg (t.justifiedTally)) = .ok ws) :
    (cs.filter fun n => decide (n ∈ xs) && retained gloas s n).mapM
        (s.weighNode cfg (s.justifiedTally)) =
      .ok (ws.filter fun w => decide (w.node ∈ xs) && retained gloas s w.node) := by
  induction cs generalizing ws with
  | nil =>
    cases weighed
    rfl
  | cons c cs ih =>
    obtain ⟨w, rest, wc, tail, rfl⟩ := mapM_cons_ok.mp weighed
    have nd := (weighNode_ok_iff.mp wc).1
    simp only [List.filter_cons, nd]
    split
    · rename_i ok
      obtain ⟨ps, rfl⟩ := frame
      rw [weighNode_setPayloads gloas ps c
        (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2) more] at wc
      exact mapM_cons_ok.mpr ⟨w, _, wc, ih tail, rfl⟩
    · exact ih tail

-- Work back from the head to show that the replay keeps each node of the chosen path.
include frame more gloas in
private theorem getHeadFrom_of_retained {xs ys : List ForkChoiceNode} {n h : ForkChoiceNode}
    (parents : s.FullParentsVerified gloas) (sub : xs ⊆ ys)
    (tree : t.getFilteredNodeTree cfg = .ok ys) (mem : n ∈ ys) (held : retained gloas s h)
    (walk : t.getHeadFrom cfg (t.justifiedTally) ys n = .ok h) :
    retained gloas s n ∧ ∀ bs, s.filterNodeTree cfg n = .ok bs → bs ⊆ xs →
      n ∈ bs ∧ s.getHeadFrom cfg (s.justifiedTally) xs n = .ok h := by
  induction n using getHeadFrom.induct t with
  | _ n ih =>
  have stop := getHeadFrom_leaf walk
  rw [getHeadFrom, bind_ok_iff] at walk
  obtain ⟨res, step, next⟩ := walk
  obtain ⟨cs, ws, read, weighed, win⟩ := heaviestChild_eq step
  have small := (getNodeChildren_filter gloas frame more read).1
  have choose (zs : List WeightedNode)
      (weighted : ((cs.filter (retained gloas s)).filter (· ∈ xs)).mapM
        (s.weighNode cfg (s.justifiedTally)) = .ok zs) :
      s.heaviestChild cfg (s.justifiedTally) xs n = .ok (chooseHeaviest zs) := by
    unfold heaviestChild
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    exact ⟨_, small, _, weighted, rfl⟩
  cases res with
  | none =>
    have eq : n = h := Except.ok.inj next
    subst h
    obtain ⟨_, csOk, leaf⟩ := stop
    cases read.symm.trans csOk
    have empty : cs = [] := by
      by_contra ne
      obtain ⟨a, m, v⟩ := filterNodeTree_child tree n mem read ne
      exact leaf a m v
    have viable := filterNodeTree_leaf tree n mem read leaf
    rw [← isViableLeaf_eq frame] at viable
    subst cs
    refine ⟨held, fun bs eq _ => ?_⟩
    rw [filterNodeTree, small] at eq
    rw [getHeadFrom, choose [] rfl]
    simp [bind, Except.bind, pure, Except.pure, viable, chooseHeaviest] at eq ⊢
    simp [← eq]
  | some c =>
    simp only at next
    split at next
    case isFalse => cases next
    rename_i lt
    obtain ⟨a, b, inList, -⟩ := chooseHeaviest_some win
    obtain ⟨d, dm, wd⟩ := mapM_ok_mem weighed _ inList
    have cd : c = d := (weighNode_ok_iff.mp wd).1
    subst d
    obtain ⟨member, inY⟩ := List.mem_filter.mp dm
    obtain ⟨kept, back⟩ := ih c lt (of_decide_eq_true inY) next
    refine ⟨decide_eq_true fun full => ?_, fun bs eq inc => ?_⟩
    -- A full node above the head has a child block, so its payload was verified before replay.
    · obtain ⟨-, block, parent, found, link, ok, status⟩ :=
        (mem_getNodeChildren_of_gloas gloas (by simp [full]) read).mp member
      obtain ⟨_, rfl⟩ := frame
      rw [← link]
      exact parents _ _ _ found (link ▸ ok) (status.trans full)
    obtain ⟨below, lower, valid, lift⟩ := filterNodeTree_sub eq small
      (List.mem_filter.mpr ⟨member, kept⟩)
    obtain ⟨inside, again⟩ := back below valid fun _ m => inc (lift _ m)
    -- The chosen child stays viable, so the current node stays viable too.
    have cin := lift _ inside
    refine ⟨filterNodeTree_self eq (List.ne_nil_of_mem cin), ?_⟩
    let p := fun w : WeightedNode => decide (w.node ∈ xs) && retained gloas s w.node
    have hwin : chooseHeaviest (ws.filter p) = some c := by
      have proj (l) : chooseHeaviest l = (heaviestEntry l).map WeightedNode.node := by
        cases l <;> rfl
      rw [proj] at win ⊢
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp win
      rw [heaviestEntry_filter p hw (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (inc cin), kept⟩)]
      rfl
    have pick : s.heaviestChild cfg (s.justifiedTally) xs n = .ok (some c) := by
      have mapped := weighNode_filter (xs := xs) gloas frame more weighed
      have same : ((cs.filter (retained gloas s)).filter (· ∈ xs)) =
          ((cs.filter (· ∈ ys)).filter fun j => decide (j ∈ xs) && retained gloas s j) := by
        rw [List.filter_filter, List.filter_filter]
        refine List.filter_congr fun j _ => ?_
        by_cases hit : j ∈ xs
        · simp [hit, sub hit]
        · simp [hit]
      rw [choose (ws.filter p) (same ▸ mapped), hwin]
    rw [getHeadFrom, pick]
    simpa only [bind, Except.bind, lower, ↓reduceDIte] using again

include frame more gloas in
private theorem getHead_of_retained {h : ForkChoiceNode} (parents : s.FullParentsVerified gloas)
    (held : retained gloas s h) (head : t.getHead cfg = .ok h) : s.getHead cfg = .ok h := by
  have justified : s.justifiedCheckpoint = t.justifiedCheckpoint := by
    obtain ⟨_, rfl⟩ := frame
    rfl
  obtain ⟨ys, _, tree, -⟩ := getHead_leaf head
  obtain ⟨xs, ok, sub⟩ := filterNodeTree_subset gloas frame more tree
  have small : s.getFilteredNodeTree cfg = .ok xs := by
    unfold getFilteredNodeTree
    rw [justified]
    exact ok
  simp only [getHead, tree, small, bind, Except.bind, gloas, true_and, List.isEmpty_iff,
    justified] at head ⊢
  -- If the original tree is empty, both stores return the empty node of the justified block.
  by_cases nil : ys = []
  · subst ys
    simpa only [List.eq_nil_of_subset_nil sub, ↓reduceIte] using head
  rw [ite_eq_right nil] at head
  obtain ⟨m, w⟩ := (getHeadFrom_of_retained gloas frame more parents sub tree
    (filterNodeTree_self tree nil) held head).2 xs ok (List.Subset.refl _)
  rwa [ite_eq_right (List.ne_nil_of_mem m)]

variable {checks : SignatureChecks} {sources : BlockSources preset fork}
  {batch : List (SignedExecutionPayloadEnvelope preset fork)}

private theorem envelopeBatch_verified (run : batch.foldlM
    (fun u e => u.onExecutionPayloadEnvelope cfg checks sources gloas e) s = .ok t) :
    (∃ ps, t = {s with payloads := ps}) ∧ ∀ r, t.isPayloadVerified gloas r = true ↔
      s.isPayloadVerified gloas r = true ∨ ∃ e ∈ batch, r = e.message.beaconBlockRoot := by
  induction batch generalizing s with
  | nil =>
    cases run
    exact ⟨⟨_, rfl⟩, fun r => by simp⟩
  | cons e l ih =>
    rw [List.foldlM_cons, bind_ok_iff] at run
    obtain ⟨u, step, tail⟩ := run
    obtain ⟨⟨ps, same⟩, eq⟩ := ih tail
    obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes step
    exact ⟨⟨ps, same⟩, fun r => by simp [eq, onExecutionPayloadEnvelope_isPayloadVerified_iff step,
      or_assoc]⟩

/-- Any list drawn from an accepted batch of payload envelopes is accepted from the same store. -/
theorem envelopeBatch_replay_ok
    -- Both runs use the same fork from Gloas onward, checks and block sources.
    (gloas : .glamsterdam ≤ fork) {checks : SignatureChecks}
    {sources : BlockSources preset fork} {batch : List (SignedExecutionPayloadEnvelope preset fork)}
    -- The handler accepts the entire batch.
    (run : batch.foldlM (fun u e => u.onExecutionPayloadEnvelope cfg checks sources gloas e) s =
      .ok t)
    -- The replay may omit, repeat or reorder envelopes from the batch.
    (xs : List (SignedExecutionPayloadEnvelope preset fork)) (sub : xs ⊆ batch) :
    -- The handler accepts the replay from the same initial store.
    ∃ v, xs.foldlM (fun u e => u.onExecutionPayloadEnvelope cfg checks sources gloas e) s =
      .ok v := by
  -- All prefixes leave the block states used by the envelope checks unchanged.
  have replay (u : Store preset fork) (same : u.blockStates = s.blockStates) :
      ∃ v, xs.foldlM (fun a e => a.onExecutionPayloadEnvelope cfg checks sources gloas e) u =
        .ok v := by
    induction xs generalizing u with
    | nil => exact ⟨_, rfl⟩
    | cons e l ih =>
      obtain ⟨_, _, a, b, _, pre, step⟩ := foldlM_ok_of_mem (sub List.mem_cons_self) run
      obtain ⟨_, rfl⟩ := (envelopeBatch_verified gloas pre).1
      obtain ⟨state, found, data, checked, -⟩ := onExecutionPayloadEnvelope_ok step
      rw [List.foldlM_cons,
        onExecutionPayloadEnvelope_of_ok (store := u) (same ▸ found) data checked]
      exact ih (fun _ m => sub (List.mem_cons_of_mem _ m)) _ same
  exact replay s rfl

/-- A replay gives the batch head exactly when a full head is already verified or replayed. -/
theorem envelopeBatch_replay_getHead_iff
    -- Both runs use the same fork from Gloas onward, checks and block sources.
    (gloas : .glamsterdam ≤ fork) {checks : SignatureChecks}
    {sources : BlockSources preset fork} {batch : List (SignedExecutionPayloadEnvelope preset fork)}
    {anchor : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- The handlers reach the initial store from the anchor.
    (reach : Reachable cfg anchor block s)
    -- The initial store holds no block at the parent root of the anchor.
    (absent : s.blocks[block.parentRoot]? = none)
    -- The handler accepts the entire batch.
    (run : batch.foldlM (fun u e => u.onExecutionPayloadEnvelope cfg checks sources gloas e) s =
      .ok t)
    -- Fork choice returns the node after the batch.
    {h : ForkChoiceNode} (head : t.getHead cfg = .ok h)
    -- The replay draws its envelopes from the batch.
    {xs : List (SignedExecutionPayloadEnvelope preset fork)} (sub : xs ⊆ batch)
    {v : Store preset fork}
    -- The handler accepts the replay from the same initial store.
    (replay : xs.foldlM (fun u e => u.onExecutionPayloadEnvelope cfg checks sources gloas e) s =
      .ok v) :
    -- The replay selects the same head exactly when any required payload is verified.
    v.getHead cfg = .ok h ↔
      (h.payloadStatus = .full →
        s.isPayloadVerified gloas h.root = true ∨
          ∃ e ∈ xs, h.root = e.message.beaconBlockRoot) := by
  obtain ⟨⟨ps, fr⟩, verified⟩ := envelopeBatch_verified gloas replay
  obtain ⟨⟨qs, fr'⟩, verified'⟩ := envelopeBatch_verified gloas run
  refine ⟨fun hh full => (verified _).mp (isPayloadVerified_of_getHead gloas hh full), ?_⟩
  intro held
  refine getHead_of_retained gloas ⟨qs, by rw [fr, fr']⟩ ?_ ?_ (decide_eq_true fun full =>
    (verified _).mpr (held full)) head
  · intro r yes
    exact (verified' r).mpr (((verified r).mp yes).imp_right fun ⟨e, m, eq⟩ => ⟨e, sub m, eq⟩)
  · intro r b p found ok' full
    subst v
    exact (verified _).mpr (.inl (reach.fullParentsVerified absent gloas r b p found ok' full))

end Store

end EthLib.Consensus
