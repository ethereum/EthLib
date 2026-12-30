module

public import EthLib.Engine.Node
import EthLib.Engine.Proofs.Node.Custody
import all EthLib.Engine.Proofs.Node.Grounded

/-!
# Proofs: deferred validation across forkchoice updates

A node keeps as accepted a payload whose parent is accepted, or valid but not the head.

An update that names its chain runs it, as step 1 of payload validation in the Engine API allows.

After updates in a row, a block entry changes exactly as some update alone changes it.

So the order of those updates never changes what the node knows of its blocks.
-/

@[expose] public section

namespace EthLib.Engine.Node

open EthLib EthLib.Base EthLib.Engine

/-- One forkchoice update call with its payload builder, Engine API version and JSON parameters. -/
structure ForkchoiceUpdateCall where
  /-- Payload builder used when the update starts a build. -/
  builder : Builder
  /-- Engine API version of the forkchoice update call. -/
  version : Nat
  /-- Raw JSON parameters supplied to the forkchoice update call. -/
  params : Lean.Json

/-- A block with its fork. -/
private abbrev FullBlock :=
  (f : Fork) × Execution.Blocks.Block f Execution.Transactions.Transaction

/-- The parent hash of a block. -/
private abbrev parentOf (b : FullBlock) : Hash32 :=
  b.2.header.parentHash

/-- The entry of a block kept as accepted, with its request. -/
private abbrev acceptedEntry (b : FullBlock) (t : Option (Nat × Nat))
    (v : Nat) (j : Lean.Json) : KnownBlock :=
  { full := b, powTotalDifficulty := t, validity := .accepted v j }

/-- A set of accepted blocks whose parents stay inside the set. -/
private def ParentClosed (n : Node) (s : List Hash32) : Prop :=
  ∀ x ∈ s, ∃ b t v j, n.blocks[x]? = some (acceptedEntry b t v j) ∧ parentOf b ∈ s

/-- Replaying one accepted block against a settled parent yields its new record, if any. -/
private def replayAccepted (n : Node) (b : FullBlock) (v : Nat) (j : Lean.Json) :
    Option KnownBlock → Option KnownBlock
  | some { powTotalDifficulty := t, validity := .valid post, .. } =>
    -- The run of a block reads only the chain of its parent, which validation leaves as it was.
    --
    -- So the replay reads that chain in the initial node.
    --
    -- The state and the total difficulty come from the parent record that it receives.
    match newPayloadOnChain n.transition (t.elim 0 (·.1)) (n.chainAt (parentOf b) post) v j with
    | .error _ => none
    | .ok a => match a.imported with
      | some p => some { full := b, powTotalDifficulty := none, validity := .valid p.postState }
      | none =>
        if a.payloadStatus.status = .invalid then
          some { full := b, powTotalDifficulty := none, validity := .invalid }
        else none
  | some { validity := .invalid, .. } =>
    some { full := b, powTotalDifficulty := none, validity := .invalid }
  | _ => none

/-- Every changed entry replays an accepted record of the initial node against a settled parent. -/
private structure Coherent (n m : Node) : Prop where
  /-- The configuration of the chain is that of the initial node. -/
  config : m.config = n.config
  /-- The configuration of the transition is that of the initial node. -/
  transition : m.transition = n.transition
  /-- The node knows as many blocks as the initial node. -/
  size : m.blocks.size = n.blocks.size
  /-- Each entry is unchanged, or a settled replay of an accepted entry outside any closed set. -/
  entry : ∀ x : Hash32, m.blocks[x]? = n.blocks[x]? ∨
    ∃ b t v j c, n.blocks[x]? = some (acceptedEntry b t v j) ∧ m.blocks[x]? = some c ∧
      c.full = b ∧ c.validity.isAccepted = false ∧
      replayAccepted n b v j m.blocks[parentOf b]? = some c ∧
      ∀ s, ParentClosed n s → x ∉ s

/-- Changes in the combined node are the union of the changes of the two others.

It speaks only of entries that differ from those of the initial node. -/
private def ChangesUnion (n m l z : Node) : Prop :=
  ∀ (y : Hash32) (w : Option KnownBlock),
    w ≠ n.blocks[y]? → (z.blocks[y]? = w ↔ m.blocks[y]? = w ∨ l.blocks[y]? = w)

variable {n m : Node} {x : Hash32}
  {b : (f : Fork) × Execution.Blocks.Block f Execution.Transactions.Transaction}
  {v : Nat} {j : Lean.Json}
  {t : Option (Nat × Nat)} {c : KnownBlock}

/-- Replaying succeeds only when the parent record is already settled. -/
private theorem replayAccepted_parent_settled {q : Option KnownBlock}
    (replayed : replayAccepted n b v j q = some c) :
    ∃ p, q = some p ∧ p.validity.isAccepted = false := by
  unfold replayAccepted at replayed
  split at replayed <;> first | exact ⟨_, rfl, rfl⟩ | contradiction

/-- A coherent node gives every block the chain of the initial node. -/
private theorem chainAt_eq_of_coherent (coh : Coherent n m)
    (h : Hash32) (post : Execution.State.State) :
    m.chainAt h post = n.chainAt h post := by
  have recent (z : Hash32) :
      (m.blocks[z]?).map KnownBlock.toRecentBlock =
        (n.blocks[z]?).map KnownBlock.toRecentBlock := by
    rcases coh.entry z with same | ⟨d, _, _, _, _, before, after, full, _⟩
    · rw [same]
    · subst d
      rw [after, before]
      rfl
  have anc (k : Nat) (z : Hash32) :
      ancestors m.payloadTree k z = ancestors n.payloadTree k z := by
    induction k generalizing z with
    | zero => rfl
    | succ k ih =>
      simp only [ancestors, payloadTree_lookup]
      rcases coh.entry z with same | ⟨d, _, _, _, _, before, after, full, _⟩
      · rw [same]
        cases n.blocks[z]? <;> first | rfl | exact congrArg (z :: ·) (ih _)
      · subst d
        rw [after, before]
        exact congrArg (z :: ·) (ih _)
  simp only [chainAt, coh.config, recentTo, anc, recent]

/-- A coherent node keeps each entry of a parent-closed set of accepted blocks. -/
private theorem lookup_eq_of_parentClosed (coh : Coherent n m) {s : List Hash32}
    (closed : ParentClosed n s) (mem : x ∈ s) :
    m.blocks[x]? = n.blocks[x]? := by
  rcases coh.entry x with same | ⟨_, _, _, _, _, _, _, _, _, _, out⟩
  · exact same
  · exact (out s closed mem).elim

/-- Recording a replayed settled outcome preserves coherence. -/
private theorem coherent_recordBlock (coh : Coherent n m)
    (acc : n.blocks[x]? = some (acceptedEntry b t v j))
    (replayed : replayAccepted n b v j m.blocks[parentOf b]? = some c)
    (full : c.full = b) (settled : c.validity.isAccepted = false) :
    Coherent n (m.recordBlock x c) := by
  obtain ⟨p, hp, hsettled⟩ := replayAccepted_parent_settled replayed
  have notInCycle : ∀ s, ParentClosed n s → x ∉ s := by
    intro s closed mem
    obtain ⟨_, _, _, _, ha, hpar⟩ := closed x mem
    rw [acc] at ha
    cases ha
    obtain ⟨_, _, _, _, hl, _⟩ := closed _ hpar
    rw [lookup_eq_of_parentClosed coh closed hpar, hl] at hp
    cases hp
    cases hsettled
  have neParent : x ≠ parentOf b := fun eq => notInCycle [x] (by
    simp only [ParentClosed, List.mem_singleton, forall_eq]
    exact ⟨_, _, _, _, acc, eq.symm⟩) (by simp)
  have inBlocks : x ∈ m.blocks := by
    rw [Std.TreeMap.mem_iff_isSome_getElem?]
    rcases coh.entry x with same | ⟨_, _, _, _, _, _, after, _⟩
    · rw [same, acc]
      rfl
    · rw [after]
      rfl
  refine { config := coh.config, transition := coh.transition, size := ?_, entry := fun y => ?_ }
  · simp [recordBlock, Std.TreeMap.size_insert, inBlocks, coh.size]
  by_cases hy : y = x
  · subst y
    refine .inr ⟨b, t, v, j, c, acc, by simp [recordBlock], full, settled, ?_, notInCycle⟩
    rw [recordBlock_lookup_of_ne _ _ neParent.symm]
    exact replayed
  rw [recordBlock_lookup_of_ne _ _ hy]
  rcases coh.entry y with same |
      ⟨block, td, version, params, kept, initial, current, full, settled, replay, outside⟩
  · exact .inl same
  refine .inr ⟨block, td, version, params, kept, initial, current, full, settled, ?_, outside⟩
  by_cases parentIsX : parentOf block = x
  · rw [parentIsX] at replay ⊢
    obtain ⟨parent, parentLookup, parentSettled⟩ := replayAccepted_parent_settled replay
    rcases coh.entry x with same | ⟨_, _, _, _, _, xInitial, xCurrent, _, _, xReplay, _⟩
    · rw [same, acc] at parentLookup
      cases parentLookup
      cases parentSettled
    · rw [acc] at xInitial
      cases xInitial
      rw [replayed] at xReplay
      cases xReplay
      simp only [recordBlock, Std.TreeMap.getElem?_insert_self, xCurrent] at replay ⊢
      exact replay
  rw [recordBlock_lookup_of_ne _ _ parentIsX]
  exact replay

/-- Validating a block whose record is already settled leaves the node unchanged. -/
private theorem validateChain_of_settled (lookup : m.blocks[x]? = some c)
    (settled : c.validity.isAccepted = false) (k : Nat) :
    m.validateChain k x = m := by
  obtain ⟨d, z, w⟩ := c
  cases k <;> cases w <;> first | rfl | solve | cases settled | simp only [validateChain, lookup]

/-- One step of chain validation updates at most the target hash according to its parent. -/
private theorem validateChain_succ_coherent
    -- The initial node holds an accepted record at the target hash.
    (acc : n.blocks[x]? = some (acceptedEntry b t v j))
    (k : Nat) (coh : Coherent n m) (parentCoh : Coherent n (m.validateChain k (parentOf b))) :
    -- The node stays coherent, and differs from the node after the parent walk only at the target.
    let afterParent := m.validateChain k (parentOf b)
    let afterTarget := m.validateChain (k + 1) x
    Coherent n afterTarget ∧
      afterTarget.blocks[x]? = (replayAccepted n b v j afterParent.blocks[parentOf b]?).or
        n.blocks[x]? ∧
      ∀ y : Hash32, y ≠ x → afterTarget.blocks[y]? = afterParent.blocks[y]? := by
  rcases coh.entry x with same | ⟨_, _, _, _, w, before, after, _, settled, rep, _⟩
  · let afterParent := m.validateChain k (parentOf b)
    have stepEq : m.validateChain (k + 1) x =
        (replayAccepted n b v j afterParent.blocks[parentOf b]?).elim
          afterParent (afterParent.recordBlock x) := by
      rw [acc] at same
      rw [validateChain, same]
      simp only [afterParent, parentOf, executeOn, totalDifficulty, parentCoh.transition,
        chainAt_eq_of_coherent parentCoh]
      rcases afterParent.blocks[parentOf b]? with _ | ⟨_, td, u⟩
      · rfl
      cases u <;> try rfl
      rename_i post
      simp only [replayAccepted, parentOf, Option.bind_some, recordExecution]
      cases newPayloadOnChain n.transition (td.elim 0 (·.1)) (n.chainAt (parentOf b) post) v j with
      | error => rfl
      | ok ans =>
        dsimp only
        cases ans.imported <;> first | rfl | (dsimp only; split <;> rfl)
    dsimp only
    rw [stepEq]
    change Coherent n _ ∧ _ = (replayAccepted n b v j afterParent.blocks[parentOf b]?).or _ ∧
      ∀ y : Hash32, y ≠ x → _ = afterParent.blocks[y]?
    cases outcome : replayAccepted n b v j afterParent.blocks[parentOf b]? with
    | none =>
      refine ⟨parentCoh, ?_, fun _ _ => rfl⟩
      rcases parentCoh.entry x with he | ⟨_, _, _, _, _, ha, _, _, _, ho, _⟩
      · exact he
      · rw [acc] at ha
        cases ha
        rw [outcome] at ho
        contradiction
    | some w =>
      have prop : w.full = b ∧ w.validity.isAccepted = false := by
        unfold replayAccepted at outcome
        repeat' split at outcome
        all_goals cases outcome <;> exact ⟨rfl, rfl⟩
      exact ⟨coherent_recordBlock parentCoh acc outcome prop.1 prop.2,
        by simp [Option.elim, recordBlock],
        fun _ hy => recordBlock_lookup_of_ne _ _ hy⟩
  · rw [acc] at before
    cases before
    obtain ⟨p, hp, hu⟩ := replayAccepted_parent_settled rep
    dsimp only
    rw [validateChain_of_settled after settled, validateChain_of_settled hp hu, rep, after]
    exact ⟨coh, rfl, fun _ _ => rfl⟩

/-- Validating any member of a parent-closed set leaves a coherent node unchanged. -/
private theorem validateChain_of_parentClosed (coh : Coherent n m) {s : List Hash32}
    (closed : ParentClosed n s) (mem : x ∈ s) (k : Nat) :
    m.validateChain k x = m :=
  -- The coherent node keeps each entry of the set, so the set is closed in it too.
  validateChain_of_closed (fun y inCycle => by
    obtain ⟨_, _, _, _, acc, parentInCycle⟩ := closed y inCycle
    exact ⟨_, (lookup_eq_of_parentClosed coh closed inCycle).trans acc, rfl, parentInCycle⟩) k x mem

/-- Coherence is reflexive on any node. -/
private theorem coherent_refl (n : Node) : Coherent n n :=
  { config := rfl, transition := rfl, size := rfl, entry := fun _ => .inl rfl }

/-- Validating a head on a coherent node merges the changes of validating it on the initial node.
-/
private theorem validateChain_coherent_union
    -- The current node is coherent with the initial snapshot.
    (coh : Coherent n m) (k : Nat) (visited : List Hash32)
    -- The visited hashes are distinct and fit within the remaining fuel.
    (nodup : visited.Nodup) (fuel : n.blocks.size ≤ visited.length + k)
    -- Every visited hash is an accepted block whose parent is the target or a visited hash.
    (chain : ∀ y ∈ visited, ∃ b t v j,
      n.blocks[y]? = some (acceptedEntry b t v j) ∧ parentOf b ∈ x :: visited) :
    -- Both walks remain coherent, agree at the target hash, and merge their block changes.
    let isolated := n.validateChain k x
    let combined := m.validateChain k x
    Coherent n isolated ∧ Coherent n combined ∧
      combined.blocks[x]? = isolated.blocks[x]? ∧ ChangesUnion n m isolated combined := by
  induction k using Nat.strongRecOn generalizing visited x with
  | ind k ih =>
    have unchanged (sameAtX : m.blocks[x]? = n.blocks[x]?)
        (isolatedSame : n.validateChain k x = n) (combinedSame : m.validateChain k x = m) :
        Coherent n (n.validateChain k x) ∧ Coherent n (m.validateChain k x) ∧
          (m.validateChain k x).blocks[x]? = (n.validateChain k x).blocks[x]? ∧
          ChangesUnion n m (n.validateChain k x) (m.validateChain k x) := by
      rw [isolatedSame, combinedSame]
      exact ⟨coherent_refl n, coh, sameAtX, fun _ _ ne => by simp [Ne.symm ne]⟩
    -- A repeated hash makes the visited set parent-closed.
    by_cases hx : x ∈ visited
    · have closed : ParentClosed n visited := by
        intro y hy
        obtain ⟨_, _, _, _, acc, hpar⟩ := chain y hy
        exact ⟨_, _, _, _, acc, (List.mem_cons.mp hpar).elim (fun h => h.symm ▸ hx) id⟩
      exact unchanged (lookup_eq_of_parentClosed coh closed hx)
        (validateChain_of_parentClosed (coherent_refl n) closed hx k)
        (validateChain_of_parentClosed coh closed hx k)
    by_cases ac : ∃ b t v j, n.blocks[x]? = some (acceptedEntry b t v j)
    · obtain ⟨b, t, v, j, acc⟩ := ac
      have nd := List.nodup_cons.mpr ⟨hx, nodup⟩
      have nextChain : ∀ y ∈ x :: visited, ∃ z t v j,
          n.blocks[y]? = some (acceptedEntry z t v j) ∧
            parentOf z ∈ parentOf b :: x :: visited := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | h
        · exact ⟨_, _, _, _, acc, by simp⟩
        obtain ⟨_, _, _, _, e, hpar⟩ := chain y h
        exact ⟨_, _, _, _, e, List.mem_cons_of_mem _ hpar⟩
      have bound := ByHash.length_le_size (m := n.blocks) nd fun y hy => by
        obtain ⟨_, _, _, _, e, _⟩ := nextChain y hy
        rw [Std.TreeMap.mem_iff_isSome_getElem?, e]
        rfl
      cases k with
      | zero =>
        simp only [List.length_cons] at bound
        omega
      | succ k =>
        obtain ⟨parentIsolatedCoh, parentCombinedCoh, parentAgree, parentMerged⟩ :=
          ih k (by omega) (x := parentOf b) (x :: visited) nd
            (by simp only [List.length_cons]; omega) nextChain
        obtain ⟨isolatedCoh, isolatedAtX, isolatedElsewhere⟩ :=
          validateChain_succ_coherent acc k (coherent_refl n) parentIsolatedCoh
        obtain ⟨combinedCoh, combinedAtX, combinedElsewhere⟩ :=
          validateChain_succ_coherent acc k coh parentCombinedCoh
        have eq := combinedAtX.trans
          ((congrArg (fun q => (replayAccepted n b v j q).or n.blocks[x]?) parentAgree).trans
            isolatedAtX.symm)
        refine ⟨isolatedCoh, combinedCoh, eq, fun y w ne => ?_⟩
        by_cases hy : y = x
        · subst y
          refine ⟨fun e => .inr (eq.symm.trans e), ?_⟩
          rintro (e | e)
          · rcases coh.entry x with h | ⟨_, _, _, _, _, _, h, _, hu, _⟩
            · exact (ne (e.symm.trans h)).elim
            · rw [validateChain_of_settled h hu, e]
          · exact eq.trans e
        rw [combinedElsewhere y hy, isolatedElsewhere y hy]
        exact parentMerged y w ne
    have e : m.blocks[x]? = n.blocks[x]? := by
      rcases coh.entry x with e | ⟨_, _, _, _, _, acc, _⟩
      · exact e
      · exact (ac ⟨_, _, _, _, acc⟩).elim
    apply unchanged e
    all_goals
      cases k with
      | zero => rfl
      | succ k =>
        simp only [validateChain, e]
        rcases he : n.blocks[x]? with _ | ⟨_, _, val⟩
        · rfl
        cases val <;> first | rfl | exact (ac ⟨_, _, _, _, he⟩).elim

/-- The node after one forkchoice update call with custody. -/
private abbrev applyCall (m : Node) (call : ForkchoiceUpdateCall) : Node :=
  (m.forkchoiceUpdatedCustodyStep call.builder call.version call.params).2

/-- A coherent node stays coherent under a change that keeps its blocks and configurations. -/
private theorem Coherent.of_blocks_eq {l : Node} (coh : Coherent n m) (blocks : l.blocks = m.blocks)
    (config : l.config = m.config) (transition : l.transition = m.transition) : Coherent n l where
  config := config.trans coh.config
  transition := transition.trans coh.transition
  size := blocks ▸ coh.size
  entry y := blocks ▸ coh.entry y

/-- One forkchoice update call preserves coherence and merges its isolated block changes. -/
private theorem coherent_applyCall (coh : Coherent n m) (call : ForkchoiceUpdateCall) :
    Coherent n (applyCall m call) ∧ ChangesUnion n m (applyCall n call) (applyCall m call) := by
  have validated :
      Coherent n (m.validateHead call.version call.params) ∧
        ChangesUnion n m (n.validateHead call.version call.params)
          (m.validateHead call.version call.params) := by
    simp only [validateHead, coh.size]
    rcases forkchoiceUpdatedParams call.version call.params with _ | ⟨state, _⟩
    · exact ⟨coh, fun _ _ ne => by simp [Ne.symm ne]⟩
    have walk := validateChain_coherent_union (x := state.headBlockHash) coh n.blocks.size []
      (by simp) (by simp) (by simp)
    exact ⟨walk.2.1, walk.2.2.2⟩
  -- The step changes the known blocks only through the validation of its head.
  have stepBlocks (l : Node) := forkchoiceUpdatedCustodyStep_blocks l call.builder call.version
    call.params
  refine ⟨validated.1.of_blocks_eq (stepBlocks m) ?_ ?_, ?_⟩
  · rw [forkchoiceUpdatedCustodyStep_config]
    exact (congrArg Node.config (validateHead_with_blocks m call.version call.params) :).symm
  · rw [forkchoiceUpdatedCustodyStep_transition, validateHead_transition]
  · unfold ChangesUnion
    rw [stepBlocks n, stepBlocks m]
    exact validated.2

/-- After forkchoice updates in a row, a block entry changes exactly as some update alone does.

The condition reads only which updates the list holds, so their order never matters. -/
theorem forkchoiceUpdatedCustodyStep_foldl_blocks_iff
    -- The initial node, the updates in order, a block hash and an entry for that hash.
    (node : Node) (calls : List ForkchoiceUpdateCall) (hash : Hash32) (entry : Option KnownBlock)
    -- The entry differs from the one that the initial node holds.
    (changed : entry ≠ node.blocks[hash]?) :
    -- The sequence ends with that entry exactly when one update alone gives it.
    (calls.foldl
      (fun m call => (m.forkchoiceUpdatedCustodyStep call.builder call.version call.params).2)
      node).blocks[hash]? = entry ↔
      ∃ call ∈ calls,
        (node.forkchoiceUpdatedCustodyStep call.builder call.version call.params).2.blocks[hash]? =
          entry := by
  suffices ∀ m, Coherent node m →
      ((calls.foldl applyCall m).blocks[hash]? = entry ↔
        m.blocks[hash]? = entry ∨ ∃ call ∈ calls, (applyCall node call).blocks[hash]? = entry) by
    simpa only [Ne.symm changed, false_or] using this node (coherent_refl node)
  induction calls with
  | nil => simp
  | cons call calls ih =>
    intro m coh
    obtain ⟨nextCoh, merged⟩ := coherent_applyCall coh call
    rw [List.foldl_cons, ih _ nextCoh, merged hash entry changed]
    simp [or_assoc]

/-- Forkchoice updates in a row give the same known blocks in any order. -/
theorem forkchoiceUpdatedCustodyStep_foldl_blocks_of_perm
    -- The initial node, the updates in two orders and a block hash.
    (node : Node) {calls reordered : List ForkchoiceUpdateCall} (perm : calls.Perm reordered)
    (hash : Hash32) :
    -- Both orders end with the same entry for that hash.
    (calls.foldl
      (fun m call => (m.forkchoiceUpdatedCustodyStep call.builder call.version call.params).2)
      node).blocks[hash]? =
    (reordered.foldl
      (fun m call => (m.forkchoiceUpdatedCustodyStep call.builder call.version call.params).2)
      node).blocks[hash]? := by
  -- Each entry that differs from the initial one is reached in one order exactly when in the other.
  have sameChanges : ∀ entry, entry ≠ node.blocks[hash]? →
      ((calls.foldl applyCall node).blocks[hash]? = entry ↔
        (reordered.foldl applyCall node).blocks[hash]? = entry) := fun entry changed => by
    rw [forkchoiceUpdatedCustodyStep_foldl_blocks_iff _ _ _ _ changed,
      forkchoiceUpdatedCustodyStep_foldl_blocks_iff _ _ _ _ changed]
    exact exists_congr fun call => and_congr_left fun _ => perm.mem_iff
  by_cases kept : (calls.foldl applyCall node).blocks[hash]? = node.blocks[hash]?
  · by_cases keptReordered : (reordered.foldl applyCall node).blocks[hash]? = node.blocks[hash]?
    · exact kept.trans keptReordered.symm
    · exact absurd ((sameChanges _ keptReordered).mpr rfl) fun same =>
        keptReordered (same.symm.trans kept)
  · exact ((sameChanges _ kept).mp rfl).symm

end EthLib.Engine.Node
