module

public import EthLib.Consensus.Proofs.ForkChoice.Head
import EthLib.Consensus.Proofs.ForkChoice.Ghost

/-!
# Proofs: when the head of any store fails

At every fork, the head fails exactly on a tree error or a failed weight or tiebreaker on the walk.

Building the viable tree already lists the children of each node it keeps and checks their ranks.

So only the weights and tiebreakers of the viable children that the walk compares can fail.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

namespace Store

variable {config : Config} {store : Store preset fork}

/-- The first error of the tree or of a reached weight or tiebreaker is the head error. -/
theorem getHead_eq_error_iff {e : ForkChoiceError} :
    store.getHead config = .error e ↔ store.HeadFailure config e := by
  unfold HeadFailure
  cases tree : store.getFilteredNodeTree config with
  | error fault => simp [getHead, tree, bind, Except.bind]
  | ok nodes =>
  simp only [reduceCtorEq, false_or, Except.ok.injEq, exists_eq_left']
  by_cases empty : nodes = []
  · subst nodes
    by_cases gloas : .glamsterdam ≤ fork
    · simp [getHead_of_empty gloas tree]
    -- Before Gloas the walk starts and stops at the justified block, with no child to weigh.
    simp [getHead, tree, gloas, getHeadFrom, heaviestChild, getNodeChildren, bind, Except.bind,
      pure, Except.pure, chooseHeaviest]
  have walk : store.getHead config = store.getHeadFrom config store.justifiedTally nodes
      { root := store.justifiedCheckpoint.root } := by
    simp [getHead, tree, empty, bind, Except.bind]
  rw [walk, getHeadFrom_eq_error_iff, and_iff_right empty]
  constructor
  · rintro ⟨node, path, bad⟩
    -- Filtering already read the children and checked the rank of every child.
    have viable := path.mem (filterNodeTree_self tree empty)
    obtain ⟨block, held⟩ := (filterNodeTree_mem tree node viable).2.1
    obtain ⟨children, found⟩ := getNodeChildren_ok_of_known (status := node.payloadStatus) held
    rcases bad with failed | ⟨child, choice, rank, -⟩
    · rcases heaviestChild_eq_error_iff.mp failed with missing | keys
      · cases found.symm.trans missing
      exact ⟨node, path, keys⟩
    · exact absurd (filterNodeTree_child_rank tree node viable found child
        (mem_children_of_heaviestChild found choice)) rank
  · rintro ⟨node, path, keys⟩
    exact ⟨node, path, .inl (heaviestChild_eq_error_iff.mpr (.inr keys))⟩

/-- A head exists exactly when the viable tree builds and every compared child can be weighed. -/
theorem getHead_ok_iff :
    -- A head exists exactly when the viable tree is computed,
    (∃ head, store.getHead config = .ok head) ↔
      ∃ nodes, store.getFilteredNodeTree config = .ok nodes ∧
        -- And, unless the tree is empty, at each node the walk reaches,
        (nodes ≠ [] → ∀ node, store.HeadPath config store.justifiedTally nodes
          { root := store.justifiedCheckpoint.root } node →
          -- Each viable child has both a weight and a tiebreaker.
          ∀ children, store.getNodeChildren node = .ok children → ∀ c ∈ children, c ∈ nodes →
            ∃ w t, store.getWeight config store.justifiedTally c = .ok w ∧
              store.tiebreaker config c = .ok t) := by
  constructor
  · rintro ⟨head, got⟩
    cases tree : store.getFilteredNodeTree config with
    | error e => cases got.symm.trans (getHead_eq_error_iff.mpr (.inl tree))
    | ok nodes =>
    refine ⟨nodes, rfl, fun nonempty node path children found c mem viable => ?_⟩
    -- If the map fails at this node, its first error is also the head error.
    cases weighed : (children.filter (· ∈ nodes)).mapM (store.weighNode config store.justifiedTally)
      with
    | error e =>
      have bad : store.HeadFailure config e :=
        .inr ⟨nodes, tree, nonempty, node, path, children, found, mapM_weighNode_eq_error_iff.mp
          weighed⟩
      cases got.symm.trans (getHead_eq_error_iff.mpr bad)
    | ok keys =>
      obtain ⟨key, ok⟩ := mapM_ok_of_mem weighed c
        (List.mem_filter.mpr ⟨mem, by simpa using viable⟩)
      exact ⟨_, _, (weighNode_ok_iff.mp ok).2⟩
  · rintro ⟨nodes, tree, each⟩
    cases got : store.getHead config with
    | ok head => exact ⟨head, rfl⟩
    | error e =>
      rcases getHead_eq_error_iff.mp got with
        failed | ⟨other, same, nonempty, node, path, children, found, bad⟩
      · cases tree.symm.trans failed
      have eq := Except.ok.inj (same.symm.trans tree)
      subst other
      -- All the keys at this node exist, contradicting the failed map.
      have failed := mapM_weighNode_eq_error_iff.mpr bad
      obtain ⟨c, mem, fault⟩ := exists_mem_of_mapM_error failed
      obtain ⟨inside, viable⟩ := List.mem_filter.mp mem
      obtain ⟨w, t, weight, tie⟩ := each nonempty node path children found c inside
        (of_decide_eq_true viable)
      have key : store.weighNode config store.justifiedTally c =
          .ok { node := c, weight := w, tiebreaker := t } :=
        weighNode_ok_iff.mpr ⟨rfl, weight, tie⟩
      cases key.symm.trans fault

end Store

end EthLib.Consensus
