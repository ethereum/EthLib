module

public import EthLib.Consensus.ForkChoice.Head
import EthLib.Base.Proofs.MapM
import Std.Data.TreeMap.Lemmas

/-!
# Proofs: the votes of a node from a tally

The votes of a node are read from a tally that groups the votes by the node each one supports.

The count over the tally checks each group once, in the order of its first vote.

It agrees with a count over the validators in order.

The results agree in every case: the same sum, the same overflow and the same first error.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

namespace Store

variable (store : Store preset)

/-- The order of nodes is transitive, as an order by root and then by status. -/
instance : Std.TransCmp ForkChoiceNode.compare :=
  inferInstanceAs
    (Std.TransCmp (compareLex (compareOn ForkChoiceNode.root)
      (compareOn fun node : ForkChoiceNode => node.payloadStatus.code)))

/-- Two nodes that the order finds equal are equal. -/
instance : Std.LawfulEqCmp ForkChoiceNode.compare where
  eq_of_compare {a b} same := by
    obtain ⟨root, status⟩ := a
    obtain ⟨root', status'⟩ := b
    simp only [ForkChoiceNode.compare, Ordering.then_eq_eq] at same
    obtain ⟨roots, codes⟩ := same
    cases Std.LawfulEqCmp.eq_of_compare roots
    have codes := Std.LawfulEqCmp.eq_of_compare codes
    cases status <;> cases status' <;> first | rfl | cases codes

/-- One when the check that a node descends from another passes and holds, and zero otherwise. -/
private def weightOf (fork : Fork) (supported node : ForkChoiceNode) : Nat :=
  match store.isAncestor fork supported node with
  | .ok true => 1
  | _ => 0

/-- The count over groups that all pass their check adds each sum whose node descends. -/
private theorem foldlM_groups_ok (node : ForkChoiceNode)
    (sums : Std.TreeMap ForkChoiceNode Nat ForkChoiceNode.compare)
    {nodes : List ForkChoiceNode}
    -- The check that each node of `nodes` descends from `node` passes.
    (pass : ∀ supported ∈ nodes, ∃ descends, store.isAncestor fork supported node = .ok descends)
    (start : Nat) :
    -- The count over the groups of `nodes` from `start` adds each sum whose node descends.
    (nodes.map fun supported => (supported, sums.getD supported 0)).foldlM (init := start)
        (fun (total : Nat) (supported, weight) => do
          if ← store.isAncestor fork supported node then return total + weight
          return total : Nat → ForkChoiceNode × Nat → Except ForkChoiceError Nat) =
      -- It gives `start` plus each sum times one when its node descends, and times zero otherwise.
      .ok (start + (nodes.map fun supported =>
        sums.getD supported 0 * store.weightOf fork supported node).sum) := by
  induction nodes generalizing start with
  | nil => simp [pure, Except.pure]
  | cons head tail ih =>
    obtain ⟨descends, passes⟩ := pass head List.mem_cons_self
    rw [List.map_cons, List.foldlM_cons]
    simp only [ih (fun other mem => pass other (List.mem_cons_of_mem _ mem))]
    cases descends <;> simp [weightOf, passes, bind, Except.bind, pure, Except.pure]
    omega

/-- When every group passes its check, the count gives the error of the tally or a sum. -/
private theorem scoreFromTally_of_ok {nodes : List ForkChoiceNode}
    {sums : Std.TreeMap ForkChoiceNode Nat ForkChoiceNode.compare}
    {failure : Option ForkChoiceError}
    {node : ForkChoiceNode}
    -- The check that each node of `nodes` descends from `node` passes.
    (pass : ∀ supported ∈ nodes, ∃ descends, store.isAncestor fork supported node = .ok descends) :
    -- The count for `node` over the groups of `nodes`, with the error `failure`, is as below.
    store.scoreFromTally fork
        { groups := nodes.map fun supported => (supported, sums.getD supported 0), failure }
        node =
      match failure with
      -- With an error in the tally, the count gives that error.
      | some error => .error error
      -- Without one, the total is the sum of the sums whose node descends.
      | none =>
        let total := (nodes.map fun supported =>
          sums.getD supported 0 * store.weightOf fork supported node).sum
        -- A total of at least `2^64` is an overflow, and a smaller total is the result.
        if 2 ^ 64 ≤ total then .error (.arith .overflow) else .ok total.toUInt64 := by
  unfold scoreFromTally
  rw [foldlM_groups_ok store node sums pass 0, Nat.zero_add]
  cases failure <;> simp [bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw]

/-- When the groups before it pass, the count fails as the check of the first group that fails. -/
private theorem scoreFromTally_of_error {before after : List ForkChoiceNode}
    {supported : ForkChoiceNode} {sums : Std.TreeMap ForkChoiceNode Nat ForkChoiceNode.compare}
    {failure : Option ForkChoiceError} {node : ForkChoiceNode} {error : ForkChoiceError}
    -- The check that each node of `before` descends from `node` passes.
    (pass : ∀ earlier ∈ before, ∃ descends, store.isAncestor fork earlier node = .ok descends)
    -- The check that `supported` descends from `node` fails with `error`.
    (fails : store.isAncestor fork supported node = .error error) :
    -- The count for `node` over the groups of `before`, `supported` and `after` gives `error`.
    store.scoreFromTally fork
        { groups := (before ++ supported :: after).map fun supported =>
            (supported, sums.getD supported 0),
          failure }
        node = .error error := by
  unfold scoreFromTally
  rw [List.map_append, List.foldlM_append, foldlM_groups_ok store node sums pass 0]
  simp [List.foldlM_cons, fails, bind, Except.bind]

/-- The grouped nodes start with the given nodes, in reverse. -/
private theorem groupVotes_prefix (votes : List (ValidatorIndex × Gwei))
    (nodes : List ForkChoiceNode) (sums : Std.TreeMap ForkChoiceNode Nat ForkChoiceNode.compare) :
    ∃ rest, (store.groupVotes fork votes nodes sums).1 = nodes.reverse ++ rest := by
  induction votes generalizing nodes sums with
  | nil => exact ⟨[], by simp [groupVotes]⟩
  | cons vote rest ih =>
    obtain ⟨index, balance⟩ := vote
    rw [groupVotes]
    split
    · exact ih nodes sums
    · split
      · exact ih nodes sums
      · split
        · exact ⟨[], by simp⟩
        · rename_i supported _
          split
          · exact ih nodes _
          · obtain ⟨more, eq⟩ := ih (supported :: nodes) (sums.insert supported
              (sums.getD supported 0 + balance.toNat))
            exact ⟨supported :: more, by simp [eq]⟩

omit store in
/-- A balance added at one node changes a weighted total over a list without repeats. -/
private theorem sum_insert (sums : Std.TreeMap ForkChoiceNode Nat ForkChoiceNode.compare)
    (weight : ForkChoiceNode → Nat)
    (supported : ForkChoiceNode) (balance : Nat) {nodes : List ForkChoiceNode}
    -- The list `nodes` has no repeats.
    (distinct : nodes.Nodup) :
    -- The weighted total over `nodes`, once `balance` joins the sum of `supported`, is as below.
    (nodes.map fun other =>
        (sums.insert supported (sums.getD supported 0 + balance)).getD other 0 * weight other).sum =
      -- It is the weighted total before the balance joins.
      (nodes.map fun other => sums.getD other 0 * weight other).sum +
        -- It grows by `balance` times the weight of `supported` when `nodes` holds that node.
        if supported ∈ nodes then balance * weight supported else 0 := by
  induction nodes with
  | nil => simp
  | cons first rest ih =>
    rw [List.nodup_cons] at distinct
    rw [List.map_cons, List.sum_cons, ih distinct.2, List.map_cons, List.sum_cons]
    simp only [Std.TreeMap.getD_insert, Std.LawfulEqCmp.compare_eq_iff_eq, List.mem_cons]
    by_cases same : supported = first
    · subst same
      simp [distinct.1, Nat.add_mul]
      omega
    · by_cases mem : supported ∈ rest <;> simp [same, mem]
      omega

/-- The count over the remaining validators agrees with the tally built from the given nodes. -/
private theorem fold_eq_scoreFromTally (node : ForkChoiceNode)
    -- The remaining validators come with their balances, and the seen nodes are newest first.
    (votes : List (ValidatorIndex × Gwei)) (seen : List ForkChoiceNode)
    -- The seen nodes have their sums, and `start` is the count so far.
    (sums : Std.TreeMap ForkChoiceNode Nat ForkChoiceNode.compare) (start : Nat)
    -- The check that each seen node descends from `node` passes.
    (pass : ∀ supported ∈ seen, ∃ descends, store.isAncestor fork supported node = .ok descends)
    -- The count so far is the total of the sums whose node descends.
    (weighted : start = (seen.map fun supported =>
      sums.getD supported 0 * store.weightOf fork supported node).sum)
    -- The seen nodes are exactly the nodes with a sum.
    (keys : ∀ supported, sums.contains supported = true ↔ supported ∈ seen)
    -- The seen nodes have no repeats.
    (distinct : seen.Nodup) {nodes : List ForkChoiceNode}
    {grouped : Std.TreeMap ForkChoiceNode Nat ForkChoiceNode.compare}
    {failure : Option ForkChoiceError}
    -- Grouping the remaining votes from there gives the nodes, the sums and the error `failure`.
    (group : store.groupVotes fork votes seen sums = (nodes, grouped, failure)) :
    -- The count that goes on over the remaining validators gives the result below.
    (do
      -- The remaining validators are read in order, from the count so far.
      let total ← votes.foldlM (init := start)
          fun (total : Nat) (index, balance) =>
            -- The latest message of the validator is read.
            match store.latestMessages[index]? with
            -- A validator without a message adds nothing.
            | none => pure total
            -- A validator with a message is counted as below.
            | some message => do
              -- An equivocator adds nothing.
              if store.equivocatingIndices.contains index then return total
              -- The balance is added when the node of the vote is found and descends.
              if ← store.isAncestor fork (← store.getSupportedNode fork message) node then
                return total + balance.toNat
              return total
      -- A total of at least `2^64` is an overflow.
      if 2 ^ 64 ≤ total then throw (.arith .overflow)
      return total.toUInt64 : Except ForkChoiceError Gwei) =
    -- It is the count for `node` over the grouped nodes, their sums and `failure`.
    store.scoreFromTally fork
        { groups := nodes.map fun supported => (supported, grouped.getD supported 0), failure }
        node := by
  induction votes generalizing seen sums start with
  | nil =>
    simp only [groupVotes, Prod.mk.injEq] at group
    obtain ⟨rfl, rfl, rfl⟩ := group
    rw [scoreFromTally_of_ok store fun supported mem => pass supported (List.mem_reverse.mp mem)]
    simp only [List.map_reverse, List.sum_reverse, ← weighted]
    simp [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  | cons vote rest ih =>
    obtain ⟨index, balance⟩ := vote
    rw [groupVotes] at group
    rw [List.foldlM_cons, bind_assoc]
    cases latest : store.latestMessages[index]? with
    | none =>
      simp only [latest] at group
      simpa only [latest, pure_bind] using ih seen sums start pass weighted keys distinct group
    | some message =>
      simp only [latest] at group
      by_cases equivocating : store.equivocatingIndices.contains index
      · simp only [equivocating, ↓reduceIte] at group
        simpa only [latest, equivocating, ↓reduceIte, pure_bind] using
          ih seen sums start pass weighted keys distinct group
      simp only [equivocating, ↓reduceIte, Bool.false_eq_true] at group
      simp only [latest, equivocating, ↓reduceIte, Bool.false_eq_true]
      have seenPass : ∀ supported ∈ seen.reverse, ∃ descends,
          store.isAncestor fork supported node = .ok descends := fun supported mem =>
        pass supported (List.mem_reverse.mp mem)
      cases supportedNode : store.getSupportedNode fork message with
      | error error =>
        simp only [supportedNode, Prod.mk.injEq] at group
        obtain ⟨rfl, rfl, rfl⟩ := group
        rw [scoreFromTally_of_ok store seenPass]
        rfl
      | ok supported =>
        simp only [supportedNode] at group
        cases check : store.isAncestor fork supported node with
        | error error =>
          -- A node seen before passes its check, so the failing node is new.
          have fresh : supported ∉ seen := fun mem => by
            obtain ⟨_, passes⟩ := pass supported mem
            rw [passes] at check
            cases check
          have absent : sums.contains supported = false := by
            cases contained : sums.contains supported
            · rfl
            · exact absurd ((keys supported).mp contained) fresh
          simp only [absent, Bool.false_eq_true, ↓reduceIte] at group
          obtain ⟨more, prefixEq⟩ := groupVotes_prefix store rest (supported :: seen)
            (sums.insert supported (sums.getD supported 0 + balance.toNat))
          rw [group] at prefixEq
          simp only at prefixEq
          rw [prefixEq, List.reverse_cons, List.append_assoc, List.singleton_append,
            scoreFromTally_of_error store seenPass check]
          simp only [check, bind, Except.bind]
        | ok descends =>
          have counted :
              store.weightOf fork supported node = if descends then 1 else 0 := by
            cases descends <;> simp [weightOf, check]
          have next := ih (if sums.contains supported then seen else supported :: seen)
            (sums.insert supported (sums.getD supported 0 + balance.toNat))
            (if descends then start + balance.toNat else start) ?pass ?weighted ?keys ?distinct
            group
          · cases descends <;> simpa only [check, Except.bind, bind, ↓reduceIte,
              Bool.false_eq_true, pure, Except.pure] using next
          case pass =>
            intro other mem
            by_cases contained : sums.contains supported
            · simp only [contained, ↓reduceIte] at mem
              exact pass other mem
            · simp only [contained, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at mem
              rcases mem with rfl | mem
              · exact ⟨descends, check⟩
              · exact pass other mem
          case weighted =>
            by_cases contained : sums.contains supported
            · have mem := (keys supported).mp contained
              simp only [contained, ↓reduceIte]
              rw [sum_insert _ _ _ _ distinct, ← weighted, counted]
              cases descends <;> simp [mem]
            · have fresh : supported ∉ seen := fun mem => contained ((keys supported).mpr mem)
              have zero : sums.getD supported 0 = 0 :=
                Std.TreeMap.getD_eq_fallback_of_contains_eq_false (Bool.eq_false_iff.mpr contained)
              simp only [contained, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
              rw [sum_insert _ _ _ _ distinct, ← weighted, counted, Std.TreeMap.getD_insert_self,
                zero]
              cases descends <;> simp [fresh]
              omega
          case keys =>
            intro other
            rw [Std.TreeMap.contains_insert, Bool.or_eq_true, beq_iff_eq,
              Std.LawfulEqCmp.compare_eq_iff_eq, keys]
            by_cases contained : sums.contains supported
            · simp only [contained, ↓reduceIte]
              have mem := (keys supported).mp contained
              constructor
              · rintro (rfl | mem')
                · exact mem
                · exact mem'
              · exact Or.inr
            · simp only [contained, Bool.false_eq_true, ↓reduceIte, List.mem_cons, eq_comm]
          case distinct =>
            by_cases contained : sums.contains supported
            · simp only [contained, ↓reduceIte]
              exact distinct
            · simp only [contained, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
              exact ⟨fun mem => contained ((keys supported).mpr mem), distinct⟩

/-- The votes of a node from the tally are the count over the validators, one vote at a time. -/
theorem getAttestationScore_eq_fold (node : ForkChoiceNode) {stateFork : Fork}
    (state : BeaconState preset stateFork) :
    -- The score of `node` in `state` is the count below.
    store.getAttestationScore fork node state = (do
      -- The unslashed active validators of `state` are read in order, from a count of zero.
      let total ← (unslashedActiveBalances state).foldlM (init := 0)
          fun (total : Nat) (index, balance) =>
            -- The latest message of the validator is read.
            match store.latestMessages[index]? with
            -- A validator without a message adds nothing.
            | none => pure total
            -- A validator with a message is counted as below.
            | some message => do
              -- An equivocator adds nothing.
              if store.equivocatingIndices.contains index then return total
              -- The balance is added when the vote's node descends; the first error is returned.
              if ← store.isAncestor fork (← store.getSupportedNode fork message) node then
                return total + balance.toNat
              return total
      -- A total of at least `2^64` is an overflow.
      if 2 ^ 64 ≤ total then throw (.arith .overflow)
      return total.toUInt64 : Except ForkChoiceError Gwei) := by
  rw [getAttestationScore, tallyVotes]
  rcases group : store.groupVotes fork (unslashedActiveBalances state) [] ∅ with
    ⟨nodes, grouped, failure⟩
  exact (fold_eq_scoreFromTally store node _ [] ∅ 0 (by simp) (by simp) (by simp) List.nodup_nil
    group).symm

/-- Whether the latest vote of a validator counts for a node.

The validator has a message and does not equivocate.

The node of its vote is found, and the check that it descends from the node passes and holds. -/
def voteCountsFor (fork : Fork) (node : ForkChoiceNode) (index : ValidatorIndex) : Bool :=
  match store.latestMessages[index]? with
  | none => false
  | some message =>
    if store.equivocatingIndices.contains index then false
    else
      match store.getSupportedNode fork message >>= (store.isAncestor fork · node) with
      | .ok descends => descends
      | .error _ => false

/-- The vote of a validator with a message that does not equivocate counts as its check says. -/
theorem voteCountsFor_of_check {node : ForkChoiceNode} {index : ValidatorIndex}
    {message : ForkedLatestMessage} {descends : Bool}
    (latest : store.latestMessages[index]? = some message)
    (honest : store.equivocatingIndices.contains index = false)
    (checked :
      (store.getSupportedNode fork message >>= (store.isAncestor fork · node)) = .ok descends) :
    store.voteCountsFor fork node index = descends := by
  simp only [voteCountsFor, latest, honest, Bool.false_eq_true, ↓reduceIte, checked]

/-- A vote that counts for a node is the latest vote of a validator that does not equivocate.

The node of that vote is found, and it descends from the node. -/
theorem exists_of_voteCountsFor {node : ForkChoiceNode} {index : ValidatorIndex}
    (counts : store.voteCountsFor fork node index = true) :
    ∃ message supported, store.latestMessages[index]? = some message ∧
      store.equivocatingIndices.contains index = false ∧
      store.getSupportedNode fork message = .ok supported ∧
      store.isAncestor fork supported node = .ok true := by
  unfold voteCountsFor at counts
  cases latest : store.latestMessages[index]? with
  | none => simp [latest] at counts
  | some message =>
    rw [latest] at counts
    dsimp only at counts
    by_cases member : store.equivocatingIndices.contains index = true
    · simp only [member, ↓reduceIte] at counts
      exact absurd counts (by simp)
    · have honest : store.equivocatingIndices.contains index = false := by simpa using member
      rw [honest] at counts
      cases supported : store.getSupportedNode fork message with
      | error e => simp [supported, bind, Except.bind] at counts
      | ok supported' =>
        cases check : store.isAncestor fork supported' node with
        | error e => simp [supported, check, bind, Except.bind] at counts
        | ok descends =>
          simp only [supported, check, bind, Except.bind, Bool.false_eq_true, ↓reduceIte] at counts
          subst counts
          exact ⟨message, supported', rfl, honest, supported, check⟩

/-- A computed score of a node found the node of each vote that it reads.

Those are the votes of the validators active and not slashed in the given state.

The check that the node of each such vote descends from the node passes too.

A validator without a message, or an equivocator, has no such vote. -/
theorem getAttestationScore_checked {node : ForkChoiceNode} {stateFork : Fork}
    {state : BeaconState preset stateFork}
    {score : Gwei} (computed : store.getAttestationScore fork node state = .ok score) :
    ∀ entry ∈ unslashedActiveBalances state, ∀ message,
      store.latestMessages[entry.1]? = some message →
      store.equivocatingIndices.contains entry.1 = false →
      ∃ descends,
        (store.getSupportedNode fork message >>= (store.isAncestor fork · node)) =
          .ok descends := by
  rw [getAttestationScore_eq_fold, bind_ok_iff] at computed
  obtain ⟨total, fold, -⟩ := computed
  refine foldlM_forall_of_ok (P := fun (entry : ValidatorIndex × Gwei) =>
      ∀ message, store.latestMessages[entry.1]? = some message →
        store.equivocatingIndices.contains entry.1 = false →
        ∃ descends,
          (store.getSupportedNode fork message >>= (store.isAncestor fork · node)) = .ok descends)
    ?_ _ _ _ fold
  rintro acc ⟨index, balance⟩ result step message latest honest
  simp only [latest, honest, Bool.false_eq_true, ↓reduceIte] at step
  cases supported : store.getSupportedNode fork message with
  | error e => simp [supported, bind, Except.bind] at step
  | ok supported' =>
    cases check : store.isAncestor fork supported' node with
    | error e => simp [supported, check, bind, Except.bind] at step
    | ok descends => exact ⟨descends, by simp [check, bind, Except.bind]⟩

/-- When the check of each counted vote can be computed, the score of a node is a sum. -/
theorem getAttestationScore_eq_of_checked {node : ForkChoiceNode}
    {stateFork : Fork} {state : BeaconState preset stateFork}
    -- Take each unslashed active validator with a latest message that does not equivocate.
    (checked : ∀ entry ∈ unslashedActiveBalances state, ∀ message,
      store.latestMessages[entry.1]? = some message →
      store.equivocatingIndices.contains entry.1 = false →
      ∃ descends,
        -- Finding the node of its vote and checking that it descends from `node` both succeed.
        (store.getSupportedNode fork message >>= (store.isAncestor fork · node)) = .ok descends) :
    -- The score of `node` in `state` is as below.
    store.getAttestationScore fork node state =
      -- The total is the sum of the balances of the unslashed active validators whose vote counts.
      let total := ((unslashedActiveBalances state).map fun entry =>
        if store.voteCountsFor fork node entry.1 then entry.2.toNat else 0).sum
      -- A total of at least `2^64` is an overflow, and a smaller total is the score.
      if 2 ^ 64 ≤ total then .error (.arith .overflow) else .ok total.toUInt64 := by
  -- Each step adds the balance exactly when the vote counts.
  rw [getAttestationScore_eq_fold, foldlM_eq_ok_foldl (L := unslashedActiveBalances state)
    (step := fun (total : Nat) (entry : ValidatorIndex × Gwei) =>
      total + if store.voteCountsFor fork node entry.1 then entry.2.toNat else 0) ?steps 0]
  case steps =>
    rintro acc ⟨index, balance⟩ mem
    cases latest : store.latestMessages[index]? with
    | none => simp [latest, voteCountsFor, pure, Except.pure]
    | some message =>
      by_cases equivocating : store.equivocatingIndices.contains index
      · have member : index ∈ store.equivocatingIndices := by simpa using equivocating
        simp [latest, voteCountsFor, member, pure, Except.pure]
      have honest := Bool.eq_false_iff.mpr equivocating
      obtain ⟨descends, found⟩ := checked _ mem message latest honest
      rw [voteCountsFor_of_check store latest honest found]
      have absent : index ∉ store.equivocatingIndices := by simpa using equivocating
      cases supported : store.getSupportedNode fork message with
      | error e => simp [supported, bind, Except.bind] at found
      | ok supported' =>
        simp only [supported, bind, Except.bind] at found
        cases descends <;>
          simp [latest, absent, supported, found, bind, Except.bind, pure, Except.pure]
  have sum : ∀ (entries : List (ValidatorIndex × Gwei)) (start : Nat),
      entries.foldl (fun total entry =>
          total + if store.voteCountsFor fork node entry.1 then entry.2.toNat else 0) start =
        start + (entries.map fun entry =>
          if store.voteCountsFor fork node entry.1 then entry.2.toNat else 0).sum := by
    intro entries
    induction entries with
    | nil => simp
    | cons entry rest ih =>
      intro start
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      omega
  rw [sum, Nat.zero_add]
  simp only [bind, Except.bind, pure, Except.pure]
  split <;> rfl

/-- A computed score of a node is the sum of the balances of the validators whose vote counts.

The validators are those active and not slashed in the given state. -/
theorem getAttestationScore_toNat_eq_sum {node : ForkChoiceNode}
    {stateFork : Fork} {state : BeaconState preset stateFork} {score : Gwei}
    (computed : store.getAttestationScore fork node state = .ok score) :
    score.toNat = ((unslashedActiveBalances state).map fun entry =>
      if store.voteCountsFor fork node entry.1 then entry.2.toNat else 0).sum := by
  rw [store.getAttestationScore_eq_of_checked (store.getAttestationScore_checked computed)]
    at computed
  dsimp only at computed
  split at computed
  · cases computed
  · rw [Except.ok.injEq] at computed
    subst computed
    exact UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)

end Store

end EthLib.Consensus
