module

public import EthLib.Consensus.ForkChoice.Handlers
import EthLib.Consensus.Proofs.ForkChoice.AttestationScores

/-!
# Proofs: the order of the grouped votes, and the terminal block of proof of work

A vote counts when its validator has a latest message and does not equivocate.

The grouping stops at the first counted vote whose node cannot be found.

The votes before it add their balances to the sums of their nodes.

A node joins the list at its first counted vote, unless it already has a sum.

A terminal block of proof of work reaches the terminal total difficulty, and its parent does not.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

namespace Store

variable {store : Store preset}

/-- The grouping of votes, from the outcome of each vote, its failure and its supported node. -/
private theorem groupVotes_eq_of_step
    -- The outcome of each vote: nothing, an error, or the node that it supports.
    {outcome : ValidatorIndex × Gwei → Option (Except ForkChoiceError ForkChoiceNode)}
    -- The failure of each vote, if any.
    {failure : ValidatorIndex × Gwei → Option ForkChoiceError}
    -- The supported node of each vote, if any.
    {supported : ValidatorIndex × Gwei → Option ForkChoiceNode}
    -- The failure of a vote is the error of its outcome, if it has one.
    (failureEq : ∀ vote, failure vote = (outcome vote).bind fun result => match result with
      | .ok _ => none
      | .error error => some error)
    -- The supported node of a vote is the node of its outcome, if it has one.
    (supportedEq : ∀ vote, supported vote = (outcome vote).bind Except.toOption)
    -- A step skips a vote without outcome, stops at an error, or adds the balance to the node.
    (step : ∀ vote rest nodes sums, store.groupVotes fork (vote :: rest) nodes sums =
      match outcome vote with
      | none => store.groupVotes fork rest nodes sums
      | some (.error error) => (nodes.reverse, sums, some error)
      | some (.ok node) => store.groupVotes fork rest
          (if sums.contains node then nodes else node :: nodes)
          (sums.insert node (sums.getD node 0 + vote.2.toNat)))
    -- The votes, the nodes listed so far, and the sums so far.
    {votes : List (ValidatorIndex × Gwei)} {nodes : List ForkChoiceNode}
    {sums : Std.TreeMap ForkChoiceNode Nat ForkChoiceNode.compare} :
    -- The grouping lists the given nodes first, in reverse.
    (store.groupVotes fork votes nodes sums).1 = nodes.reverse ++
        -- Each node of a vote before the failure joins at its first vote, unless `sums` holds it.
        (((votes.takeWhile fun vote => (failure vote).isNone).filterMap supported).filter
          fun node => !sums.contains node).eraseDups ∧
      -- A node has a sum when the given sums hold it or a vote before the failure supports it.
      (∀ node, (store.groupVotes fork votes nodes sums).2.1.contains node =
        (sums.contains node ||
          ((votes.takeWhile fun vote => (failure vote).isNone).filterMap supported).contains
            node)) ∧
      -- The sum of each node grows by the balances of the votes before the failure that support it.
      (∀ node, (store.groupVotes fork votes nodes sums).2.1.getD node 0 = sums.getD node 0 +
        (((votes.takeWhile fun vote => (failure vote).isNone).filter
          fun vote => decide (supported vote = some node)).map fun vote => vote.2.toNat).sum) ∧
      -- The failure of the grouping is that of the first failing vote, if any.
      (store.groupVotes fork votes nodes sums).2.2 = votes.findSome? failure := by
  induction votes generalizing nodes sums with
  | nil => simp [groupVotes]
  | cons vote rest ih =>
    rw [step]
    cases outcomeEq : outcome vote with
    | none =>
      have skipped : failure vote = none := by simp [failureEq, outcomeEq]
      have unsupported : supported vote = none := by simp [supportedEq, outcomeEq]
      dsimp only
      simpa [skipped, unsupported] using @ih nodes sums
    | some result =>
      cases result with
      | error error =>
        have failed : failure vote = some error := by simp [failureEq, outcomeEq]
        dsimp only
        simp [failed]
      | ok node =>
        have counted : failure vote = none := by simp [failureEq, outcomeEq]
        have found : supported vote = some node := by
          simp [supportedEq, outcomeEq, Except.toOption]
        dsimp only
        obtain ⟨first, second, third, fourth⟩ := @ih (if sums.contains node then nodes
          else node :: nodes) (sums.insert node (sums.getD node 0 + vote.2.toNat))
        have contains : ∀ other, (sums.insert node (sums.getD node 0 + vote.2.toNat)).contains
            other = (other == node || sums.contains other) := by
          intro other
          rw [Std.TreeMap.contains_insert]
          by_cases same : other = node
          · subst same
            simp
          · have differs : ForkChoiceNode.compare node other ≠ .eq :=
              fun equal => same (Std.LawfulEqCmp.eq_of_compare equal).symm
            rw [beq_eq_false_iff_ne.mpr differs, beq_eq_false_iff_ne.mpr same]
        simp only [List.takeWhile_cons, counted, Option.isNone_none, ↓reduceIte,
          List.filterMap_cons, found, List.findSome?_cons]
        refine ⟨?_, fun other => ?_, fun other => ?_, fourth⟩
        · rw [first]
          by_cases present : sums.contains node
          · simp only [present, ↓reduceIte, List.filter_cons, Bool.not_true,
              Bool.false_eq_true]
            congr 2
            refine List.filter_congr fun other _ => ?_
            rw [contains]
            by_cases same : other = node
            · subst same
              simp [present]
            · simp [same]
          · simp only [present, Bool.false_eq_true, ↓reduceIte, List.reverse_cons,
              List.filter_cons, Bool.not_false, List.eraseDups_cons, List.append_assoc,
              List.singleton_append, List.filter_filter]
            congr 3
            refine List.filter_congr fun other _ => ?_
            rw [contains]
            simp
        · rw [second, contains]
          simp only [List.contains_cons]
          cases other == node <;> cases sums.contains other <;> simp
        · rw [third, Std.TreeMap.getD_insert]
          by_cases same : node = other
          · subst same
            simp [found]
            omega
          · simp [Std.LawfulEqCmp.compare_eq_iff_eq, same, found]

/-- The grouping of votes, in full. -/
theorem groupVotes_eq
    -- The votes, the nodes listed so far, and the sums so far.
    {votes : List (ValidatorIndex × Gwei)} {nodes : List ForkChoiceNode}
    {sums : Std.TreeMap ForkChoiceNode Nat ForkChoiceNode.compare} :
    -- A vote whose validator has a latest message looks up the node of that message.
    let outcome := fun vote : ValidatorIndex × Gwei =>
      store.latestMessages[vote.1]?.bind fun message =>
        -- A vote counts only when its validator does not equivocate.
        if store.equivocatingIndices.contains vote.1 then none
        else some (store.getSupportedNode fork message)
    -- The failure of a counted vote is the error of its lookup, when its node cannot be found.
    let failure := fun vote : ValidatorIndex × Gwei =>
      (outcome vote).bind fun result => match result with
        | .ok _ => none
        | .error error => some error
    -- The votes before the first failure.
    let before := votes.takeWhile fun vote => (failure vote).isNone
    -- The supported node of a counted vote is the node that its lookup finds.
    let supported := fun vote : ValidatorIndex × Gwei => (outcome vote).bind Except.toOption
    -- The grouping lists the given nodes first, in reverse.
    (store.groupVotes fork votes nodes sums).1 =
        nodes.reverse ++
          -- Each node of a vote before the failure joins at its first vote, unless `sums` holds it.
          ((before.filterMap supported).filter fun node => !sums.contains node).eraseDups ∧
      -- A node has a sum when the given sums hold it or a vote before the failure supports it.
      (∀ node, (store.groupVotes fork votes nodes sums).2.1.contains node =
        (sums.contains node || (before.filterMap supported).contains node)) ∧
      -- The sum of each node grows by the balances of the votes before the failure that support it.
      (∀ node, (store.groupVotes fork votes nodes sums).2.1.getD node 0 = sums.getD node 0 +
        ((before.filter fun vote => decide (supported vote = some node)).map
          fun vote => vote.2.toNat).sum) ∧
      -- The failure of the grouping is the error of the first failing vote, if any.
      (store.groupVotes fork votes nodes sums).2.2 = votes.findSome? failure := by
  intro outcome failure before supported
  refine groupVotes_eq_of_step (outcome := outcome) (fun _ => rfl) (fun _ => rfl) ?_
  rintro ⟨index, balance⟩ rest nodes sums
  rw [groupVotes]
  cases latest : store.latestMessages[index]? with
  | none => simp only [outcome, latest, Option.bind_none]
  | some message =>
    cases equivocates : store.equivocatingIndices.contains index with
    | true => simp only [outcome, latest, equivocates, Option.bind_some, ↓reduceIte]
    | false =>
      cases node : store.getSupportedNode fork message <;>
        simp only [outcome, latest, equivocates, node, Option.bind_some, Bool.false_eq_true,
          ↓reduceIte]

/-- The tally of the votes of a state, in full. -/
theorem tallyVotes_eq {stateFork : Fork} (state : BeaconState preset stateFork) :
    -- A vote whose validator has a latest message looks up the node of that message.
    let outcome := fun vote : ValidatorIndex × Gwei =>
      store.latestMessages[vote.1]?.bind fun message =>
        -- A vote counts only when its validator does not equivocate.
        if store.equivocatingIndices.contains vote.1 then none
        else some (store.getSupportedNode fork message)
    -- The failure of a counted vote is the error of its lookup, when its node cannot be found.
    let failure := fun vote : ValidatorIndex × Gwei =>
      (outcome vote).bind fun result => match result with
        | .ok _ => none
        | .error error => some error
    -- The votes of the unslashed active balances of the state, before the first failure.
    let before := (unslashedActiveBalances state).takeWhile fun vote => (failure vote).isNone
    -- The supported node of a counted vote is the node that its lookup finds.
    let supported := fun vote : ValidatorIndex × Gwei => (outcome vote).bind Except.toOption
    -- The tally of the state is the record below.
    store.tallyVotes fork state =
      -- The groups are the nodes of the votes before the failure, each at its first vote.
      { groups := (before.filterMap supported).eraseDups.map fun node =>
          -- Each group sums the balances of the votes before the failure that support its node.
          (node, ((before.filter fun vote => decide (supported vote = some node)).map
            fun vote => vote.2.toNat).sum)
        -- The failure is the error of the first counted vote whose node cannot be found.
        failure := (unslashedActiveBalances state).findSome? failure } := by
  intro outcome failure before supported
  obtain ⟨first, -, third, fourth⟩ := groupVotes_eq (store := store) (fork := fork)
    (votes := unslashedActiveBalances state) (nodes := []) (sums := ∅)
  simp only [tallyVotes]
  generalize store.groupVotes fork (unslashedActiveBalances state) [] ∅ = grouped
    at first third fourth
  obtain ⟨nodes, sums, failed⟩ := grouped
  have keep : ∀ list : List ForkChoiceNode, list.filter (fun _ => true) = list :=
    fun _ => List.filter_eq_self.mpr fun _ _ => rfl
  simp only [Std.TreeMap.contains_emptyc, Bool.not_false, List.reverse_nil, List.nil_append,
    keep] at first
  simp only [Std.TreeMap.getD_emptyc, Nat.zero_add] at third
  dsimp only at fourth
  rw [first, fourth]
  simp only [third]
  rfl

end Store

/-- A block of proof of work is terminal exactly when:

- its total difficulty is at least the terminal total difficulty;
- and the total difficulty of its parent is below it. -/
theorem isValidTerminalPowBlock_iff {config : Config} {block parent : PowBlock} :
    isValidTerminalPowBlock config block parent = true ↔
      config.TERMINAL_TOTAL_DIFFICULTY ≤ block.totalDifficulty ∧
        parent.totalDifficulty < config.TERMINAL_TOTAL_DIFFICULTY := by
  simp [isValidTerminalPowBlock]

end EthLib.Consensus
