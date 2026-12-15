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
    {outcome : ValidatorIndex × Gwei → Option (Except ForkChoiceError ForkChoiceNode)}
    {failure : ValidatorIndex × Gwei → Option ForkChoiceError}
    {supported : ValidatorIndex × Gwei → Option ForkChoiceNode}
    (failureEq : ∀ vote, failure vote = (outcome vote).bind fun result => match result with
      | .ok _ => none
      | .error error => some error)
    (supportedEq : ∀ vote, supported vote = (outcome vote).bind Except.toOption)
    (step : ∀ vote rest nodes sums, store.groupVotes fork (vote :: rest) nodes sums =
      match outcome vote with
      | none => store.groupVotes fork rest nodes sums
      | some (.error error) => (nodes.reverse, sums, some error)
      | some (.ok node) => store.groupVotes fork rest
          (if sums.contains node then nodes else node :: nodes)
          (sums.insert node (sums.getD node 0 + vote.2.toNat)))
    {votes : List (ValidatorIndex × Gwei)} {nodes : List ForkChoiceNode}
    {sums : Std.TreeMap ForkChoiceNode Nat ForkChoiceNode.compare} :
    (store.groupVotes fork votes nodes sums).1 = nodes.reverse ++
        (((votes.takeWhile fun vote => (failure vote).isNone).filterMap supported).filter
          fun node => !sums.contains node).eraseDups ∧
      (∀ node, (store.groupVotes fork votes nodes sums).2.1.contains node =
        (sums.contains node ||
          ((votes.takeWhile fun vote => (failure vote).isNone).filterMap supported).contains
            node)) ∧
      (∀ node, (store.groupVotes fork votes nodes sums).2.1.getD node 0 = sums.getD node 0 +
        (((votes.takeWhile fun vote => (failure vote).isNone).filter
          fun vote => decide (supported vote = some node)).map fun vote => vote.2.toNat).sum) ∧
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

/-- The grouping of votes, in full.

A vote is counted when its validator has a latest message and does not equivocate.

The grouping reads the votes up to the first counted vote whose node cannot be found.

The given nodes come first, in reverse.

Each node of a counted vote before the first failure follows, at its first such vote.

A node that the given sums already hold does not join, even at its first vote.

The sum of each node grows by the balances of its counted votes before the failure.

The failure is the error of the failing vote. -/
theorem groupVotes_eq {votes : List (ValidatorIndex × Gwei)} {nodes : List ForkChoiceNode}
    {sums : Std.TreeMap ForkChoiceNode Nat ForkChoiceNode.compare} :
    let outcome := fun vote : ValidatorIndex × Gwei =>
      store.latestMessages[vote.1]?.bind fun message =>
        if store.equivocatingIndices.contains vote.1 then none
        else some (store.getSupportedNode fork message)
    let failure := fun vote : ValidatorIndex × Gwei =>
      (outcome vote).bind fun result => match result with
        | .ok _ => none
        | .error error => some error
    let before := votes.takeWhile fun vote => (failure vote).isNone
    let supported := fun vote : ValidatorIndex × Gwei => (outcome vote).bind Except.toOption
    (store.groupVotes fork votes nodes sums).1 =
        nodes.reverse ++
          ((before.filterMap supported).filter fun node => !sums.contains node).eraseDups ∧
      (∀ node, (store.groupVotes fork votes nodes sums).2.1.contains node =
        (sums.contains node || (before.filterMap supported).contains node)) ∧
      (∀ node, (store.groupVotes fork votes nodes sums).2.1.getD node 0 = sums.getD node 0 +
        ((before.filter fun vote => decide (supported vote = some node)).map
          fun vote => vote.2.toNat).sum) ∧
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

/-- The tally of the votes of a state, in full.

Its groups are the nodes of the counted votes before the first failure, each at its first vote.

Each group sums the balances of those votes for its node.

Its failure is the error of the first counted vote whose node cannot be found. -/
theorem tallyVotes_eq {stateFork : Fork} (state : BeaconState preset stateFork) :
    let outcome := fun vote : ValidatorIndex × Gwei =>
      store.latestMessages[vote.1]?.bind fun message =>
        if store.equivocatingIndices.contains vote.1 then none
        else some (store.getSupportedNode fork message)
    let failure := fun vote : ValidatorIndex × Gwei =>
      (outcome vote).bind fun result => match result with
        | .ok _ => none
        | .error error => some error
    let before := (unslashedActiveBalances state).takeWhile fun vote => (failure vote).isNone
    let supported := fun vote : ValidatorIndex × Gwei => (outcome vote).bind Except.toOption
    store.tallyVotes fork state =
      { groups := (before.filterMap supported).eraseDups.map fun node =>
          (node, ((before.filter fun vote => decide (supported vote = some node)).map
            fun vote => vote.2.toNat).sum)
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
