module

public import EthLib.Consensus.ForkChoice.Handlers
import EthLib.Consensus.Proofs.ForkChoice.AttestationScores

/-!
# Proofs: the grouped votes and the slots left before a tick

The fork choice groups the latest votes by the node that each one supports.

A validator without a vote counts for nothing, and so does an equivocator.

Each other vote adds its balance to the sum of its node, until a node cannot be found.

The clock of the store is some slots before a later slot, or none past it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

namespace Store

variable {store : Store preset}

/-- With no counted vote whose node cannot be found, the grouping has no failure.

Each sum is then the given sum plus the balances of the counted votes for its node.

A vote counts when its validator has a latest message and does not equivocate. -/
theorem groupVotes_of_forall {votes : List (ValidatorIndex × Gwei)} {nodes : List ForkChoiceNode}
    {sums : Std.TreeMap ForkChoiceNode Nat ForkChoiceNode.compare}
    (found : ∀ vote ∈ votes, ∀ message, store.latestMessages[vote.1]? = some message →
      store.equivocatingIndices.contains vote.1 = false →
        ∃ node, store.getSupportedNode fork message = .ok node) :
    (store.groupVotes fork votes nodes sums).2.2 = none ∧
      ∀ node, (store.groupVotes fork votes nodes sums).2.1.getD node 0 = sums.getD node 0 +
        ((votes.filter fun vote => store.latestMessages[vote.1]?.any fun message =>
            !store.equivocatingIndices.contains vote.1 &&
              decide ((store.getSupportedNode fork message).toOption = some node)).map
          fun vote => vote.2.toNat).sum := by
  induction votes generalizing nodes sums with
  | nil => simp [groupVotes]
  | cons vote rest ih =>
    obtain ⟨index, balance⟩ := vote
    have next := fun nodes sums =>
      @ih nodes sums fun vote mem => found vote (List.mem_cons_of_mem _ mem)
    rw [groupVotes]
    cases latest : store.latestMessages[index]? with
    | none => simpa [List.filter_cons, latest] using next nodes sums
    | some message =>
      cases equivocates : store.equivocatingIndices.contains index
      · obtain ⟨supported, ok⟩ := found _ List.mem_cons_self message latest equivocates
        obtain ⟨none', sums'⟩ := next (if sums.contains supported then nodes
          else supported :: nodes) (sums.insert supported (sums.getD supported 0 + balance.toNat))
        simp only [Bool.false_eq_true, ↓reduceIte, ok]
        refine ⟨none', fun node => ?_⟩
        rw [sums', Std.TreeMap.getD_insert]
        simp only [List.filter_cons, latest, equivocates, ok, Option.any_some]
        by_cases same : supported = node
        · subst same
          simp [Except.toOption]
          omega
        · simp [Except.toOption, same]
      · simp only [List.filter_cons, latest, equivocates, Option.any_some]
        simpa using next nodes sums

/-- With no counted vote whose node cannot be found, the grouped nodes are the given and new ones.

The given nodes must be those with a sum.

A new node is one that a counted vote supports. -/
theorem mem_groupVotes_of_forall {votes : List (ValidatorIndex × Gwei)}
    {nodes : List ForkChoiceNode} {sums : Std.TreeMap ForkChoiceNode Nat ForkChoiceNode.compare}
    (keys : ∀ node, sums.contains node = true ↔ node ∈ nodes)
    (found : ∀ vote ∈ votes, ∀ message, store.latestMessages[vote.1]? = some message →
      store.equivocatingIndices.contains vote.1 = false →
        ∃ node, store.getSupportedNode fork message = .ok node) (node : ForkChoiceNode) :
    node ∈ (store.groupVotes fork votes nodes sums).1 ↔ node ∈ nodes ∨
      ∃ vote ∈ votes, ∃ message, store.latestMessages[vote.1]? = some message ∧
        store.equivocatingIndices.contains vote.1 = false ∧
        store.getSupportedNode fork message = .ok node := by
  induction votes generalizing nodes sums with
  | nil => simp [groupVotes]
  | cons vote rest ih =>
    obtain ⟨index, balance⟩ := vote
    have next := fun nodes sums keys =>
      @ih nodes sums keys fun vote mem => found vote (List.mem_cons_of_mem _ mem)
    rw [groupVotes]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    cases latest : store.latestMessages[index]? with
    | none => simpa using next nodes sums keys
    | some message =>
      cases equivocates : store.equivocatingIndices.contains index
      · obtain ⟨supported, ok⟩ := found _ List.mem_cons_self message latest equivocates
        simp only [Bool.false_eq_true, ↓reduceIte, ok, Option.some.injEq, exists_eq_left',
          Except.ok.injEq, true_and]
        rw [next _ _ ?keys]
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
        by_cases contained : sums.contains supported
        · have mem := (keys supported).mp contained
          simp only [contained, ↓reduceIte]
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · rintro (h | rfl | h)
            · exact Or.inl h
            · exact Or.inl mem
            · exact Or.inr h
        · simp only [contained, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
          constructor
          · rintro ((rfl | h) | h)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · rintro (h | rfl | h)
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr h
      · simpa [equivocates] using next nodes sums keys

/-- The first counted vote whose node cannot be found stops the grouping with its error.

The nodes and the sums are then those of the votes before it. -/
theorem groupVotes_append_error {before after : List (ValidatorIndex × Gwei)}
    {index : ValidatorIndex} {balance : Gwei} {message : ForkedLatestMessage}
    {error : ForkChoiceError} {nodes : List ForkChoiceNode}
    {sums : Std.TreeMap ForkChoiceNode Nat ForkChoiceNode.compare}
    (found : ∀ vote ∈ before, ∀ message, store.latestMessages[vote.1]? = some message →
      store.equivocatingIndices.contains vote.1 = false →
        ∃ node, store.getSupportedNode fork message = .ok node)
    (latest : store.latestMessages[index]? = some message)
    (honest : store.equivocatingIndices.contains index = false)
    (fails : store.getSupportedNode fork message = .error error) :
    store.groupVotes fork (before ++ (index, balance) :: after) nodes sums =
      ((store.groupVotes fork before nodes sums).1, (store.groupVotes fork before nodes sums).2.1,
        some error) := by
  induction before generalizing nodes sums with
  | nil => simp only [List.nil_append, groupVotes, latest, honest, fails, Bool.false_eq_true,
      ↓reduceIte]
  | cons vote rest ih =>
    obtain ⟨other, weight⟩ := vote
    have next := fun nodes sums =>
      @ih nodes sums fun vote mem => found vote (List.mem_cons_of_mem _ mem)
    rw [List.cons_append, groupVotes, groupVotes]
    cases seen : store.latestMessages[other]? with
    | none => exact next nodes sums
    | some voted =>
      cases equivocates : store.equivocatingIndices.contains other
      · obtain ⟨supported, ok⟩ := found _ List.mem_cons_self voted seen equivocates
        simp only [Bool.false_eq_true, ↓reduceIte, ok]
        exact next _ _
      · exact next nodes sums

end Store

namespace Store

variable {config : Config} {store : Store preset}

/-- With a current slot, the count is the slot less the current slot, or zero past it. -/
theorem slotsBefore_of_ok {slot current : Slot}
    (clock : store.getCurrentSlot config = .ok current) :
    store.slotsBefore config slot = slot.toNat - current.toNat := by
  simp [slotsBefore, clock]

/-- With no current slot, the store counts no slot before any slot. -/
theorem slotsBefore_of_error {slot : Slot} {error : ForkChoiceError}
    (clock : store.getCurrentSlot config = .error error) :
    store.slotsBefore config slot = 0 := by
  simp [slotsBefore, clock]

end Store

end EthLib.Consensus
