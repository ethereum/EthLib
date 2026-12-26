module

public import EthLib.Cryptography.Proofs.Indifferentiability
public import EthLib.Cryptography.Proofs.Sponge.Graph

/-!
# Proofs: the simulator of the sponge

It answers the permutation and its inverse with coins and a random oracle.

It simplifies Algorithm 3 of [Bertoni, Daemen, Peeters, Van Assche, Eurocrypt 2008][sponge], §4.3.

It draws each fresh answer from all states, and it never checks for saturation.

So its distance to the sponge is a collision bound, not the term of their Lemma 5.

[sponge]: https://keccak.team/files/SpongeIndifferentiability.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

open OracleComp OracleSpec LazyPermutation Indifferentiability

variable {Dg E C Msg : Type}

/-- The state of the simulator.

A rooted state here is one recorded with a sponge path from the initial state. -/
structure SimState (Dg E C : Type) where
  /-- The pairs `(x, π x)` answered so far, forward or inverse, the most recent first. -/
  edges : PermCache (SpongeState Dg E C)
  /-- The rooted states with the blocks of their paths, the most recent first. -/
  chains : List (SpongeState Dg E C × List (Dg × E))

/-- The first state of the simulator: no pair yet, and the state `iv` with the empty path. -/
def SimState.init (iv : SpongeState Dg E C) : SimState Dg E C :=
  { edges := [], chains := [(iv, [])] }

/-- The state after a new pair `(x, y)`. -/
abbrev SimState.record (σ : SimState Dg E C) (x y : SpongeState Dg E C) : SimState Dg E C :=
  { edges := (x, y) :: σ.edges, chains := σ.chains }

/-- The state after a new pair `(x, y)` whose answer is rooted with the path `β`. -/
abbrev SimState.recordRooted (σ : SimState Dg E C) (x y : SpongeState Dg E C)
    (β : List (Dg × E)) : SimState Dg E C :=
  { edges := (x, y) :: σ.edges, chains := (y, β) :: σ.chains }

/-- The first rooted state whose capacity is that of `x`, with its path. -/
def chainOf [DecidableEq C] (chains : List (SpongeState Dg E C × List (Dg × E)))
    (x : SpongeState Dg E C) : Option (SpongeState Dg E C × List (Dg × E)) :=
  chains.find? fun p => decide (p.1.2 = x.2)

/-- The rooted state that the search finds is a rooted state. -/
theorem mem_of_chainOf_eq_some [DecidableEq C] {VC : List (SpongeState Dg E C × List (Dg × E))}
    {x s : SpongeState Dg E C} {β : List (Dg × E)} (h : chainOf VC x = some (s, β)) :
    (s, β) ∈ VC :=
  List.mem_of_find?_eq_some h

/-- The rooted state that the search finds has the capacity of the query. -/
theorem cap_eq_of_chainOf_eq_some [DecidableEq C]
    {VC : List (SpongeState Dg E C × List (Dg × E))} {x s : SpongeState Dg E C}
    {β : List (Dg × E)} (h : chainOf VC x = some (s, β)) : s.2 = x.2 := by
  simpa using List.find?_some h

/-- When the search finds no rooted state, none has the capacity of the query. -/
theorem cap_ne_of_chainOf_eq_none [DecidableEq C]
    {VC : List (SpongeState Dg E C × List (Dg × E))} {x : SpongeState Dg E C}
    (h : chainOf VC x = none) : ∀ p ∈ VC, p.1.2 ≠ x.2 := by
  intro p hp hpx
  have := List.find?_eq_none.mp h p hp
  simp [hpx] at this

variable [SampleableType Dg] [SampleableType E] [SampleableType C]

/-- The answer at a new rooted state whose path is `β`, for any random oracles `hs` beside coins.

When `β` pads a message `m`, the digest part is `hash m`, and the rest of the state is uniform.

Otherwise it is `other`. -/
noncomputable def rootedAnswerWith {ι : Type} {hs : OracleSpec ι} (P : Padding Msg (Dg × E))
    (hash : Msg → OracleComp (unifSpec + hs) Dg)
    (other : OracleComp (unifSpec + hs) (SpongeState Dg E C)) (β : List (Dg × E)) :
    OracleComp (unifSpec + hs) (SpongeState Dg E C) :=
  match P.unpad β with
  | some m => do
    let d ← hash m
    let ec ← (liftM ($ᵗ (E × C)) : OracleComp (unifSpec + hs) (E × C))
    pure ((d, ec.1), ec.2)
  | none => other

/-- The answer to a fresh query from a rooted state, where `β` is the path of the answer.

When `β` pads a message `m`, the digest part is the random oracle at `m`.

The rest of the state is uniform, and so is the whole state when `β` pads no message. -/
noncomputable def rootedAnswer (P : Padding Msg (Dg × E)) (β : List (Dg × E)) :
    OracleComp (RomSpec Msg Dg) (SpongeState Dg E C) :=
  rootedAnswerWith P (fun m => ((RomSpec Msg Dg).query (.inr m) : OracleComp (RomSpec Msg Dg) Dg))
    (liftM ($ᵗ (SpongeState Dg E C))) β

omit [SampleableType Dg] in
/-- A rooted answer asks the random oracles at most once, when the hash and the other answer do. -/
theorem isQueryBoundP_rootedAnswerWith {ι : Type} {hs : OracleSpec ι} (P : Padding Msg (Dg × E))
    {hash : Msg → OracleComp (unifSpec + hs) Dg}
    {other : OracleComp (unifSpec + hs) (SpongeState Dg E C)}
    (hhash : ∀ m, IsQueryBoundP (hash m) (·.isRight = true) 1)
    (hother : IsQueryBoundP other (·.isRight = true) 1) (β : List (Dg × E)) :
    IsQueryBoundP (rootedAnswerWith P hash other β) (·.isRight = true) 1 := by
  unfold rootedAnswerWith
  split
  · exact isQueryBoundP_bind (hhash _) fun _ _ =>
      isQueryBoundP_bind (isQueryBoundP_liftM_isRight _) fun _ _ => isQueryBoundP_pure _ _ 0
  · exact hother

/-- A rooted answer asks the random oracle at most once. -/
theorem isQueryBoundP_rootedAnswer (P : Padding Msg (Dg × E)) (β : List (Dg × E)) :
    IsQueryBoundP (rootedAnswer (C := C) P β) (·.isRight = true) 1 :=
  isQueryBoundP_rootedAnswerWith P (fun _ => (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
    ((isQueryBoundP_liftM_isRight _).mono (Nat.zero_le 1)) β

omit [SampleableType Dg] in
/-- A rooted answer at a path that pads a message, under the random oracles. -/
theorem rootedAnswerWith_run_some
    -- The random oracles `hs` beside coins, indexed by `ι`.
    {ι : Type} [DecidableEq ι] {hs : OracleSpec ι}
    -- Each range of `hs` can be sampled uniformly, and `P` is the padding.
    [∀ t, SampleableType (hs.Range t)] (P : Padding Msg (Dg × E))
    -- The digest of each message.
    (hash : Msg → OracleComp (unifSpec + hs) Dg)
    -- The answer at a path that pads no message, the path `β`, and the message `m`.
    (other : OracleComp (unifSpec + hs) (SpongeState Dg E C)) {β : List (Dg × E)} {m : Msg}
    -- The path `β` pads the message `m`.
    (hm : P.unpad β = some m)
    -- The cache of the random oracles.
    (c : hs.QueryCache) :
    -- The rooted answer at `β`, run on the cache `c`, is this.
    (simulateQ hs.romImpl (rootedAnswerWith P hash other β)).run c =
      -- It first runs the digest of `m` on `c`.
      ((simulateQ hs.romImpl (hash m)).run c >>= fun w =>
        -- It draws the rest of the state uniformly, and keeps the cache that the digest left.
        ($ᵗ (E × C)) >>= fun ec => pure (((w.1, ec.1), ec.2), w.2)) := by
  simp [rootedAnswerWith, hm, simulateQ_romImpl_liftM_run]

omit [SampleableType Dg] in
/-- A rooted answer at a path that pads no message is the other answer. -/
theorem rootedAnswerWith_of_none {ι : Type} {hs : OracleSpec ι} (P : Padding Msg (Dg × E))
    (hash : Msg → OracleComp (unifSpec + hs) Dg)
    (other : OracleComp (unifSpec + hs) (SpongeState Dg E C)) {β : List (Dg × E)}
    (hm : P.unpad β = none) : rootedAnswerWith P hash other β = other := by
  simp [rootedAnswerWith, hm]

variable [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C]

/-- **The simulator's lists as a sponge graph.**

A node is a rooted state with its path, and the newest node of a capacity is the first one listed.

A rooted answer extends the path of its parent by the block from the parent's state to the input.
-/
def SimState.graph :
    SpongeGraph (SimState Dg E C) (SpongeState Dg E C × List (Dg × E)) Dg E C where
  init := SimState.init
  hasIn σ x := (σ.edges.lookup x).isSome
  hasOut σ y := ((σ.edges.map Prod.swap).lookup y).isSome
  newestAt σ c := σ.chains.find? fun p => decide (p.1.2 = c)
  addPair σ x y := σ.record x y
  addRooted σ x y v := σ.recordRooted x y (v.2 ++ [blockTo v.1 x])
  observe σ _ _ := σ

/-- The state after the answer `y` to a forward query at `x`, as the simulator records it.

A new pair at the capacity of a rooted state is rooted with the path one block longer. -/
def SimState.recordFwd (σ : SimState Dg E C) (x y : SpongeState Dg E C) : SimState Dg E C :=
  SimState.graph.step σ (.inl x, y)

omit [SampleableType Dg] [SampleableType E] [SampleableType C] in
/-- The state after a forward query, case by case. -/
theorem SimState.recordFwd_eq (σ : SimState Dg E C) (x y : SpongeState Dg E C) :
    -- The state after the answer `y` to a forward query at `x` is this.
    σ.recordFwd x y =
      match σ.edges.lookup x with
      -- If a pair starts at `x`, the state is unchanged.
      | some _ => σ
      -- Otherwise the pair `(x, y)` is recorded.
      | none =>
        match chainOf σ.chains x with
        -- It is rooted when the search finds a rooted state at the capacity of `x`.
        | some (s, β) => σ.recordRooted x y (β ++ [blockTo s x])
        -- Else it is recorded without a root.
        | none => σ.record x y := by
  simp only [SimState.recordFwd, SpongeGraph.step, SimState.graph, chainOf]
  by_cases h : (σ.edges.lookup x).isSome
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    simp only [hv, Option.isSome_some, ite_true]
  · simp only [Option.not_isSome_iff_eq_none] at h
    simp only [h, Option.isSome_none, Bool.false_eq_true, ite_false]
    split <;> rename_i hc <;> simp only [hc]

/-- The state after the answer `x` to an inverse query at `y`.

The pair is recorded only when no recorded pair ends at `y`. -/
def SimState.recordInv (σ : SimState Dg E C) (x y : SpongeState Dg E C) : SimState Dg E C :=
  SimState.graph.step σ (.inr y, x)

omit [SampleableType Dg] [SampleableType E] [SampleableType C] in
/-- The state after an inverse query: unchanged if a pair ends at `y`, else the pair recorded. -/
theorem SimState.recordInv_eq (σ : SimState Dg E C) (x y : SpongeState Dg E C) :
    σ.recordInv x y =
      match (σ.edges.map Prod.swap).lookup y with
      | some _ => σ
      | none => σ.record x y := by
  simp only [SimState.recordInv, SpongeGraph.step, SimState.graph]
  by_cases h : ((σ.edges.map Prod.swap).lookup y).isSome
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    simp only [hv, Option.isSome_some, ite_true]
  · simp only [Option.not_isSome_iff_eq_none] at h
    simp only [h, Option.isSome_none, Bool.false_eq_true, ite_false]

omit [SampleableType Dg] [SampleableType E] [SampleableType C] in
/-- At an inverse query with no recorded pair, the simulator records the new pair. -/
theorem SimState.recordInv_of_lookup_eq_none {σ : SimState Dg E C} {x y : SpongeState Dg E C}
    (h : (σ.edges.map Prod.swap).lookup y = none) : σ.recordInv x y = σ.record x y := by
  rw [SimState.recordInv_eq, h]

/-- The messages that `dec` reads from the rooted paths, each with the digest part of its state. -/
def SimState.pathsWith (dec : List (Dg × E) → Option Msg) (σ : SimState Dg E C) :
    List (Msg × Dg) :=
  σ.chains.filterMap fun p => (dec p.2).map fun m => (m, p.1.1.1)

/-- The messages whose paddings the simulator has rooted, each with the digest part of its state. -/
noncomputable def SimState.paths (P : Padding Msg (Dg × E)) (σ : SimState Dg E C) :
    List (Msg × Dg) :=
  σ.pathsWith P.unpad

omit [SampleableType Dg] [SampleableType E] [SampleableType C] in
/-- An input with no pair after a forward query at `x` had none before, and is not `x`. -/
theorem lookup_recordFwd_eq_none {σ : SimState Dg E C} {x y x' : SpongeState Dg E C}
    (h : (σ.recordFwd x y).edges.lookup x' = none) : σ.edges.lookup x' = none ∧ x' ≠ x := by
  rw [SimState.recordFwd_eq] at h
  split at h
  · next hx =>
    refine ⟨h, fun hx' => ?_⟩
    subst hx'
    simp [hx] at h
  · split at h <;>
    · by_cases hx' : x' = x
      · subst hx'
        simp [List.lookup] at h
      · simp only [List.lookup, beq_false_of_ne hx'] at h
        exact ⟨h, hx'⟩

omit [SampleableType Dg] [SampleableType E] [SampleableType C] in
/-- An input with no pair after an inverse query had none before. -/
theorem lookup_recordInv_eq_none {σ : SimState Dg E C} {x y x' : SpongeState Dg E C}
    (h : (σ.recordInv x y).edges.lookup x' = none) : σ.edges.lookup x' = none := by
  rw [SimState.recordInv_eq] at h
  split at h
  · exact h
  · by_cases hx' : x' = x
    · subst hx'
      simp [List.lookup] at h
    · simpa [List.lookup, beq_false_of_ne hx'] using h

/-- **The simulator of the sponge, for any random oracles beside coins.**

A query recorded in its direction gets the recorded answer again.

A fresh forward query at the capacity of a rooted state gets `rooted` at the longer path.

Every other fresh forward query gets `fresh`, and every fresh inverse query a uniform state. -/
noncomputable def simulatorWith {ι : Type} {hs : OracleSpec ι}
    (rooted : List (Dg × E) → SpongeState Dg E C → OracleComp (unifSpec + hs) (SpongeState Dg E C))
    (fresh : SpongeState Dg E C → OracleComp (unifSpec + hs) (SpongeState Dg E C)) :
    QueryImpl (PermSpec (SpongeState Dg E C))
      (StateT (SimState Dg E C) (OracleComp (unifSpec + hs))) where
  toFun
    | .inl x => StateT.mk fun σ =>
      match σ.edges.lookup x with
      | some y => pure (y, σ)
      | none =>
        match chainOf σ.chains x with
        | some (s, β) => do
          let y ← rooted (β ++ [blockTo s x]) x
          pure (y, σ.recordFwd x y)
        | none => do
          let y ← fresh x
          pure (y, σ.recordFwd x y)
    | .inr y => StateT.mk fun σ =>
      match (σ.edges.map Prod.swap).lookup y with
      | some x => pure (x, σ)
      | none => do
        let x ← (liftM ($ᵗ (SpongeState Dg E C)) : OracleComp (unifSpec + hs) _)
        pure (x, σ.recordInv x y)

/-- **The simulator of the sponge.**

A query recorded in its direction gets the recorded answer again.

A fresh forward query at the capacity of a rooted state extends its path by one block.

Its answer is rooted with the longer path, and every other fresh answer is uniform. -/
noncomputable def simulator (P : Padding Msg (Dg × E)) :
    QueryImpl (PermSpec (SpongeState Dg E C))
      (StateT (SimState Dg E C) (OracleComp (RomSpec Msg Dg))) :=
  simulatorWith (fun β _ => rootedAnswer P β) fun _ => liftM ($ᵗ (SpongeState Dg E C))

/-- The simulator asks the random oracles at most once per call, when its fresh answers do. -/
theorem isQueryBoundP_simulatorWith {ι : Type} {hs : OracleSpec ι}
    {rooted : List (Dg × E) → SpongeState Dg E C → OracleComp (unifSpec + hs) (SpongeState Dg E C)}
    {fresh : SpongeState Dg E C → OracleComp (unifSpec + hs) (SpongeState Dg E C)}
    (hrooted : ∀ β x, IsQueryBoundP (rooted β x) (·.isRight = true) 1)
    (hfresh : ∀ x, IsQueryBoundP (fresh x) (·.isRight = true) 1)
    (t : (PermSpec (SpongeState Dg E C)).Domain) (σ : SimState Dg E C) :
    IsQueryBoundP ((simulatorWith rooted fresh t).run σ) (·.isRight = true) 1 := by
  rcases t with x | y
  · change IsQueryBoundP (match σ.edges.lookup x with
      | some y => pure (y, σ)
      | none => _) _ 1
    split
    · exact isQueryBoundP_pure _ _ _
    · split
      · exact isQueryBoundP_bind (hrooted _ _) fun _ _ => isQueryBoundP_pure _ _ 0
      · exact isQueryBoundP_bind (hfresh _) fun _ _ => isQueryBoundP_pure _ _ 0
  · change IsQueryBoundP (match (σ.edges.map Prod.swap).lookup y with
      | some x => pure (x, σ)
      | none => _) _ 1
    split
    · exact isQueryBoundP_pure _ _ _
    -- Sampling a uniform state asks the random oracles nothing.
    · exact (isQueryBoundP_bind (isQueryBoundP_liftM_isRight _) fun _ _ =>
        isQueryBoundP_pure _ _ 0).mono (Nat.zero_le 1)

/-- The simulator asks the random oracle at most once per call, from every state. -/
theorem asksOnce_simulator (P : Padding Msg (Dg × E)) :
    AsksOnce (simulator (C := C) P) :=
  isQueryBoundP_simulatorWith (fun β _ => isQueryBoundP_rootedAnswer P β)
    fun _ => (isQueryBoundP_liftM_isRight _).mono (Nat.zero_le 1)

end EthLib.Cryptography.Sponge
