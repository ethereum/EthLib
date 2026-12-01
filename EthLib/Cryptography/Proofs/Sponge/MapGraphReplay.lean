module

public import EthLib.Cryptography.Proofs.Sponge.MapGraph
public import EthLib.Cryptography.Proofs.Sponge.Replay
import EthLib.Base.Proofs.List

/-!
# Proofs: the sponge graph in one map refines the simulator's lists

The store refines the simulator's lists, from any map with no entry.

Its index finds the only rooted state with a key.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

open EthLib.Base

variable {Dg E C I : Type}

namespace MapGraph

variable {M : Type} [DMap M (Key Dg E C I) Val]

variable [DecidableEq Dg] [DecidableEq E] [DecidableEq C]

/-- **The store represents the simulator's lists.**

A pair starts or ends at a state in the store exactly when it does in the lists.

The nodes are the rooted states, the newest first.

The other fields are the invariants that a step keeps. -/
structure Sim (key : KeyFn Dg E C I) (g : M) (s : SimState Dg E C) : Prop where
  /-- A pair starts at a state in the store exactly when it does in the lists. -/
  contains_input (x : SpongeState Dg E C) :
    DMap.contains g (Key.input x) = (s.edges.lookup x).isSome
  /-- A pair ends at a state in the store exactly when it does in the lists. -/
  contains_output (y : SpongeState Dg E C) :
    DMap.contains g (Key.output y) = ((s.edges.map Prod.swap).lookup y).isSome
  /-- The nodes, with their states and paths, are the rooted states, the newest first. -/
  chains_eq : chains g = s.chains
  /-- A node has a record exactly when its number is below the size. -/
  isSome_node_iff (w : Nat) : (DMap.get? g (Key.node w)).isSome ↔ w < size g
  /-- The parent of a node is older than the node. -/
  parent_lt {w p : Nat} {d : NodeData Dg E C} {B : Dg × E} :
    DMap.get? g (Key.node w) = some d → d.parent = some (p, B) → p < w
  /-- The depth of a node is the length of its path. -/
  length_pathOf {w : Nat} {d : NodeData Dg E C} :
    DMap.get? g (Key.node w) = some d → (pathOf g (w, d)).length = d.depth
  /-- The newest node at a capacity has a number below the size. -/
  newest_lt {c : C} {w : Nat} : DMap.get? g (Key.newest c) = some w → w < size g
  /-- The newest node at a capacity is the first rooted state with that capacity. -/
  map_newestAt (c : C) :
    (newestAt g c).map (nodeOf g) = s.chains.find? fun p => decide (p.1.2 = c)
  /-- A key with no entry in the index is the key of no node. -/
  index_eq_none {k : I} : DMap.get? g (Key.index k) = none → ∀ w, ¬HasKey key g k w
  /-- A key that the index gives to one node is the key of that node and of no other. -/
  index_eq_one {k : I} {w : Nat} :
    DMap.get? g (Key.index k) = some (.one w) →
      HasKey key g k w ∧ ∀ w', HasKey key g k w' → w' = w
  /-- A key that the index marks as many is the key of two distinct nodes. -/
  index_eq_many {k : I} :
    DMap.get? g (Key.index k) = some .many →
      ∃ w₁ w₂, w₁ ≠ w₂ ∧ HasKey key g k w₁ ∧ HasKey key g k w₂

omit [DecidableEq Dg] [DecidableEq E] [DecidableEq C]

/-- A node read from the store is its number with its record. -/
private theorem nodeAt_eq_map (g : M) (w : Nat) :
    nodeAt g w = (DMap.get? g (Key.node w)).map (Prod.mk w) := by
  unfold nodeAt
  split <;> simp_all

/-- A walk along the parents puts the blocks that it collects in front of its list. -/
private theorem pathFrom_append (g : M) (fuel w : Nat) (l acc : List (Dg × E)) :
    pathFrom g fuel w (l ++ acc) = pathFrom g fuel w l ++ acc := by
  induction fuel generalizing w l with
  | zero => rfl
  | succ fuel ih =>
    cases hd : DMap.get? g (Key.node w) with
    | none => simp [pathFrom, hd]
    | some d =>
      rcases d with ⟨_, _, _ | ⟨p, B⟩⟩
      · simp [pathFrom, hd]
      · simp only [pathFrom, hd]
        rw [← List.cons_append, ih]

/--
If parents are older in `g` and `g'` keeps the records below `n`, both walk alike from below `n`.
-/
private theorem pathFrom_congr {g g' : M} {n : Nat}
    (hp : ∀ {w p : Nat} {d : NodeData Dg E C} {B : Dg × E},
      DMap.get? g (Key.node w) = some d → d.parent = some (p, B) → p < w)
    (h : ∀ w < n, DMap.get? g' (Key.node w) = DMap.get? g (Key.node w))
    (fuel w : Nat) (acc : List (Dg × E)) (hw : w < n) :
    pathFrom g' fuel w acc = pathFrom g fuel w acc := by
  induction fuel generalizing w acc with
  | zero => rfl
  | succ fuel ih =>
    simp only [pathFrom, h w hw]
    cases hd : DMap.get? g (Key.node w) with
    | none => rfl
    | some d =>
      rcases d with ⟨st, dp, _ | ⟨p, B⟩⟩
      · rfl
      · exact ih p (B :: acc) (lt_trans (hp hd rfl) hw)

/-- Two stores with the same records walk alike. -/
private theorem pathFrom_eq_of_node {g g' : M}
    (h : ∀ w, DMap.get? g' (Key.node w) = DMap.get? g (Key.node w))
    (fuel w : Nat) (acc : List (Dg × E)) :
    pathFrom g' fuel w acc = pathFrom g fuel w acc := by
  induction fuel generalizing w acc with
  | zero => rfl
  | succ fuel ih =>
    simp only [pathFrom, h w]
    split <;> simp [ih]

/-- Adding a pair leaves every key other than its input and its output as it is. -/
private theorem get?_addPair_of_ne (g : M) (a b : SpongeState Dg E C) {k : Key Dg E C I}
    (ha : Key.input a ≠ k) (hb : Key.output b ≠ k) :
    DMap.get? (addPair g a b) k = DMap.get? g k := by
  rw [addPair, DMap.get?_insert_of_ne _ _ hb, DMap.get?_insert_of_ne _ _ ha]

/-- Counting a node under a key leaves every other key as it is. -/
private theorem get?_addKey_of_ne (g : M) (k₀ : I) (w : Nat) {k : Key Dg E C I}
    (h : Key.index k₀ ≠ k) : DMap.get? (addKey g k₀ w) k = DMap.get? g k := by
  unfold addKey
  split <;> exact DMap.get?_insert_of_ne _ _ h

/-- Counting a node under a key gives it one node if it had none, else many. -/
private theorem get?_addKey_self (g : M) (k₀ : I) (w : Nat) :
    DMap.get? (addKey g k₀ w) (Key.index k₀) =
      some (match DMap.get? g (Key.index k₀) with
        | none => .one w
        | some _ => .many) := by
  unfold addKey
  split <;> simp_all

/-- Two stores with the same entry at the size key have the same size. -/
private theorem size_eq_of_get? {g g' : M}
    (h : DMap.get? g' Key.size = DMap.get? g Key.size) : size g' = size g := by
  simp only [size, h]

/-- Adding a pair leaves the forward table as it is. -/
private theorem get?_addPair_forward (g : M) (a b x : SpongeState Dg E C) :
    DMap.get? (addPair g a b) (Key.forward x) = DMap.get? g (Key.forward x) := by
  simp [addPair]

/-- Counting a node under a key leaves the forward table as it is. -/
private theorem get?_addKey_forward (g : M) (k : I) (w : Nat) (x : SpongeState Dg E C) :
    DMap.get? (addKey g k w) (Key.forward x) = DMap.get? g (Key.forward x) := by
  unfold addKey
  split <;> simp

variable [DecidableEq Dg] [DecidableEq E] [DecidableEq C]

/-- After a pair is added, a pair starts at its input, and elsewhere as before. -/
private theorem contains_addPair_input (g : M) (a b z : SpongeState Dg E C) :
    DMap.contains (addPair g a b) (Key.input z) =
      (decide (z = a) || DMap.contains g (Key.input z)) := by
  by_cases h : z = a
  · subst h
    simp [addPair]
  · simp [addPair, h, Ne.symm h]

/-- After a pair is added, a pair ends at its output, and elsewhere as before. -/
private theorem contains_addPair_output (g : M) (a b z : SpongeState Dg E C) :
    DMap.contains (addPair g a b) (Key.output z) =
      (decide (z = b) || DMap.contains g (Key.output z)) := by
  by_cases h : z = b
  · subst h
    simp [addPair]
  · simp [addPair, h, Ne.symm h]

/-- A store with the nodes and index of a related store is related to lists with its pairs.

They must keep the rooted states. -/
private theorem sim_of_get?_eq {key : KeyFn Dg E C I} {g g' : M} {s s' : SimState Dg E C}
    (hS : Sim key g s) (hnode : ∀ w, DMap.get? g' (Key.node w) = DMap.get? g (Key.node w))
    (hnewest : ∀ c, DMap.get? g' (Key.newest c) = DMap.get? g (Key.newest c))
    (hsize : DMap.get? g' Key.size = DMap.get? g Key.size)
    (hindex : ∀ k, DMap.get? g' (Key.index k) = DMap.get? g (Key.index k))
    (hin : ∀ x, DMap.contains g' (Key.input x) = (s'.edges.lookup x).isSome)
    (hout : ∀ y, DMap.contains g' (Key.output y) = ((s'.edges.map Prod.swap).lookup y).isSome)
    (hch : s'.chains = s.chains) : Sim key g' s' := by
  have hsz := size_eq_of_get? hsize
  have hpath : pathFrom g' = pathFrom g := by
    funext fuel w acc
    exact pathFrom_eq_of_node hnode fuel w acc
  have hnO : nodeOf g' = nodeOf g := by
    funext v
    simp [nodeOf, pathOf, hpath]
  have hnA : ∀ w, nodeAt g' w = nodeAt g w := by
    simp [nodeAt_eq_map, hnode]
  have hnew : ∀ c, newestAt g' c = newestAt g c := by
    intro c
    simp only [newestAt, hnewest, hnA]
  have hchains : chains g' = chains g := by
    simp only [chains, hsz, hnA, hnO]
  refine ⟨hin, hout, hchains.trans (hS.chains_eq.trans hch.symm), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    rw [hnode, hsz]
    exact hS.isSome_node_iff w
  · intro w p d B h hp
    rw [hnode] at h
    exact hS.parent_lt h hp
  · intro w d h
    rw [hnode] at h
    simpa [pathOf, hpath] using hS.length_pathOf h
  · intro c w h
    rw [hnewest] at h
    exact hsz ▸ hS.newest_lt h
  · intro c
    rw [hnew, hnO, hch]
    exact hS.map_newestAt c
  · intro k h w
    rw [hindex] at h
    simpa only [HasKey, hnode, hnO] using hS.index_eq_none h w
  · intro k w h
    rw [hindex] at h
    simpa only [HasKey, hnode, hnO] using hS.index_eq_one h
  · intro k h
    rw [hindex] at h
    simpa only [HasKey, hnode, hnO] using hS.index_eq_many h

/-- Adding a pair unrooted keeps the relation, with the pair recorded in the lists. -/
private theorem sim_addPair {key : KeyFn Dg E C I} {g : M} {s : SimState Dg E C}
    (hS : Sim key g s) (x y : SpongeState Dg E C) : Sim key (addPair g x y) (s.record x y) :=
  sim_of_get?_eq hS (fun _ => get?_addPair_of_ne g x y (by simp) (by simp))
    (fun _ => get?_addPair_of_ne g x y (by simp) (by simp))
    (get?_addPair_of_ne g x y (by simp) (by simp))
    (fun _ => get?_addPair_of_ne g x y (by simp) (by simp))
    (fun z => by rw [contains_addPair_input, hS.contains_input, List.isSome_lookup_cons])
    (fun z => by
      rw [contains_addPair_output, hS.contains_output]
      exact (List.isSome_lookup_cons y x _ z).symm)
    rfl

/-- Observing a forward query keeps the relation. -/
private theorem sim_observe {key : KeyFn Dg E C I} {g : M} {s : SimState Dg E C}
    (hS : Sim key g s) (x y : SpongeState Dg E C) : Sim key (observe g x y) s :=
  sim_of_get?_eq hS (fun _ => DMap.get?_insertIfNew_of_ne _ _ (by simp))
    (fun _ => DMap.get?_insertIfNew_of_ne _ _ (by simp))
    (DMap.get?_insertIfNew_of_ne _ _ (by simp))
    (fun _ => DMap.get?_insertIfNew_of_ne _ _ (by simp))
    (fun z => by simp only [observe, DMap.contains, ← hS.contains_input,
      DMap.get?_insertIfNew_of_ne _ _ (show Key.forward x ≠ Key.input z by simp)])
    (fun z => by simp only [observe, DMap.contains, ← hS.contains_output,
      DMap.get?_insertIfNew_of_ne _ _ (show Key.forward x ≠ Key.output z by simp)])
    rfl

variable [XorOp Dg] [XorOp E]

omit [DecidableEq Dg] [DecidableEq E] [DecidableEq C] in
/-- Adding a rooted pair records the new node at the old size, and every other node as before. -/
private theorem get?_addRooted_node (key : KeyFn Dg E C I) (g : M) (x y : SpongeState Dg E C)
    (v : Nat × NodeData Dg E C) (w : Nat) :
    DMap.get? (addRooted key g x y v) (Key.node w) =
      if w = size g then some ⟨y, v.2.depth + 1, some (v.1, blockTo v.2.state x)⟩
      else DMap.get? g (Key.node w) := by
  dsimp only [addRooted]
  split <;>
  · try rw [get?_addKey_of_ne _ _ _ (by simp)]
    by_cases h : w = size g
    · subst h
      simp
    · simp [h, Ne.symm h, get?_addPair_of_ne]

omit [DecidableEq Dg] [DecidableEq E] in
/-- Adding a rooted pair makes the new node the newest at the capacity of its answer. -/
private theorem get?_addRooted_newest (key : KeyFn Dg E C I) (g : M) (x y : SpongeState Dg E C)
    (v : Nat × NodeData Dg E C) (c : C) :
    DMap.get? (addRooted key g x y v) (Key.newest c) =
      if c = y.2 then some (size g) else DMap.get? g (Key.newest c) := by
  dsimp only [addRooted]
  split <;>
  · try rw [get?_addKey_of_ne _ _ _ (by simp)]
    by_cases h : c = y.2
    · subst h
      simp
    · simp [h, Ne.symm h, get?_addPair_of_ne]

omit [DecidableEq Dg] [DecidableEq E] [DecidableEq C] in
/-- Adding a rooted pair counts one more node. -/
private theorem size_addRooted (key : KeyFn Dg E C I) (g : M) (x y : SpongeState Dg E C)
    (v : Nat × NodeData Dg E C) : size (addRooted key g x y v) = size g + 1 := by
  conv_lhs => unfold size
  dsimp only [addRooted]
  split <;>
  · try rw [get?_addKey_of_ne _ _ _ (by simp)]
    simp

omit [DecidableEq Dg] [DecidableEq E] [DecidableEq C] in
/-- Adding a rooted pair records its pair as adding the pair unrooted does. -/
private theorem get?_addRooted_pair (key : KeyFn Dg E C I) (g : M) (x y : SpongeState Dg E C)
    (v : Nat × NodeData Dg E C) {k : Key Dg E C I}
    (hk : (∃ z, k = Key.input z) ∨ ∃ z, k = Key.output z) :
    DMap.get? (addRooted key g x y v) k = DMap.get? (addPair g x y) k := by
  dsimp only [addRooted]
  rcases hk with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> split <;>
  · try rw [get?_addKey_of_ne _ _ _ (by simp)]
    simp

omit [DecidableEq Dg] [DecidableEq E] [DecidableEq C] in
/-- Adding a rooted pair counts its node under its key in the index, if it has one. -/
private theorem get?_addRooted_index (key : KeyFn Dg E C I) (g : M) (x y : SpongeState Dg E C)
    (v : Nat × NodeData Dg E C) (k : I) :
    DMap.get? (addRooted key g x y v) (Key.index k) =
      match key (v.2.depth + 1) y (blockTo v.2.state x) with
      | some k₀ => DMap.get? (addKey g k₀ (size g)) (Key.index k)
      | none => DMap.get? g (Key.index k) := by
  dsimp only [addRooted]
  split
  · next k₀ hk₀ =>
    simp only [hk₀]
    by_cases h : k₀ = k
    · subst h
      simp [get?_addKey_self, get?_addPair_of_ne]
    · rw [get?_addKey_of_ne _ _ _ (by simpa using h), get?_addKey_of_ne _ _ _ (by simpa using h)]
      simp [get?_addPair_of_ne]
  · next hk₀ => simp [hk₀, get?_addPair_of_ne]

omit [XorOp Dg] [XorOp E] [DecidableEq Dg] [DecidableEq E] [DecidableEq C] in
/-- The newest node at a capacity is a recorded node, with its record. -/
private theorem exists_of_newestAt_eq_some {g : M} {c : C} {v : Nat × NodeData Dg E C}
    (h : newestAt g c = some v) : ∃ w d, DMap.get? g (Key.node w) = some d ∧ v = (w, d) := by
  unfold newestAt at h
  split at h
  · rw [nodeAt_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨d, hd, rfl⟩ := h
    exact ⟨_, d, hd, rfl⟩
  · exact absurd h (by simp)

/-- Rooting a pair under the newest node at the input's capacity keeps the relation. -/
private theorem sim_addRooted {key : KeyFn Dg E C I} {g : M} {s : SimState Dg E C}
    (hS : Sim key g s) (x y : SpongeState Dg E C) {v : Nat × NodeData Dg E C}
    (hv : newestAt g x.2 = some v) :
    Sim key (addRooted key g x y v)
      (s.recordRooted x y ((nodeOf g v).2 ++ [blockTo (nodeOf g v).1 x])) := by
  obtain ⟨w, d, hd, rfl⟩ := exists_of_newestAt_eq_some hv
  have hw : w < size g := (hS.isSome_node_iff w).1 (by simp [hd])
  -- The new node gets the old size as its number.
  generalize hn : size g = n at hw
  have hnode := get?_addRooted_node key g x y (w, d)
  have hsize := size_addRooted key g x y (w, d)
  rw [hn] at hnode hsize
  generalize hg' : addRooted key g x y (w, d) = g' at hnode hsize
  generalize hB : blockTo d.state x = B at hnode
  -- The records of the old nodes are kept, and the new node had none.
  have hold : ∀ w' < n, DMap.get? g' (Key.node w') = DMap.get? g (Key.node w') :=
    fun w' h => by rw [hnode, ite_eq_right h.ne]
  have hlt : ∀ {w'} {d' : NodeData Dg E C}, DMap.get? g (Key.node w') = some d' → w' < n :=
    fun h => hn ▸ (hS.isSome_node_iff _).1 (by simp [h])
  have hgn : DMap.get? g (Key.node n) = none := by
    cases h : DMap.get? g (Key.node n)
    · rfl
    · exact absurd (hlt h) (lt_irrefl n)
  -- The old nodes keep their paths.
  have hnO : ∀ {w'} {d' : NodeData Dg E C},
      DMap.get? g (Key.node w') = some d' → nodeOf g' (w', d') = nodeOf g (w', d') := fun h => by
    simp [nodeOf, pathOf, pathFrom_congr hS.parent_lt hold _ _ _ (hlt h)]
  -- The new node's path is its parent's path, then the block from the parent's state.
  have hpathNew : pathOf g' (n, ⟨y, d.depth + 1, some (w, B)⟩) = pathOf g (w, d) ++ [B] := by
    have h := pathFrom_append g' d.depth w [] [B]
    rw [List.nil_append] at h
    simp only [pathOf, pathFrom, hnode, ite_true, h, pathFrom_congr hS.parent_lt hold _ _ _ hw]
  have hkeyNew : keyOf key (nodeOf g' (n, ⟨y, d.depth + 1, some (w, B)⟩)) =
      key (d.depth + 1) y B := by
    simp [keyOf, nodeOf, hpathNew, hS.length_pathOf hd]
  -- A node of the new store has a key exactly when it is the new node with that key, or an old one.
  have hQ : ∀ w' k, HasKey key g' k w' ↔
      (w' = n ∧ key (d.depth + 1) y B = some k) ∨ HasKey key g k w' := by
    intro w' k
    by_cases h : w' = n
    · subst h
      simp [HasKey, hnode, hgn, hkeyNew]
    · simp only [HasKey, hnode, h, false_and, false_or]
      constructor
      · rintro ⟨d', hd', hk⟩
        exact ⟨d', hd', hnO hd' ▸ hk⟩
      · rintro ⟨d', hd', hk⟩
        exact ⟨d', hd', (hnO hd').symm ▸ hk⟩
  -- The index is kept at every key but the new node's, where the node is counted.
  have hidx : ∀ k, (key (d.depth + 1) y B ≠ some k ∧
      DMap.get? g' (Key.index k) = DMap.get? g (Key.index k)) ∨
      (key (d.depth + 1) y B = some k ∧
        DMap.get? g' (Key.index k) =
          some (match DMap.get? g (Key.index k) with
            | none => .one n
            | some _ => .many)) := by
    intro k
    rw [← hg', get?_addRooted_index]
    simp only [hB, hn]
    split
    · next k₀ hk₀ =>
      by_cases h : k₀ = k
      · subst h
        exact .inr ⟨hk₀, get?_addKey_self _ _ _⟩
      · exact .inl ⟨by simpa [hk₀] using h, get?_addKey_of_ne _ _ _ (by simpa using h)⟩
    · next hk₀ => exact .inl ⟨by simp [hk₀], rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- A pair starts at the input of the rooted pair, and elsewhere as before.
    intro z
    rw [DMap.contains, ← hg', get?_addRooted_pair key g x y _ (.inl ⟨z, rfl⟩), ← DMap.contains,
      contains_addPair_input, hS.contains_input]
    exact (List.isSome_lookup_cons x y _ z).symm
  · -- A pair ends at the output of the rooted pair, and elsewhere as before.
    intro z
    rw [DMap.contains, ← hg', get?_addRooted_pair key g x y _ (.inr ⟨z, rfl⟩), ← DMap.contains,
      contains_addPair_output, hS.contains_output]
    exact (List.isSome_lookup_cons y x _ z).symm
  · -- The new node comes first, then the old nodes with their old paths.
    simp only [MapGraph.chains, hsize, List.range_succ, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.filterMap_cons, nodeAt_eq_map,
      hnode, ite_true, Option.map_some]
    rw [← hS.chains_eq]
    simp only [MapGraph.chains, hn]
    congr 1
    · simp [nodeOf, hpathNew, hB]
    · refine List.filterMap_congr fun w' hw' => ?_
      have hw'n : w' < n := by simpa using hw'
      rw [ite_eq_right hw'n.ne, nodeAt_eq_map]
      cases h : DMap.get? g (Key.node w')
      · rfl
      · simp [hnO h]
  · intro w'
    rw [hnode, hsize]
    by_cases h : w' = n
    · simp [h]
    · rw [ite_eq_right h, hS.isSome_node_iff w', hn]
      omega
  · intro w' p d' B' h hp
    rw [hnode] at h
    by_cases hw' : w' = n
    · rw [ite_eq_left hw'] at h
      obtain rfl := Option.some.inj h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hp)
      exact hw' ▸ hw
    · rw [ite_eq_right hw'] at h
      exact hS.parent_lt h hp
  · intro w' d' h
    rw [hnode] at h
    by_cases hw' : w' = n
    · rw [ite_eq_left hw'] at h
      obtain rfl := Option.some.inj h
      subst hw'
      simp [hpathNew, hS.length_pathOf hd]
    · rw [ite_eq_right hw'] at h
      simpa [nodeOf] using (congrArg (·.2.length) (hnO h)).trans (hS.length_pathOf h)
  · intro c w' h
    rw [← hg', get?_addRooted_newest, hn] at h
    rw [hsize]
    split at h
    · obtain rfl := Option.some.inj h
      exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hn ▸ hS.newest_lt h)
  · intro c
    -- At the capacity of the answer, the new node is the newest and the first rooted state.
    have hnew : DMap.get? g' (Key.newest c) =
        if c = y.2 then some n else DMap.get? g (Key.newest c) := by
      rw [← hg', get?_addRooted_newest, hn]
    by_cases hc : c = y.2
    · subst hc
      simp [newestAt, hnew, nodeAt_eq_map, hnode, nodeOf, hpathNew, hB]
    · have hc' : ¬ y.2 = c := fun h => hc h.symm
      simp only [List.find?_cons, hc', decide_false]
      rw [← hS.map_newestAt c]
      simp only [newestAt, hnew, ite_eq_right hc]
      cases h : DMap.get? g (Key.newest c)
      · rfl
      · next w₀ =>
        have hw₀ : w₀ < n := hn ▸ hS.newest_lt h
        simp only [nodeAt_eq_map, hold w₀ hw₀]
        cases h' : DMap.get? g (Key.node w₀)
        · rfl
        · simp [hnO h']
  · intro k h w'
    rw [hQ]
    rcases hidx k with ⟨hne, he⟩ | ⟨-, he⟩
    · rw [he] at h
      rintro (⟨-, hk⟩ | hq)
      · exact hne hk
      · exact hS.index_eq_none h w' hq
    · rw [he] at h
      exact absurd h (by simp)
  · intro k w' h
    rcases hidx k with ⟨hne, he⟩ | ⟨heq, he⟩
    · rw [he] at h
      obtain ⟨h1, h2⟩ := hS.index_eq_one h
      refine ⟨(hQ w' k).2 (.inr h1), fun w'' hq => ?_⟩
      rcases (hQ w'' k).1 hq with ⟨-, hk⟩ | hq
      · exact absurd hk hne
      · exact h2 w'' hq
    · rw [he] at h
      cases ho : DMap.get? g (Key.index k)
      · rw [ho] at h
        obtain rfl : n = w' := by simpa using h
        refine ⟨(hQ n k).2 (.inl ⟨rfl, heq⟩), fun w'' hq => ?_⟩
        rcases (hQ w'' k).1 hq with ⟨rfl, -⟩ | hq
        · rfl
        · exact absurd hq (hS.index_eq_none ho w'')
      · rw [ho] at h
        exact absurd h (by simp)
  · intro k h
    rcases hidx k with ⟨-, he⟩ | ⟨heq, he⟩
    · rw [he] at h
      obtain ⟨w₁, w₂, hne, h1, h2⟩ := hS.index_eq_many h
      exact ⟨w₁, w₂, hne, (hQ _ _).2 (.inr h1), (hQ _ _).2 (.inr h2)⟩
    · rw [he] at h
      cases ho : DMap.get? g (Key.index k) with
      | none =>
        rw [ho] at h
        exact absurd h (by simp)
      | some hk =>
        cases hk with
        | one w₀ =>
          -- The node counted before and the new node are two distinct nodes with the key.
          obtain ⟨h1, -⟩ := hS.index_eq_one ho
          have ⟨d₀, hd₀, _⟩ := h1
          exact ⟨w₀, n, (hlt hd₀).ne, (hQ _ _).2 (.inr h1), (hQ _ _).2 (.inl ⟨rfl, heq⟩)⟩
        | many =>
          obtain ⟨w₁, w₂, hne, h1, h2⟩ := hS.index_eq_many ho
          exact ⟨w₁, w₂, hne, (hQ _ _).2 (.inr h1), (hQ _ _).2 (.inr h2)⟩

omit [XorOp Dg] [XorOp E] in
/-- The store from a root, on a map with no entry, is related to the lists from the same root. -/
theorem sim_initOn (key : KeyFn Dg E C I) (m : M) (hm : ∀ k, DMap.get? m k = none)
    (iv : SpongeState Dg E C) : Sim key (initOn m iv) (SimState.init iv) := by
  have hnode : ∀ w, DMap.get? (initOn m iv) (Key.node w) =
      if w = 0 then some ⟨iv, 0, none⟩ else none := by
    intro w
    by_cases h : w = 0
    · subst h
      simp [initOn]
    · simp [initOn, h, Ne.symm h, hm]
  have hsize : size (initOn m iv) = 1 := by
    simp [size, initOn]
  have hroot : nodeOf (initOn m iv) (0, ⟨iv, 0, none⟩) = (iv, []) := rfl
  have hnewest : ∀ c, newestAt (initOn m iv) c =
      if c = iv.2 then some (0, ⟨iv, 0, none⟩) else none := by
    intro c
    by_cases h : c = iv.2
    · subst h
      simp [newestAt, nodeAt_eq_map, initOn]
    · simp [newestAt, initOn, h, Ne.symm h, hm]
  refine ⟨fun x => by simp [initOn, SimState.init, hm],
    fun y => by simp [initOn, SimState.init, hm], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [MapGraph.chains, hsize, nodeAt_eq_map, hnode, hroot, SimState.init]
  · intro w
    rw [hnode, hsize]
    by_cases h : w = 0 <;> simp [h]
  · intro w p d B h hp
    rw [hnode] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact absurd hp (by simp)
    · exact absurd h (by simp)
  · intro w d h
    rw [hnode] at h
    split at h
    · obtain rfl := Option.some.inj h
      rfl
    · exact absurd h (by simp)
  · intro c w h
    rw [hsize]
    by_cases hc : c = iv.2
    · subst hc
      simp [initOn] at h
      subst h
      exact Nat.one_pos
    · simp [initOn, Ne.symm hc, hm] at h
  · intro c
    rw [hnewest]
    by_cases hc : c = iv.2
    · simp [hc, hroot, SimState.init]
    · have hc' : ¬ iv.2 = c := fun h => hc h.symm
      simp [hc, hc', SimState.init]
  · intro k _ w
    rintro ⟨d, hd, hk⟩
    rw [hnode] at hd
    split at hd
    · subst_vars
      obtain rfl := Option.some.inj hd
      simp [hroot, keyOf] at hk
    · exact absurd hd (by simp)
  · intro k w h
    simp [initOn, hm] at h
  · intro k h
    simp [initOn, hm] at h

omit [XorOp Dg] [XorOp E] in
/-- The nodes of a related store, with their states and paths, are its records. -/
private theorem mem_chains_iff {key : KeyFn Dg E C I} {g : M} {s : SimState Dg E C}
    (hS : Sim key g s) (p : SpongeState Dg E C × List (Dg × E)) :
    p ∈ chains g ↔ ∃ w d, DMap.get? g (Key.node w) = some d ∧ nodeOf g (w, d) = p := by
  simp only [chains, List.mem_filterMap, List.mem_reverse, List.mem_range, nodeAt_eq_map,
    Option.map_map, Option.map_eq_some_iff, Function.comp_apply]
  constructor
  · rintro ⟨w, -, d, hd, rfl⟩
    exact ⟨w, d, hd, rfl⟩
  · rintro ⟨w, d, hd, rfl⟩
    exact ⟨w, (hS.isSome_node_iff w).1 (by simp [hd]), d, hd, rfl⟩

omit [XorOp Dg] [XorOp E] in
/-- Distinct nodes of a related store have distinct paths, when the rooted states do. -/
private theorem eq_of_pathOf_eq {key : KeyFn Dg E C I} {g : M} {s : SimState Dg E C}
    (hS : Sim key g s) (hnd : (s.chains.map Prod.snd).Nodup) {w₁ w₂ : Nat}
    {d₁ d₂ : NodeData Dg E C} (h₁ : DMap.get? g (Key.node w₁) = some d₁)
    (h₂ : DMap.get? g (Key.node w₂) = some d₂)
    (h : (nodeOf g (w₁, d₁)).2 = (nodeOf g (w₂, d₂)).2) : w₁ = w₂ := by
  rw [← hS.chains_eq, chains, List.map_filterMap] at hnd
  refine List.inj_on_of_nodup_filterMap hnd
    (by simpa using (hS.isSome_node_iff w₁).1 (by simp [h₁]))
    (by simpa using (hS.isSome_node_iff w₂).1 (by simp [h₂]))
    (c := (nodeOf g (w₁, d₁)).2) ?_ ?_
  · simp [nodeAt_eq_map, h₁]
  · simp [nodeAt_eq_map, h₂, h]

omit [DecidableEq Dg] [DecidableEq E] [DecidableEq C] in
/-- Adding a rooted pair leaves the forward table as it is. -/
private theorem get?_addRooted_forward (key : KeyFn Dg E C I) (g : M) (a b : SpongeState Dg E C)
    (v : Nat × NodeData Dg E C) (x : SpongeState Dg E C) :
    DMap.get? (addRooted key g a b v) (Key.forward x) = DMap.get? g (Key.forward x) := by
  dsimp only [addRooted]
  split <;> simp [get?_addKey_forward, get?_addPair_forward]

/-- A step of the store keeps each first forward answer, and records one where there was none. -/
private theorem forward_step (key : KeyFn Dg E C I) (g : M) (e : PermEntry (SpongeState Dg E C))
    (x : SpongeState Dg E C) :
    forward ((graph key).step g e) x =
      (forward g x).or (if e.1 = .inl x then some e.2 else none) := by
  rcases e with ⟨x' | y, z⟩
  · -- The step before the observation leaves the forward table as it is.
    obtain ⟨g₁, hstep, hin⟩ : ∃ g₁, (graph key).step g (.inl x', z) = observe g₁ x' z ∧
        DMap.get? g₁ (Key.forward x) = DMap.get? g (Key.forward x) := by
      refine ⟨_, rfl, ?_⟩
      split
      · rfl
      · split
        · exact get?_addRooted_forward key g x' z _ x
        · exact get?_addPair_forward g x' z x
    rw [hstep]
    simp only [forward, observe]
    by_cases h : x' = x
    · subst h
      rw [DMap.get?_insertIfNew_self, hin]
      cases DMap.get? g (Key.forward x') <;> simp
    · rw [DMap.get?_insertIfNew_of_ne _ _ (by simpa using h), hin]
      simp [h]
  · simp only [SpongeGraph.step, forward]
    split
    · simp
    · simp [graph, get?_addPair_forward]

/-- The store refines the simulator's lists. -/
theorem refines_graph (key : KeyFn Dg E C I) : (graph (M := M) key).Refines (Sim key) nodeOf where
  init iv := sim_initOn key DMap.empty (fun _ => DMap.get?_empty _) iv
  hasIn x h := h.contains_input x
  hasOut y h := h.contains_output y
  observe x y h _ := sim_observe h x y
  newestAt x h := h.map_newestAt x.2
  addPair x y h _ := sim_addPair h x y
  addRooted x y _ h _ hv := sim_addRooted h x y hv

/-- The store run from a root, on a map with no entry, is related to the replay of the lists. -/
private theorem sim_run_initOn (key : KeyFn Dg E C I) {m : M} (hm : ∀ k, DMap.get? m k = none)
    (iv : SpongeState Dg E C) (log : List (PermEntry (SpongeState Dg E C))) :
    Sim key ((graph key).run (initOn m iv) log) (SimState.replay iv log) :=
  (refines_graph key).run (sim_initOn key m hm iv) log

/-- **The nodes of the store run from a root are the rooted states of the simulator.**

The store starts from a map with no entry, and its nodes are listed the newest first. -/
theorem chains_run_initOn (key : KeyFn Dg E C I) {m : M} (hm : ∀ k, DMap.get? m k = none)
    (iv : SpongeState Dg E C) (log : List (PermEntry (SpongeState Dg E C))) :
    chains ((graph key).run (initOn m iv) log) = (SimState.replay iv log).chains :=
  (sim_run_initOn key hm iv log).chains_eq

/-- **The nodes of the replayed store are the rooted states of the simulator, the newest first.** -/
theorem chains_replay (key : KeyFn Dg E C I) (iv : SpongeState Dg E C)
    (log : List (PermEntry (SpongeState Dg E C))) :
    chains ((graph (M := M) key).replay iv log) = (SimState.replay iv log).chains :=
  chains_run_initOn key (fun _ => DMap.get?_empty _) iv log

/-- **The forward table of the store run from a root holds the first forward answers.**

The store starts from a map with no entry. -/
theorem forward_run_initOn (key : KeyFn Dg E C I) {m : M} (hm : ∀ k, DMap.get? m k = none)
    (iv : SpongeState Dg E C) (log : List (PermEntry (SpongeState Dg E C)))
    (x : SpongeState Dg E C) :
    forward ((graph key).run (initOn m iv) log) x = firstForward log x := by
  induction log using List.reverseRecOn with
  | nil => simp [SpongeGraph.run, initOn, forward, firstForward, hm]
  | append_singleton log e ih =>
    rw [SpongeGraph.run_append, firstForward_append, forward_step, ih]

/-- **The forward table of the replayed store holds the first forward answers.** -/
theorem forward_replay (key : KeyFn Dg E C I) (iv : SpongeState Dg E C)
    (log : List (PermEntry (SpongeState Dg E C))) (x : SpongeState Dg E C) :
    forward ((graph (M := M) key).replay iv log) x = firstForward log x :=
  forward_run_initOn key (fun _ => DMap.get?_empty _) iv log x

/-- **The index of the store run from a root finds the only rooted state with a key.**

The store starts from a map with no entry.

It finds a rooted state exactly when that state has the key and no other rooted state has it.

Uniqueness is among the rooted states: a message whose path the simulator does not root is not seen.
-/
theorem resolve_run_initOn_eq_some_iff [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E]
    (key : KeyFn Dg E C I) {m : M} (hm : ∀ k, DMap.get? m k = none) (iv : SpongeState Dg E C)
    (log : List (PermEntry (SpongeState Dg E C))) (k : I)
    (p : SpongeState Dg E C × List (Dg × E)) :
    resolve ((graph key).run (initOn m iv) log) k = some p ↔
      p ∈ (SimState.replay iv log).chains ∧ keyOf key p = some k ∧
        ∀ q ∈ (SimState.replay iv log).chains, keyOf key q = some k → q = p := by
  have hS := sim_run_initOn key hm iv log
  have hnd := nodup_map_snd_chains_replay iv log
  rw [← hS.chains_eq]
  have hmem := mem_chains_iff hS
  unfold resolve
  constructor
  · intro h
    split at h
    · next w hw =>
      rw [nodeAt_eq_map] at h
      cases hd : DMap.get? ((graph key).run (initOn m iv) log) (Key.node w) with
      | none => simp [hd] at h
      | some d =>
        simp only [hd, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨⟨d', hd', hk⟩, huniq⟩ := hS.index_eq_one hw
        obtain rfl : d' = d := Option.some.inj (hd'.symm.trans hd)
        refine ⟨(hmem _).2 ⟨w, d', hd, rfl⟩, hk, fun q hq hqk => ?_⟩
        obtain ⟨w', d'', hd'', rfl⟩ := (hmem q).1 hq
        obtain rfl := huniq w' ⟨d'', hd'', hqk⟩
        obtain rfl : d'' = d' := Option.some.inj (hd''.symm.trans hd)
        rfl
    · exact absurd h (by simp)
  · rintro ⟨hp, hpk, huniq⟩
    obtain ⟨w, d, hd, rfl⟩ := (hmem p).1 hp
    cases hi : DMap.get? ((graph key).run (initOn m iv) log) (Key.index k) with
    | none => exact absurd ⟨d, hd, hpk⟩ (hS.index_eq_none hi w)
    | some hh =>
      cases hh with
      | one w' =>
        -- The node that the index names has the key, so it is the given rooted state.
        obtain ⟨⟨d', hd', hk'⟩, -⟩ := hS.index_eq_one hi
        have he := huniq _ ((hmem _).2 ⟨w', d', hd', rfl⟩) hk'
        simp [nodeAt_eq_map, hd', he]
      | many =>
        -- Two distinct nodes with the key would both be the given rooted state, with one path.
        obtain ⟨w₁, w₂, hne, ⟨d₁, h₁, k₁⟩, ⟨d₂, h₂, k₂⟩⟩ := hS.index_eq_many hi
        have e₁ := huniq _ ((hmem _).2 ⟨w₁, d₁, h₁, rfl⟩) k₁
        have e₂ := huniq _ ((hmem _).2 ⟨w₂, d₂, h₂, rfl⟩) k₂
        exact absurd (eq_of_pathOf_eq hS hnd h₁ h₂ (congrArg Prod.snd (e₁.trans e₂.symm))) hne

/-- **The index of the replayed store finds the only rooted state with a key.**

It finds a rooted state exactly when that state has the key and no other rooted state has it.

Uniqueness is among the rooted states: a message whose path the simulator does not root is not seen.
-/
theorem resolve_replay_eq_some_iff [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E]
    (key : KeyFn Dg E C I) (iv : SpongeState Dg E C)
    (log : List (PermEntry (SpongeState Dg E C))) (k : I)
    (p : SpongeState Dg E C × List (Dg × E)) :
    resolve ((graph (M := M) key).replay iv log) k = some p ↔
      p ∈ (SimState.replay iv log).chains ∧ keyOf key p = some k ∧
        ∀ q ∈ (SimState.replay iv log).chains, keyOf key q = some k → q = p :=
  resolve_run_initOn_eq_some_iff key (fun _ => DMap.get?_empty _) iv log k p

end MapGraph

end EthLib.Cryptography.Sponge
