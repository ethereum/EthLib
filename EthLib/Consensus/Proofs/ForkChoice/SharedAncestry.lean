module

public import EthLib.Consensus.Proofs.ForkChoice.Reachable

/-!
# Proofs: two stores agree on the ancestry of the blocks they share

A safety argument for the fast confirmation rule works across honest nodes.

It learns an ancestry in the store of one node and uses it in the store of another.

The walk of the first store is also the walk of the second, or a search names a collision.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

/-- Selected partial lookups agree at shared keys, or two selected lookups disagree there. -/
theorem lookup_agree_or_disagree {ι κ α : Type*}
    (lookup : ι → κ → Option α) (selected : ι → Prop) :
    (∀ i, selected i → ∀ j, selected j → ∀ k a b,
      lookup i k = some a → lookup j k = some b → a = b) ∨
    ∃ i, selected i ∧ ∃ j, selected j ∧ ∃ k a b,
      lookup i k = some a ∧ lookup j k = some b ∧ a ≠ b := by
  classical
  by_cases agree : ∀ i, selected i → ∀ j, selected j → ∀ k a b,
      lookup i k = some a → lookup j k = some b → a = b
  · exact .inl agree
  · right
    push Not at agree
    exact agree

variable {preset : Preset} {fork : Fork}

namespace Store

open Classical in
/-- The first root of a list where two stores hold different blocks, with those two blocks.

Blocks have no decidable equality, so the search compares them classically. -/
noncomputable def findBlockCollision (first second : Store preset) :
    List Root → Option (Root × ForkedBeaconBlock preset × ForkedBeaconBlock preset)
  | [] => none
  | root :: roots =>
    match first.blocks[root]?, second.blocks[root]? with
    | some block₁, some block₂ =>
      if block₁ = block₂ then findBlockCollision first second roots
      else some (root, block₁, block₂)
    | _, _ => findBlockCollision first second roots

variable {config : Config} {anchorState₁ anchorState₂ : BeaconState preset fork}
  {anchorBlock₁ anchorBlock₂ : BeaconBlock preset fork} {first second : Store preset}

/-- Without a collision over the roots, stores hold equal blocks wherever both hold one. -/
private theorem eq_of_findBlockCollision_none {roots : List Root} {root : Root}
    {b₁ b₂ : ForkedBeaconBlock preset} (none : findBlockCollision first second roots = none)
    (mem : root ∈ roots) (h₁ : first.blocks[root]? = some b₁)
    (h₂ : second.blocks[root]? = some b₂) : b₁ = b₂ := by
  induction roots with
  | nil => simp at mem
  | cons head tail ih =>
    simp only [findBlockCollision] at none
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [h₁, h₂] at none
      simp only at none
      split at none
      · assumption
      · simp at none
    · split at none
      · rename_i c₁ c₂ _ _
        split at none
        · exact ih none mem
        · simp at none
      · exact ih none mem

/-- Selected stores agree at shared roots, or a search names a collision between two of them. -/
theorem blocks_agree_or_collision {ι : Type*}
    -- A family of stores, and the predicate that selects some of them.
    (stores : ι → Store preset) (selected : ι → Prop) :
    -- Any two selected stores that both hold a block at a root hold the same block there.
    (∀ i, selected i → ∀ j, selected j → ∀ (root : Root)
      (left right : ForkedBeaconBlock preset),
      (stores i).blocks[root]? = some left →
      (stores j).blocks[root]? = some right → left = right) ∨
    ∃ i, selected i ∧ ∃ j, selected j ∧ ∃ root collision,
      -- The search of the two stores over one root names a collision.
      findBlockCollision (stores i) (stores j) [root] = some collision := by
  classical
  rcases lookup_agree_or_disagree (fun i (root : Root) => (stores i).blocks[root]?) selected with
    agree | ⟨i, hi, j, hj, root, left, right, heldLeft, heldRight, different⟩
  · exact .inl agree
  · exact .inr ⟨i, hi, j, hj, root, (root, left, right),
      by simp [findBlockCollision, heldLeft, heldRight, different]⟩

/-- Without a collision, a store that holds a block at each root of a walk agrees on them. -/
private theorem agree_of_findBlockCollision_none {node : ForkChoiceNode} {slot : Slot}
    {roots : List Root}
    -- The search over the list names no collision between the two stores.
    (none : findBlockCollision first second roots = none)
    -- The list holds the first store's ancestor root at each slot from `slot` on.
    (cover : ∀ later visited, slot ≤ later → first.getAncestor fork node later = .ok visited →
      visited.root ∈ roots)
    -- The second store holds a block at each of those roots.
    (known : ∀ later visited, slot ≤ later → first.getAncestor fork node later = .ok visited →
      second.blocks.contains visited.root) :
    -- At each of those roots, the second store holds the same block as the first.
    ∀ later visited, slot ≤ later → first.getAncestor fork node later = .ok visited →
      second.blocks[visited.root]? = first.blocks[visited.root]? := by
  intro later visited hle hw
  obtain ⟨b₁, h₁, -⟩ := getAncestor_le hw
  have hc := known later visited hle hw
  obtain ⟨b₂, h₂⟩ : ∃ b₂, second.blocks[visited.root]? = some b₂ := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at hc
    exact Option.isSome_iff_exists.mp hc
  rw [h₂, h₁, eq_of_findBlockCollision_none none (cover later visited hle hw) h₁ h₂]

/-- A collision names a root where the two stores hold different blocks. -/
theorem findBlockCollision_held {roots : List Root} {root : Root}
    {left right : ForkedBeaconBlock preset}
    (found : findBlockCollision first second roots = some (root, left, right)) :
    first.blocks[root]? = some left ∧ second.blocks[root]? = some right ∧ left ≠ right := by
  induction roots with
  | nil => simp [findBlockCollision] at found
  | cons head tail ih =>
    simp only [findBlockCollision] at found
    split at found
    · rename_i b₁ b₂ h₁ h₂
      split at found
      · exact ih found
      · rename_i ne
        simp only [Option.some.injEq, Prod.mk.injEq] at found
        obtain ⟨rfl, rfl, rfl⟩ := found
        exact ⟨h₁, h₂, ne⟩
    · exact ih found

/-- A search on two reachable stores names two different blocks with one hash tree root.

In a reachable store each known block is of the anchor's fork, keyed by its own hash tree root. -/
theorem findBlockCollision_valid (reachable₁ : ReachableAt config anchorState₁ anchorBlock₁ first)
    (reachable₂ : ReachableAt config anchorState₂ anchorBlock₂ second) {roots : List Root}
    {root : Root} {left right : ForkedBeaconBlock preset}
    (found : findBlockCollision first second roots = some (root, left, right)) :
    ∃ block₁ block₂ : BeaconBlock preset fork, left = ⟨fork, block₁⟩ ∧ right = ⟨fork, block₂⟩ ∧
      block₁ ≠ block₂ ∧ SszType.hashTreeRoot block₁ = .ok root ∧
        SszType.hashTreeRoot block₂ = .ok root := by
  obtain ⟨h₁, h₂, ne⟩ := findBlockCollision_held found
  obtain ⟨block₁, rfl⟩ := reachable₁.block_of_fork h₁
  obtain ⟨block₂, rfl⟩ := reachable₂.block_of_fork h₂
  exact ⟨block₁, block₂, rfl, rfl, fun same => ne (same ▸ rfl), reachable₁.root h₁,
    reachable₂.root h₂⟩

/-- A search finds no collision between a store and itself. -/
theorem findBlockCollision_self (store : Store preset) (roots : List Root) :
    findBlockCollision store store roots = none := by
  induction roots with
  | nil => simp [findBlockCollision]
  | cons head tail ih =>
    simp only [findBlockCollision]
    split
    · rename_i b₁ b₂ h₁ h₂
      rw [h₁] at h₂
      cases h₂
      simp [ih]
    · exact ih

/-- A walk to an ancestor gives the same result in a store that holds the same blocks on it.

The walk reads only the blocks of the store, by their roots.

The second store must hold, at each root that the walk of the first visits, the same block. -/
theorem getAncestor_of_agree {node ancestor : ForkChoiceNode} {slot : Slot}
    (agree : ∀ later visited, slot ≤ later → first.getAncestor fork node later = .ok visited →
      second.blocks[visited.root]? = first.blocks[visited.root]?)
    (walk : first.getAncestor fork node slot = .ok ancestor) :
    second.getAncestor fork node slot = .ok ancestor := by
  induction walk using getAncestor_ok_induction with
  | stop node block found le =>
    have h := agree slot _ (UInt64.le_refl _) (getAncestor_of_le found le)
    rw [found] at h
    exact getAncestor_of_le h le
  | step node ancestor block parent found above parentFound lower walk ih =>
    have nodeAgree := agree _ node (UInt64.le_of_lt (UInt64.not_le.mp above))
      (getAncestor_of_le found (UInt64.le_refl _))
    have parentAgree : second.blocks[block.parentRoot]? = first.blocks[block.parentRoot]? := by
      by_cases le : slot ≤ parent.slot
      · exact agree _ _ le (getAncestor_parent_of_slot_lt found parentFound lower)
      · have h : first.getAncestor fork node slot =
            .ok ⟨block.parentRoot, parentPayloadStatus fork block parent⟩ := by
          rw [getAncestor_step found above parentFound lower]
          exact getAncestor_of_le parentFound (UInt64.le_of_lt (UInt64.not_le.mp le))
        exact agree _ _ (UInt64.le_refl _) h
    have parentAgree' := parentAgree
    rw [found] at nodeAgree
    rw [parentFound] at parentAgree'
    rw [getAncestor_step nodeAgree above parentAgree' lower]
    apply ih _
    intro later visited hle hw
    by_cases hb : block.slot ≤ later
    · rw [getAncestor_of_le parentFound (UInt64.le_trans (UInt64.le_of_lt lower) hb)] at hw
      cases hw
      exact parentAgree
    · rw [← getAncestor_step found hb parentFound lower] at hw
      exact agree later visited hle hw

/-- A walk carries over to a store with a block at each root it visits, or a collision is found. -/
theorem getAncestor_transport_or_collision {node ancestor : ForkChoiceNode} {slot : Slot}
    {roots : List Root}
    -- The list holds the first store's ancestor root at each slot from `slot` on.
    (cover : ∀ later visited, slot ≤ later → first.getAncestor fork node later = .ok visited →
      visited.root ∈ roots)
    -- The second store holds a block at each of those roots.
    (known : ∀ later visited, slot ≤ later → first.getAncestor fork node later = .ok visited →
      second.blocks.contains visited.root)
    -- In the first store, the ancestor of the node at `slot` is `ancestor`.
    (walk : first.getAncestor fork node slot = .ok ancestor) :
    -- In the second store, the ancestor of the node at `slot` is also `ancestor`.
    second.getAncestor fork node slot = .ok ancestor ∨
      -- Or the search names a collision, at a root of two different blocks for reachable stores.
      ∃ collision, findBlockCollision first second roots = some collision := by
  by_cases none : findBlockCollision first second roots = none
  · exact .inl (getAncestor_of_agree (agree_of_findBlockCollision_none none cover known) walk)
  · exact .inr (Option.ne_none_iff_exists'.mp none)

/-- Ancestry carries over to a store holding the ancestor and the walk, or a collision is found. -/
theorem isAncestor_transport_or_collision {node ancestor : ForkChoiceNode}
    {ancestorBlock : ForkedBeaconBlock preset} {result : Bool} {roots : List Root}
    -- The first store holds the block `ancestorBlock` at the root of the ancestor.
    (found : first.blocks[ancestor.root]? = some ancestorBlock)
    -- The second store holds a block at the root of the ancestor.
    (knownAncestor : second.blocks.contains ancestor.root)
    -- The list holds the root of the ancestor.
    (coverAncestor : ancestor.root ∈ roots)
    -- The list holds the first store's ancestor root at each slot from that of `ancestorBlock` on.
    (cover : ∀ later visited, ancestorBlock.slot ≤ later →
      first.getAncestor fork node later = .ok visited → visited.root ∈ roots)
    -- The second store holds a block at each of those roots.
    (known : ∀ later visited, ancestorBlock.slot ≤ later →
      first.getAncestor fork node later = .ok visited → second.blocks.contains visited.root)
    -- In the first store, the ancestry check of the node against `ancestor` gives `result`.
    (ancestry : first.isAncestor fork node ancestor = .ok result) :
    -- In the second store, the same check gives the same `result`.
    second.isAncestor fork node ancestor = .ok result ∨
      -- Or the search over the list names a collision between the two stores.
      ∃ collision, findBlockCollision first second roots = some collision := by
  by_cases none : findBlockCollision first second roots = none
  · refine .inl ?_
    obtain ⟨b₂, h₂⟩ : ∃ b₂, second.blocks[ancestor.root]? = some b₂ := by
      rw [Std.TreeMap.contains_eq_isSome_getElem?] at knownAncestor
      exact Option.isSome_iff_exists.mp knownAncestor
    have eq := eq_of_findBlockCollision_none none coverAncestor found h₂
    subst eq
    have agree := agree_of_findBlockCollision_none none cover known
    unfold isAncestor at ancestry ⊢
    simp only [block_ok_iff.mpr found, block_ok_iff.mpr h₂, bind, Except.bind] at ancestry ⊢
    split at ancestry
    · simp at ancestry
    · rename_i f walk
      rw [getAncestor_of_agree agree walk]
      exact ancestry
  · exact .inr (Option.ne_none_iff_exists'.mp none)

end Store

end EthLib.Consensus
