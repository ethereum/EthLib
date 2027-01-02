module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.ForkChoice.OptimisticSync
public import EthLib.Consensus.Proofs.ForkChoice.Handlers
public import EthLib.Consensus.Proofs.Transition.Payload
public import EthLib.Consensus.Proofs.ForkChoice.Optimistic
public import EthLib.Consensus.Proofs.ForkSchedule

/-!
# Proofs: optimistic sync

These proofs cover the optimistic import of a block and the latest verified ancestor of a node.

They cover the payload chain of a block, and how a valid or an invalid payload changes the store.

They also cover the optimistic head and node, and the domains an optimistic validator may not sign.

From Gloas, with linked bids, an invalid payload drops the optimistic roots the fork choice drops.

It also drops the first invalid block, which the fork choice keeps without its payload.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

/-- Before Bellatrix, no block carries a payload. -/
theorem isExecutionBlock_of_lt_bellatrix (before : fork < .bellatrix)
    (block : BeaconBlock preset fork) : isExecutionBlock block = false := by
  have notGloas : ¬(Fork.glamsterdam ≤ fork) := fun gloas =>
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le before (Nat.le_trans (by decide) gloas))
  have notBellatrix : ¬(Fork.bellatrix ≤ fork) := Nat.not_le_of_lt before
  simp [isExecutionBlock, notGloas, notBellatrix]

/-- From Bellatrix to Fulu, a block carries a payload when its payload is not the empty one. -/
theorem isExecutionBlock_of_range (range : .bellatrix ≤ fork ∧ fork < .glamsterdam)
    (block : BeaconBlock preset fork) :
    isExecutionBlock block = (block.body.executionPayload range != .empty preset fork) := by
  have notGloas : ¬(Fork.glamsterdam ≤ fork) := Nat.not_le_of_lt range.2
  simp [isExecutionBlock, notGloas, range.1]

/-- From Gloas, a block carries a payload when its bid names a nonzero block hash. -/
theorem isExecutionBlock_of_glamsterdam (gloas : .glamsterdam ≤ fork)
    (block : BeaconBlock preset fork) :
    isExecutionBlock block =
      ((block.body.signedExecutionPayloadBid gloas).message.blockHash !=
        Vector.replicate 32 0) := by
  simp [isExecutionBlock, gloas]

/-- A block may be imported optimistically exactly when its known parent allows it. -/
theorem OptimisticStore.isOptimisticCandidateBlock_eq_ok_iff
    -- The optimistic store, the slot of the clock, the count of safe slots, the block, the answer.
    {store : OptimisticStore preset fork}
    {currentSlot safeSlots : Slot} {block : BeaconBlock preset fork} {answer : Bool} :
    -- The check gives `answer` exactly when the facts below hold.
    store.isOptimisticCandidateBlock currentSlot block safeSlots = .ok answer ↔
      -- The parent of the block is known.
      ∃ parent, store.blocks[block.parentRoot]? = some parent ∧
        -- In the first case the parent carries a payload that is not empty.
        ((isExecutionBlock parent = true ∧
          -- In that case the answer is true.
          answer = true) ∨
          -- In the second case the parent carries no payload, or the empty one.
          (isExecutionBlock parent = false ∧ ∃ enough,
            -- The slot of the block plus the count does not overflow, and the sum is `enough`.
            Uint64.addChecked block.slot safeSlots = .ok enough ∧
              -- The answer is whether `enough` is at most the slot of the clock.
              answer = decide (enough ≤ currentSlot))) := by
  unfold isOptimisticCandidateBlock
  cases found : store.blocks[block.parentRoot]? with
  | none =>
    simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq, false_iff, not_exists,
      not_and]
    exact fun _ none => absurd none (by simp)
  | some parent =>
    simp only [Option.some.injEq, exists_eq_left']
    cases execution : isExecutionBlock parent with
    | true =>
      simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq, true_and, Bool.true_eq_false,
        false_and, or_false]
      exact eq_comm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, false_and, true_and, false_or]
      cases sum : Uint64.addChecked block.slot safeSlots with
      | error e =>
        simp only [Except.mapError, bind, Except.bind, reduceCtorEq, false_iff, not_exists,
          not_and]
        exact fun _ none => absurd none (by simp)
      | ok enough =>
        simp only [Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          exists_eq_left']
        exact eq_comm

namespace OptimisticStore

variable (store : OptimisticStore preset fork)

/-- The roots that a walk of optimistic blocks reaches from a block, each step to the parent.

A step leaves an optimistic block whose parent root is not zero. -/
inductive OptimisticWalk : Root → Root → Prop where
  /-- The walk may stop at once. -/
  | here (root : Root) : OptimisticWalk root root
  /-- The walk may go from an optimistic block to its parent. -/
  | parent {root last : Root} {block : BeaconBlock preset fork}
      (found : store.blocks[root]? = some block) (optimistic : store.isOptimistic root = true)
      (notGenesis : block.parentRoot ≠ Vector.replicate 32 0)
      (rest : OptimisticWalk block.parentRoot last) : OptimisticWalk root last

/-- The latest verified block is reached through optimistic blocks.

It is known, and it is not optimistic or its parent root is zero. -/
theorem latestVerifiedBlock_spec {root ancestor : Root}
    (found : store.latestVerifiedBlock root = .ok ancestor) :
    store.OptimisticWalk root ancestor ∧ ∃ block, store.blocks[ancestor]? = some block ∧
      (store.isOptimistic ancestor = false ∨ block.parentRoot = Vector.replicate 32 0) := by
  induction root using latestVerifiedBlock.induct (store := store) with
  | case1 root unknown =>
    rw [latestVerifiedBlock, unknown] at found
    simp [throw, throwThe, MonadExceptOf.throw] at found
  | case2 root block known stops =>
    rw [latestVerifiedBlock, known] at found
    simp only [stops, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at found
    subst found
    refine ⟨.here _, block, known, ?_⟩
    simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at stops
    exact stops
  | case3 root block known goes unknown =>
    rw [latestVerifiedBlock, known] at found
    simp only [goes, Bool.false_eq_true, ↓reduceIte] at found
    split at found
    · simp [throw, throwThe, MonadExceptOf.throw] at found
    · simp_all
  | case4 root block known goes parent parentFound lower ih =>
    rw [latestVerifiedBlock, known] at found
    simp only [goes, Bool.false_eq_true, ↓reduceIte] at found
    split at found
    · simp_all
    · rename_i other otherFound
      rw [parentFound, Option.some.injEq] at otherFound
      subst otherFound
      simp only [lower, ↓reduceDIte] at found
      obtain ⟨walk, rest⟩ := ih found
      simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq,
        not_or, Bool.not_eq_false] at goes
      exact ⟨.parent known goes.1 goes.2 walk, rest⟩
  | case5 root block known goes parent parentFound notLower =>
    rw [latestVerifiedBlock, known] at found
    simp only [goes, Bool.false_eq_true, ↓reduceIte] at found
    split at found
    · simp_all
    · rename_i other otherFound
      rw [parentFound, Option.some.injEq] at otherFound
      subst otherFound
      simp only [notLower, ↓reduceDIte] at found
      simp [throw, throwThe, MonadExceptOf.throw] at found

/-- Before Gloas, the latest verified ancestor of a node walks back from its block.

It keeps the status of the node. -/
theorem latestVerifiedAncestor_of_lt_glamsterdam (config : Config) (before : fork < .glamsterdam)
    (node : ForkChoiceNode) :
    store.latestVerifiedAncestor config node =
      (store.latestVerifiedBlock node.root).map
          ({ root := ·, payloadStatus := node.payloadStatus }) := by
  have notGloas : ¬(Fork.glamsterdam ≤ fork) := Nat.not_le_of_lt before
  simp only [latestVerifiedAncestor, notGloas, ↓reduceDIte]
  cases store.latestVerifiedBlock node.root <;> rfl

/-- Before Gloas, the latest verified ancestor is reached through optimistic blocks.

Its block is known, and it is not optimistic or its parent root is zero. -/
theorem latestVerifiedAncestor_spec {config : Config} {node ancestor : ForkChoiceNode}
    (before : fork < .glamsterdam)
    (found : store.latestVerifiedAncestor config node = .ok ancestor) :
    store.OptimisticWalk node.root ancestor.root ∧ ancestor.payloadStatus = node.payloadStatus ∧
      ∃ block, store.blocks[ancestor.root]? = some block ∧
        (store.isOptimistic ancestor.root = false ∨ block.parentRoot = Vector.replicate 32 0) := by
  rw [latestVerifiedAncestor_of_lt_glamsterdam store config before] at found
  cases walked : store.latestVerifiedBlock node.root with
  | error => simp [walked, Except.map] at found
  | ok root =>
    simp only [walked, Except.map, Except.ok.injEq] at found
    subst found
    obtain ⟨walk, rest⟩ := latestVerifiedBlock_spec store walked
    exact ⟨walk, rfl, rest⟩

/-- The chain of a block that is not known fails. -/
private theorem chain_of_unknown {root : Root} (unknown : store.blocks[root]? = none) :
    store.chain root = .error (.unknownBlock root) := by
  rw [chain, unknown]
  rfl

/-- The chain of a known block whose parent is not known is the block alone. -/
private theorem chain_of_parent_unknown {root : Root} {block : BeaconBlock preset fork}
    (known : store.blocks[root]? = some block)
    (unknown : store.blocks[block.parentRoot]? = none) :
    store.chain root = .ok [root] := by
  rw [chain, known]
  dsimp only
  split
  · rfl
  · simp_all

/-- The chain of a known block whose known parent is at a lower slot. -/
private theorem chain_of_lower {root : Root} {block parent : BeaconBlock preset fork}
    (known : store.blocks[root]? = some block)
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    (lower : parent.slot < block.slot) :
    store.chain root = (store.chain block.parentRoot >>= fun rest => pure (root :: rest)) := by
  rw [chain, known]
  dsimp only
  split
  · simp_all
  · rename_i other otherFound
    rw [parentFound, Option.some.injEq] at otherFound
    subst otherFound
    rw [dite_eq_left lower]

/-- The chain of a known block whose known parent is not at a lower slot fails. -/
private theorem chain_of_not_lower {root : Root} {block parent : BeaconBlock preset fork}
    (known : store.blocks[root]? = some block)
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    (notLower : ¬parent.slot < block.slot) :
    store.chain root = .error (.parentSlotNotLower root) := by
  rw [chain, known]
  dsimp only
  split
  · simp_all
  · rename_i other otherFound
    rw [parentFound, Option.some.injEq] at otherFound
    subst otherFound
    rw [dite_eq_right notLower]
    rfl

variable {store} in
/-- The payload chain of a held block can be read when held blocks have held, lower parents.

A held block's known parent must be held and sit at a lower slot. -/
private theorem payloadChain_exists_of_held (held : Root → Prop)
    (lower : ∀ (root : Root) (block parent : BeaconBlock preset fork), held root →
      store.blocks[root]? = some block → store.blocks[block.parentRoot]? = some parent →
        held block.parentRoot ∧ parent.slot < block.slot)
    {root : Root} {block : BeaconBlock preset fork} (isHeld : held root)
    (found : store.blocks[root]? = some block) :
    ∃ roots, store.payloadChain root = .ok roots := by
  -- The chain of a held block exists, by induction on its slot.
  have chainOk : ∀ (n : ℕ) (root : Root) (block : BeaconBlock preset fork),
      block.slot.toNat = n → held root → store.blocks[root]? = some block →
        ∃ roots, store.chain root = .ok roots := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro root block hn isHeld found
    cases parentFound : store.blocks[block.parentRoot]? with
    | none => exact ⟨_, chain_of_parent_unknown store found parentFound⟩
    | some parent =>
      obtain ⟨parentHeld, below⟩ := lower root block parent isHeld found parentFound
      obtain ⟨rest, restOk⟩ := ih parent.slot.toNat
        (hn ▸ UInt64.lt_iff_toNat_lt.mp below) _ parent rfl parentHeld parentFound
      exact ⟨root :: rest, by
        rw [chain_of_lower store found parentFound below, restOk]; rfl⟩
  obtain ⟨roots, rootsOk⟩ := chainOk _ root block rfl isHeld found
  by_cases gloas : .glamsterdam ≤ fork
  · exact ⟨store.payloadsOnChain gloas none roots, by
      simp [payloadChain, rootsOk, gloas, bind, Except.bind, pure, Except.pure]⟩
  · exact ⟨roots, by simp [payloadChain, rootsOk, gloas, bind, Except.bind, pure, Except.pure]⟩

variable {store} in
/-- The payload chain of a known block can be read when each known parent is at a lower slot. -/
theorem payloadChain_exists
    -- Each known parent of a known block is at a lower slot.
    (lower : ∀ (root : Root) (block parent : BeaconBlock preset fork),
      store.blocks[root]? = some block → store.blocks[block.parentRoot]? = some parent →
        parent.slot < block.slot)
    {root : Root} {block : BeaconBlock preset fork} (found : store.blocks[root]? = some block) :
    ∃ roots, store.payloadChain root = .ok roots :=
  payloadChain_exists_of_held (fun _ => True)
    (fun root block parent _ found parentFound =>
      ⟨trivial, lower root block parent found parentFound⟩)
    trivial found

/-- Each root of the chain of a known block is a known block at a slot at most its slot. -/
private theorem chain_slot_le {root : Root} {all : List Root} {block : BeaconBlock preset fork}
    (chained : store.chain root = .ok all) (known : store.blocks[root]? = some block) :
    ∀ other ∈ all, ∃ otherBlock, store.blocks[other]? = some otherBlock ∧
      otherBlock.slot.toNat ≤ block.slot.toNat := by
  induction root using chain.induct (store := store) generalizing all block with
  | case1 root unknown =>
    rw [chain_of_unknown store unknown] at chained
    cases chained
  | case2 root this thisFound unknown =>
    rw [known, Option.some.injEq] at thisFound
    subst thisFound
    rw [chain_of_parent_unknown store known unknown, Except.ok.injEq] at chained
    subst chained
    simp only [List.mem_singleton, forall_eq]
    exact ⟨block, known, Nat.le_refl _⟩
  | case3 root this thisFound parent parentFound lower ih =>
    rw [known, Option.some.injEq] at thisFound
    subst thisFound
    rw [chain_of_lower store known parentFound lower, bind_ok_iff] at chained
    obtain ⟨rest, restOk, chained⟩ := chained
    simp only [pure, Except.pure, Except.ok.injEq] at chained
    subst chained
    intro other mem
    rcases List.mem_cons.mp mem with same | mem
    · subst same
      exact ⟨block, known, Nat.le_refl _⟩
    · obtain ⟨otherBlock, otherFound, le⟩ := ih restOk parentFound other mem
      exact ⟨otherBlock, otherFound,
        Nat.le_trans le (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp lower))⟩
  | case4 root this thisFound parent parentFound notLower =>
    rw [known, Option.some.injEq] at thisFound
    subst thisFound
    rw [chain_of_not_lower store known parentFound notLower] at chained
    cases chained

/-- The chain of a block starts at the block, which is known. -/
private theorem chain_cons {root : Root} {all : List Root} (chained : store.chain root = .ok all) :
    ∃ block tail, store.blocks[root]? = some block ∧ all = root :: tail := by
  cases known : store.blocks[root]? with
  | none =>
    rw [chain_of_unknown store known] at chained
    cases chained
  | some block =>
    cases parentFound : store.blocks[block.parentRoot]? with
    | none =>
      rw [chain_of_parent_unknown store known parentFound, Except.ok.injEq] at chained
      exact ⟨block, [], rfl, chained.symm⟩
    | some parent =>
      by_cases lower : parent.slot < block.slot
      · rw [chain_of_lower store known parentFound lower, bind_ok_iff] at chained
        obtain ⟨rest, _, chained⟩ := chained
        simp only [pure, Except.pure, Except.ok.injEq] at chained
        exact ⟨block, rest, rfl, chained.symm⟩
      · rw [chain_of_not_lower store known parentFound lower] at chained
        cases chained

/-- The chain of a block has no root twice. -/
private theorem chain_nodup {root : Root} {all : List Root} (chained : store.chain root = .ok all) :
    all.Nodup := by
  induction root using chain.induct (store := store) generalizing all with
  | case1 root unknown =>
    rw [chain_of_unknown store unknown] at chained
    cases chained
  | case2 root block known unknown =>
    rw [chain_of_parent_unknown store known unknown, Except.ok.injEq] at chained
    subst chained
    exact List.nodup_singleton _
  | case3 root block known parent parentFound lower ih =>
    rw [chain_of_lower store known parentFound lower, bind_ok_iff] at chained
    obtain ⟨rest, restOk, chained⟩ := chained
    simp only [pure, Except.pure, Except.ok.injEq] at chained
    subst chained
    refine List.nodup_cons.mpr ⟨fun mem => ?_, ih restOk⟩
    obtain ⟨other, otherFound, le⟩ := chain_slot_le store restOk parentFound root mem
    rw [known, Option.some.injEq] at otherFound
    subst otherFound
    exact absurd (UInt64.lt_iff_toNat_lt.mp lower) (Nat.not_lt_of_le le)
  | case4 root block known parent parentFound notLower =>
    rw [chain_of_not_lower store known parentFound notLower] at chained
    cases chained

/-- The chain of a block, from one of its roots on, is the chain of that root. -/
private theorem chain_suffix {root middle : Root} {all : List Root}
    (chained : store.chain root = .ok all) (member : middle ∈ all) :
    ∃ before rest, store.chain middle = .ok rest ∧ all = before ++ rest := by
  induction root using chain.induct (store := store) generalizing all with
  | case1 root unknown =>
    rw [chain_of_unknown store unknown] at chained
    cases chained
  | case2 root block known unknown =>
    have same := chained
    rw [chain_of_parent_unknown store known unknown, Except.ok.injEq] at same
    subst same
    rw [List.mem_singleton] at member
    subst member
    exact ⟨[], _, chained, rfl⟩
  | case3 root block known parent parentFound lower ih =>
    have same := chained
    rw [chain_of_lower store known parentFound lower, bind_ok_iff] at same
    obtain ⟨rest, restOk, same⟩ := same
    simp only [pure, Except.pure, Except.ok.injEq] at same
    subst same
    rcases List.mem_cons.mp member with here | below
    · subst here
      exact ⟨[], _, chained, rfl⟩
    · obtain ⟨before, after, afterOk, split⟩ := ih restOk below
      exact ⟨root :: before, after, afterOk, by rw [split, List.cons_append]⟩
  | case4 root block known parent parentFound notLower =>
    rw [chain_of_not_lower store known parentFound notLower] at chained
    cases chained

variable {store} in
/-- A root is in the chain of another exactly when that other root descends from it.

The two stores must hold the same blocks. -/
theorem mem_chain_iff_isAncestor {forkChoice : Store preset fork}
    (same : store.blocks = forkChoice.blocks) {root first : Root} {all : List Root}
    (chained : store.chain root = .ok all) :
    first ∈ all ↔ forkChoice.isAncestor { root } { root := first } = .ok true := by
  induction root using chain.induct (store := store) generalizing all with
  | case1 root unknown =>
    rw [chain_of_unknown store unknown] at chained
    cases chained
  | case2 root block known unknown =>
    rw [chain_of_parent_unknown store known unknown, Except.ok.injEq] at chained
    subst chained
    rw [same] at known unknown
    constructor
    · intro member
      rw [List.mem_singleton.mp member]
      exact Store.isAncestor_self known
    · intro descends
      by_cases here : root = first
      · rw [here]
        exact List.mem_singleton_self _
      -- A block that descends from another root has a known parent, and this one has none.
      obtain ⟨parent, parentKnown, -⟩ := Store.isAncestor_parentRoot_of_ne known descends here
      rw [unknown] at parentKnown
      cases parentKnown
  | case3 root block known parent parentFound lower ih =>
    rw [chain_of_lower store known parentFound lower, bind_ok_iff] at chained
    obtain ⟨rest, restOk, chained⟩ := chained
    simp only [pure, Except.pure, Except.ok.injEq] at chained
    subst chained
    rw [same] at known parentFound
    rw [List.mem_cons, ih restOk]
    constructor
    · rintro (here | descends)
      · rw [here]
        exact Store.isAncestor_self known
      · exact Store.isAncestor_of_parent known parentFound lower descends
    · intro descends
      by_cases here : first = root
      · exact .inl here
      -- Another root that the block descends from is one its parent descends from.
      obtain ⟨-, -, -, up⟩ := Store.isAncestor_parentRoot_of_ne known descends (Ne.symm here)
      exact .inr up
  | case4 root block known parent parentFound notLower =>
    rw [chain_of_not_lower store known parentFound notLower] at chained
    cases chained

/-- The filter of a chain keeps some of its roots, in their order. -/
private theorem payloadsOnChain_sublist (gloas : .glamsterdam ≤ fork) (expected : Option Hash32)
    (roots : List Root) : (store.payloadsOnChain gloas expected roots).Sublist roots := by
  induction roots generalizing expected with
  | nil => exact List.Sublist.slnil
  | cons root rest ih =>
    unfold payloadsOnChain
    split
    · exact (ih expected).cons root
    · dsimp only
      split
      · exact (ih _).cons_cons root
      · exact (ih expected).cons root

/-- From no expected hash, the filter keeps the first root when it is a known block. -/
private theorem payloadsOnChain_none_cons (gloas : .glamsterdam ≤ fork) {root : Root}
    {block : BeaconBlock preset fork} (known : store.blocks[root]? = some block)
    (rest : List Root) :
    store.payloadsOnChain gloas none (root :: rest) =
      root :: store.payloadsOnChain gloas
        (some (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash) rest := by
  simp [payloadsOnChain, known]

/-- Each root that the filter keeps first, from an expected hash, has a bid naming that hash. -/
private theorem payloadsOnChain_some_head (gloas : .glamsterdam ≤ fork) {hash : Hash32}
    {roots kept : List Root} {first : Root}
    (filtered : store.payloadsOnChain gloas (some hash) roots = first :: kept) :
    ∃ block, store.blocks[first]? = some block ∧
      (block.body.signedExecutionPayloadBid gloas).message.blockHash = hash := by
  induction roots with
  | nil => simp [payloadsOnChain] at filtered
  | cons root rest ih =>
    unfold payloadsOnChain at filtered
    split at filtered
    · exact ih filtered
    · rename_i block known
      dsimp only at filtered
      split at filtered
      · rename_i named
        simp only [List.cons.injEq] at filtered
        obtain ⟨rfl, -⟩ := filtered
        simp only [Option.all_some, beq_iff_eq] at named
        exact ⟨block, known, named.symm⟩
      · exact ih filtered

/-- When the filter keeps a root that a list holds once, it goes on as from that root alone. -/
private theorem payloadsOnChain_split
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {root : Root} {block : BeaconBlock preset fork}
    -- The block of `root` is known.
    (known : store.blocks[root]? = some block)
    -- The roots before and after `root` in the list.
    {before after : List Root}
    -- The list holds no root twice.
    (distinct : (before ++ root :: after).Nodup)
    -- The hash that the first kept payload must have, if any.
    (expected : Option Hash32)
    -- The filter keeps `root`.
    (member : root ∈ store.payloadsOnChain gloas expected (before ++ root :: after)) :
    -- The filter gives some roots `kept`, then `root`, then the filter of the roots after it.
    ∃ kept, store.payloadsOnChain gloas expected (before ++ root :: after) =
      -- That last filter expects the parent block hash of the bid of the block.
      kept ++ root :: store.payloadsOnChain gloas
        (some (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash) after := by
  induction before generalizing expected with
  | nil =>
    refine ⟨[], ?_⟩
    simp only [List.nil_append] at distinct member ⊢
    simp only [payloadsOnChain, known] at member ⊢
    split at member
    · rename_i named
      simp only [named, ↓reduceIte]
    · exact absurd ((payloadsOnChain_sublist store gloas _ _).subset member)
        (List.nodup_cons.mp distinct).1
  | cons first before ih =>
    simp only [List.cons_append] at distinct member ⊢
    have rest := (List.nodup_cons.mp distinct).2
    cases firstFound : store.blocks[first]? with
    | none =>
      simp only [payloadsOnChain, firstFound] at member ⊢
      exact ih rest expected member
    | some firstBlock =>
      simp only [payloadsOnChain, firstFound] at member ⊢
      split at member
      · rename_i named
        simp only [named, ↓reduceIte]
        rcases List.mem_cons.mp member with same | member
        · subst same
          exact absurd (by simp) (List.nodup_cons.mp distinct).1
        · obtain ⟨kept, split⟩ := ih rest _ member
          exact ⟨first :: kept, by rw [split, List.cons_append]⟩
      · rename_i named
        simp only [named, ↓reduceIte, Bool.false_eq_true]
        exact ih rest expected member

/-- Before Gloas, the payload chain of a block is its chain. -/
theorem payloadChain_of_lt_glamsterdam (before : fork < .glamsterdam) (root : Root) :
    store.payloadChain root = store.chain root := by
  have notGloas : ¬(Fork.glamsterdam ≤ fork) := Nat.not_le_of_lt before
  simp only [payloadChain, notGloas, ↓reduceDIte]
  cases store.chain root <;> rfl

/-- From Gloas, the payload chain of a block is its chain, filtered from no expected hash.

It keeps the ancestors whose payload the chain builds on, linked by their bids. -/
theorem payloadChain_of_glamsterdam (gloas : .glamsterdam ≤ fork) (root : Root) :
    store.payloadChain root = (store.payloadsOnChain gloas none ·) <$> store.chain root := by
  simp only [payloadChain, gloas, ↓reduceDIte]
  cases store.chain root <;> rfl

/-- From Gloas, a payload chain is the filter of the chain of its block from no expected hash. -/
private theorem payloadChain_ok_of_glamsterdam (gloas : .glamsterdam ≤ fork) {root : Root}
    {roots : List Root} (walked : store.payloadChain root = .ok roots) :
    ∃ all, store.chain root = .ok all ∧ roots = store.payloadsOnChain gloas none all := by
  rw [payloadChain_of_glamsterdam store gloas] at walked
  cases chained : store.chain root with
  | error => simp [chained, Functor.map, Except.map] at walked
  | ok all =>
    simp only [chained, Functor.map, Except.map, Except.ok.injEq] at walked
    exact ⟨all, rfl, walked.symm⟩

/-- A payload chain keeps some roots of the chain of its block, in their order. -/
theorem payloadChain_sublist {root : Root} {roots : List Root}
    (walked : store.payloadChain root = .ok roots) :
    ∃ all, store.chain root = .ok all ∧ roots.Sublist all := by
  by_cases gloas : Fork.glamsterdam ≤ fork
  · obtain ⟨all, chained, rfl⟩ := payloadChain_ok_of_glamsterdam store gloas walked
    exact ⟨all, chained, payloadsOnChain_sublist store gloas none all⟩
  · rw [payloadChain_of_lt_glamsterdam store (Nat.lt_of_not_le gloas)] at walked
    exact ⟨roots, walked, List.Sublist.refl _⟩

/-- The payload chain of a block starts at the block. -/
theorem payloadChain_head? {root : Root} {roots : List Root}
    (walked : store.payloadChain root = .ok roots) : roots.head? = some root := by
  by_cases gloas : Fork.glamsterdam ≤ fork
  · obtain ⟨all, chained, rfl⟩ := payloadChain_ok_of_glamsterdam store gloas walked
    obtain ⟨block, tail, known, rfl⟩ := chain_cons store chained
    rw [payloadsOnChain_none_cons store gloas known]
    rfl
  · rw [payloadChain_of_lt_glamsterdam store (Nat.lt_of_not_le gloas)] at walked
    obtain ⟨block, tail, known, rfl⟩ := chain_cons store walked
    rfl

/-- Each root that the filter keeps builds on the payload of the next one it keeps. -/
private theorem payloadsOnChain_links (gloas : .glamsterdam ≤ fork) (expected : Option Hash32)
    (roots : List Root) (i : Nat)
    (next : i + 1 < (store.payloadsOnChain gloas expected roots).length) :
    store.PayloadLink (store.payloadsOnChain gloas expected roots)[i]
      (store.payloadsOnChain gloas expected roots)[i + 1] := by
  suffices key : ∀ kept, store.payloadsOnChain gloas expected roots = kept →
      ∀ i (next : i + 1 < kept.length), store.PayloadLink kept[i] kept[i + 1] from
    key _ rfl i next
  intro kept filtered
  clear next
  induction roots generalizing expected kept with
  | nil =>
    simp only [payloadsOnChain] at filtered
    subst filtered
    intro step next
    simp at next
  | cons root rest ih =>
    cases known : store.blocks[root]? with
    | none =>
      simp only [payloadsOnChain, known] at filtered
      exact ih expected kept filtered
    | some block =>
      simp only [payloadsOnChain, known] at filtered
      split at filtered
      · rename_i named
        subst filtered
        intro step next
        cases step with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          generalize later : store.payloadsOnChain gloas _ rest = after at next ⊢
          match after, later with
          | first :: _, later =>
            obtain ⟨parent, parentFound, hash⟩ := payloadsOnChain_some_head store gloas later
            refine ⟨block, parent, known, parentFound, ?_⟩
            simp [Store.parentPayloadStatus, gloas, hash]
        | succ step =>
          simp only [List.getElem_cons_succ]
          exact ih _ _ rfl step (by simpa using next)
      · exact ih expected kept filtered

/-- From Gloas, each root of a payload chain builds on the payload of the next one. -/
theorem payloadChain_links (gloas : .glamsterdam ≤ fork) {root : Root} {roots : List Root}
    (walked : store.payloadChain root = .ok roots) (i : Nat) (next : i + 1 < roots.length) :
    store.PayloadLink roots[i] roots[i + 1] := by
  obtain ⟨all, _, rfl⟩ := payloadChain_ok_of_glamsterdam store gloas walked
  exact payloadsOnChain_links store gloas none all i next

/-- From Gloas, the parent of a block is on its payload chain exactly when it builds on its payload.

The fork choice then sees the parent as full. -/
theorem parentRoot_mem_payloadChain_iff (gloas : .glamsterdam ≤ fork) {root : Root}
    {roots : List Root} {block parent : BeaconBlock preset fork}
    (found : store.blocks[root]? = some block)
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    (walked : store.payloadChain root = .ok roots) :
    block.parentRoot ∈ roots ↔ Store.parentPayloadStatus block parent = .full := by
  obtain ⟨all, chained, rfl⟩ := payloadChain_ok_of_glamsterdam store gloas walked
  by_cases lower : parent.slot < block.slot
  · rw [chain_of_lower store found parentFound lower, bind_ok_iff] at chained
    obtain ⟨rest, restOk, chained⟩ := chained
    simp only [pure, Except.pure, Except.ok.injEq] at chained
    subst chained
    obtain ⟨parent', tail, parentFound', rfl⟩ := chain_cons store restOk
    have distinct := chain_nodup store restOk
    rw [payloadsOnChain_none_cons store gloas found]
    simp only [payloadsOnChain, parentFound]
    simp only [Store.parentPayloadStatus, gloas, dite_true]
    by_cases named : (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (parent.body.signedExecutionPayloadBid gloas).message.blockHash
    · simp [named]
    · simp only [Option.all_some, named, beq_iff_eq, ↓reduceIte,
        reduceCtorEq, iff_false, List.mem_cons, not_or]
      refine ⟨fun same => ?_, fun member => ?_⟩
      · rw [same, found, Option.some.injEq] at parentFound
        subst parentFound
        exact Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp lower)
      · exact (List.nodup_cons.mp distinct).1
          ((payloadsOnChain_sublist store gloas _ tail).subset member)
  · rw [chain_of_not_lower store found parentFound lower] at chained
    cases chained

/-- Dropping the roots that fail a test leaves nothing when no root passes it. -/
private theorem dropWhile_not_of_find?_eq_none {test : Root → Bool} {roots : List Root}
    (missing : roots.find? test = none) : (roots.dropWhile fun root => !test root) = [] := by
  -- Every root fails the test, so the whole list is dropped.
  have dropped : ((roots ++ []).dropWhile fun root => !test root) = [] :=
    List.dropWhile_append_of_pos fun root member => by
      simpa using List.find?_eq_none.mp missing root member
  simpa using dropped

/-- Dropping the roots that fail a test leaves the first root that passes it and the rest. -/
private theorem dropWhile_not_of_find?_eq_some {test : Root → Bool} {roots : List Root}
    {first : Root} (search : roots.find? test = some first) :
    ∃ before after, roots = before ++ first :: after ∧
      (roots.dropWhile fun root => !test root) = first :: after := by
  -- The roots before the first passing one all fail the test, so they are dropped.
  obtain ⟨passed, before, after, split, failed⟩ := List.find?_eq_some_iff_append.mp search
  refine ⟨before, after, split, ?_⟩
  rw [split, List.dropWhile_append_of_pos fun root member => by simpa using failed root member,
    List.dropWhile_cons_of_neg (by simpa using passed)]

/-- In a list without repeated roots, what follows a root is fixed by the list. -/
private theorem suffix_eq_of_nodup {middle : Root} {before after other rest : List Root}
    (distinct : (before ++ middle :: after).Nodup)
    (same : before ++ middle :: after = other ++ middle :: rest) : after = rest := by
  induction before generalizing other with
  | nil =>
    cases other with
    | nil => simpa using same
    | cons first other =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact absurd (by simp) (List.nodup_cons.mp distinct).1
  | cons first before ih =>
    cases other with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at same
      obtain ⟨rfl, -⟩ := same
      exact absurd (by simp) (List.nodup_cons.mp distinct).1
    | cons second other =>
      simp only [List.cons_append, List.cons.injEq] at same
      exact ih (List.nodup_cons.mp distinct).2 same.2

/-- From an expected hash, the filter skips the roots before the first whose bid names it. -/
private theorem payloadsOnChain_some (gloas : .glamsterdam ≤ fork) (hash : Hash32)
    (roots : List Root) :
    store.payloadsOnChain gloas (some hash) roots = store.payloadsOnChain gloas none
      (roots.dropWhile fun ancestor => !(store.blocks[ancestor]?).any fun known =>
        (known.body.signedExecutionPayloadBid gloas).message.blockHash == hash) := by
  induction roots with
  | nil => rfl
  | cons root rest ih =>
    cases known : store.blocks[root]? with
    | none => simpa [payloadsOnChain, known] using ih
    | some block =>
      by_cases named : (block.body.signedExecutionPayloadBid gloas).message.blockHash = hash
      · simp [payloadsOnChain, known, named]
      · simpa [payloadsOnChain, known, named, Ne.symm named] using ih

/-- From Gloas, a block's payload chain goes on at the first root of its chain that it names. -/
private theorem payloadChain_eq_cons
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The root, its block and the ancestors on its chain.
    {root : Root} {block : BeaconBlock preset fork} {all : List Root}
    -- The block of `root` is known.
    (found : store.blocks[root]? = some block)
    -- The chain of `root` is `root`, then `all`.
    (chained : store.chain root = .ok (root :: all)) :
    -- The payload chain of `root` is `root`, then what follows.
    store.payloadChain root = .ok (root ::
      -- What follows depends on the first ancestor whose bid names the hash the block builds on.
      match all.find? (fun ancestor => (store.blocks[ancestor]?).any fun known =>
          (known.body.signedExecutionPayloadBid gloas).message.blockHash ==
            (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash) with
      -- Without such an ancestor, nothing follows.
      | none => []
      -- With such an ancestor, its payload chain follows, or nothing when that fails.
      | some next => (store.payloadChain next).toOption.getD []) := by
  rw [payloadChain_of_glamsterdam store gloas, chained]
  show Except.ok (store.payloadsOnChain gloas none (root :: all)) = _
  rw [payloadsOnChain_none_cons store gloas found, payloadsOnChain_some store gloas]
  congr 2
  split
  · rename_i missing
    rw [dropWhile_not_of_find?_eq_none missing]
    rfl
  · rename_i next search
    obtain ⟨before, after, split, dropped⟩ := dropWhile_not_of_find?_eq_some search
    rw [dropped]
    have member : next ∈ root :: all := by simp [split]
    obtain ⟨other, rest, restOk, whole⟩ := chain_suffix store chained member
    obtain ⟨nextBlock, tail, -, rfl⟩ := chain_cons store restOk
    have distinct := chain_nodup store chained
    rw [split, ← List.cons_append] at distinct whole
    rw [suffix_eq_of_nodup distinct whole, payloadChain_of_glamsterdam store gloas, restOk]
    rfl

/-- From Gloas, the payload chain of a block goes on at the first ancestor that its bid names. -/
theorem payloadChain_of_find?_some
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The root, the ancestor `next`, the block and the ancestors on the chain.
    {root next : Root} {block : BeaconBlock preset fork} {all : List Root}
    -- The block of `root` is known.
    (found : store.blocks[root]? = some block)
    -- The chain of `root` is `root`, then `all`.
    (chained : store.chain root = .ok (root :: all))
    -- The first root of `all` whose bid names the block hash that the block builds on is `next`.
    (named : all.find? (store.namesBlockHash gloas
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash) = some next) :
    -- The block of `next` is known.
    ∃ nextBlock rest, store.blocks[next]? = some nextBlock ∧
      -- The chain of `next` is `next`, then `rest`.
      store.chain next = .ok (next :: rest) ∧
      -- The payload chain of `next` is found, as `tail`.
      ∃ tail, store.payloadChain next = .ok tail ∧
        -- The payload chain of `root` is `root`, then `tail`.
        store.payloadChain root = .ok (root :: tail) := by
  have member : next ∈ root :: all := List.mem_cons_of_mem _ (List.mem_of_find?_eq_some named)
  obtain ⟨-, rest, restOk, -⟩ := chain_suffix store chained member
  obtain ⟨nextBlock, tail, nextFound, rfl⟩ := chain_cons store restOk
  have walked :
      store.payloadChain next = .ok (store.payloadsOnChain gloas none (next :: tail)) := by
    rw [payloadChain_of_glamsterdam store gloas, restOk]
    rfl
  refine ⟨nextBlock, tail, nextFound, restOk, _, walked, ?_⟩
  have cons := payloadChain_eq_cons store gloas found chained
  rw [show all.find? (fun ancestor => (store.blocks[ancestor]?).any fun known =>
      (known.body.signedExecutionPayloadBid gloas).message.blockHash ==
        (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash) = some next
    from named] at cons
  rw [cons]
  simp only [walked]
  rfl

/-- From Gloas, the payload chain of a block is the block alone when no ancestor is named.

No root of the chain below the block has a bid that names the parent block hash of the block. -/
theorem payloadChain_of_find?_none (gloas : .glamsterdam ≤ fork) {root : Root}
    {block : BeaconBlock preset fork} {all : List Root}
    (found : store.blocks[root]? = some block) (chained : store.chain root = .ok (root :: all))
    (unnamed : all.find? (store.namesBlockHash gloas
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash) = none) :
    store.payloadChain root = .ok [root] := by
  have cons := payloadChain_eq_cons store gloas found chained
  rw [show all.find? (fun ancestor => (store.blocks[ancestor]?).any fun known =>
      (known.body.signedExecutionPayloadBid gloas).message.blockHash ==
        (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash) = none
    from unnamed] at cons
  exact cons

/-- The payload chain of a block, from one of its roots on, is the payload chain of that root.

So a payload that builds on a payload of the chain also builds on every payload below it. -/
theorem payloadChain_suffix {root middle : Root} {roots : List Root}
    (walked : store.payloadChain root = .ok roots) (member : middle ∈ roots) :
    ∃ before rest, store.payloadChain middle = .ok rest ∧ roots = before ++ rest := by
  by_cases gloas : Fork.glamsterdam ≤ fork
  · obtain ⟨all, chained, rfl⟩ := payloadChain_ok_of_glamsterdam store gloas walked
    have inAll := (payloadsOnChain_sublist store gloas none all).subset member
    obtain ⟨before, rest, restOk, split⟩ := chain_suffix store chained inAll
    obtain ⟨middleBlock, tail, middleFound, rfl⟩ := chain_cons store restOk
    have distinct := chain_nodup store chained
    subst split
    obtain ⟨kept, filtered⟩ :=
      payloadsOnChain_split store gloas middleFound distinct none member
    refine ⟨kept, _, ?_, filtered⟩
    rw [payloadChain_of_glamsterdam store gloas, restOk,
      ← payloadsOnChain_none_cons store gloas middleFound]
    rfl
  · rw [payloadChain_of_lt_glamsterdam store (Nat.lt_of_not_le gloas)] at walked ⊢
    exact chain_suffix store walked member

/-- A root on the payload chain of a root on the payload chain of a block is on the latter. -/
theorem mem_payloadChain_trans {root middle last : Root} {roots rest : List Root}
    (walked : store.payloadChain root = .ok roots) (member : middle ∈ roots)
    (inner : store.payloadChain middle = .ok rest) (onInner : last ∈ rest) : last ∈ roots := by
  obtain ⟨before, after, afterOk, split⟩ := payloadChain_suffix store walked member
  rw [inner, Except.ok.injEq] at afterOk
  subst afterOk split
  exact List.mem_append_right before onInner

/-- From Gloas, the latest verified ancestor of a node walks the nodes of the fork choice. -/
theorem latestVerifiedAncestor_of_glamsterdam (config : Config) (gloas : .glamsterdam ≤ fork)
    (node : ForkChoiceNode) :
    store.latestVerifiedAncestor config node = store.latestVerifiedNode config gloas node := by
  simp only [latestVerifiedAncestor, gloas, ↓reduceDIte]

/-- The latest verified block of a known block that is not optimistic is the block itself. -/
private theorem latestVerifiedBlock_of_not_optimistic {root : Root}
    {block : BeaconBlock preset fork} (found : store.blocks[root]? = some block)
    (verified : store.isOptimistic root = false) :
    store.latestVerifiedBlock root = .ok root := by
  rw [latestVerifiedBlock]
  split
  · simp_all
  · simp [verified, pure, Except.pure]

/-- The walk by root from a known block ends at a known block at no higher slot. -/
private theorem latestVerifiedBlock_slot_le {root ancestor : Root} {start : BeaconBlock preset fork}
    (known : store.blocks[root]? = some start)
    (walked : store.latestVerifiedBlock root = .ok ancestor) :
    ∃ block, store.blocks[ancestor]? = some block ∧ block.slot ≤ start.slot := by
  induction root using latestVerifiedBlock.induct (store := store) generalizing start with
  | case1 root unknown => simp_all
  | case2 root block found stops =>
    rw [latestVerifiedBlock, found] at walked
    simp only [stops, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at walked
    subst walked
    rw [found, Option.some.injEq] at known
    subst known
    exact ⟨block, found, UInt64.le_refl _⟩
  | case3 root block found goes unknown =>
    rw [latestVerifiedBlock, found] at walked
    simp only [goes, Bool.false_eq_true, ↓reduceIte] at walked
    split at walked
    · simp [throw, throwThe, MonadExceptOf.throw] at walked
    · simp_all
  | case4 root block found goes parent parentFound lower ih =>
    rw [latestVerifiedBlock, found] at walked
    simp only [goes, Bool.false_eq_true, ↓reduceIte] at walked
    split at walked
    · simp_all
    · rename_i other otherFound
      rw [parentFound, Option.some.injEq] at otherFound
      subst otherFound
      simp only [lower, ↓reduceDIte] at walked
      rw [found, Option.some.injEq] at known
      subst known
      obtain ⟨reached, reachedFound, below⟩ := ih parentFound walked
      exact ⟨reached, reachedFound, UInt64.le_trans below (UInt64.le_of_lt lower)⟩
  | case5 root block found goes parent parentFound notLower =>
    rw [latestVerifiedBlock, found] at walked
    simp only [goes, Bool.false_eq_true, ↓reduceIte] at walked
    split at walked
    · simp_all
    · rename_i other otherFound
      rw [parentFound, Option.some.injEq] at otherFound
      subst otherFound
      simp [notLower, throw, throwThe, MonadExceptOf.throw] at walked

/-- A block at no higher slot than another is at a fork no later. -/
private theorem blockFork_le_of_slot_le (config : Config) {earlier later : BeaconBlock preset fork}
    (le : earlier.slot ≤ later.slot) : blockFork config earlier ≤ blockFork config later :=
  Config.consensusForkAtEpoch_mono (UInt64.le_iff_toNat_le.mpr (by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
    exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp le)))

/-- From Gloas, the walk from a node of a known block before Gloas walks on by root.

It keeps the status of the node, as the walk before Gloas does. -/
theorem latestVerifiedNode_of_blockFork_lt {config : Config} (gloas : .glamsterdam ≤ fork)
    {node : ForkChoiceNode} {block : BeaconBlock preset fork}
    (found : store.blocks[node.root]? = some block)
    (early : blockFork config block < .glamsterdam) :
    store.latestVerifiedNode config gloas node =
      (store.latestVerifiedBlock node.root).map
        ({ root := ·, payloadStatus := node.payloadStatus }) := by
  rw [latestVerifiedNode]
  split
  · simp_all
  · rename_i other otherFound
    rw [found, Option.some.injEq] at otherFound
    subst otherFound
    simp only [early, ↓reduceIte]
    cases store.latestVerifiedBlock node.root <;> rfl

/-- From Gloas, the latest verified node has a known block, and is verified or of genesis.

For a block from Gloas it reads its node.

Of genesis it is pending, or builds on a payload that is not optimistic or of unknown status.

Else its block is before Gloas, and the walk by root ended at it.

It keeps the status of a node before Gloas, or is pending.

Its root is not optimistic, or its parent root is zero. -/
theorem latestVerifiedNode_spec {config : Config} (gloas : .glamsterdam ≤ fork)
    {node ancestor : ForkChoiceNode}
    -- The walk from the node ends at the ancestor.
    (found : store.latestVerifiedNode config gloas node = .ok ancestor) :
    ∃ block, store.blocks[ancestor.root]? = some block ∧
      -- The block is from Gloas, by its epoch, and its node ends the walk.
      ((.glamsterdam ≤ blockFork config block ∧
        (store.isNodeOptimistic config gloas ancestor = .ok false ∨
          block.parentRoot = Vector.replicate 32 0 ∧ (ancestor.payloadStatus = .pending ∨
            (store.parentPayloadOptimistic? config gloas block).getD false = false))) ∨
      -- Or the block is before Gloas, by its epoch, and the walk by root ended at it.
      (blockFork config block < .glamsterdam ∧
        -- The answer keeps the status of a node of a block before Gloas, or is pending.
        ((∃ start, store.blocks[node.root]? = some start ∧
            blockFork config start < .glamsterdam ∧
            ancestor.payloadStatus = node.payloadStatus) ∨
          ancestor.payloadStatus = .pending) ∧
        -- The block is not optimistic, or its parent root is zero.
        (store.isOptimistic ancestor.root = false ∨
          block.parentRoot = Vector.replicate 32 0))) := by
  induction node using latestVerifiedNode.induct (store := store) (config := config)
    (gloas := gloas) generalizing ancestor with
  | case1 node nf =>
    rw [latestVerifiedNode] at found
    split at found <;> simp_all [throw, throwThe, MonadExceptOf.throw]
  | case2 node block nf early =>
    rw [latestVerifiedNode_of_blockFork_lt store gloas nf early] at found
    cases walked : store.latestVerifiedBlock node.root with
    | error => simp [walked, Except.map] at found
    | ok root =>
      simp only [walked, Except.map, Except.ok.injEq] at found
      subst found
      obtain ⟨-, reached, known, ends⟩ := latestVerifiedBlock_spec store walked
      obtain ⟨other, otherKnown, below⟩ := latestVerifiedBlock_slot_le store nf walked
      rw [known, Option.some.injEq] at otherKnown
      subst otherKnown
      exact ⟨reached, known, Or.inr ⟨Nat.lt_of_le_of_lt
        (blockFork_le_of_slot_le config below) early, Or.inl ⟨block, nf, early, rfl⟩, ends⟩⟩
  | case3 node block nf notEarly bid h =>
    rw [latestVerifiedNode] at found
    split at found
    · simp_all
    · rename_i other otherFound
      rw [nf, Option.some.injEq] at otherFound
      subst otherFound
      have verified : store.isNodeOptimistic config gloas node = .ok false := by
        simp_all [isNodeOptimistic, bid, pure, Except.pure]
      simp only [notEarly, ↓reduceIte] at found
      split_ifs at found with stops
      · cases found
        exact ⟨block, nf, Or.inl ⟨Nat.not_lt.mp notEarly, Or.inl verified⟩⟩
      · exact absurd h stops
  | case4 node block nf notEarly bid h genesis =>
    rw [latestVerifiedNode] at found
    split at found
    · simp_all
    · rename_i other otherFound
      rw [nf, Option.some.injEq] at otherFound
      subst otherFound
      simp only [notEarly, genesis, ↓reduceIte, pure, Except.pure] at found
      split_ifs at found with first stays
      · exact absurd first h
      · cases found
        exact ⟨block, nf, Or.inl ⟨Nat.not_lt.mp notEarly,
          Or.inr ⟨genesis, Or.inr (by simpa using stays.2)⟩⟩⟩
      · cases found
        exact ⟨block, nf, Or.inl ⟨Nat.not_lt.mp notEarly, Or.inr ⟨genesis, Or.inl rfl⟩⟩⟩
  | case5 node block nf notEarly bid h genesis unknown =>
    rw [latestVerifiedNode] at found
    split at found
    · simp_all
    · rename_i other otherFound
      rw [nf, Option.some.injEq] at otherFound
      subst otherFound
      have notVerified : ¬(node.payloadStatus = .full ∧ (!store.isOptimisticPayload gloas
          (block.body.signedExecutionPayloadBid gloas).message.blockHash) = true) := h
      simp only [notEarly, notVerified, genesis, unknown, ↓reduceIte] at found
      simp [throw, throwThe, MonadExceptOf.throw] at found
  | case6 node block nf notEarly bid h genesis verified =>
    rw [latestVerifiedNode] at found
    split at found
    · simp_all
    · rename_i other otherFound
      rw [nf, Option.some.injEq] at otherFound
      subst otherFound
      have notVerified : ¬(node.payloadStatus = .full ∧ (!store.isOptimisticPayload gloas
          (block.body.signedExecutionPayloadBid gloas).message.blockHash) = true) := h
      simp only [notEarly, notVerified, genesis, verified, ↓reduceIte, pure, Except.pure] at found
      have current := Except.ok.inj found
      subst current
      refine ⟨block, ?_, Or.inl ⟨Nat.not_lt.mp notEarly, Or.inl ?_⟩⟩
      · by_cases full : node.payloadStatus = .full <;> simp [full, nf]
      · by_cases full : node.payloadStatus = .full
        · simp_all [isNodeOptimistic, pure, Except.pure]
        · cases status : node.payloadStatus <;>
            simp_all [isNodeOptimistic, pure, Except.pure]
  | case7 node block nf notEarly bid h genesis optimistic pf =>
    rw [latestVerifiedNode] at found
    split at found
    · simp_all
    · rename_i other otherFound
      rw [nf, Option.some.injEq] at otherFound
      subst otherFound
      have notVerified : ¬(node.payloadStatus = .full ∧ (!store.isOptimisticPayload gloas
          (block.body.signedExecutionPayloadBid gloas).message.blockHash) = true) := h
      simp only [notEarly, notVerified, genesis, optimistic, ↓reduceIte] at found
      split at found
      all_goals simp_all [throw, throwThe, MonadExceptOf.throw]
  | case8 node block nf notEarly bid h genesis optimistic parent pf lower ih =>
    rw [latestVerifiedNode] at found
    split at found
    · simp_all
    · rename_i other otherFound
      rw [nf, Option.some.injEq] at otherFound
      subst otherFound
      have notVerified : ¬(node.payloadStatus = .full ∧ (!store.isOptimisticPayload gloas
          (block.body.signedExecutionPayloadBid gloas).message.blockHash) = true) := h
      simp only [notEarly, notVerified, genesis, optimistic, ↓reduceIte] at found
      split at found
      · simp_all
      · rename_i other otherFound
        rw [pf, Option.some.injEq] at otherFound
        subst otherFound
        simp only [lower, ↓reduceDIte] at found
        obtain ⟨reached, known, ends⟩ := ih found
        refine ⟨reached, known, ends.imp_right fun ⟨early, status, stops⟩ =>
          ⟨early, Or.inr ?_, stops⟩⟩
        rcases status with ⟨start, startFound, startEarly, same⟩ | pending
        · rw [pf, Option.some.injEq] at startFound
          subst startFound
          simpa [startEarly] using same
        · exact pending
  | case9 node block nf notEarly bid h genesis optimistic parent pf lower =>
    rw [latestVerifiedNode] at found
    split at found
    · simp_all
    · rename_i other otherFound
      rw [nf, Option.some.injEq] at otherFound
      subst otherFound
      have notVerified : ¬(node.payloadStatus = .full ∧ (!store.isOptimisticPayload gloas
          (block.body.signedExecutionPayloadBid gloas).message.blockHash) = true) := h
      simp only [notEarly, notVerified, genesis, optimistic, ↓reduceIte] at found
      split at found
      · simp_all
      · rename_i other otherFound
        rw [pf, Option.some.injEq] at otherFound
        subst otherFound
        simp only [lower, ↓reduceDIte] at found
        simp [throw, throwThe, MonadExceptOf.throw] at found

/-- From Gloas, a node that is not optimistic, by the fork of its block, ends the walk at once. -/
theorem latestVerifiedNode_of_not_optimistic {config : Config} (gloas : .glamsterdam ≤ fork)
    {node : ForkChoiceNode} (verified : store.isNodeOptimisticAtFork config node = .ok false) :
    store.latestVerifiedNode config gloas node = .ok node := by
  cases found : store.blocks[node.root]? with
  | none =>
    simp [isNodeOptimisticAtFork, isNodeOptimistic, gloas, found, throw, throwThe,
      MonadExceptOf.throw] at verified
  | some block =>
    by_cases early : blockFork config block < .glamsterdam
    · simp only [isNodeOptimisticAtFork, gloas, ↓reduceDIte, found, Option.any_some,
        decide_eq_true early, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at verified
      rw [latestVerifiedNode_of_blockFork_lt store gloas found early,
        latestVerifiedBlock_of_not_optimistic store found verified]
      rfl
    · simp only [isNodeOptimisticAtFork, gloas, ↓reduceDIte, found, Option.any_some,
        decide_eq_false early, Bool.false_eq_true, ↓reduceIte] at verified
      rw [latestVerifiedNode]
      split
      · simp_all
      · rename_i other otherFound
        rw [found, Option.some.injEq] at otherFound
        subst otherFound
        simp only [isNodeOptimistic, found] at verified
        cases status : node.payloadStatus <;>
          cases parentStatus : store.parentPayloadOptimistic? config gloas block <;>
          simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- From Gloas, an optimistic full node of a block from Gloas walks on as its pending node. -/
theorem latestVerifiedNode_of_full_optimistic {config : Config} (gloas : .glamsterdam ≤ fork)
    {node : ForkChoiceNode} {block : BeaconBlock preset fork}
    -- The block of the node is known.
    (found : store.blocks[node.root]? = some block)
    -- The block is from Gloas, by its epoch.
    (late : .glamsterdam ≤ blockFork config block)
    -- The node is full.
    (full : node.payloadStatus = .full)
    -- The payload of the block is optimistic.
    (optimistic : store.isOptimisticPayload gloas
      (block.body.signedExecutionPayloadBid gloas).message.blockHash = true) :
    -- The walk goes on from the pending node of the block.
    store.latestVerifiedNode config gloas node =
      store.latestVerifiedNode config gloas { root := node.root } := by
  have notEarly : ¬ blockFork config block < .glamsterdam := Nat.not_lt.mpr late
  conv_rhs => rw [latestVerifiedNode]
  split
  next missing => simp_all
  next other otherFound =>
    rw [found, Option.some.injEq] at otherFound
    subst otherFound
    conv_lhs => rw [latestVerifiedNode]
    split
    next missing => simp_all
    next again againFound =>
      rw [found, Option.some.injEq] at againFound
      subst againFound
      simp [notEarly, full, optimistic]

/-- From Gloas, an optimistic node of a block from Gloas that is not full climbs to its parent. -/
theorem latestVerifiedNode_climb {config : Config}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The node, its block and the parent of that block.
    {node : ForkChoiceNode} {block parent : BeaconBlock preset fork}
    -- The block of the node is known.
    (found : store.blocks[node.root]? = some block)
    -- The block is from Gloas, by its epoch.
    (late : .glamsterdam ≤ blockFork config block)
    -- The node is not full.
    (notFull : node.payloadStatus ≠ .full)
    -- The parent root of the block is not zero, so the block is not of genesis.
    (notGenesis : block.parentRoot ≠ Vector.replicate 32 0)
    -- The payload that the block builds on is optimistic.
    (optimistic : store.parentPayloadOptimistic? config gloas block = some true)
    -- The parent of the block is known.
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    -- The parent sits at a lower slot than the block.
    (lower : parent.slot < block.slot) :
    -- The walk from the node gives what the walk from the node of the parent gives.
    store.latestVerifiedNode config gloas node =
      store.latestVerifiedNode config gloas
        -- A parent before Gloas is read by its pending node.
        --
        -- Else the parent node has the payload status on which the block builds.
        { root := block.parentRoot,
          payloadStatus := if blockFork config parent < .glamsterdam then .pending
            else Store.parentPayloadStatus block parent } := by
  have notEarly : ¬ blockFork config block < .glamsterdam := Nat.not_lt.mpr late
  conv_lhs => rw [latestVerifiedNode]
  split
  · simp_all
  · rename_i other otherFound
    rw [found, Option.some.injEq] at otherFound
    subst otherFound
    simp only [notEarly, notFull, false_and, ↓reduceIte, notGenesis, optimistic]
    split
    · simp_all
    · rename_i other otherFound
      rw [parentFound, Option.some.injEq] at otherFound
      subst otherFound
      simp only [lower, ↓reduceDIte]

/-- Before Gloas, a node is optimistic exactly when its block is, whatever its status. -/
theorem isNodeOptimisticAtFork_of_lt_glamsterdam (config : Config) (before : fork < .glamsterdam)
    (node : ForkChoiceNode) :
    store.isNodeOptimisticAtFork config node = .ok (store.isOptimistic node.root) := by
  have notGloas : ¬(Fork.glamsterdam ≤ fork) := Nat.not_le_of_lt before
  simp only [isNodeOptimisticAtFork, notGloas, ↓reduceDIte]
  rfl

/-- In a store from Gloas, a node of a known block before Gloas is optimistic iff its root is.

That holds whatever the status of the node.

The fork of the block is that of the epoch of its slot. -/
theorem isNodeOptimisticAtFork_of_blockFork_lt {config : Config} (gloas : .glamsterdam ≤ fork)
    {node : ForkChoiceNode} {block : BeaconBlock preset fork}
    (found : store.blocks[node.root]? = some block)
    (early : blockFork config block < .glamsterdam) :
    store.isNodeOptimisticAtFork config node = .ok (store.isOptimistic node.root) := by
  simp only [isNodeOptimisticAtFork, gloas, ↓reduceDIte, found, Option.any_some,
    decide_eq_true early, ↓reduceIte]
  rfl

/-- In a store from Gloas, a node of a known block from Gloas reads the payload of its node.

The fork of the block is that of the epoch of its slot. -/
theorem isNodeOptimisticAtFork_of_gloas {config : Config} (gloas : .glamsterdam ≤ fork)
    {node : ForkChoiceNode} {block : BeaconBlock preset fork}
    (found : store.blocks[node.root]? = some block) (late : .glamsterdam ≤ blockFork config block) :
    store.isNodeOptimisticAtFork config node = store.isNodeOptimistic config gloas node := by
  have notEarly : ¬ blockFork config block < .glamsterdam := Nat.not_lt.mpr late
  simp only [isNodeOptimisticAtFork, gloas, ↓reduceDIte, found, Option.any_some, notEarly,
    decide_false, Bool.false_eq_true, ↓reduceIte]

/-- From Gloas, a parent from Gloas built on without its payload leads to the same carrier.

Its bid builds on the same payload as the bid of the block, and it sits at a lower slot. -/
theorem preGloasPayloadRoot?_of_gloas_parent {config : Config} (gloas : .glamsterdam ≤ fork)
    {block parent : BeaconBlock preset fork}
    -- The parent is known.
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    -- The parent is from Gloas, by its epoch.
    (late : .glamsterdam ≤ blockFork config parent)
    -- The parent sits at a lower slot.
    (lower : parent.slot < block.slot)
    -- The bid of the parent builds on the same payload.
    (same : (parent.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash) :
    -- The walk goes on from the parent.
    store.preGloasPayloadRoot? config gloas block =
      store.preGloasPayloadRoot? config gloas parent := by
  have notEarly : ¬ blockFork config parent < .glamsterdam := Nat.not_lt.mpr late
  rw [preGloasPayloadRoot?]
  simp [parentFound, notEarly, lower, same]

/-- From Gloas, a payload that no block before Gloas carries, but a bid names, reads by the bids. -/
theorem parentPayloadOptimistic?_of_knowsPayload {config : Config} (gloas : .glamsterdam ≤ fork)
    {block : BeaconBlock preset fork}
    -- No block before Gloas carries the payload.
    (uncarried : store.preGloasPayloadRoot? config gloas block = none)
    -- A known block names it.
    (known : store.knowsPayload gloas
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash = true) :
    -- The status is that of the payload by its hash.
    store.parentPayloadOptimistic? config gloas block = some (store.isOptimisticPayload gloas
      (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash) := by
  simp [parentPayloadOptimistic?, uncarried, known]

/-- From Gloas, the payload that a block builds on, under a parent before Gloas, is that parent's.

Its status is whether the root of the parent is optimistic. -/
theorem parentPayloadOptimistic?_of_blockFork_lt {config : Config} (gloas : .glamsterdam ≤ fork)
    {block parent : BeaconBlock preset fork}
    -- The parent is known.
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    -- The parent is from before Gloas, by its epoch.
    (early : blockFork config parent < .glamsterdam) :
    -- The status is that of the root of the parent.
    store.parentPayloadOptimistic? config gloas block =
      some (store.isOptimistic block.parentRoot) := by
  rw [parentPayloadOptimistic?, preGloasPayloadRoot?]
  simp [parentFound, early]

/-- From Gloas, an empty or pending node of a block from Gloas reads a parent before Gloas.

The parent carries the payload that the block builds on, so its root gives the status. -/
theorem isNodeOptimisticAtFork_of_preGloasParent {config : Config} (gloas : .glamsterdam ≤ fork)
    {node : ForkChoiceNode} {block parent : BeaconBlock preset fork}
    -- The node is pending or empty.
    (notFull : node.payloadStatus ≠ .full)
    -- Its block is known.
    (found : store.blocks[node.root]? = some block)
    -- The block is from Gloas, by its epoch.
    (late : .glamsterdam ≤ blockFork config block)
    -- The parent is known.
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    -- The parent is from before Gloas, by its epoch.
    (early : blockFork config parent < .glamsterdam) :
    -- The node is optimistic exactly when the root of the parent is.
    store.isNodeOptimisticAtFork config node = .ok (store.isOptimistic block.parentRoot) := by
  rw [store.isNodeOptimisticAtFork_of_gloas gloas found late]
  have read := store.parentPayloadOptimistic?_of_blockFork_lt gloas parentFound early
  cases status : node.payloadStatus <;>
    simp_all [isNodeOptimistic, pure, Except.pure]

/-- In a store from Gloas, a node of a block that the store does not know fails. -/
theorem isNodeOptimisticAtFork_of_unknown {config : Config} (gloas : .glamsterdam ≤ fork)
    {node : ForkChoiceNode} (missing : store.blocks[node.root]? = none) :
    store.isNodeOptimisticAtFork config node = .error (.unknownBlock node.root) := by
  simp only [isNodeOptimisticAtFork, isNodeOptimistic, gloas, ↓reduceDIte, missing,
    Option.any_none, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Before Gloas, the head is optimistic exactly when its block is, whatever its status. -/
theorem isHeadOptimistic_of_lt_glamsterdam (config : Config) (before : fork < .glamsterdam) :
    store.isHeadOptimistic config = .ok (store.isOptimistic store.head.root) :=
  store.isNodeOptimisticAtFork_of_lt_glamsterdam config before store.head

/-- In a store from Gloas, a head block before Gloas is optimistic exactly when its root is.

The fork of the block is that of the epoch of its slot. -/
theorem isHeadOptimistic_of_blockFork_lt {config : Config} (gloas : .glamsterdam ≤ fork)
    {block : BeaconBlock preset fork} (found : store.blocks[store.head.root]? = some block)
    (early : blockFork config block < .glamsterdam) :
    store.isHeadOptimistic config = .ok (store.isOptimistic store.head.root) :=
  store.isNodeOptimisticAtFork_of_blockFork_lt gloas found early

/-- From Gloas, a full head is optimistic exactly when the payload its bid names is.

The store and the head block, by the epoch of its slot, are from Gloas. -/
theorem isHeadOptimistic_of_full {config : Config} (gloas : .glamsterdam ≤ fork)
    (full : store.head.payloadStatus = .full) {block : BeaconBlock preset fork}
    (found : store.blocks[store.head.root]? = some block)
    (late : .glamsterdam ≤ blockFork config block) :
    store.isHeadOptimistic config = .ok (store.isOptimisticPayload gloas
      (block.body.signedExecutionPayloadBid gloas).message.blockHash) := by
  rw [isHeadOptimistic, store.isNodeOptimisticAtFork_of_gloas gloas found late]
  simp only [isNodeOptimistic, found, full]
  rfl

/-- From Gloas, an empty or pending head is optimistic exactly when the payload it builds on is. -/
theorem isHeadOptimistic_of_not_full
    -- The configuration.
    {config : Config}
    -- The store is from Gloas.
    (gloas : .glamsterdam ≤ fork)
    -- The head is not full, so it is empty or pending.
    (notFull : store.head.payloadStatus ≠ .full)
    {block : BeaconBlock preset fork} {optimistic : Bool}
    -- The block of the head is known.
    (found : store.blocks[store.head.root]? = some block)
    -- The head block is from Gloas, by the epoch of its slot.
    (late : .glamsterdam ≤ blockFork config block)
    -- The store tells the status of the payload that the head builds on.
    (read : store.parentPayloadOptimistic? config gloas block = some optimistic) :
    -- The check of the head gives that status.
    store.isHeadOptimistic config = .ok optimistic := by
  rw [isHeadOptimistic, store.isNodeOptimisticAtFork_of_gloas gloas found late]
  simp only [isNodeOptimistic, found]
  cases status : store.head.payloadStatus
  · simp [read]
    rfl
  · exact absurd status notFull
  · simp [read]
    rfl

/-- From Gloas, an empty or pending head fails when the store cannot tell its parent payload.

That happens at an empty anchor, whose parent payload the store does not hold.

The store and the head block, by the epoch of its slot, are from Gloas. -/
theorem isHeadOptimistic_of_not_full_of_unknown_payload {config : Config}
    -- The store is from Gloas, and the head is not full.
    (gloas : .glamsterdam ≤ fork) (notFull : store.head.payloadStatus ≠ .full)
    -- The head block is known and from Gloas, by its epoch.
    {block : BeaconBlock preset fork} (found : store.blocks[store.head.root]? = some block)
    (late : .glamsterdam ≤ blockFork config block)
    -- The store cannot tell the status of the payload that the head builds on.
    (unknown : store.parentPayloadOptimistic? config gloas block = none) :
    -- The check of the head fails.
    store.isHeadOptimistic config = .error (.payloadNotVerified store.head.root) := by
  rw [isHeadOptimistic, store.isNodeOptimisticAtFork_of_gloas gloas found late]
  simp only [isNodeOptimistic, found]
  cases status : store.head.payloadStatus
  · simp [unknown]
    rfl
  · exact absurd status notFull
  · simp [unknown]
    rfl

/-- From Gloas, the head rule fails at a head block that the store does not know. -/
theorem isHeadOptimistic_of_unknown {config : Config} (gloas : .glamsterdam ≤ fork)
    (missing : store.blocks[store.head.root]? = none) :
    store.isHeadOptimistic config = .error (.unknownBlock store.head.root) :=
  store.isNodeOptimisticAtFork_of_unknown gloas missing

/-- From Gloas, a payload is optimistic exactly when an optimistic root names its block hash. -/
theorem isOptimisticPayload_eq_true_iff (gloas : .glamsterdam ≤ fork) {hash : Hash32} :
    store.isOptimisticPayload gloas hash = true ↔
      ∃ root ∈ store.optimisticRoots, store.namesBlockHash gloas hash root = true := by
  simp only [isOptimisticPayload, List.any_eq_true]

/-- From Gloas, a payload is optimistic as a block that names it is, when no other root does.

So the read by block hash and the read by root agree when no two optimistic roots share a payload.
-/
theorem isOptimisticPayload_eq_isOptimistic (gloas : .glamsterdam ≤ fork) {hash : Hash32}
    {root : Root} (named : store.namesBlockHash gloas hash root = true)
    (only : ∀ other ∈ store.optimisticRoots,
      store.namesBlockHash gloas hash other = true → other = root) :
    store.isOptimisticPayload gloas hash = store.isOptimistic root := by
  apply Bool.eq_iff_iff.mpr
  rw [isOptimisticPayload_eq_true_iff store gloas]
  simp only [isOptimistic, List.contains_iff_mem]
  constructor
  · rintro ⟨other, mem, names⟩
    rwa [← only other mem names]
  · intro mem
    exact ⟨root, mem, named⟩

/-- The roots of a payload chain are distinct. -/
theorem payloadChain_nodup {root : Root} {roots : List Root}
    (walked : store.payloadChain root = .ok roots) : roots.Nodup := by
  obtain ⟨all, chained, sublist⟩ := payloadChain_sublist store walked
  exact sublist.nodup (chain_nodup store chained)

/-- From Gloas, the chain of valid payloads of a block from Gloas crosses into the blocks before.

It keeps the payload chain of the blocks from Gloas at the top of the chain of the block.

The earliest of them builds on the payload of a block before Gloas.

The chain then ends with that block and its known ancestors, whose payloads it builds on too. -/
theorem validPayloadChain_of_preGloasPayloadRoot {config : Config} (gloas : .glamsterdam ≤ fork)
    {root carrier last : Root} {block earliest : BeaconBlock preset fork}
    {all below : List Root}
    -- The block is known.
    (found : store.blocks[root]? = some block)
    -- The block is from Gloas, by its epoch.
    (late : .glamsterdam ≤ blockFork config block)
    -- The chain of the block.
    (chained : store.chain root = .ok all)
    -- The payload chain of the blocks from Gloas at its top ends at a root.
    (ends : (store.payloadsOnChain gloas none
      (all.takeWhile (!store.isBlockBeforeGloas config ·))).getLast? = some last)
    -- That root names a known block.
    (earliestFound : store.blocks[last]? = some earliest)
    -- That block builds on the payload of a block before Gloas.
    (carried : store.preGloasPayloadRoot? config gloas earliest = some carrier)
    -- The chain of that block before Gloas.
    (beneath : store.chain carrier = .ok below) :
    -- The valid chain is that payload chain, then the chain of the block before Gloas.
    store.validPayloadChain config root =
      .ok (store.payloadsOnChain gloas none
        (all.takeWhile (!store.isBlockBeforeGloas config ·)) ++ below) := by
  have notEarly : store.isBlockBeforeGloas config root = false := by
    have notLower : ¬ blockFork config block < .glamsterdam := Nat.not_lt.mpr late
    simp [isBlockBeforeGloas, found, notLower]
  simp [validPayloadChain, gloas, notEarly, chained, ends, earliestFound, carried, beneath,
    bind, Except.bind, pure, Except.pure]

/-- The known parent of a known block is on the chain of the block. -/
private theorem parentRoot_mem_chain {root : Root} {all : List Root}
    {block parent : BeaconBlock preset fork}
    (chained : store.chain root = .ok all) (known : store.blocks[root]? = some block)
    (parentFound : store.blocks[block.parentRoot]? = some parent) :
    block.parentRoot ∈ all := by
  by_cases lower : parent.slot < block.slot
  · rw [chain_of_lower store known parentFound lower] at chained
    cases rest : store.chain block.parentRoot with
    | error => simp [rest, bind, Except.bind] at chained
    | ok tail =>
      simp only [rest, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at chained
      subst chained
      obtain ⟨-, tail, -, rfl⟩ := chain_cons store rest
      simp
  · rw [chain_of_not_lower store known parentFound lower] at chained
    cases chained

/-- From Gloas, the block before Gloas that a block builds on is on the chain of the block. -/
private theorem preGloasPayloadRoot?_mem_chain {config : Config} (gloas : .glamsterdam ≤ fork)
    {carrier : Root} (slot : Nat) :
    ∀ {root : Root} {rest : List Root} {block : BeaconBlock preset fork},
      block.slot.toNat = slot → store.chain root = .ok rest →
      store.blocks[root]? = some block →
      store.preGloasPayloadRoot? config gloas block = some carrier → carrier ∈ rest := by
  induction slot using Nat.strong_induction_on with
  | _ slot ih =>
  intro root rest block atSlot chained known carried
  rw [preGloasPayloadRoot?] at carried
  split at carried
  · cases carried
  · rename_i parent parentFound
    have inChain := parentRoot_mem_chain store chained known parentFound
    split_ifs at carried with early next
    · cases carried
      exact inChain
    · obtain ⟨before, tail, tailChained, rfl⟩ := chain_suffix store chained inChain
      exact List.mem_append_right before (ih parent.slot.toNat
        (atSlot ▸ UInt64.lt_iff_toNat_lt.mp next.1) rfl tailChained parentFound carried)

/-- Every root of the chain of valid payloads of a block is on the chain of the block.

So a valid payload clears only the block and its known ancestors. -/
theorem validPayloadChain_mem {config : Config} {root : Root} {roots : List Root}
    -- The chain of valid payloads of the block.
    (walked : store.validPayloadChain config root = .ok roots) :
    -- The chain of the block holds each of its roots.
    ∃ all, store.chain root = .ok all ∧ ∀ other ∈ roots, other ∈ all := by
  unfold validPayloadChain at walked
  split at walked
  · rename_i gloas
    split at walked
    · exact ⟨roots, walked, fun _ member => member⟩
    · cases chained : store.chain root with
      | error => simp [chained, bind, Except.bind] at walked
      | ok all =>
        refine ⟨all, rfl, ?_⟩
        simp only [chained, bind, Except.bind] at walked
        have kept : ∀ other ∈ store.payloadsOnChain gloas none
            (all.takeWhile (!store.isBlockBeforeGloas config ·)), other ∈ all :=
          fun other member => (List.takeWhile_sublist _).subset
            ((payloadsOnChain_sublist store gloas none _).subset member)
        split at walked
        · rename_i carrier carried
          cases beneath : store.chain carrier with
          | error => simp [beneath] at walked
          | ok below =>
            simp only [beneath, pure, Except.pure, Except.ok.injEq] at walked
            subst walked
            obtain ⟨last, ends, lastFound⟩ : ∃ last, (store.payloadsOnChain gloas none
                (all.takeWhile (!store.isBlockBeforeGloas config ·))).getLast? = some last ∧
                ∃ earliest, store.blocks[last]? = some earliest ∧
                  store.preGloasPayloadRoot? config gloas earliest = some carrier := by
              simp only [Option.bind_eq_some_iff] at carried
              obtain ⟨earliest, got, carriedBy⟩ := carried
              obtain ⟨last, ends, lastFound⟩ := got
              exact ⟨last, ends, earliest, lastFound, carriedBy⟩
            obtain ⟨earliest, earliestFound, carriedBy⟩ := lastFound
            have lastIn := kept last (List.mem_of_getLast? ends)
            obtain ⟨before, tail, tailChained, rfl⟩ := chain_suffix store chained lastIn
            have carrierIn := preGloasPayloadRoot?_mem_chain store gloas _ rfl tailChained
              earliestFound carriedBy
            obtain ⟨middle, rest, restChained, restSplit⟩ :=
              chain_suffix store tailChained carrierIn
            rw [beneath, Except.ok.injEq] at restChained
            subst restChained
            intro other member
            rcases List.mem_append.mp member with inKept | inBelow
            · exact kept other inKept
            · exact List.mem_append_right before (restSplit ▸ List.mem_append_right _ inBelow)
        · simp only [pure, Except.pure, Except.ok.injEq] at walked
          subst walked
          exact kept
  · obtain ⟨all, chained, sublist⟩ := payloadChain_sublist store walked
    exact ⟨all, chained, fun _ member => sublist.subset member⟩

/-- A valid payload removes exactly the roots of its chain of valid payloads from the set.

Those are the block and its known ancestors whose payloads it builds on.

From Gloas they include the blocks before Gloas below that chain.

The head and the blocks stay as they were. -/
theorem onValidPayload_spec {config : Config} {root : Root} {after : OptimisticStore preset fork}
    (updated : store.onValidPayload config root = .ok after) :
    ∃ ancestors, store.validPayloadChain config root = .ok ancestors ∧
      (∀ optimistic, optimistic ∈ after.optimisticRoots ↔
        optimistic ∈ store.optimisticRoots ∧ optimistic ∉ ancestors) ∧
      after.head = store.head ∧ after.blocks = store.blocks := by
  simp only [onValidPayload, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at updated
  obtain ⟨ancestors, chained, rfl⟩ := updated
  refine ⟨ancestors, chained, fun optimistic => ?_, rfl, rfl⟩
  simp

/-- The first invalid block removes exactly the optimistic roots whose payload chain holds it.

Those are the first invalid block and its known descendants that build on its payload.

Before Gloas these are all its known descendants.

Every other root stays, and so do the head and the blocks. -/
theorem onInvalidatedPayload_spec {first : Root} {after : OptimisticStore preset fork}
    (updated : store.onInvalidatedPayload first = .ok after) :
    (∀ optimistic, optimistic ∈ after.optimisticRoots ↔
      optimistic ∈ store.optimisticRoots ∧
        ∃ chain, store.payloadChain optimistic = .ok chain ∧ first ∉ chain) ∧
      after.head = store.head ∧ after.blocks = store.blocks := by
  simp only [onInvalidatedPayload, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at updated
  obtain ⟨kept, keptOk, rfl⟩ := updated
  refine ⟨fun optimistic => ?_, rfl, rfl⟩
  rw [mem_filterMapM_ok keptOk]
  constructor
  · rintro ⟨root, member, checked⟩
    cases chained : store.payloadChain root with
    | error => simp [chained, bind, Except.bind] at checked
    | ok chain =>
      by_cases holds : first ∈ chain
      · simp [chained, holds, bind, Except.bind] at checked
      · simp only [chained, holds, bind, Except.bind, List.contains_iff_mem, ↓reduceIte,
          Except.ok.injEq, Option.some.injEq] at checked
        subst checked
        exact ⟨member, chain, chained, holds⟩
  · rintro ⟨member, chain, chained, holds⟩
    refine ⟨optimistic, member, ?_⟩
    simp [chained, holds, bind, Except.bind]

variable {store} in
/-- The removal for an invalid payload succeeds when each optimistic root is a held, known block.

A held block's known parent must be held and sit at a lower slot. -/
private theorem onInvalidatedPayload_ok_of_held (held : Root → Prop)
    (lower : ∀ (root : Root) (block parent : BeaconBlock preset fork), held root →
      store.blocks[root]? = some block → store.blocks[block.parentRoot]? = some parent →
        held block.parentRoot ∧ parent.slot < block.slot)
    (known : ∀ root ∈ store.optimisticRoots, held root ∧ ∃ block, store.blocks[root]? = some block)
    (first : Root) : ∃ after, store.onInvalidatedPayload first = .ok after := by
  -- The payload chain of each optimistic root can be read, so the filter succeeds.
  have each : ∀ root ∈ store.optimisticRoots, ∃ y, (do
      return if (← store.payloadChain root).contains first then none else some root :
        Except ForkChoiceError (Option Root)) = .ok y := by
    intro root member
    obtain ⟨isHeld, block, found⟩ := known root member
    obtain ⟨roots, rootsOk⟩ := payloadChain_exists_of_held held lower isHeld found
    exact ⟨if roots.contains first then none else some root, by rw [rootsOk]; rfl⟩
  obtain ⟨kept, keptOk⟩ := filterMapM_ok_of_forall each
  refine ⟨{ store with optimisticRoots := kept }, ?_⟩
  unfold onInvalidatedPayload
  rw [keptOk]
  rfl

variable {store} in
/-- The removal for an invalid payload succeeds, at every fork, when the chains are well formed. -/
theorem onInvalidatedPayload_ok
    -- Each known parent of a known block is at a lower slot.
    (lower : ∀ (root : Root) (block parent : BeaconBlock preset fork),
      store.blocks[root]? = some block → store.blocks[block.parentRoot]? = some parent →
        parent.slot < block.slot)
    -- Each optimistic root is a known block.
    (known : ∀ root ∈ store.optimisticRoots, ∃ block, store.blocks[root]? = some block)
    (first : Root) :
    -- The removal for any first invalid block `first` succeeds with some store `after`.
    ∃ after, store.onInvalidatedPayload first = .ok after :=
  onInvalidatedPayload_ok_of_held (fun _ => True)
    (fun root block parent _ found parentFound =>
      ⟨trivial, lower root block parent found parentFound⟩)
    (fun root member => ⟨trivial, known root member⟩) first

variable {store} in
/-- A valid payload keeps every optimistic root a known block. -/
theorem onValidPayload_known {config : Config} {valid : Root}
    {after : OptimisticStore preset fork} (updated : store.onValidPayload config valid = .ok after)
    (known : ∀ root ∈ store.optimisticRoots, ∃ block, store.blocks[root]? = some block) :
    ∀ root ∈ after.optimisticRoots, ∃ block, after.blocks[root]? = some block := by
  obtain ⟨ancestors, -, members, -, blocks⟩ := onValidPayload_spec store updated
  intro optimistic member
  rw [blocks]
  exact known optimistic ((members optimistic).mp member).1

variable {store} in
/-- An invalid payload keeps every optimistic root a known block. -/
theorem onInvalidatedPayload_known {first : Root} {after : OptimisticStore preset fork}
    (updated : store.onInvalidatedPayload first = .ok after)
    (known : ∀ root ∈ store.optimisticRoots, ∃ block, store.blocks[root]? = some block) :
    ∀ root ∈ after.optimisticRoots, ∃ block, after.blocks[root]? = some block := by
  obtain ⟨members, -, blocks⟩ := onInvalidatedPayload_spec store updated
  intro optimistic member
  rw [blocks]
  exact known optimistic ((members optimistic).mp member).1

variable {store} in
/-- The removal for an invalid payload succeeds on the blocks of a reachable fork-choice store. -/
theorem onInvalidatedPayload_ok_of_reachable {config : Config}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {forkChoice : Store preset fork}
    -- The handlers build the fork-choice store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock forkChoice)
    -- The anchor block sits at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The parent root of the anchor names no known block.
    (unknown : forkChoice.blocks[anchorBlock.parentRoot]? = none)
    -- The optimistic store holds exactly the blocks of the fork-choice store.
    (same : store.blocks = forkChoice.blocks)
    -- Each optimistic root is a known block.
    (known : ∀ root ∈ store.optimisticRoots, ∃ block, store.blocks[root]? = some block)
    (first : Root) :
    -- The removal for any first invalid block `first` succeeds with some store `after`.
    ∃ after, store.onInvalidatedPayload first = .ok after :=
  onInvalidatedPayload_ok (same ▸ reachable.parentsBelow anchorSlot unknown) known first

variable {store} in
/-- An invalidation that succeeds walks the payload chain of each optimistic root. -/
private theorem payloadChain_of_onInvalidatedPayload {first : Root}
    {kept : OptimisticStore preset fork} (invalidated : store.onInvalidatedPayload first = .ok kept)
    {root : Root} (optimistic : root ∈ store.optimisticRoots) :
    ∃ roots, store.payloadChain root = .ok roots := by
  have read := invalidated
  simp only [onInvalidatedPayload, bind_ok_iff] at read
  obtain ⟨_, filtered, -⟩ := read
  obtain ⟨_, checked⟩ := filterMapM_ok_of_mem filtered root optimistic
  obtain ⟨roots, walked, -⟩ := bind_ok_iff.mp checked
  exact ⟨roots, walked⟩

variable {store} in
/-- With the same blocks, the fork choice store knows each optimistic root.

The invalidation must succeed, since it reads the block of each optimistic root. -/
theorem contains_of_onInvalidatedPayload {forkChoice : Store preset fork}
    (same : store.blocks = forkChoice.blocks) {first : Root} {kept : OptimisticStore preset fork}
    (invalidated : store.onInvalidatedPayload first = .ok kept) :
    ∀ root ∈ store.optimisticRoots, forkChoice.blocks.contains root := fun root optimistic => by
  obtain ⟨roots, walked⟩ := payloadChain_of_onInvalidatedPayload invalidated optimistic
  obtain ⟨all, chained, -⟩ := payloadChain_sublist store walked
  obtain ⟨block, -, known, -⟩ := chain_cons store chained
  rw [Std.TreeMap.contains_eq_isSome_getElem?, ← same, known]
  rfl

/-- The status of a node that a payload chain reaches with an expected hash.

None is the start of the chain, a pending node.

The block hash of the node's bid is a full node, and another hash an empty node. -/
private def expectedStatus (gloas : .glamsterdam ≤ fork) (block : BeaconBlock preset fork) :
    Option Hash32 → PayloadStatus
  | none => .pending
  | some hash =>
    if hash = (block.body.signedExecutionPayloadBid gloas).message.blockHash then .full else .empty

/-- Each block of a fork choice store is a block of the optimistic store, unchanged.

Each parent of such a block that the optimistic store knows is in the fork choice store too.

The store that carries the predicate is the optimistic one; the argument is the closed store. -/
structure AncestorClosed (forkChoice : Store preset fork) : Prop where
  /-- Each block of the fork choice store is a block of the optimistic store. -/
  kept : ∀ (root : Root) (block : BeaconBlock preset fork), forkChoice.blocks[root]? = some block →
    store.blocks[root]? = some block
  /-- A block of the fork choice store keeps each parent that the optimistic store knows. -/
  parents : ∀ (root : Root) (block parent : BeaconBlock preset fork),
    forkChoice.blocks[root]? = some block → store.blocks[block.parentRoot]? = some parent →
      forkChoice.blocks[block.parentRoot]? = some parent

variable {store} in
/-- Two stores with the same blocks are ancestor closed. -/
theorem AncestorClosed.of_eq {forkChoice : Store preset fork}
    (same : store.blocks = forkChoice.blocks) : store.AncestorClosed forkChoice :=
  ⟨fun _ _ found => same ▸ found, fun _ _ _ _ parentFound => same ▸ parentFound⟩

variable {store} in
/-- An ancestor-closed fork choice store does not know a root that the optimistic store lacks. -/
theorem AncestorClosed.unknown {forkChoice : Store preset fork}
    (closed : store.AncestorClosed forkChoice) {root : Root}
    (unknown : store.blocks[root]? = none) : forkChoice.blocks[root]? = none := by
  cases found : forkChoice.blocks[root]? with
  | none => rfl
  | some block => rw [closed.kept _ _ found] at unknown; cases unknown

variable {store} in
/-- The walk returns its candidate when the block builds on the hash.

Otherwise it returns the first root of the payload chain below the block that builds on it. -/
private theorem AncestorClosed.firstInvalidPayload_eq_find?_payloadsOnChain
    -- From Gloas the fork choice store keeps the ancestors of its blocks.
    (gloas : .glamsterdam ≤ fork) {forkChoice : Store preset fork}
    (closed : store.AncestorClosed forkChoice)
    -- Each bid links to the bid of its parent, which sits at a lower slot.
    (linked : forkChoice.LinkedBids) (below : forkChoice.ParentsBelow)
    -- Start at a known block.
    {root : Root} {block : BeaconBlock preset fork} (known : forkChoice.blocks[root]? = some block)
    -- Search for the latest valid hash from the reply.
    (hash : Hash32) :
    -- The remaining beacon ancestors follow the current block.
    ∃ rest, store.chain root = .ok (root :: rest) ∧ ∀ candidate,
      forkChoice.firstInvalidPayload gloas hash candidate block =
        -- The candidate is returned when the block builds on the hash.
        .ok (if (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash = hash then
            some candidate
          -- Else the first payload below the block that builds on the hash, if any.
          else (store.payloadsOnChain gloas
              (some (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash)
              rest).find? fun r => (store.blocks[r]?).any fun b =>
            (b.body.signedExecutionPayloadBid gloas).message.parentBlockHash == hash) := by
  induction root using chain.induct (store := store) generalizing block with
  | case1 root unknown => exact absurd known (by rw [closed.unknown unknown]; simp)
  | case2 root child found missing =>
    rw [closed.kept _ _ known, Option.some.injEq] at found
    subst child
    refine ⟨[], chain_of_parent_unknown store (closed.kept _ _ known) missing, fun candidate => ?_⟩
    by_cases named : (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash = hash
    · simp [Store.firstInvalidPayload_of_named named, named]
    · simp [Store.firstInvalidPayload_of_orphan named (closed.unknown missing), named,
        payloadsOnChain]
  | case3 root child found parent parentFound lower ih =>
    have held := closed.kept _ _ known
    rw [held, Option.some.injEq] at found
    subst child
    have parentKnown := closed.parents _ _ _ known parentFound
    obtain ⟨rest, chained, step⟩ := ih parentKnown
    refine ⟨block.parentRoot :: rest, ?_, fun candidate => ?_⟩
    · rw [chain_of_lower store held parentFound lower, chained]
      rfl
    by_cases named : (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash = hash
    · simp [Store.firstInvalidPayload_of_named named, named]
    simp only [named, ↓reduceIte, payloadsOnChain, parentFound]
    by_cases full : Store.parentPayloadStatus block parent = .full
    · -- A full parent is the next payload, so the walk makes it the candidate.
      have same : (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (parent.body.signedExecutionPayloadBid gloas).message.blockHash := by
        simpa [Store.parentPayloadStatus, gloas] using full
      rw [Store.firstInvalidPayload_of_full named parentKnown lower full, step]
      by_cases builds : (parent.body.signedExecutionPayloadBid gloas).message.parentBlockHash = hash
      <;> simp [same, parentFound, builds]
    · -- An empty parent passes on the same expected hash and keeps the candidate.
      have diff : (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
          (parent.body.signedExecutionPayloadBid gloas).message.blockHash := by
        simpa [Store.parentPayloadStatus, gloas] using full
      have same := (linked _ _ _ known parentKnown gloas).resolve_left diff
      rw [Store.firstInvalidPayload_of_empty named parentKnown lower full, step, ← same]
      simp [diff, named]
  | case4 root child found parent parentFound notLower =>
    rw [closed.kept _ _ known, Option.some.injEq] at found
    subst child
    exact absurd (below _ _ _ known (closed.parents _ _ _ known parentFound)) notLower

variable {store} in
/-- The Gloas walk returns the first root of the payload chain whose bid builds on the hash.

On that chain each bid builds on the payload of the next root.

So the root found is the child of the payload that the hash names.

The walk finds nothing when no root of the chain builds on the hash. -/
theorem AncestorClosed.firstInvalidPayload_eq_find?_payloadChain
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) {forkChoice : Store preset fork}
    -- The fork choice store keeps the ancestors of each of its blocks.
    (closed : store.AncestorClosed forkChoice)
    -- Each bid builds on one of the two hashes of its parent's bid.
    (linked : forkChoice.LinkedBids)
    -- Each known parent sits below its child.
    (below : forkChoice.ParentsBelow) {root : Root} {block : BeaconBlock preset fork}
    -- The fork choice store holds the block whose payload the reply concerns.
    (known : forkChoice.blocks[root]? = some block) (hash : Hash32) :
    -- The payload chain starts at the reported block.
    ∃ older, store.payloadChain root = .ok (root :: older) ∧
      -- The walk returns the first root of that chain that builds on the hash.
      forkChoice.firstInvalidPayload gloas hash root block = .ok ((root :: older).find?
        fun r => (store.blocks[r]?).any fun b =>
          (b.body.signedExecutionPayloadBid gloas).message.parentBlockHash == hash) := by
  obtain ⟨rest, chained, walk⟩ :=
    closed.firstInvalidPayload_eq_find?_payloadsOnChain gloas linked below known hash
  rw [payloadChain_of_glamsterdam store gloas, chained]
  simp only [Functor.map, Except.map, payloadsOnChain_none_cons store gloas (closed.kept _ _ known)]
  refine ⟨_, rfl, ?_⟩
  rw [walk root, List.find?_cons, closed.kept _ _ known]
  by_cases named : (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash = hash
  · simp [named]
  · simp [named, beq_eq_false_iff_ne.mpr named]

variable {store} in
/-- Under ancestor closure, the chain of a block of the fork choice store reads only its blocks.

It is the chain in the optimistic store with the blocks of the fork choice store. -/
private theorem AncestorClosed.chain_eq {forkChoice : Store preset fork}
    (closed : store.AncestorClosed forkChoice) {root : Root} {block : BeaconBlock preset fork}
    (known : forkChoice.blocks[root]? = some block) :
    store.chain root =
      ({ store with blocks := forkChoice.blocks } : OptimisticStore preset fork).chain root := by
  -- By induction on the slot of the block.
  suffices each : ∀ (n : ℕ) (root : Root) (block : BeaconBlock preset fork),
      block.slot.toNat = n → forkChoice.blocks[root]? = some block →
        store.chain root =
          ({ store with blocks := forkChoice.blocks } : OptimisticStore preset fork).chain root from
    each _ root block rfl known
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro root block hn known
  have optimisticKnown := closed.kept _ _ known
  cases parentFound : store.blocks[block.parentRoot]? with
  | none =>
    rw [chain_of_parent_unknown store optimisticKnown parentFound,
      chain_of_parent_unknown
        ({ store with blocks := forkChoice.blocks } : OptimisticStore preset fork)
        known (closed.unknown parentFound)]
  | some parent =>
    have parentKnown := closed.parents _ _ _ known parentFound
    by_cases lower : parent.slot < block.slot
    · rw [chain_of_lower store optimisticKnown parentFound lower,
        chain_of_lower
          ({ store with blocks := forkChoice.blocks } : OptimisticStore preset fork)
          known parentKnown lower,
        ih parent.slot.toNat (hn ▸ UInt64.lt_iff_toNat_lt.mp lower) _ parent rfl parentKnown]
    · rw [chain_of_not_lower store optimisticKnown parentFound lower,
        chain_of_not_lower
          ({ store with blocks := forkChoice.blocks } : OptimisticStore preset fork)
          known parentKnown lower]

variable {store} in
/-- Before Gloas, an invalid payload drops an optimistic root exactly when its block is dropped. -/
theorem onInvalidatedPayload_removeDescendants_of_closed
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The fork choice store is ancestor closed in the optimistic store.
    {forkChoice : Store preset fork} (closed : store.AncestorClosed forkChoice) {first : Root}
    -- The invalidation from the first invalid block `first` succeeds with the store `kept`.
    {kept : OptimisticStore preset fork} (invalidated : store.onInvalidatedPayload first = .ok kept)
    -- The fork choice removal of the same block and its descendants succeeds with `after`.
    {after : Store preset fork} (removed : forkChoice.removeDescendants first = .ok after)
    -- The root is optimistic before the invalidation.
    {root : Root} (optimistic : root ∈ store.optimisticRoots)
    -- The fork choice store knows the root.
    (tracked : forkChoice.blocks.contains root) :
    -- The root stays optimistic exactly when the fork choice store `after` still knows it.
    root ∈ kept.optimisticRoots ↔ after.blocks.contains root := by
  -- The invalidation reads the chain of every optimistic root.
  obtain ⟨all, chained⟩ := payloadChain_of_onInvalidatedPayload invalidated optimistic
  rw [payloadChain_of_lt_glamsterdam store before] at chained
  have keptIff : root ∈ kept.optimisticRoots ↔ first ∉ all := by
    rw [(onInvalidatedPayload_spec store invalidated).1,
      payloadChain_of_lt_glamsterdam store before]
    constructor
    · rintro ⟨-, other, otherOk, absent⟩
      rw [chained, Except.ok.injEq] at otherOk
      exact otherOk ▸ absent
    · exact fun absent => ⟨optimistic, all, chained, absent⟩
  have trackedSome : (forkChoice.blocks[root]?).isSome = true := by
    rw [← Std.TreeMap.contains_eq_isSome_getElem?]
    exact tracked
  obtain ⟨block, known⟩ := Option.isSome_iff_exists.mp trackedSome
  -- The chain reads only blocks of the fork choice store.
  let view : OptimisticStore preset fork := { store with blocks := forkChoice.blocks }
  have viewChained : view.chain root = .ok all := closed.chain_eq known ▸ chained
  rw [keptIff]
  rcases Store.removeDescendants_eq removed with ⟨unknown, unchanged⟩ |
      ⟨roots, -, members, removedEq⟩
  · -- A first root unknown to the fork choice is not in the chain of the tracked root.
    -- The fork choice keeps every block.
    rw [unchanged]
    simp only [tracked, iff_true]
    intro member
    obtain ⟨other, otherKnown, -⟩ := chain_slot_le view viewChained known first member
    simp only [Std.TreeMap.contains_eq_isSome_getElem?, view] at unknown otherKnown
    simp only [otherKnown, Option.isSome_some, Bool.true_eq_false] at unknown
  · rw [mem_chain_iff_isAncestor (store := view) rfl viewChained, removedEq]
    simp only [Std.TreeMap.contains_eq_isSome_getElem?, Store.removeBlocks_blocks]
    by_cases descends : forkChoice.isAncestor ⟨root, .pending⟩ ⟨first, .pending⟩ = .ok true
    · have member := (members root).mpr ⟨tracked, descends⟩
      simp only [descends, not_true_eq_false, List.contains_eq_mem, member, decide_true,
        ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
    · have absent : root ∉ roots := fun member => descends ((members root).mp member).2
      simp only [descends, not_false_eq_true, List.contains_eq_mem, absent, decide_false,
        Bool.false_eq_true, ↓reduceIte, known, Option.isSome_some]

variable {store} in
/-- Before Gloas, an invalid payload drops an optimistic root exactly when the fork choice drops it.

The two stores must hold the same blocks, and both sides start from the same first invalid block. -/
theorem onInvalidatedPayload_removeDescendants (before : fork < .glamsterdam)
    {forkChoice : Store preset fork} (same : store.blocks = forkChoice.blocks) {first : Root}
    {kept : OptimisticStore preset fork} (invalidated : store.onInvalidatedPayload first = .ok kept)
    {after : Store preset fork} (removed : forkChoice.removeDescendants first = .ok after)
    {root : Root} (optimistic : root ∈ store.optimisticRoots) :
    root ∈ kept.optimisticRoots ↔ after.blocks.contains root :=
  onInvalidatedPayload_removeDescendants_of_closed before (.of_eq same) invalidated removed
    optimistic (contains_of_onInvalidatedPayload same invalidated root optimistic)

variable {store} in
/-- Both removals keep the fork choice store ancestor closed, at every fork.

Each known parent of the fork choice store must sit below its child. -/
theorem AncestorClosed.removeDescendants {forkChoice : Store preset fork}
    (closed : store.AncestorClosed forkChoice) (below : forkChoice.ParentsBelow) {first : Root}
    {kept : OptimisticStore preset fork} (invalidated : store.onInvalidatedPayload first = .ok kept)
    {after : Store preset fork} (removed : forkChoice.removeDescendants first = .ok after) :
    kept.AncestorClosed after := by
  have same := (onInvalidatedPayload_spec store invalidated).2.2
  -- The fork choice only drops blocks, and keeps the known parent of each block that stays.
  have fromBefore := fun (root : Root) (block : BeaconBlock preset fork) found =>
    Store.blocks_of_removeDescendants (root := root) (block := block) removed found
  exact ⟨fun _ _ found => same ▸ closed.kept _ _ (fromBefore _ _ found),
    fun _ _ _ found parentFound => Store.parent_of_removeDescendants below removed found
      (closed.parents _ _ _ (fromBefore _ _ found) (same ▸ parentFound))⟩

variable {store} in
/-- Before Gloas, the fork choice store knows each optimistic root that stays after both removals.

It must know each optimistic root before them and be ancestor closed. -/
theorem contains_of_removeDescendants (before : fork < .glamsterdam)
    {forkChoice : Store preset fork} (closed : store.AncestorClosed forkChoice)
    (tracked : ∀ root ∈ store.optimisticRoots, forkChoice.blocks.contains root) {first : Root}
    {kept : OptimisticStore preset fork} (invalidated : store.onInvalidatedPayload first = .ok kept)
    {after : Store preset fork} (removed : forkChoice.removeDescendants first = .ok after) :
    ∀ root ∈ kept.optimisticRoots, after.blocks.contains root := fun root stays => by
  -- An optimistic root that stays is one that the fork choice keeps.
  have optimistic := ((onInvalidatedPayload_spec store invalidated).1 root |>.mp stays).1
  exact (onInvalidatedPayload_removeDescendants_of_closed before closed invalidated removed
    optimistic (tracked root optimistic)).mp stays

variable {store} in
/-- Before Gloas, both removals of one invalid payload keep what the next invalidation reads. -/
theorem AncestorClosed.onInvalidatedPayload_removeDescendants
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The fork choice store is ancestor closed in the optimistic store.
    {forkChoice : Store preset fork} (closed : store.AncestorClosed forkChoice)
    -- Each known parent of the fork choice store sits below its child.
    (below : forkChoice.ParentsBelow)
    -- The fork choice store knows each optimistic root.
    (tracked : ∀ root ∈ store.optimisticRoots, forkChoice.blocks.contains root) {first : Root}
    -- The invalidation from the first invalid block `first` succeeds with the store `kept`.
    {kept : OptimisticStore preset fork} (invalidated : store.onInvalidatedPayload first = .ok kept)
    -- The fork choice removal of the same block and its descendants succeeds with `after`.
    {after : Store preset fork} (removed : forkChoice.removeDescendants first = .ok after) :
    -- The fork choice store `after` stays ancestor closed in the store `kept`.
    kept.AncestorClosed after ∧
      -- Each known parent of the fork choice store `after` sits below its child.
      after.ParentsBelow ∧
      -- The fork choice store `after` knows each optimistic root that stays.
      ∀ root ∈ kept.optimisticRoots, after.blocks.contains root :=
  -- The order of parents below their children is what keeps closure through the removal.
  ⟨closed.removeDescendants below invalidated removed, below.removeDescendants removed,
    contains_of_removeDescendants before closed tracked invalidated removed⟩

variable {store} in
/-- The removal for an invalid payload succeeds, at every fork, on an ancestor-closed store. -/
theorem AncestorClosed.onInvalidatedPayload_ok {forkChoice : Store preset fork}
    -- The fork choice store is ancestor closed in the optimistic store, which holds its blocks.
    (closed : store.AncestorClosed forkChoice)
    -- Each known parent of the fork choice store, not the optimistic one, sits below its child.
    (lower : forkChoice.ParentsBelow)
    -- The fork choice store knows each optimistic root.
    (tracked : ∀ root ∈ store.optimisticRoots, forkChoice.blocks.contains root) (first : Root) :
    -- The removal for any first invalid block `first` succeeds with some store `after`.
    ∃ after, store.onInvalidatedPayload first = .ok after := by
  refine onInvalidatedPayload_ok_of_held (fun root => forkChoice.blocks.contains root)
    (fun root block parent isHeld found parentFound => ?_) (fun root member => ?_) first
  · -- A block of the fork choice store has the same block, and the same parent, in both stores.
    have heldSome : (forkChoice.blocks[root]?).isSome = true := by
      rw [← Std.TreeMap.contains_eq_isSome_getElem?]
      exact isHeld
    obtain ⟨held, heldFound⟩ := Option.isSome_iff_exists.mp heldSome
    rw [closed.kept _ _ heldFound, Option.some.injEq] at found
    subst found
    have parentHeld := closed.parents root held parent heldFound parentFound
    refine ⟨?_, lower root held parent heldFound parentHeld⟩
    rw [Std.TreeMap.contains_eq_isSome_getElem?, parentHeld]
    rfl
  · have trackedSome : (forkChoice.blocks[root]?).isSome = true := by
      rw [← Std.TreeMap.contains_eq_isSome_getElem?]
      exact tracked root member
    obtain ⟨block, found⟩ := Option.isSome_iff_exists.mp trackedSome
    exact ⟨tracked root member, block, closed.kept _ _ found⟩

variable {store} in
/-- From Gloas, a payload chain holds a block exactly when the fork choice walk reaches it full. -/
private theorem mem_payloadsOnChain_iff
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The fork choice store is ancestor closed in the optimistic store.
    {forkChoice : Store preset fork} (closed : store.AncestorClosed forkChoice)
    -- The fork choice store has linked bids.
    (linked : forkChoice.LinkedBids) {first root : Root} {all : List Root}
    -- The chain of the root in the optimistic store is `all`, from the root back to its ancestors.
    (chained : store.chain root = .ok all) {block : BeaconBlock preset fork}
    -- The fork choice store knows the root of the chain.
    (known : forkChoice.blocks[root]? = some block) {expected : Option Hash32}
    -- An expected hash is the block hash or the parent block hash of the bid of `block`.
    (aligned : ∀ hash, expected = some hash →
      hash = (block.body.signedExecutionPayloadBid gloas).message.blockHash ∨
        hash = (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash) :
    -- The payload chain of `all` from the expected hash holds `first` exactly in two cases.
    first ∈ store.payloadsOnChain gloas expected all ↔
      -- Either no hash is expected and `first` is the root, the first block of the chain.
      (expected = none ∧ root = first) ∨
        -- Or the full node of `first` is an ancestor of the root, in the status the hash gives.
        forkChoice.isAncestor { root, payloadStatus := expectedStatus gloas block expected }
            { root := first, payloadStatus := .full } =
          .ok true := by
  induction root using chain.induct (store := store) generalizing all block expected with
  | case1 root unknown =>
    rw [closed.kept _ _ known] at unknown
    cases unknown
  | case2 root this thisFound unknown =>
    rw [closed.kept _ _ known, Option.some.injEq] at thisFound
    subst thisFound
    rw [chain_of_parent_unknown store (closed.kept _ _ known) unknown, Except.ok.injEq] at chained
    subst chained
    rw [Store.isAncestor_full_iff gloas]
    replace unknown := closed.unknown unknown
    -- The walk stops at the block, or fails at its unknown parent.
    have walk : ∀ firstBlock : BeaconBlock preset fork,
        forkChoice.blocks[first]? = some firstBlock →
        (forkChoice.getAncestor ⟨root, expectedStatus gloas block expected⟩ firstBlock.slot =
            .ok ⟨first, .full⟩ ↔ root = first ∧ expectedStatus gloas block expected = .full) := by
      intro firstBlock firstFound
      by_cases le : block.slot ≤ firstBlock.slot
      · rw [Store.getAncestor_of_le known le]
        simp [ForkChoiceNode.mk.injEq]
      · rw [Store.getAncestor]
        split
        · simp_all
        · rename_i b bFound
          rw [known, Option.some.injEq] at bFound
          subst bFound
          simp only [le, ↓reduceIte]
          split
          · simp only [reduceCtorEq, false_iff, not_and]
            intro rfl
            rw [known, Option.some.injEq] at firstFound
            subst firstFound
            exact absurd (UInt64.le_refl _) le
          · simp_all
    simp only [payloadsOnChain, closed.kept _ _ known, List.mem_ite_nil_right,
      List.mem_singleton]
    constructor
    · rintro ⟨kept, rfl⟩
      cases expected with
      | none => exact .inl ⟨rfl, rfl⟩
      | some hash =>
        refine .inr ⟨block, known, (walk block known).mpr ⟨rfl, ?_⟩⟩
        simp only [Option.all_some, beq_iff_eq] at kept
        simp [expectedStatus, kept]
    · rintro (⟨rfl, rfl⟩ | ⟨firstBlock, firstFound, walked⟩)
      · exact ⟨rfl, rfl⟩
      · obtain ⟨rfl, full⟩ := (walk firstBlock firstFound).mp walked
        refine ⟨?_, rfl⟩
        cases expected with
        | none => rfl
        | some hash =>
          simp only [expectedStatus] at full
          split at full
          · simp_all
          · cases full
  | case3 root this thisFound parent parentFound lower ih =>
    rw [closed.kept _ _ known, Option.some.injEq] at thisFound
    subst thisFound
    rw [chain_of_lower store (closed.kept _ _ known) parentFound lower, bind_ok_iff] at chained
    obtain ⟨rest, restOk, chained⟩ := chained
    simp only [pure, Except.pure, Except.ok.injEq] at chained
    subst chained
    let bid := (block.body.signedExecutionPayloadBid gloas).message
    -- The hash that the chain expects at the parent, and the status the walk gives the parent.
    let next := if expected.all (· == bid.blockHash) then some bid.parentBlockHash else expected
    have nextParent : next = some bid.parentBlockHash := by
      by_cases kept : expected.all (· == bid.blockHash)
      · simp [next, kept]
      · cases expected with
        | none => simp at kept
        | some hash =>
          simp only [Option.all_some, beq_iff_eq] at kept
          simp only [next, Option.all_some, beq_iff_eq, kept, ↓reduceIte]
          exact congrArg some ((aligned hash rfl).resolve_left kept)
    have parentStatus :
        expectedStatus gloas parent next = Store.parentPayloadStatus block parent := by
      rw [nextParent]
      simp [expectedStatus, Store.parentPayloadStatus, gloas, bid]
    -- The fork choice store keeps the parent that the optimistic store knows.
    have parentKnown := closed.parents _ _ _ known parentFound
    have ihNext := ih restOk (block := parent) parentKnown (expected := next) (by
      intro hash isNext
      rw [nextParent, Option.some.injEq] at isNext
      subst isNext
      exact linked _ block parent known parentKnown gloas)
    rw [nextParent] at ihNext
    simp only [reduceCtorEq, false_and, false_or] at ihNext
    rw [← nextParent, parentStatus] at ihNext
    -- The list after the block is the parent's chain, filtered from the hash it expects.
    have listEq : store.payloadsOnChain gloas expected (root :: rest) =
        (if expected.all (· == bid.blockHash) then [root] else []) ++
          store.payloadsOnChain gloas next rest := by
      simp only [payloadsOnChain, closed.kept _ _ known, next, bid]
      split <;> simp
    rw [listEq, List.mem_append, ihNext]
    replace parentFound := parentKnown
    -- The walk from the parent stops at once below the block, at the parent's node.
    have parentWalk : ∀ {slot : Slot}, parent.slot ≤ slot →
        forkChoice.getAncestor ⟨block.parentRoot, Store.parentPayloadStatus block parent⟩ slot =
          .ok ⟨block.parentRoot, Store.parentPayloadStatus block parent⟩ :=
      fun le => Store.getAncestor_of_le parentFound le
    by_cases here : root = first
    · subst here
      -- The parent's walk never reaches the block, which sits above it.
      have notParent : ¬ forkChoice.isAncestor ⟨block.parentRoot,
          Store.parentPayloadStatus block parent⟩ ⟨root, .full⟩ = .ok true := by
        rw [Store.isAncestor_full_iff gloas]
        rintro ⟨firstBlock, firstFound, walked⟩
        rw [known, Option.some.injEq] at firstFound
        subst firstFound
        rw [parentWalk (UInt64.le_of_lt lower), Except.ok.injEq, ForkChoiceNode.mk.injEq]
          at walked
        rw [walked.1, known, Option.some.injEq] at parentFound
        subst parentFound
        exact absurd lower (UInt64.lt_irrefl _)
      -- The block's own walk stops at the block, with the status that the hash gives.
      have own : forkChoice.isAncestor ⟨root, expectedStatus gloas block expected⟩ ⟨root, .full⟩ =
          .ok true ↔ expectedStatus gloas block expected = .full := by
        rw [Store.isAncestor_full_iff gloas]
        constructor
        · rintro ⟨firstBlock, firstFound, walked⟩
          rw [known, Option.some.injEq] at firstFound
          subst firstFound
          rw [Store.getAncestor_of_le known (UInt64.le_refl _), Except.ok.injEq,
            ForkChoiceNode.mk.injEq] at walked
          exact walked.2
        · intro full
          exact ⟨block, known, by rw [Store.getAncestor_of_le known (UInt64.le_refl _), full]⟩
      rw [own]
      simp only [notParent, or_false, List.mem_ite_nil_right, List.mem_singleton, and_true]
      cases expected with
      | none => simp [expectedStatus]
      | some hash => simp [expectedStatus, bid]
    · -- Below the block's slot the two walks agree, and above it neither reaches the other root.
      have notHere : first ∉ (if expected.all (· == bid.blockHash) then [root] else []) := by
        split <;> simp [Ne.symm here]
      simp only [notHere, false_or, here, and_false]
      rw [Store.isAncestor_full_iff gloas, Store.isAncestor_full_iff gloas]
      refine exists_congr fun firstBlock => and_congr_right fun firstFound => ?_
      by_cases le : block.slot ≤ firstBlock.slot
      · rw [Store.getAncestor_of_le (node := ⟨root, expectedStatus gloas block expected⟩) known le,
          parentWalk (UInt64.le_trans (UInt64.le_of_lt lower) le)]
        simp only [Except.ok.injEq, ForkChoiceNode.mk.injEq, here, false_and, iff_false,
          not_and]
        intro parentIsFirst
        rw [parentIsFirst, firstFound, Option.some.injEq] at parentFound
        subst parentFound
        exact absurd (UInt64.lt_of_lt_of_le lower le) (UInt64.lt_irrefl _)
      · rw [Store.getAncestor_step (node := ⟨root, expectedStatus gloas block expected⟩) known le
          parentFound lower]
  | case4 root this thisFound parent parentFound notLower =>
    rw [closed.kept _ _ known, Option.some.injEq] at thisFound
    subst thisFound
    rw [chain_of_not_lower store (closed.kept _ _ known) parentFound notLower] at chained
    cases chained

variable {store} in
/-- From Gloas, an invalidation that succeeds walks the payload chain of each optimistic root. -/
private theorem chain_of_onInvalidatedPayload (gloas : .glamsterdam ≤ fork) {first : Root}
    {kept : OptimisticStore preset fork} (invalidated : store.onInvalidatedPayload first = .ok kept)
    {root : Root} (optimistic : root ∈ store.optimisticRoots) :
    ∃ all, store.payloadChain root = .ok (store.payloadsOnChain gloas none all) ∧
      store.chain root = .ok all := by
  obtain ⟨roots, walked⟩ := payloadChain_of_onInvalidatedPayload invalidated optimistic
  obtain ⟨all, chained, rfl⟩ := payloadChain_ok_of_glamsterdam store gloas walked
  exact ⟨all, walked, chained⟩

variable {store} in
/-- From Gloas, an invalid payload drops an optimistic root exactly as the fork choice drops it. -/
theorem onInvalidatedPayload_removeFullDescendants
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The fork choice store is ancestor closed in the optimistic store.
    {forkChoice : Store preset fork} (closed : store.AncestorClosed forkChoice)
    -- The fork choice store has linked bids.
    (linked : forkChoice.LinkedBids) {first : Root} {kept : OptimisticStore preset fork}
    -- The invalidation from the first invalid block `first` succeeds with the store `kept`.
    (invalidated : store.onInvalidatedPayload first = .ok kept) {after : Store preset fork}
    -- The fork choice removal from the full node of the same block succeeds with `after`.
    (removed : forkChoice.removeFullDescendants gloas first = .ok after) {root : Root}
    -- The root is optimistic before the invalidation.
    (optimistic : root ∈ store.optimisticRoots)
    -- The fork choice store knows the root.
    (tracked : forkChoice.blocks.contains root) :
    -- The root stays optimistic exactly when both facts below hold.
    root ∈ kept.optimisticRoots ↔
      -- The root is not the first invalid block, which the fork choice keeps without its payload.
      root ≠ first ∧
      -- The fork choice store `after` still knows the root.
      after.blocks.contains root := by
  -- The invalidation reads the payload chain of every optimistic root.
  obtain ⟨all, walked, chained⟩ := chain_of_onInvalidatedPayload gloas invalidated optimistic
  have keptIff : root ∈ kept.optimisticRoots ↔ first ∉ store.payloadsOnChain gloas none all := by
    rw [(onInvalidatedPayload_spec store invalidated).1]
    constructor
    · rintro ⟨-, other, otherOk, absent⟩
      rw [walked, Except.ok.injEq] at otherOk
      exact otherOk ▸ absent
    · exact fun absent => ⟨optimistic, _, walked, absent⟩
  obtain ⟨block, -, storeKnown, -⟩ := chain_cons store chained
  -- The fork choice store holds the root with the block of the optimistic store.
  have known : forkChoice.blocks[root]? = some block := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at tracked
    obtain ⟨found, foundOk⟩ := Option.isSome_iff_exists.mp tracked
    rw [closed.kept _ _ foundOk] at storeKnown
    rw [foundOk, storeKnown]
  -- The payload chain holds the first block exactly when it is the root.
  --
  -- Or else when the root's walk reaches its payload.
  rw [keptIff, mem_payloadsOnChain_iff gloas closed linked chained known (by simp)]
  simp only [expectedStatus, true_and, not_or]
  have contains : forkChoice.blocks.contains root := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?, known]
    rfl
  rcases Store.removeFullDescendants_eq removed with ⟨unknown, unchanged⟩ |
      ⟨dropped, -, members, -, rfl⟩
  · -- An unknown first block is reached by no walk, and the fork choice keeps every block.
    have notReached :
        ¬ forkChoice.isAncestor ⟨root, .pending⟩ ⟨first, .full⟩ = .ok true := by
      rw [Store.isAncestor_full_iff gloas]
      rintro ⟨firstBlock, firstFound, -⟩
      simp [Std.TreeMap.contains_eq_isSome_getElem?, firstFound] at unknown
    rw [unchanged]
    simp [notReached, contains]
  · -- Otherwise the fork choice drops exactly the blocks whose walk reaches that payload.
    show _ ↔ _ ∧ ((forkChoice.removeBlocks dropped).blocks.contains root)
    simp only [Std.TreeMap.contains_eq_isSome_getElem?, Store.removeBlocks_blocks]
    by_cases reached : forkChoice.isAncestor ⟨root, .pending⟩ ⟨first, .full⟩ = .ok true
    · have member := (members root).mpr ⟨contains, reached⟩
      simp [member, reached]
    · have absent : root ∉ dropped := fun member => reached ((members root).mp member).2
      simp [absent, reached, known]

variable {store} in
/-- From Gloas, both removals of one invalid payload keep the fork choice store ancestor closed.

Each known parent of the fork choice store must sit below its child before the removals. -/
theorem AncestorClosed.removeFullDescendants (gloas : .glamsterdam ≤ fork)
    {forkChoice : Store preset fork} (closed : store.AncestorClosed forkChoice)
    (below : forkChoice.ParentsBelow) {first : Root} {kept : OptimisticStore preset fork}
    (invalidated : store.onInvalidatedPayload first = .ok kept) {after : Store preset fork}
    (removed : forkChoice.removeFullDescendants gloas first = .ok after) :
    kept.AncestorClosed after := by
  have same := (onInvalidatedPayload_spec store invalidated).2.2
  -- The fork choice only drops blocks, and keeps the known parent of each block that stays.
  have fromBefore := fun (root : Root) (block : BeaconBlock preset fork) found =>
    Store.blocks_of_removeFullDescendants (root := root) (block := block) removed found
  exact ⟨fun _ _ found => same ▸ closed.kept _ _ (fromBefore _ _ found),
    fun _ _ _ found parentFound => Store.parent_of_removeFullDescendants below removed found
      (closed.parents _ _ _ (fromBefore _ _ found) (same ▸ parentFound))⟩

variable {store} in
/-- From Gloas, the fork choice store knows each optimistic root that stays after both removals. -/
theorem contains_of_removeFullDescendants
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The store of the fork choice.
    {forkChoice : Store preset fork}
    -- Its blocks are blocks of the optimistic store, and keep the parents known there.
    (closed : store.AncestorClosed forkChoice)
    -- The fork choice store has linked bids.
    (linked : forkChoice.LinkedBids)
    -- The fork choice store knows each optimistic root before the removals.
    (tracked : ∀ root ∈ store.optimisticRoots, forkChoice.blocks.contains root)
    -- The first invalid block and the optimistic store after.
    {first : Root}
    {kept : OptimisticStore preset fork}
    -- The optimistic store drops the roots whose payload chain holds `first`, giving `kept`.
    (invalidated : store.onInvalidatedPayload first = .ok kept)
    -- The fork choice store after.
    {after : Store preset fork}
    -- The removal from Gloas of the payload of `first` gives `after`.
    (removed : forkChoice.removeFullDescendants gloas first = .ok after) :
    -- The fork choice store after knows each optimistic root that stays.
    ∀ root ∈ kept.optimisticRoots, after.blocks.contains root := fun root stays => by
  -- An optimistic root that stays is one that the fork choice keeps.
  have optimistic := ((onInvalidatedPayload_spec store invalidated).1 root |>.mp stays).1
  exact ((onInvalidatedPayload_removeFullDescendants gloas closed linked invalidated removed
    optimistic (tracked root optimistic)).mp stays).2

variable {store} in
/-- From Gloas, both removals of one invalid payload keep the premises of their relation. -/
theorem AncestorClosed.onInvalidatedPayload_removeFullDescendants
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The fork choice store is ancestor closed in the optimistic store.
    {forkChoice : Store preset fork} (closed : store.AncestorClosed forkChoice)
    -- The fork choice store has linked bids.
    (linked : forkChoice.LinkedBids)
    -- Each known parent of the fork choice store sits below its child.
    (below : forkChoice.ParentsBelow)
    -- The fork choice store knows each optimistic root.
    (tracked : ∀ root ∈ store.optimisticRoots, forkChoice.blocks.contains root) {first : Root}
    -- The invalidation from the first invalid block `first` succeeds with the store `kept`.
    {kept : OptimisticStore preset fork} (invalidated : store.onInvalidatedPayload first = .ok kept)
    {after : Store preset fork}
    -- The fork choice removal from the full node of the same block succeeds with `after`.
    (removed : forkChoice.removeFullDescendants gloas first = .ok after) :
    -- The fork choice store `after` stays ancestor closed in the store `kept`.
    kept.AncestorClosed after ∧
      -- The fork choice store `after` has linked bids.
      after.LinkedBids ∧
      -- Each known parent of the fork choice store `after` sits below its child.
      after.ParentsBelow ∧
      -- The fork choice store `after` knows each optimistic root that stays.
      ∀ root ∈ kept.optimisticRoots, after.blocks.contains root :=
  ⟨closed.removeFullDescendants gloas below invalidated removed,
    linked.removeFullDescendants removed, below.removeFullDescendants removed,
    contains_of_removeFullDescendants gloas closed linked tracked invalidated removed⟩

/-! ## Runs of invalid payloads -/

/-- The chain of a block reads only the blocks of the store. -/
private theorem chain_congr {left right : OptimisticStore preset fork}
    (same : left.blocks = right.blocks) (root : Root) : left.chain root = right.chain root := by
  induction root using OptimisticStore.chain.induct left with
  | case1 root unknown =>
    rw [chain_of_unknown left unknown, chain_of_unknown right (same ▸ unknown)]
  | case2 root block found parentUnknown =>
    rw [chain_of_parent_unknown left found parentUnknown,
      chain_of_parent_unknown right (same ▸ found) (same ▸ parentUnknown)]
  | case3 root block found parent parentFound lower ih =>
    rw [chain_of_lower left found parentFound lower,
      chain_of_lower right (same ▸ found) (same ▸ parentFound) lower, ih]
  | case4 root block found parent parentFound notLower =>
    rw [chain_of_not_lower left found parentFound notLower,
      chain_of_not_lower right (same ▸ found) (same ▸ parentFound) notLower]

/-- The payload chain of a block reads only the blocks of the store. -/
private theorem payloadChain_congr {left right : OptimisticStore preset fork}
    (same : left.blocks = right.blocks) (root : Root) :
    left.payloadChain root = right.payloadChain root := by
  have filtered : ∀ (gloas : .glamsterdam ≤ fork) (roots : List Root) (expected : Option Hash32),
      left.payloadsOnChain gloas expected roots = right.payloadsOnChain gloas expected roots := by
    intro gloas roots
    induction roots with
    | nil => intro _; rfl
    | cons root rest ih =>
      intro expected
      simp only [OptimisticStore.payloadsOnChain, same, ih]
  unfold OptimisticStore.payloadChain
  simp only [chain_congr same, filtered]

/-- Whether the payload chain of a root does not hold a block, or cannot be read. -/
private def avoidsFirst (optimistic : OptimisticStore preset fork) (root first : Root) : Bool :=
  match optimistic.payloadChain root with
  | .ok chain => !chain.contains first
  | .error _ => true

/-- Two stores with the same blocks agree on which payload chains avoid a block. -/
private theorem avoidsFirst_congr {left right : OptimisticStore preset fork}
    (same : left.blocks = right.blocks) : avoidsFirst left = avoidsFirst right := by
  funext root first
  simp only [avoidsFirst, payloadChain_congr same]

variable {store} in
/-- An invalidation that succeeds keeps the optimistic roots whose payload chain avoids it. -/
private theorem onInvalidatedPayload_eq_filter {first : Root} {kept : OptimisticStore preset fork}
    (invalidated : store.onInvalidatedPayload first = .ok kept) :
    kept = { store with
      optimisticRoots := store.optimisticRoots.filter (avoidsFirst store · first) } := by
  simp only [onInvalidatedPayload, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at invalidated
  obtain ⟨roots, rootsOk, rfl⟩ := invalidated
  rw [eq_filterMap_of_filterMapM_ok (g := Option.guard (avoidsFirst store · first))
    (fun root _ answer read => ?_) rootsOk, List.filterMap_eq_filter]
  cases chained : store.payloadChain root <;>
    simp_all [avoidsFirst, bind, Except.bind, Option.guard]

variable {store} in
/-- An invalidation succeeds when the payload chain of each optimistic root can be read. -/
private theorem onInvalidatedPayload_eq_ok
    (chains : ∀ root ∈ store.optimisticRoots, ∃ chain, store.payloadChain root = .ok chain)
    (first : Root) :
    store.onInvalidatedPayload first = .ok { store with
      optimisticRoots := store.optimisticRoots.filter (avoidsFirst store · first) } := by
  have each : ∀ root ∈ store.optimisticRoots, ∃ answer, (do
      return if (← store.payloadChain root).contains first then none else some root :
        Except ForkChoiceError (Option Root)) = .ok answer := fun root member => by
    obtain ⟨chain, read⟩ := chains root member
    exact ⟨_, by rw [read]; rfl⟩
  obtain ⟨roots, rootsOk⟩ := filterMapM_ok_of_forall each
  have done : store.onInvalidatedPayload first = .ok { store with optimisticRoots := roots } := by
    unfold onInvalidatedPayload
    rw [rootsOk]
    rfl
  rw [done, ← onInvalidatedPayload_eq_filter done]

variable {store} in
/-- An invalidation that fails gives the same error for every first invalid block. -/
private theorem onInvalidatedPayload_error {first : Root} {error : ForkChoiceError}
    (failed : store.onInvalidatedPayload first = .error error) (other : Root) :
    store.onInvalidatedPayload other = .error error := by
  -- The filter fails at the first root whose payload chain fails, whatever block it tests.
  have each : ∀ roots : List Root,
      (roots.filterMapM fun root => do
        return if (← store.payloadChain root).contains first then none else some root :
          Except ForkChoiceError (List Root)) = .error error →
      (roots.filterMapM fun root => do
        return if (← store.payloadChain root).contains other then none else some root :
          Except ForkChoiceError (List Root)) = .error error := by
    intro roots
    induction roots with
    | nil => simp [pure, Except.pure]
    | cons root rest ih =>
      rw [List.filterMapM_cons, List.filterMapM_cons]
      cases read : store.payloadChain root with
      | error => simp [bind, Except.bind]
      | ok chain =>
        intro failedHere
        cases restRead : (rest.filterMapM fun root => do
            return if (← store.payloadChain root).contains first then none else some root :
              Except ForkChoiceError (List Root)) with
        | ok kept =>
          rw [restRead] at failedHere
          by_cases holds : first ∈ chain <;>
            simp [holds, bind, Except.bind, pure, Except.pure] at failedHere
        | error restError =>
          rw [restRead] at failedHere
          have same : restError = error := by
            by_cases holds : first ∈ chain <;>
              simpa [holds, bind, Except.bind, pure, Except.pure] using failedHere
          subst same
          rw [ih restRead]
          by_cases holds : other ∈ chain <;> simp [holds, bind, Except.bind, pure, Except.pure]
  unfold onInvalidatedPayload at failed ⊢
  cases filtered : (store.optimisticRoots.filterMapM fun root => do
      return if (← store.payloadChain root).contains first then none else some root :
        Except ForkChoiceError (List Root)) with
  | ok kept =>
    rw [filtered] at failed
    cases failed
  | error =>
    rw [filtered] at failed
    simp only [bind, Except.bind, Except.error.injEq] at failed
    subst failed
    rw [each _ filtered]
    rfl

/-- A run of invalidations, when every optimistic root has a payload chain, is one filter. -/
private theorem foldlM_onInvalidatedPayload_eq_filter (firsts : List Root)
    {optimistic : OptimisticStore preset fork}
    -- The payload chain of each optimistic root can be read.
    (chains : ∀ root ∈ optimistic.optimisticRoots,
      ∃ chain, optimistic.payloadChain root = .ok chain) :
    -- The run keeps the roots whose payload chain avoids every first invalid block.
    firsts.foldlM onInvalidatedPayload optimistic = .ok { optimistic with
      optimisticRoots := optimistic.optimisticRoots.filter
        fun root => firsts.all (avoidsFirst optimistic root) } := by
  induction firsts generalizing optimistic with
  | nil => simp [pure, Except.pure]
  | cons first rest ih =>
    rw [List.foldlM_cons, onInvalidatedPayload_eq_ok chains first]
    show rest.foldlM _ _ = _
    have same : avoidsFirst { optimistic with
        optimisticRoots := optimistic.optimisticRoots.filter (avoidsFirst optimistic · first) } =
          avoidsFirst optimistic := avoidsFirst_congr rfl
    rw [ih fun root member => by
      obtain ⟨chain, read⟩ := chains root (List.mem_filter.mp member).1
      exact ⟨chain, by rw [← read]; exact payloadChain_congr (by rfl) root⟩, same]
    simp only [List.filter_filter, List.all_cons, Bool.and_comm]

/-- A block that a removal keeps was in the store before it. -/
private theorem contains_of_blocks {forkChoice after : Store preset fork}
    (fromBefore : ∀ (root : Root) (block : BeaconBlock preset fork),
      after.blocks[root]? = some block → forkChoice.blocks[root]? = some block)
    {root : Root} (held : after.blocks.contains root) : forkChoice.blocks.contains root := by
  rw [Std.TreeMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at held ⊢
  obtain ⟨block, found⟩ := held
  exact ⟨block, fromBefore root block found⟩

/-- Before Gloas, one removal keeps the premises and the blocks whose payload chain avoids it. -/
private theorem one_removal
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    {optimistic : OptimisticStore preset fork} {forkChoice after : Store preset fork}
    -- The fork choice store is ancestor closed in the optimistic store.
    {first : Root} (closed : optimistic.AncestorClosed forkChoice)
    -- Each known parent of the fork choice store sits below its child.
    (below : forkChoice.ParentsBelow)
    -- The removal of `first` and its descendants succeeds with `after`.
    (removed : forkChoice.removeDescendants first = .ok after) :
    -- The two premises hold after the removal.
    optimistic.AncestorClosed after ∧ after.ParentsBelow ∧
      -- A block stays exactly when it was known and its payload chain avoids `first`.
      ∀ root, after.blocks.contains root = true ↔
        forkChoice.blocks.contains root = true ∧ avoidsFirst optimistic root first = true := by
  -- Each block of the fork choice store, taken as optimistic, follows the relation of removals.
  let all : OptimisticStore preset fork :=
    { optimistic with optimisticRoots := forkChoice.blocks.keys }
  have closedAll : all.AncestorClosed forkChoice := ⟨closed.kept, closed.parents⟩
  have sameAvoids : avoidsFirst all = avoidsFirst optimistic := avoidsFirst_congr rfl
  obtain ⟨kept, done⟩ := closedAll.onInvalidatedPayload_ok below (by simp [all]) first
  have closedAfter := closedAll.removeDescendants below done removed
  have keptEq := onInvalidatedPayload_eq_filter done
  subst keptEq
  refine ⟨⟨closedAfter.kept, closedAfter.parents⟩, below.removeDescendants removed,
    fun root => ?_⟩
  by_cases known : forkChoice.blocks.contains root = true
  · rw [← onInvalidatedPayload_removeDescendants_of_closed before closedAll done removed
      (by simpa [all] using known) known, List.mem_filter, sameAvoids]
    simp [all, known, Std.TreeMap.mem_keys, ← Std.TreeMap.contains_iff_mem]
  · exact ⟨fun held => absurd (contains_of_blocks
      (fun _ _ found => Store.blocks_of_removeDescendants removed found) held) known,
      fun held => absurd held.1 known⟩

/-- From Gloas, one removal keeps the premises and the first block or the blocks that avoid it. -/
private theorem one_full_removal
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    {optimistic : OptimisticStore preset fork} {forkChoice after : Store preset fork}
    -- The fork choice store is ancestor closed in the optimistic store.
    {first : Root} (closed : optimistic.AncestorClosed forkChoice)
    -- Each known parent of the fork choice store sits below its child.
    (below : forkChoice.ParentsBelow)
    -- The fork choice store has linked bids.
    (linked : forkChoice.LinkedBids)
    -- The removal from the payload of `first` succeeds with `after`.
    (removed : forkChoice.removeFullDescendants gloas first = .ok after) :
    -- The three premises hold after the removal.
    optimistic.AncestorClosed after ∧ after.ParentsBelow ∧ after.LinkedBids ∧
      -- A block stays exactly when it was known, and it is `first` or its chain avoids `first`.
      ∀ root, after.blocks.contains root = true ↔ forkChoice.blocks.contains root = true ∧
        (root = first ∨ avoidsFirst optimistic root first = true) := by
  -- Each block of the fork choice store, taken as optimistic, follows the relation of removals.
  let all : OptimisticStore preset fork :=
    { optimistic with optimisticRoots := forkChoice.blocks.keys }
  have closedAll : all.AncestorClosed forkChoice := ⟨closed.kept, closed.parents⟩
  have sameAvoids : avoidsFirst all = avoidsFirst optimistic := avoidsFirst_congr rfl
  obtain ⟨kept, done⟩ := closedAll.onInvalidatedPayload_ok below (by simp [all]) first
  have closedAfter := closedAll.removeFullDescendants gloas below done removed
  have keptEq := onInvalidatedPayload_eq_filter done
  subst keptEq
  refine ⟨⟨closedAfter.kept, closedAfter.parents⟩, below.removeFullDescendants removed,
    linked.removeFullDescendants removed, fun root => ?_⟩
  by_cases known : forkChoice.blocks.contains root = true
  · by_cases own : root = first
    · -- The fork choice keeps the first invalid block, without its payload.
      subst own
      have self := (Store.removeFullDescendants_self removed known).1
      simp only [true_or, and_true, known, iff_true]
      rw [Std.TreeMap.contains_eq_isSome_getElem?, self, ← Std.TreeMap.contains_eq_isSome_getElem?]
      exact known
    · rw [← (onInvalidatedPayload_removeFullDescendants gloas closedAll linked done removed
        (by simpa [all] using known) known).trans (and_iff_right own), List.mem_filter,
        sameAvoids]
      simp [all, known, own, Std.TreeMap.mem_keys, ← Std.TreeMap.contains_iff_mem]
  · exact ⟨fun held => absurd (contains_of_blocks
      (fun _ _ found => Store.blocks_of_removeFullDescendants removed found) held) known,
      fun held => absurd held.1 known⟩

/-- Before Gloas, a run of removals keeps the premises and the blocks no first block removes. -/
private theorem foldlM_removeDescendants_facts (before : fork < .glamsterdam)
    {optimistic : OptimisticStore preset fork} {after : Store preset fork} :
    -- For any list of first invalid blocks and starting fork choice store:
    ∀ (firsts : List Root) (forkChoice : Store preset fork),
    -- The starting store is ancestor closed and has parents below children.
    optimistic.AncestorClosed forkChoice → forkChoice.ParentsBelow →
    -- The run of descendant removals succeeds with `after`.
    firsts.foldlM (fun acc first => acc.removeDescendants first) forkChoice = .ok after →
    -- The two premises hold after the run.
    optimistic.AncestorClosed after ∧ after.ParentsBelow ∧
      -- A block stays exactly when it was known and its payload chain avoids each first block.
      (∀ root, after.blocks.contains root = true ↔ forkChoice.blocks.contains root = true ∧
        ∀ first ∈ firsts, avoidsFirst optimistic root first = true) ∧
      -- Each block that stays is in the starting store, unchanged.
      ∀ (root : Root) (block : BeaconBlock preset fork), after.blocks[root]? = some block →
        forkChoice.blocks[root]? = some block := by
  intro firsts
  induction firsts with
  | nil =>
    intro forkChoice closed below done
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at done
    subst done
    exact ⟨closed, below, by simp, fun _ _ found => found⟩
  | cons first rest ih =>
    intro forkChoice closed below done
    rw [List.foldlM_cons, bind_ok_iff] at done
    obtain ⟨middle, removed, done⟩ := done
    obtain ⟨closed, below, one⟩ := one_removal before closed below removed
    obtain ⟨closed, below, more, kept⟩ := ih middle closed below done
    refine ⟨closed, below, fun root => ?_, fun root block found =>
      Store.blocks_of_removeDescendants removed (kept root block found)⟩
    rw [more, one, and_assoc, List.forall_mem_cons]

/-- From Gloas, a run of removals keeps the premises and the blocks no first block removes. -/
private theorem foldlM_removeFullDescendants_facts (gloas : .glamsterdam ≤ fork)
    {optimistic : OptimisticStore preset fork} {after : Store preset fork} :
    -- For any list of first invalid blocks and starting fork choice store:
    ∀ (firsts : List Root) (forkChoice : Store preset fork),
    -- The starting store is ancestor closed, has parents below children, and has linked bids.
    optimistic.AncestorClosed forkChoice → forkChoice.ParentsBelow → forkChoice.LinkedBids →
    -- The run of full-descendant removals succeeds with `after`.
    firsts.foldlM (fun acc first => acc.removeFullDescendants gloas first) forkChoice = .ok after →
    -- The three premises hold after the run.
    optimistic.AncestorClosed after ∧ after.ParentsBelow ∧ after.LinkedBids ∧
      -- A block stays exactly when it was known, and is each first block or avoids it.
      (∀ root, after.blocks.contains root = true ↔ forkChoice.blocks.contains root = true ∧
        ∀ first ∈ firsts, root = first ∨ avoidsFirst optimistic root first = true) ∧
      -- Each block that stays is in the starting store, unchanged.
      ∀ (root : Root) (block : BeaconBlock preset fork), after.blocks[root]? = some block →
        forkChoice.blocks[root]? = some block := by
  intro firsts
  induction firsts with
  | nil =>
    intro forkChoice closed below linked done
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at done
    subst done
    exact ⟨closed, below, linked, by simp, fun _ _ found => found⟩
  | cons first rest ih =>
    intro forkChoice closed below linked done
    rw [List.foldlM_cons, bind_ok_iff] at done
    obtain ⟨middle, removed, done⟩ := done
    obtain ⟨closed, below, linked, one⟩ := one_full_removal gloas closed below linked removed
    obtain ⟨closed, below, linked, more, kept⟩ := ih middle closed below linked done
    refine ⟨closed, below, linked, fun root => ?_, fun root block found =>
      Store.blocks_of_removeFullDescendants removed (kept root block found)⟩
    rw [more, one, and_assoc, List.forall_mem_cons]

/-- Two stores inside a third, with the same known roots, hold the same block at each root. -/
private theorem blocks_eq_of_contains_iff {forkChoice left right : Store preset fork}
    (fromLeft : ∀ (root : Root) (block : BeaconBlock preset fork),
      left.blocks[root]? = some block → forkChoice.blocks[root]? = some block)
    (fromRight : ∀ (root : Root) (block : BeaconBlock preset fork),
      right.blocks[root]? = some block → forkChoice.blocks[root]? = some block)
    (same : ∀ root, left.blocks.contains root = true ↔ right.blocks.contains root = true)
    (root : Root) : left.blocks[root]? = right.blocks[root]? := by
  have sameRoot := same root
  rw [Std.TreeMap.contains_eq_isSome_getElem?, Std.TreeMap.contains_eq_isSome_getElem?] at sameRoot
  cases foundLeft : left.blocks[root]? with
  | none =>
    cases foundRight : right.blocks[root]? with
    | none => rfl
    | some _ => simp [foundLeft, foundRight] at sameRoot
  | some block =>
    cases foundRight : right.blocks[root]? with
    | none => simp [foundLeft, foundRight] at sameRoot
    | some other =>
      rw [← fromLeft root block foundLeft, ← fromRight root other foundRight]

variable {store} in
/-- A run of invalid payloads succeeds when each optimistic root has a payload chain. -/
theorem foldlM_onInvalidatedPayload_ok
    -- The payload chain of each optimistic root can be read.
    (chains : ∀ root ∈ store.optimisticRoots, ∃ chain, store.payloadChain root = .ok chain)
    -- Any finite list of first invalid block roots.
    (firsts : List Root) :
    -- The run succeeds with a store `kept`.
    ∃ kept : OptimisticStore preset fork,
      firsts.foldlM onInvalidatedPayload store = .ok kept ∧
      -- The head is unchanged.
      kept.head = store.head ∧
      -- The known blocks are unchanged.
      kept.blocks = store.blocks ∧
      -- An optimistic root stays exactly when its payload chain holds no first invalid block.
      ∀ root, root ∈ kept.optimisticRoots ↔ root ∈ store.optimisticRoots ∧
        ∃ chain, store.payloadChain root = .ok chain ∧ ∀ first ∈ firsts, first ∉ chain := by
  refine ⟨_, foldlM_onInvalidatedPayload_eq_filter firsts chains, rfl, rfl, fun root => ?_⟩
  rw [List.mem_filter, List.all_eq_true]
  constructor
  · rintro ⟨member, avoids⟩
    obtain ⟨chain, read⟩ := chains root member
    exact ⟨member, chain, read, fun first inside => by
      simpa [avoidsFirst, read] using avoids first inside⟩
  · rintro ⟨member, chain, read, avoids⟩
    exact ⟨member, fun first inside => by simpa [avoidsFirst, read] using avoids first inside⟩

variable {store} in
/-- Two runs of invalid payloads with the same first invalid blocks give the same answer. -/
theorem foldlM_onInvalidatedPayload_eq_of_mem_iff
    -- Two lists with the same first invalid block roots, in any order and with any repeats.
    {firsts others : List Root} (same : ∀ root, root ∈ others ↔ root ∈ firsts) :
    -- Both runs give the same store, or fail with the same error.
    others.foldlM onInvalidatedPayload store = firsts.foldlM onInvalidatedPayload store := by
  by_cases chains : ∀ root ∈ store.optimisticRoots, ∃ chain, store.payloadChain root = .ok chain
  · rw [foldlM_onInvalidatedPayload_eq_filter others chains,
      foldlM_onInvalidatedPayload_eq_filter firsts chains]
    have allEq : ∀ root,
        others.all (avoidsFirst store root) = firsts.all (avoidsFirst store root) := fun root => by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      simp only [same]
    simp only [allEq]
  · -- A payload chain fails, so the first step of every run fails with one error.
    obtain ⟨error, failed⟩ : ∃ error, ∀ first, store.onInvalidatedPayload first = .error error := by
      cases invalidated : store.onInvalidatedPayload default with
      | error error => exact ⟨error, fun first => onInvalidatedPayload_error invalidated first⟩
      | ok _ => exact absurd (fun root member =>
          payloadChain_of_onInvalidatedPayload invalidated member) chains
    cases others with
    | nil =>
      cases firsts with
      | nil => rfl
      | cons first _ => exact absurd ((same first).mpr List.mem_cons_self) List.not_mem_nil
    | cons other _ =>
      cases firsts with
      | nil => exact absurd ((same other).mp List.mem_cons_self) List.not_mem_nil
      | cons first _ => simp only [List.foldlM_cons, failed]; rfl

variable {store} in
/-- Before Gloas, a run of invalid payloads on both stores keeps them aligned. -/
theorem AncestorClosed.foldlM_onInvalidatedPayload_removeDescendants
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The fork choice store is ancestor closed in the optimistic store.
    {forkChoice : Store preset fork} (closed : store.AncestorClosed forkChoice)
    -- Each known parent of the fork choice store sits below its child.
    (below : forkChoice.ParentsBelow)
    -- The fork choice store knows each optimistic root.
    (tracked : ∀ root ∈ store.optimisticRoots, forkChoice.blocks.contains root)
    {firsts : List Root} {after : Store preset fork}
    -- The fork choice run of descendant removals succeeds with `after`.
    (removed : firsts.foldlM (fun acc first => acc.removeDescendants first) forkChoice =
      .ok after) :
    -- The matching optimistic run succeeds with a store `kept`.
    ∃ kept : OptimisticStore preset fork,
      firsts.foldlM onInvalidatedPayload store = .ok kept ∧
      -- The fork choice store `after` stays ancestor closed in `kept`.
      kept.AncestorClosed after ∧
      -- Each known parent of `after` stays below its child.
      after.ParentsBelow ∧
      -- An optimistic root stays exactly when `after` still contains its block.
      ∀ root, root ∈ kept.optimisticRoots ↔
        root ∈ store.optimisticRoots ∧ after.blocks.contains root := by
  obtain ⟨_, invalidated⟩ := closed.onInvalidatedPayload_ok below tracked default
  obtain ⟨closedAfter, belowAfter, keeps, -⟩ :=
    foldlM_removeDescendants_facts before firsts forkChoice closed below removed
  refine ⟨_, foldlM_onInvalidatedPayload_eq_filter firsts
      (fun root member => payloadChain_of_onInvalidatedPayload invalidated member),
    ⟨closedAfter.kept, closedAfter.parents⟩, belowAfter, fun root => ?_⟩
  rw [List.mem_filter, List.all_eq_true, keeps]
  constructor
  · exact fun ⟨member, avoids⟩ => ⟨member, tracked root member, avoids⟩
  · exact fun ⟨member, _, avoids⟩ => ⟨member, avoids⟩

variable {store} in
/-- From Gloas, a run of invalid payloads on both stores keeps them aligned.

Each first invalid block also leaves the optimistic roots. -/
theorem AncestorClosed.foldlM_onInvalidatedPayload_removeFullDescendants
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The fork choice store is ancestor closed in the optimistic store.
    {forkChoice : Store preset fork} (closed : store.AncestorClosed forkChoice)
    -- Each known parent of the fork choice store sits below its child.
    (below : forkChoice.ParentsBelow)
    -- The fork choice store has linked bids.
    (linked : forkChoice.LinkedBids)
    -- The fork choice store knows each optimistic root.
    (tracked : ∀ root ∈ store.optimisticRoots, forkChoice.blocks.contains root)
    {firsts : List Root} {after : Store preset fork}
    -- The fork choice run of full-descendant removals succeeds with `after`.
    (removed : firsts.foldlM (fun acc first => acc.removeFullDescendants gloas first) forkChoice =
      .ok after) :
    -- The matching optimistic run succeeds with a store `kept`.
    ∃ kept : OptimisticStore preset fork,
      firsts.foldlM onInvalidatedPayload store = .ok kept ∧
      -- The fork choice store `after` stays ancestor closed in `kept`.
      kept.AncestorClosed after ∧
      -- Each known parent of `after` stays below its child.
      after.ParentsBelow ∧
      -- The fork choice store `after` keeps linked bids.
      after.LinkedBids ∧
      -- An optimistic root stays iff it is no first invalid block and `after` keeps its block.
      ∀ root, root ∈ kept.optimisticRoots ↔
        root ∈ store.optimisticRoots ∧ root ∉ firsts ∧ after.blocks.contains root := by
  obtain ⟨_, invalidated⟩ := closed.onInvalidatedPayload_ok below tracked default
  obtain ⟨closedAfter, belowAfter, linkedAfter, keeps, -⟩ :=
    foldlM_removeFullDescendants_facts gloas firsts forkChoice closed below linked removed
  refine ⟨_, foldlM_onInvalidatedPayload_eq_filter firsts
      (fun root member => payloadChain_of_onInvalidatedPayload invalidated member),
    ⟨closedAfter.kept, closedAfter.parents⟩, belowAfter, linkedAfter, fun root => ?_⟩
  rw [List.mem_filter, List.all_eq_true, keeps]
  constructor
  · rintro ⟨member, avoids⟩
    refine ⟨member, fun inside => ?_, tracked root member, fun first inside =>
      .inr (avoids first inside)⟩
    -- A root heads its own payload chain, so the chain of a first invalid block holds it.
    obtain ⟨chain, read⟩ := payloadChain_of_onInvalidatedPayload invalidated member
    have head := List.mem_of_mem_head? (OptimisticStore.payloadChain_head? store read)
    simpa [avoidsFirst, read, head] using avoids root inside
  · rintro ⟨member, outside, -, avoids⟩
    refine ⟨member, fun first inside => (avoids first inside).resolve_left ?_⟩
    rintro rfl
    exact outside inside

end OptimisticStore

/-- Before Gloas, two runs of removals with the same first blocks keep the same blocks. -/
theorem Store.foldlM_removeDescendants_blocks_eq_of_mem_iff
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- Each known parent of the fork choice store sits below its child.
    {forkChoice : Store preset fork} (below : forkChoice.ParentsBelow)
    -- Two lists with the same first invalid block roots, in any order and with any repeats.
    {firsts others : List Root} (same : ∀ root, root ∈ others ↔ root ∈ firsts)
    {after other : Store preset fork}
    -- The run of descendant removals over the first list succeeds with `after`.
    (removed : firsts.foldlM (fun acc first => acc.removeDescendants first) forkChoice =
      .ok after)
    -- The run over the second list succeeds with `other`.
    (otherRemoved : others.foldlM (fun acc first => acc.removeDescendants first) forkChoice =
      .ok other)
    -- Any block root.
    (root : Root) :
    -- Both runs leave the same block, or none, at the root.
    other.blocks[root]? = after.blocks[root]? := by
  -- An optimistic store with the same blocks reads the payload chains.
  let optimistic : OptimisticStore preset fork :=
    { optimisticRoots := [], head := default, blocks := forkChoice.blocks }
  have closed : optimistic.AncestorClosed forkChoice := .of_eq rfl
  obtain ⟨-, -, keeps, fromStore⟩ :=
    OptimisticStore.foldlM_removeDescendants_facts before firsts forkChoice closed below removed
  obtain ⟨-, -, otherKeeps, otherFrom⟩ := OptimisticStore.foldlM_removeDescendants_facts before
    others forkChoice closed below otherRemoved
  exact OptimisticStore.blocks_eq_of_contains_iff otherFrom fromStore (fun key => by
    rw [otherKeeps, keeps]
    simp only [same]) root

/-- From Gloas, two runs of removals with the same first blocks keep the same blocks. -/
theorem Store.foldlM_removeFullDescendants_blocks_eq_of_mem_iff
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- Each known parent of the fork choice store sits below its child.
    {forkChoice : Store preset fork} (below : forkChoice.ParentsBelow)
    -- The fork choice store has linked bids.
    (linked : forkChoice.LinkedBids)
    -- Two lists with the same first invalid block roots, in any order and with any repeats.
    {firsts others : List Root} (same : ∀ root, root ∈ others ↔ root ∈ firsts)
    {after other : Store preset fork}
    -- The run of full-descendant removals over the first list succeeds with `after`.
    (removed : firsts.foldlM (fun acc first => acc.removeFullDescendants gloas first) forkChoice =
      .ok after)
    -- The run over the second list succeeds with `other`.
    (otherRemoved : others.foldlM (fun acc first => acc.removeFullDescendants gloas first)
      forkChoice = .ok other)
    -- Any block root.
    (root : Root) :
    -- Both runs leave the same block, or none, at the root.
    other.blocks[root]? = after.blocks[root]? := by
  -- An optimistic store with the same blocks reads the payload chains.
  let optimistic : OptimisticStore preset fork :=
    { optimisticRoots := [], head := default, blocks := forkChoice.blocks }
  have closed : optimistic.AncestorClosed forkChoice := .of_eq rfl
  obtain ⟨-, -, -, keeps, fromStore⟩ := OptimisticStore.foldlM_removeFullDescendants_facts gloas
    firsts forkChoice closed below linked removed
  obtain ⟨-, -, -, otherKeeps, otherFrom⟩ := OptimisticStore.foldlM_removeFullDescendants_facts
    gloas others forkChoice closed below linked otherRemoved
  exact OptimisticStore.blocks_eq_of_contains_iff otherFrom fromStore (fun key => by
    rw [otherKeeps, keeps]
    simp only [same]) root

namespace Store

variable {config : Config} {store : Store preset fork}

/-- A block stays exactly when, in the original store, it descends from no invalid full node. -/
theorem contains_foldlM_removeFullDescendants_iff
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- Each known parent sits below its child.
    (below : store.ParentsBelow)
    -- Each bid links to the block hash or parent block hash of the parent's bid.
    (linked : store.LinkedBids) {firsts : List Root} {after : Store preset fork}
    -- Each step removes a payload and all blocks that descend from its full node.
    (removed : firsts.foldlM (fun acc first => acc.removeFullDescendants gloas first) store =
      .ok after) (root : Root) :
    -- A root stays exactly when the original store held it and the next condition holds.
    after.blocks.contains root = true ↔ store.blocks.contains root = true ∧
      -- In the original store its block descended from none of the invalid full nodes.
      ∀ first ∈ firsts, store.isAncestor { root } { root := first, payloadStatus := .full } ≠
        .ok true := by
  -- The payload chains of the original store give one test for the whole run.
  let optimistic : OptimisticStore preset fork :=
    { optimisticRoots := [], head := default, blocks := store.blocks }
  have closed : optimistic.AncestorClosed store := .of_eq rfl
  obtain ⟨-, -, -, keeps, -⟩ := OptimisticStore.foldlM_removeFullDescendants_facts gloas
    firsts store closed below linked removed
  rw [keeps]
  refine and_congr_right fun held => ?_
  rw [Std.TreeMap.contains_eq_isSome_getElem?] at held
  obtain ⟨block, found⟩ := Option.isSome_iff_exists.mp held
  obtain ⟨roots, walked⟩ := OptimisticStore.payloadChain_exists (store := optimistic) below found
  obtain ⟨all, chained, rfl⟩ :=
    OptimisticStore.payloadChain_ok_of_glamsterdam optimistic gloas walked
  refine forall_congr' fun first => forall_congr' fun _ => ?_
  -- A root heads its own payload chain, but its pending node is above its full node.
  by_cases same : root = first
  · subst first
    simp [isAncestor_full_self gloas found]
  have member := OptimisticStore.mem_payloadsOnChain_iff (first := first) (expected := none)
    gloas closed linked chained found (by simp)
  simp [OptimisticStore.avoidsFirst, walked, same, member, OptimisticStore.expectedStatus]

/-- Which payloads, votes and proposer boost a run leaves at each known root. -/
theorem foldlM_removeFullDescendants_kept
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {firsts : List Root} {after : Store preset fork}
    -- Each step removes a payload and all blocks that descend from its full node.
    (removed : firsts.foldlM (fun acc first => acc.removeFullDescendants gloas first) store =
      .ok after)
    -- The store holds the block before the run.
    {root : Root} (known : store.blocks.contains root) :
    -- The payload stays if the block stays and its root is outside the list.
    (after.payloads gloas)[root]? =
      (if after.blocks.contains root ∧ root ∉ firsts then (store.payloads gloas)[root]? else none) ∧
    -- A vote for the block stays when the block stays, except a vote for an invalid payload.
    (∀ {validator : ValidatorIndex} {message : LatestMessage fork},
      store.latestMessages[validator]? = some message → message.root = root →
      after.latestMessages[validator]? =
        if after.blocks.contains root ∧ (root ∉ firsts ∨ message.payloadPresent gloas = false)
        then some message else none) ∧
    -- A boost of the block stays when the block stays.
    (store.proposerBoostRoot = root →
      after.proposerBoostRoot =
        if after.blocks.contains root then root else Vector.replicate 32 0) := by
  induction firsts using List.reverseRecOn generalizing after with
  | nil =>
    cases removed
    simp [known]
    exact fun voted _ => voted
  | append_singleton firsts first ih =>
    -- Split off the last removal so that the induction hypothesis reads the original votes.
    rw [List.foldlM_append, bind_ok_iff] at removed
    obtain ⟨middle, before, last⟩ := removed
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure] at last
    rcases removeFullDescendants_eq last with ⟨unknown, rfl⟩ | ⟨roots, -, -, -, rfl⟩
    · -- An unknown root has already lost its payload and votes if it was known at the start.
      by_cases same : root = first
      · subst first
        simpa [unknown] using ih before
      · simpa [same] using ih before
    obtain ⟨payload, votes, boost⟩ := ih before
    -- A block present at the previous step leaves exactly when the last removal drops its root.
    have kept : (middle.removeBlocks roots).blocks.contains root =
        (middle.blocks.contains root && !roots.contains root) := by
      simp only [Std.TreeMap.contains_eq_isSome_getElem?, removeBlocks_blocks]
      cases roots.contains root <;> simp
    refine ⟨?_, ?_, ?_⟩
    · simp only [Std.TreeMap.getElem?_filter', removeBlocks_payloads, payload, kept]
      by_cases dropped : root ∈ roots <;> cases (store.payloads gloas)[root]? <;>
        simp [dropped, apply_ite (Option.filter _), Option.filter_some, ite_and]
    · intro validator message voted atRoot
      simp only [Std.TreeMap.getElem?_filter', removeBlocks_latestMessages, votes voted atRoot,
        kept, apply_ite (Option.filter _), Option.filter_none,
        Option.filter_some, atRoot]
      cases message.payloadPresent gloas <;> by_cases dropped : root ∈ roots <;>
        simp [dropped, ite_and]
    · intro boosted
      simp only [removeBlocks_proposerBoostRoot, boost boosted, kept]
      cases middle.blocks.contains root <;> simp

variable (config store) in
/-- A leaf that agrees with the checkpoints, reached from a node through children. -/
inductive ViableLeafAbove : ForkChoiceNode → ForkChoiceNode → Prop where
  /-- A node without children that agrees with the checkpoints is its own viable leaf. -/
  | leaf {node : ForkChoiceNode} : store.getNodeChildren node = .ok [] →
      store.isViableLeaf config node = .ok true → ViableLeafAbove node node
  /-- A viable leaf of a child is a viable leaf of its parent. -/
  | child {node child leaf : ForkChoiceNode} {children : List ForkChoiceNode} :
      store.getNodeChildren node = .ok children → child ∈ children →
      ViableLeafAbove child leaf → ViableLeafAbove node leaf

/-- A tree filtered from a node is non-empty exactly when a viable leaf is reached from it. -/
private theorem filterNodeTree_ne_nil_iff :
    ∀ {node : ForkChoiceNode} {nodes : List ForkChoiceNode},
      store.filterNodeTree config node = .ok nodes →
      (nodes ≠ [] ↔ ∃ leaf, store.ViableLeafAbove config node leaf) := by
  intro node
  induction hrank : store.nodeRank node using Nat.strong_induction_on generalizing node with
  | _ rank ih =>
  intro nodes walk
  rw [filterNodeTree, bind_ok_iff] at walk
  obtain ⟨children, childrenOk, walk⟩ := walk
  by_cases empty : children.isEmpty
  · have nil : children = [] := List.isEmpty_iff.mp empty
    subst nil
    simp only [empty, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at walk
    obtain ⟨isViable, viableOk, rfl⟩ := walk
    constructor
    · intro ne
      cases isViable
      · exact absurd rfl ne
      · exact ⟨node, .leaf childrenOk viableOk⟩
    · rintro ⟨leaf, reach⟩
      cases reach with
      | leaf _ ok =>
        rw [viableOk, Except.ok.injEq] at ok
        subst ok
        simp
      | child ok mem _ =>
        rw [childrenOk, Except.ok.injEq] at ok
        subst ok
        cases mem
  simp only [empty, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at walk
  obtain ⟨viable, viableOk, rfl⟩ := walk
  have below_iff : ∀ child ∈ children, ∀ below,
      store.nodeRank child < store.nodeRank node → store.filterNodeTree config child = .ok below →
        (below ≠ [] ↔ ∃ leaf, store.ViableLeafAbove config child leaf) :=
    fun child _ below lower belowOk => ih _ (hrank ▸ lower) rfl belowOk
  constructor
  · intro ne
    have ne' : viable ≠ [] := fun h => ne (by simp [h])
    obtain ⟨y, yMem⟩ := List.exists_mem_of_ne_nil _ ne'
    obtain ⟨child, childMem, below, belowOk, yBelow⟩ := (mem_of_flatMapM_ok viableOk y).mp yMem
    split at belowOk
    · rename_i lower
      obtain ⟨leaf, reach⟩ := (below_iff child childMem below lower belowOk).mp
        (List.ne_nil_of_mem yBelow)
      exact ⟨leaf, .child childrenOk childMem reach⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at belowOk
  · rintro ⟨leaf, reach⟩
    cases reach with
    | leaf nil _ =>
      rw [childrenOk, Except.ok.injEq] at nil
      subst nil
      simp at empty
    | child ok childMem reach =>
      rw [childrenOk, Except.ok.injEq] at ok
      subst ok
      obtain ⟨below, belowOk⟩ := flatMapM_ok_of_mem viableOk _ childMem
      split at belowOk
      · rename_i lower
        have nonempty := (below_iff _ childMem below lower belowOk).mpr ⟨leaf, reach⟩
        obtain ⟨y, yBelow⟩ := List.exists_mem_of_ne_nil _ nonempty
        have yMem := (mem_of_flatMapM_ok viableOk y).mpr
          ⟨_, childMem, below, by simp [lower, belowOk], yBelow⟩
        have ne' : viable ≠ [] := List.ne_nil_of_mem yMem
        simp [ne']
      · simp [throw, throwThe, MonadExceptOf.throw] at belowOk

/-- A tree filtered from a node is empty exactly when no viable leaf is reached from it. -/
theorem filterNodeTree_eq_nil_iff {node : ForkChoiceNode} {nodes : List ForkChoiceNode}
    (tree : store.filterNodeTree config node = .ok nodes) :
    nodes = [] ↔ ¬∃ leaf, store.ViableLeafAbove config node leaf := by
  rw [← filterNodeTree_ne_nil_iff tree]
  exact not_not.symm

/-- When the justified block was dropped, the tree has no viable branch. -/
theorem hasNoViableBranch_of_not_contains
    (dropped : store.blocks.contains store.justifiedCheckpoint.root = false) :
    store.hasNoViableBranch config = .ok true := by
  simp [hasNoViableBranch, dropped]
  rfl

/-- With the justified block known, the second case holds exactly when no viable leaf is reached.

The leaves are reached from the justified block, and the filter of the tree must succeed. -/
theorem hasNoViableBranch_eq_ok_true_iff
    (known : store.blocks.contains store.justifiedCheckpoint.root = true)
    {nodes : List ForkChoiceNode} (tree : store.getFilteredNodeTree config = .ok nodes) :
    store.hasNoViableBranch config = .ok true ↔
      ¬∃ leaf, store.ViableLeafAbove config { root := store.justifiedCheckpoint.root } leaf := by
  rw [← filterNodeTree_eq_nil_iff tree]
  simp [hasNoViableBranch, known, tree, bind, Except.bind, pure, Except.pure]

end Store

/-- A node whose head is optimistic is an optimistic node, whatever its tree, at every fork. -/
theorem isOptimisticNode_of_isHeadOptimistic {config : Config}
    {optimistic : OptimisticStore preset fork} (store : Store preset fork)
    (head : optimistic.isHeadOptimistic config = .ok true) :
    isOptimisticNode config optimistic store = .ok true := by
  simp only [isOptimisticNode, head, bind, Except.bind, ↓reduceIte]
  rfl

/-- A node fails, at every fork, as the optimism of its head fails. -/
theorem isOptimisticNode_of_isHeadOptimistic_error {config : Config}
    {optimistic : OptimisticStore preset fork} (store : Store preset fork)
    {error : ForkChoiceError} (failed : optimistic.isHeadOptimistic config = .error error) :
    isOptimisticNode config optimistic store = .error error := by
  simp only [isOptimisticNode, failed, bind, Except.bind]

/-- At every fork, a node whose head is not optimistic is optimistic exactly in the second case.

That case needs a dropped block at or above the justified block, then no viable branch. -/
theorem isOptimisticNode_of_not_isHeadOptimistic {config : Config}
    {optimistic : OptimisticStore preset fork} (store : Store preset fork)
    (head : optimistic.isHeadOptimistic config = .ok false)
    {dropped : Bool} (found : optimistic.invalidatedAbove store = .ok dropped) :
    isOptimisticNode config optimistic store =
      if dropped then store.hasNoViableBranch config else .ok false := by
  cases dropped
  · simp [isOptimisticNode, head, found, bind, Except.bind]
    rfl
  · simp [isOptimisticNode, head, found, bind, Except.bind]

/-- The execution layer of the sources of a payload whose status is not valid.

It accepts every payload exactly when the payload is not yet validated. -/
@[simp]
theorem BlockSources.withPayloadStatus_engine_of_ne (sources : BlockSources preset fork)
    {status : PayloadValidationStatus} (notValid : status ≠ PAYLOAD_STATUS_VALID) :
    (sources.withPayloadStatus status).engine =
      .constant (decide (status = PAYLOAD_STATUS_NOT_VALIDATED)) := by
  simp [BlockSources.withPayloadStatus, notValid]

/-- From Gloas: an envelope whose payload is invalidated is rejected. -/
theorem Store.onExecutionPayloadEnvelope_ne_ok_of_invalidated {config : Config}
    {store : Store preset fork} {checks : SignatureChecks} {sources : BlockSources preset fork}
    {gloas : .glamsterdam ≤ fork} {signed : SignedExecutionPayloadEnvelope preset fork}
    (after : Store preset fork) :
    store.onExecutionPayloadEnvelope config checks
      (sources.withPayloadStatus PAYLOAD_STATUS_INVALIDATED) gloas signed ≠ .ok after := by
  intro accepted
  obtain ⟨_, _, _, verified, _⟩ := Store.onExecutionPayloadEnvelope_ok accepted
  rw [BlockSources.withPayloadStatus_engine_of_ne sources (by decide)] at verified
  exact verifyExecutionPayloadEnvelope_constant_false verified

/-- From Gloas, the optimism of its node lets a builder bid exactly when the node is not optimistic.
-/
theorem mayBuilderSubmitBid_eq_ok_iff {config : Config} {optimistic : OptimisticStore preset fork}
    {store : Store preset fork} {gloas : .glamsterdam ≤ fork} {may : Bool} :
    mayBuilderSubmitBid config optimistic store gloas = .ok may ↔
      isOptimisticNode config optimistic store = .ok !may := by
  unfold mayBuilderSubmitBid
  cases isOptimisticNode config optimistic store with
  | error => simp [bind, Except.bind]
  | ok optimisticNode =>
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
    cases may <;> cases optimisticNode <;> decide

/-- The answer lets the unit be imported exactly for a valid or a not validated payload. -/
theorem importAction_eq_accept_iff {answer : PayloadAnswer} :
    importAction answer = .accept ↔ ∃ status latestValidHash,
      answer = .status status latestValidHash ∧
        (status = PAYLOAD_STATUS_VALID ∨ status = PAYLOAD_STATUS_NOT_VALIDATED) := by
  cases answer with
  | failure => simp [importAction]
  | status status latestValidHash =>
    by_cases imported : status = PAYLOAD_STATUS_VALID ∨ status = PAYLOAD_STATUS_NOT_VALIDATED
    · simp [importAction, imported]
    · by_cases invalid : status = PAYLOAD_STATUS_INVALIDATED
      · subst invalid
        cases latestValidHash <;>
          simp [importAction, PAYLOAD_STATUS_INVALIDATED, PAYLOAD_STATUS_VALID,
            PAYLOAD_STATUS_NOT_VALIDATED]
      · simp [importAction, imported, invalid]

/-- The unit alone is rejected exactly for an invalidated payload without a latest valid hash. -/
theorem importAction_eq_reject_iff {answer : PayloadAnswer} :
    importAction answer = .reject ↔ answer = .status PAYLOAD_STATUS_INVALIDATED none := by
  cases answer with
  | failure => simp [importAction]
  | status status hash =>
    by_cases invalid : status = PAYLOAD_STATUS_INVALIDATED
    · subst invalid
      cases hash <;> simp [importAction, PAYLOAD_STATUS_INVALIDATED, PAYLOAD_STATUS_VALID,
          PAYLOAD_STATUS_NOT_VALIDATED]
    · by_cases imported : status = PAYLOAD_STATUS_VALID ∨ status = PAYLOAD_STATUS_NOT_VALIDATED
      · simp [importAction, imported, invalid]
      · simp [importAction, imported, invalid]

/-- The answer asks to invalidate from a hash exactly for an invalidated payload with that hash. -/
theorem importAction_eq_invalidate_iff {answer : PayloadAnswer} {latestValidHash : Hash32} :
    importAction answer = .invalidate latestValidHash ↔
      answer = .status PAYLOAD_STATUS_INVALIDATED (some latestValidHash) := by
  cases answer with
  | failure => simp [importAction]
  | status status hash =>
    by_cases invalid : status = PAYLOAD_STATUS_INVALIDATED
    · subst invalid
      cases hash <;> simp [importAction, PAYLOAD_STATUS_INVALIDATED, PAYLOAD_STATUS_VALID,
          PAYLOAD_STATUS_NOT_VALIDATED, eq_comm]
    · by_cases imported : status = PAYLOAD_STATUS_VALID ∨ status = PAYLOAD_STATUS_NOT_VALIDATED
      · simp [importAction, imported, invalid]
      · simp [importAction, imported, invalid]

/-- The unit is deferred exactly for an error, or for a status outside the three of the source. -/
theorem importAction_eq_defer_iff {answer : PayloadAnswer} :
    importAction answer = .defer ↔ answer = .failure ∨ ∃ status latestValidHash,
      answer = .status status latestValidHash ∧ status ≠ PAYLOAD_STATUS_VALID ∧
        status ≠ PAYLOAD_STATUS_NOT_VALIDATED ∧ status ≠ PAYLOAD_STATUS_INVALIDATED := by
  cases answer with
  | failure => simp [importAction]
  | status status hash =>
    by_cases invalid : status = PAYLOAD_STATUS_INVALIDATED
    · subst invalid
      cases hash <;> simp [importAction, PAYLOAD_STATUS_INVALIDATED, PAYLOAD_STATUS_VALID,
          PAYLOAD_STATUS_NOT_VALIDATED]
    · by_cases imported : status = PAYLOAD_STATUS_VALID ∨ status = PAYLOAD_STATUS_NOT_VALIDATED
      · simp only [importAction, imported, ↓reduceIte, reduceCtorEq, false_iff]
        rintro (_ | ⟨_, _, same, valid, notValidated, _⟩)
        · contradiction
        · cases same
          exact imported.elim valid notValidated
      · simp only [importAction, imported, invalid, ↓reduceIte, true_iff]
        exact .inr ⟨status, hash, rfl, fun same => imported (.inl same),
          fun same => imported (.inr same), invalid⟩

/-- An optimistic validator may not sign exactly under the seven domain types of the rule.

They are those of a block, an attestation, a selection proof and an aggregate and proof.

They are also those of a sync committee message, its selection proof and a contribution. -/
theorem isOptimisticRestrictedDomain_iff (domainType : DomainType) :
    isOptimisticRestrictedDomain domainType = true ↔
      domainType = DOMAIN_BEACON_PROPOSER ∨ domainType = DOMAIN_BEACON_ATTESTER ∨
        domainType = DOMAIN_SELECTION_PROOF ∨ domainType = DOMAIN_AGGREGATE_AND_PROOF ∨
        domainType = DOMAIN_SYNC_COMMITTEE ∨ domainType = DOMAIN_SYNC_COMMITTEE_SELECTION_PROOF ∨
        domainType = DOMAIN_CONTRIBUTION_AND_PROOF := by
  simp [isOptimisticRestrictedDomain]

end EthLib.Consensus
