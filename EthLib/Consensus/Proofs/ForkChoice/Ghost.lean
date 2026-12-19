module

public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Consensus.Proofs.ForkChoice.AttestationScores
public import EthLib.Consensus.Proofs.ForkChoice.Head
public import EthLib.Consensus.Proofs.Models.ForkChoice.LmdGhost
public import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.ForkChoice.Supporters

/-!
# Proofs: the head of the fork choice is LMD-GHOST

The head rule of the store is the rule of the LMD-GHOST model, before Gloas.

The proposer boost counts as one more vote, for the boosted block.

The stake of that vote is the score of the boost.

The model is Algorithm 3.1 of Gasper, [arXiv 2003.03052v3](https://arxiv.org/abs/2003.03052v3).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models.ForkChoice

variable {preset : Preset} {fork : Fork}

section ProposerScore

open Uint64 Models

/-- The proposer score fits in 64 bits for every active stake up to a cap.

It divides the unslashed active total by the slots of an epoch, then multiplies by the boost. -/
structure Config.ProposerScoreFits (config : Config) (preset : Preset) (cap : ℕ) : Prop where
  -- The cap itself must stay below `2^64`, or the total fails.
  total : cap < 2 ^ 64
  -- The total is at least one increment, so the increment and the cap bound it.
  --
  -- The product of that bound and the boost must stay below `2^64`, or the checked product fails.
  --
  -- So the proposer score succeeds when the boost times the largest possible total fits in 64 bits.
  share : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat cap * config.PROPOSER_SCORE_BOOST.toNat <
    2 ^ 64

/-- The mainnet proposer score fits for an active stake up to `2 * 10^17` Gwei. -/
theorem Config.proposerScoreFits_mainnet :
    Config.mainnet.ProposerScoreFits Preset.mainnet (2 * 10 ^ 17) := by
  constructor <;> decide

/-- The minimal proposer score fits for an active stake up to `2 * 10^17` Gwei. -/
theorem Config.proposerScoreFits_minimal :
    Config.minimal.ProposerScoreFits Preset.minimal (2 * 10 ^ 17) := by
  constructor <;> decide

/-- The proposer score of a state succeeds when its active stake is at most a cap that fits.

The registry must stay within its limit, and an epoch must have a slot. -/
theorem computeProposerScore_exists {config : Config} {cap : ℕ}
    (fits : config.ProposerScoreFits preset cap) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    {state : BeaconState preset fork} (within : state.RegistryWithinLimit)
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ cap) :
    ∃ score, computeProposerScore config state = .ok score := by
  obtain ⟨active, activeOk⟩ := getTotalActiveBalance_exists within (by have := fits.total; omega)
  -- Each unslashed active index is an active index of the registry.
  have subset : ∀ v ∈ (unslashedActiveBalances state).map (·.1),
      v ∈ getActiveValidatorIndices state (getCurrentEpoch state) :=
    fun _ member => mem_getActiveValidatorIndices_of_mem_unslashedActiveBalances member
  obtain ⟨total, totalOk⟩ :=
    getTotalBalance_exists_of_subset (getTotalActiveBalance_ok activeOk) subset
  obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp totalOk
  have stakeLe : stake (fun v => balanceAt state v.toNat)
      ((unslashedActiveBalances state).map (·.1)).toFinset ≤ cap :=
    le_trans (stake_mono (w := fun v => balanceAt state v.toNat) fun v member =>
      List.mem_toFinset.mpr (subset v (List.mem_toFinset.mp member))) bounded
  have slotsNe : preset.SLOTS_PER_EPOCH ≠ 0 := by
    intro zero
    simp [zero] at positive
  -- The quotient is at most the total, which is at most the larger of increment and cap.
  have productFits : (total / preset.SLOTS_PER_EPOCH).toNat * config.PROPOSER_SCORE_BOOST.toNat <
      2 ^ 64 := by
    rw [UInt64.toNat_div]
    calc (total.toNat / preset.SLOTS_PER_EPOCH.toNat) * config.PROPOSER_SCORE_BOOST.toNat
        ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat cap * config.PROPOSER_SCORE_BOOST.toNat :=
          Nat.mul_le_mul_right _ (le_trans (Nat.div_le_self _ _)
            (by rw [totalEq]; exact max_le_max le_rfl stakeLe))
      _ < 2 ^ 64 := fits.share
  have quotientOk :
      divChecked total preset.SLOTS_PER_EPOCH = .ok (total / preset.SLOTS_PER_EPOCH) :=
    divChecked_ok_iff.mpr ⟨slotsNe, UInt64.toNat_div _ _⟩
  refine ⟨total / preset.SLOTS_PER_EPOCH * config.PROPOSER_SCORE_BOOST / 100, ?_⟩
  simp only [computeProposerScore, calculateCommitteeFraction, totalOk, quotientOk,
    mulChecked_of_lt productFits,
    Except.mapError, bind, Except.bind, pure, Except.pure]

end ProposerScore

namespace Store

variable (store : Store preset fork)

/-- Each known block whose parent is known sits at a later slot than its parent. -/
def ParentsBelow : Prop :=
  ∀ (root : Root) (block parent : BeaconBlock preset fork), store.blocks[root]? = some block →
    store.blocks[block.parentRoot]? = some parent → parent.slot < block.slot

variable {store} in
/-- A store whose blocks all appear, unchanged, in a store with parents below has parents below. -/
theorem ParentsBelow.mono {after : Store preset fork} (below : store.ParentsBelow)
    (kept : ∀ (root : Root) (block : BeaconBlock preset fork), after.blocks[root]? = some block →
      store.blocks[root]? = some block) : after.ParentsBelow :=
  fun root block parent found parentFound =>
    below root block parent (kept _ _ found) (kept _ _ parentFound)

/-- The height of a root in the tree of the store.

A known block sits at its slot plus 2, an unknown root at 1, and the common root at 0. -/
def treeHeight : Option Root → ℕ
  | none => 0
  | some root =>
    match store.blocks[root]? with
    | some block => block.slot.toNat + 2
    | none => 1

/-- The parent of a root in the tree of the store.

A known block hangs under its parent root, and an unknown root under the common root. -/
def treeParent : Option Root → Option Root
  | none => none
  | some root => store.blocks[root]?.map (·.parentRoot)

variable {store}

/-- The tree of the known blocks of a store whose parents sit at lower slots. -/
def blockTree (lower : store.ParentsBelow) : BlockTree (Option Root) where
  -- The known blocks of the store form a tree, and an unknown root hangs under a common root.
  genesis := none
  parent := store.treeParent
  -- The slot of a block serves as its height, so a known parent has to sit at a lower slot.
  height := store.treeHeight
  parent_genesis := rfl
  height_parent := by
    rintro (_ | root) hne
    · exact absurd rfl hne
    simp only [treeParent, treeHeight]
    cases found : store.blocks[root]? with
    | none => simp
    | some block =>
      simp only [Option.map_some]
      cases parentFound : store.blocks[block.parentRoot]? with
      | none => simp
      | some parent =>
        have := UInt64.lt_iff_toNat_lt.mp (lower root block parent found parentFound)
        dsimp only
        omega

variable {lower : store.ParentsBelow}

theorem blockTree_parent_of {root : Root} {block : BeaconBlock preset fork}
    (found : store.blocks[root]? = some block) :
    (blockTree lower).parent (some root) = some block.parentRoot := by
  simp [blockTree, treeParent, found]

theorem blockTree_height_of {root : Root} {block : BeaconBlock preset fork}
    (found : store.blocks[root]? = some block) :
    (blockTree lower).height (some root) = block.slot.toNat + 2 := by
  simp [blockTree, treeHeight, found]

/-- A root is a child of another exactly when it is a known block with that parent root. -/
theorem blockTree_isChild_iff {child root : Root} :
    (blockTree lower).IsChild (some child) (some root) ↔
      ∃ block, store.blocks[child]? = some block ∧ block.parentRoot = root := by
  simp only [BlockTree.IsChild, blockTree, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
    treeParent, Option.map_eq_some_iff]

/-- The children of a held node can be computed, when parents sit below their children.

Each child is a held node of lower rank. -/
theorem getNodeChildren_held (lower : store.ParentsBelow) {node : ForkChoiceNode}
    {block : BeaconBlock preset fork} (found : store.blocks[node.root]? = some block) :
    ∃ children, store.getNodeChildren node = .ok children ∧ ∀ child ∈ children,
      ∃ childBlock, store.blocks[child.root]? = some childBlock ∧
        store.nodeRank child < store.nodeRank node := by
  -- A child block sits at a later slot than its parent, so its rank is lower.
  have climbs : ∀ (child : ForkChoiceNode) (childBlock : BeaconBlock preset fork),
      child.payloadStatus = .pending → store.blocks[child.root]? = some childBlock →
      childBlock.parentRoot = node.root → store.nodeRank child < store.nodeRank node := by
    intro child childBlock pending childFound parent
    have below : childBlock.slot.toNat > block.slot.toNat :=
      UInt64.lt_iff_toNat_lt.mp (lower _ childBlock block childFound (parent ▸ found))
    have := childBlock.slot.toNat_lt
    simp only [nodeRank, childFound, found, pending, ↓reduceIte]
    split <;> omega
  by_cases gloas : .glamsterdam ≤ fork
  · by_cases pending : node.payloadStatus = .pending
    · -- A pending node has the empty node and maybe the full node of its block.
      refine ⟨_, getNodeChildren_of_pending gloas pending, fun child member => ⟨block, ?_, ?_⟩⟩ <;>
        · simp only [List.mem_cons] at member
          rcases member with rfl | member
          · simp [nodeRank, found, pending]
          · split at member
            · rw [List.mem_singleton.mp member]
              simp [nodeRank, found, pending]
            · cases member
    · obtain ⟨children, childrenOk⟩ :=
        getNodeChildren_ok_of_known (status := node.payloadStatus) found
      refine ⟨children, childrenOk, fun child member => ?_⟩
      obtain ⟨childPending, childBlock, -, childFound, parent, -⟩ :=
        (mem_getNodeChildren_of_gloas gloas pending childrenOk).mp member
      exact ⟨childBlock, childFound, climbs child childBlock childPending childFound parent⟩
  · have before : fork < .glamsterdam := Nat.lt_of_not_le gloas
    obtain ⟨children, childrenOk⟩ :=
      getNodeChildren_ok_of_known (status := node.payloadStatus) found
    refine ⟨children, childrenOk, fun child member => ?_⟩
    obtain ⟨childPending, childBlock, childFound, parent⟩ :=
      (mem_getNodeChildren before childrenOk).mp member
    exact ⟨childBlock, childFound, climbs child childBlock childPending childFound parent⟩

/-- Before Gloas, the ancestor walk from a known block above the slot moves to its parent. -/
theorem getAncestor_of_gt {node : ForkChoiceNode} {slot : Slot}
    {block parent : BeaconBlock preset fork} (before : fork < .glamsterdam)
    (found : store.blocks[node.root]? = some block) (above : ¬ block.slot ≤ slot)
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    (parentLower : parent.slot < block.slot) :
    store.getAncestor node slot = store.getAncestor { root := block.parentRoot } slot := by
  rw [getAncestor_step found above parentFound parentLower, parentPayloadStatus_of_lt before]

/-- A block whose parent descends from a node descends from it too.

That needs the parent at an earlier slot than the block. -/
theorem isAncestor_of_parent {root : Root} {block parent : BeaconBlock preset fork}
    {ancestor : ForkChoiceNode}
    (found : store.blocks[root]? = some block)
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    (lower : parent.slot < block.slot)
    (descends : store.isAncestor { root := block.parentRoot } ancestor = .ok true) :
    store.isAncestor { root } ancestor = .ok true := by
  obtain ⟨_, held⟩ := held_of_isAncestor descends
  exact isAncestor_trans parentFound held
    (isAncestor_pending_parent_of_slot_lt found parentFound lower) descends

/-- The ancestor walk to a slot succeeds from every known block.

Each known parent must sit below its child.

Each known block whose parent is unknown must sit at or below the slot. -/
theorem getAncestor_ok_of_orphans_le (lower : store.ParentsBelow) {slot : Slot}
    (orphansLe : ∀ (root : Root) (block : BeaconBlock preset fork),
      store.blocks[root]? = some block → store.blocks[block.parentRoot]? = none →
      block.slot ≤ slot)
    {node : ForkChoiceNode} {block : BeaconBlock preset fork}
    (found : store.blocks[node.root]? = some block) :
    ∃ ancestor, store.getAncestor node slot = .ok ancestor := by
  suffices ∀ (n : ℕ) (node : ForkChoiceNode) (block : BeaconBlock preset fork),
      block.slot.toNat = n → store.blocks[node.root]? = some block →
      ∃ ancestor, store.getAncestor node slot = .ok ancestor from
    this _ node block rfl found
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro node block size found
    by_cases le : block.slot ≤ slot
    · exact ⟨node, getAncestor_of_le found le⟩
    · cases parentFound : store.blocks[block.parentRoot]? with
      | none => exact absurd (orphansLe _ block found parentFound) le
      | some parent =>
        have parentLower := lower _ block parent found parentFound
        rw [getAncestor_step found le parentFound parentLower]
        exact ih parent.slot.toNat (size ▸ UInt64.lt_iff_toNat_lt.mp parentLower) _ parent rfl
          parentFound

/-- The ancestor walk climbs the tree of the store. -/
theorem getAncestor_climbs {node ancestor : ForkChoiceNode} {slot : Slot}
    -- The walk from `node` to the slot `slot` returns `ancestor`.
    (walk : store.getAncestor node slot = .ok ancestor) :
    -- The root of the result is in the chain of the root of `node`.
    (blockTree lower).Ancestor (some ancestor.root) (some node.root) ∧
      -- The result is `node` itself, or the parent of a block in the chain of `node`.
      (ancestor = node ∨ ∃ child, ∃ block parent : BeaconBlock preset fork,
        -- The store holds a block at the root `child`.
        store.blocks[child]? = some block ∧
        -- The store holds the parent of that block.
        store.blocks[block.parentRoot]? = some parent ∧
        -- The result has the root of that parent.
        block.parentRoot = ancestor.root ∧
        -- The result has the payload status that the block builds on.
        ancestor.payloadStatus = parentPayloadStatus block parent ∧
        -- The root `child` is in the chain of `node`.
        (blockTree lower).Ancestor (some child) (some node.root)) ∧
      -- Take a root `a` from `node` up to the result, the result excluded.
      ∀ a, (blockTree lower).Ancestor (some ancestor.root) a →
        (blockTree lower).Ancestor a (some node.root) → a ≠ some ancestor.root →
        -- The root `a` is the root of a block that the store holds.
        ∃ root block, a = some root ∧ store.blocks[root]? = some block ∧
          -- That block sits at a later slot than `slot`.
          slot < block.slot := by
  induction walk using getAncestor_ok_induction with
  | stop node block found le =>
    refine ⟨.refl _, .inl rfl, fun a below above ne => absurd (below.antisymm above).symm ne⟩
  | step node ancestor block parent found above parentFound parentLower walk ih =>
    obtain ⟨chain, origin, between⟩ := ih
    have step : (blockTree lower).parent (some node.root) = some block.parentRoot :=
      blockTree_parent_of found
    refine ⟨chain.trans ⟨1, step⟩, .inr ?_, ?_⟩
    · rcases origin with rfl | ⟨child, childBlock, childParent, childFound, childParentFound,
        parentRoot, status, below⟩
      · exact ⟨node.root, block, parent, found, parentFound, rfl, rfl, .refl _⟩
      · exact ⟨child, childBlock, childParent, childFound, childParentFound, parentRoot, status,
          below.trans ⟨1, step⟩⟩
    intro a below aboveA ne
    rcases aboveA.eq_or_parent with same | aboveParent
    · exact ⟨node.root, block, same, found, Nat.lt_of_not_le above⟩
    · rw [step] at aboveParent
      exact between a below aboveParent ne

/-- The walk to the slot of a known block reaches that block when the block is in its chain. -/
theorem getAncestor_root_eq {start node ancestor : ForkChoiceNode}
    {block : BeaconBlock preset fork} (found : store.blocks[node.root]? = some block)
    (walk : store.getAncestor start block.slot = .ok ancestor)
    (above : (blockTree lower).Ancestor (some node.root) (some start.root)) :
    ancestor.root = node.root := by
  obtain ⟨chain, -, between⟩ := getAncestor_climbs (lower := lower) walk
  obtain ⟨ancestorBlock, ancestorFound, ancestorLe⟩ := getAncestor_le walk
  -- Both roots are in the chain of the start, so one is in the chain of the other.
  rcases above.total chain with low | high
  · by_contra ne
    have := low.height_lt (fun h => ne (Option.some.inj h).symm)
    rw [blockTree_height_of found, blockTree_height_of ancestorFound] at this
    exact absurd (UInt64.le_iff_toNat_le.mp ancestorLe) (by omega)
  · by_contra ne
    obtain ⟨r, b, same, rFound, rAbove⟩ :=
      between _ high above (fun h => ne (Option.some.inj h).symm)
    cases same
    rw [found, Option.some.injEq] at rFound
    subst rFound
    exact absurd rAbove (UInt64.lt_irrefl _)

/-- A pending node descends from a known pending node exactly as in the tree. -/
theorem isAncestor_iff {root : Root} {node : ForkChoiceNode} {block : BeaconBlock preset fork}
    {result : Bool} (found : store.blocks[node.root]? = some block)
    (pending : node.payloadStatus = .pending)
    (computed : store.isAncestor { root } node = .ok result) :
    result = true ↔ (blockTree lower).Ancestor (some node.root) (some root) := by
  have known : store.block node.root = .ok block := block_ok_iff.mpr found
  cases walk : store.getAncestor ⟨root, .pending⟩ block.slot with
  | error e => simp [isAncestor, known, walk, bind, Except.bind] at computed
  | ok ancestor =>
  obtain ⟨chain, origin, -⟩ := getAncestor_climbs (lower := lower) walk
  by_cases gloas : .glamsterdam ≤ fork
  · -- From Gloas the check reads only the root at a pending node.
    simp only [isAncestor, known, walk, gloas, pending, ↓reduceIte, bind, Except.bind, pure,
      Except.pure, Except.ok.injEq, beq_self_eq_true, Bool.or_true, Bool.and_true] at computed
    subst computed
    rw [beq_iff_eq]
    exact ⟨fun same => same ▸ chain, getAncestor_root_eq found walk⟩
  simp only [isAncestor, known, walk, gloas, ↓reduceIte, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at computed
  subst computed
  have before : fork < .glamsterdam := Nat.lt_of_not_le gloas
  have ancestorPending : ancestor.payloadStatus = .pending := by
    rcases origin with rfl | ⟨_, _, _, _, _, _, status, _⟩
    · rfl
    · exact status ▸ parentPayloadStatus_of_lt before
  rw [beq_iff_eq]
  constructor
  · rintro rfl
    exact chain
  · intro above
    have sameRoot := getAncestor_root_eq found walk above
    cases ancestor
    cases node
    simp_all

/-! ## Votes and weights -/

/-- Whether the validator at a position of the registry counts: it is active and not slashed. -/
def counts (state : BeaconState preset fork) (index : ℕ) : Bool :=
  match state.validators.data[index]? with
  | some validator => isActiveValidator validator (getCurrentEpoch state) && !validator.slashed
  | none => false

/-- The validators that count in a state, by their positions in the registry. -/
def voters (state : BeaconState preset fork) : Finset ℕ :=
  (Finset.range state.validators.data.size).filter (counts state ·)

variable (store) in
/-- The latest vote of a validator, by its index, as a root of the tree.

An equivocator has none. -/
def latestVote (index : ValidatorIndex) : Option (Option Root) :=
  if store.equivocatingIndices.contains index then none
  else store.latestMessages[index]?.map (some ·.root)

variable (lower) in
/-- The view of the given nodes, their ancestors and the latest votes of the store. -/
noncomputable def view (nodes : List ForkChoiceNode) : View ℕ (Option Root) (blockTree lower) :=
  -- In the head proofs, the view holds the nodes that lead to a viable leaf, and their ancestors.
  View.ofBlocks (nodes.map (some ·.root)).toFinset (store.latestVote ·.toUInt64)

/-- A sum over the selected entries of a list with their positions is a sum over the positions. -/
private theorem sum_filterMap_zipIdx {α : Type} (l : List α) (select : α × ℕ → Option ℕ) :
    (l.zipIdx.filterMap select).sum =
      ∑ i ∈ Finset.range l.length, ((l[i]?).bind fun a => select (a, i)).getD 0 := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.zipIdx_append, List.filterMap_append, List.sum_append, ih, List.length_append,
      List.length_singleton, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i mem => ?_
      rw [List.getElem?_append_left (Finset.mem_range.mp mem)]
    · cases h : select (a, l.length) <;> simp [h]

section Votes

variable {γ : Type} {T : BlockTree γ} {vote : ValidatorIndex → Option γ} {target : γ}
  {node : ForkChoiceNode}

/-- The votes of a store, read as votes in a tree, and a node of the store read as a node there.

A validator without a message, or an equivocator, has no vote.

Each other vote supports a node of the store.

That node descends from the given node exactly when the vote is in the subtree of the target. -/
structure ReadsVotes (store : Store preset fork) (T : BlockTree γ)
    (vote : ValidatorIndex → Option γ) (node : ForkChoiceNode) (target : γ) : Prop where
  /-- A validator without a message has no vote. -/
  silent : ∀ index, store.latestMessages[index]? = none → vote index = none
  /-- An equivocator has no vote. -/
  equivocator : ∀ index, store.equivocatingIndices.contains index = true → vote index = none
  /-- A vote is in the subtree of the target exactly when its node descends from the node. -/
  supports : ∀ index message supported result, store.latestMessages[index]? = some message →
    store.equivocatingIndices.contains index = false →
    store.getSupportedNode message = .ok supported →
    store.isAncestor supported node = .ok result →
    (result = true ↔ ∃ m, vote index = some m ∧ T.Ancestor target m)

/-- A vote counts for the node exactly when it is in the subtree of the target.

The node of the vote, if the validator has one and does not equivocate, must be found and checked.
-/
private theorem voteCountsFor_iff {index : ValidatorIndex}
    (reads : ReadsVotes store T vote node target)
    (checked : ∀ message, store.latestMessages[index]? = some message →
      store.equivocatingIndices.contains index = false →
      ∃ descends, (store.getSupportedNode message >>= (store.isAncestor · node)) = .ok descends) :
    store.voteCountsFor node index = true ↔ ∃ m, vote index = some m ∧ T.Ancestor target m := by
  cases latest : store.latestMessages[index]? with
  | none => simp [voteCountsFor, latest, reads.silent index latest]
  | some message =>
    by_cases equivocating : store.equivocatingIndices.contains index
    · have member : index ∈ store.equivocatingIndices := by simpa using equivocating
      simp [voteCountsFor, latest, member, reads.equivocator index equivocating]
    have honest := Bool.eq_false_iff.mpr equivocating
    obtain ⟨descends, found⟩ := checked message latest honest
    rw [voteCountsFor_of_check store latest honest found]
    cases supported : store.getSupportedNode message with
    | error e => simp [supported, bind, Except.bind] at found
    | ok supported' =>
      simp only [supported, bind, Except.bind] at found
      exact reads.supports index message supported' descends latest honest supported found

/-- The votes for a known node are its weight in a tree that reads the votes of the store.

The voters are those that count in the given state, with their effective balances. -/
theorem getAttestationScore_eq_weight_of_reads {state : BeaconState preset fork} {score : Gwei}
    (G : View ℕ γ T) (latest : ∀ i, G.latest i = vote i.toUInt64)
    (reads : ReadsVotes store T vote node target)
    (computed : store.getAttestationScore node state = .ok score) :
    score.toNat = weight (voters state) (balanceAt state) G target := by
  classical
  -- The votes are a sum of one term per validator that counts.
  let term : ValidatorIndex × Gwei → ℕ := fun entry =>
    if ∃ m, vote entry.1 = some m ∧ T.Ancestor target m then entry.2.toNat else 0
  have total := store.getAttestationScore_toNat_eq_sum computed
  have checked := store.getAttestationScore_checked computed
  have terms : ((unslashedActiveBalances state).map fun entry =>
      if store.voteCountsFor node entry.1 then entry.2.toNat else 0) =
        (unslashedActiveBalances state).map term :=
    List.map_congr_left fun entry mem => by
      simp only [term, voteCountsFor_iff reads (checked entry mem)]
  rw [total, terms]
  -- Both sides sum over the positions of the registry.
  simp only [weight, Models.stake, supporters, voters, Finset.sum_filter, unslashedActiveBalances,
    List.map_filterMap, sum_filterMap_zipIdx, Array.length_toList]
  refine Finset.sum_congr rfl fun i mem => ?_
  rw [Array.getElem?_toList]
  cases validator : state.validators.data[i]? with
  | none => simp [counts, validator]
  | some v =>
    by_cases active : (isActiveValidator v (getCurrentEpoch state) && !v.slashed) = true
    · have active' : isActiveValidator v (getCurrentEpoch state) = true ∧ v.slashed = false := by
        simpa using active
      simp [counts, validator, active', term, balanceAt, latest]
    · have active' : ¬(isActiveValidator v (getCurrentEpoch state) = true ∧ v.slashed = false) := by
        simpa using active
      simp [counts, validator, active']

end Votes

/-- Before Gloas, the votes for a known pending node are its weight in the model.

The voters are those that count in the given state, with their effective balances. -/
theorem getAttestationScore_eq_weight {node : ForkChoiceNode} {block : BeaconBlock preset fork}
    {state : BeaconState preset fork} {score : Gwei} (before : fork < .glamsterdam)
    (found : store.blocks[node.root]? = some block) (pending : node.payloadStatus = .pending)
    (nodes : List ForkChoiceNode) (computed : store.getAttestationScore node state = .ok score) :
    score.toNat = weight (voters state) (balanceAt state) (view lower nodes) (some node.root) := by
  refine getAttestationScore_eq_weight_of_reads (vote := store.latestVote) _ (fun _ => rfl)
    ⟨fun index none => ?_, fun index equivocating => ?_,
      fun index message supported result message' honest supportedOk computed' => ?_⟩ computed
  · simp [latestVote, none]
  · simp only [latestVote, equivocating, ↓reduceIte]
  · rw [getSupportedNode_of_lt before, Except.ok.injEq] at supportedOk
    subst supportedOk
    rw [isAncestor_iff (lower := lower) found pending computed']
    simp only [latestVote, honest, Bool.false_eq_true, ↓reduceIte, message', Option.map_some]
    simp

/-! ## The viable nodes

Before Gloas, each ancestor of a viable node is viable, or the justified block descends from it.
-/

/-- Viable nodes below a node come with that node, and each is a known block.

Every other viable node is a child of a viable node. -/
theorem filterNodeTree_mem {config : Config} :
    ∀ {node : ForkChoiceNode} {nodes : List ForkChoiceNode},
      store.filterNodeTree config node = .ok nodes →
      ∀ n ∈ nodes, node ∈ nodes ∧ (∃ block, store.blocks[n.root]? = some block) ∧
        (n = node ∨ ∃ p ∈ nodes, ∃ children, store.getNodeChildren p = .ok children ∧
          n ∈ children) := by
  intro node
  induction hrank : store.nodeRank node using Nat.strong_induction_on generalizing node with
  | _ rank ih =>
  intro nodes walk n mem
  have known := filterNodeTree_known walk
  rw [filterNodeTree, bind_ok_iff] at walk
  obtain ⟨children, childrenOk, walk⟩ := walk
  by_cases empty : children.isEmpty
  · simp only [empty, ↓reduceIte, bind, Except.bind] at walk
    cases viable : store.isViableLeaf config node with
    | error e => simp [viable] at walk
    | ok isViable =>
      simp only [viable, pure, Except.pure, Except.ok.injEq] at walk
      subst walk
      cases isViable
      · cases mem
      · rw [List.mem_singleton.mp mem]
        exact ⟨List.mem_singleton_self _, known, .inl rfl⟩
  simp only [empty, Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at walk
  obtain ⟨viable, viableOk, walk⟩ := walk
  simp only [pure, Except.pure, Except.ok.injEq] at walk
  subst walk
  by_cases none : viable.isEmpty
  · simp [none] at mem
  simp only [none, Bool.false_eq_true, ↓reduceIte] at mem ⊢
  have nodeIn : node ∈ viable ++ [node] := List.mem_append_right _ (List.mem_singleton_self _)
  refine ⟨nodeIn, ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  rotate_left
  · rw [List.mem_singleton.mp mem]
    exact ⟨known, .inl rfl⟩
  · obtain ⟨child, childMem, below, belowOk, belowMem⟩ :=
      (mem_of_flatMapM_ok viableOk n).mp mem
    split at belowOk
    · rename_i lowerRank
      obtain ⟨-, nKnown, parent⟩ := ih _ (hrank ▸ lowerRank) rfl belowOk n belowMem
      -- Each node below the child is in the viable list of the node.
      have lift : ∀ x ∈ below, x ∈ viable :=
        fun x hx => (mem_of_flatMapM_ok viableOk x).mpr ⟨child, childMem, below, by
          simp [lowerRank, belowOk], hx⟩
      refine ⟨nKnown, .inr ?_⟩
      rcases parent with rfl | ⟨p, pMem, pChildren, pChildrenOk, nMem⟩
      · exact ⟨node, nodeIn, children, childrenOk, childMem⟩
      · exact ⟨p, List.mem_append_left _ (lift p pMem), pChildren, pChildrenOk, nMem⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at belowOk

/-- The viable nodes below a node lie in its subtree, in a tree that has the store's children.

Every node between that node and a viable node is viable too. -/
theorem filterNodeTree_closed {γ : Type} {T : BlockTree γ} (f : ForkChoiceNode → γ)
    {config : Config} {node : ForkChoiceNode} {nodes : List ForkChoiceNode}
    (walk : store.filterNodeTree config node = .ok nodes)
    (isChild : ∀ p ∈ nodes, ∀ {children}, store.getNodeChildren p = .ok children →
      ∀ n ∈ children, T.IsChild (f n) (f p)) :
    ∀ n ∈ nodes, T.Ancestor (f node) (f n) ∧
      ∀ a, T.Ancestor (f node) a → T.Ancestor a (f n) → ∃ m ∈ nodes, a = f m := by
  intro n
  induction hheight : T.height (f n) using Nat.strong_induction_on generalizing n with
  | _ height ih =>
  intro mem
  obtain ⟨-, -, parent⟩ := filterNodeTree_mem walk n mem
  rcases parent with rfl | ⟨p, pMem, children, childrenOk, nMem⟩
  · exact ⟨.refl _, fun a below above => ⟨n, mem, (below.antisymm above).symm⟩⟩
  have child := isChild p pMem childrenOk n nMem
  obtain ⟨chain, between⟩ := ih _ (hheight ▸ child.height_lt) p rfl pMem
  refine ⟨chain.trans child.ancestor, fun a below above => ?_⟩
  rcases above.eq_or_parent with rfl | above
  · exact ⟨n, mem, rfl⟩
  · rw [child.2] at above
    exact between a below above

/-- Before Gloas, viable nodes below a pending node come with that node.

Every other viable node is a known pending block whose parent is viable too. -/
theorem filterNodeTree_parent {config : Config} (before : fork < .glamsterdam)
    {node : ForkChoiceNode} {nodes : List ForkChoiceNode} (pending : node.payloadStatus = .pending)
    (walk : store.filterNodeTree config node = .ok nodes) :
    ∀ n ∈ nodes, node ∈ nodes ∧ (n = node ∨ n.payloadStatus = .pending ∧
      ∃ block, store.blocks[n.root]? = some block ∧ { root := block.parentRoot } ∈ nodes) := by
  intro n mem
  obtain ⟨nodeIn, -, parent⟩ := filterNodeTree_mem walk n mem
  refine ⟨nodeIn, parent.imp_right fun ⟨p, pMem, children, childrenOk, nMem⟩ => ?_⟩
  obtain ⟨nPending, block, found, parentRoot⟩ := (mem_getNodeChildren before childrenOk).mp nMem
  -- The parent is the start or a child, so it is pending too.
  have pPending : p.payloadStatus = .pending := by
    rcases (filterNodeTree_mem walk p pMem).2.2 with rfl | ⟨q, -, _, qChildrenOk, pMem'⟩
    · exact pending
    · exact ((mem_getNodeChildren before qChildrenOk).mp pMem').1
  refine ⟨nPending, block, found, ?_⟩
  obtain ⟨root, status⟩ := p
  simp only at pPending parentRoot
  rw [parentRoot, ← pPending]
  exact pMem

/-- From Gloas, viable pending nodes below a pending node come with their parent's pending node.

The tree parent of such a node is an empty or full node of its parent block.

The tree parent of that node is the parent block's pending node. -/
private theorem filterNodeTree_parent_of_gloas {config : Config} (gloas : .glamsterdam ≤ fork)
    {node : ForkChoiceNode} {nodes : List ForkChoiceNode} (start : node.payloadStatus = .pending)
    (walk : store.filterNodeTree config node = .ok nodes) :
    ∀ n ∈ nodes, n.payloadStatus = .pending → n = node ∨
      ∃ block, store.blocks[n.root]? = some block ∧ { root := block.parentRoot } ∈ nodes := by
  intro n mem nPending
  rcases (filterNodeTree_mem walk n mem).2.2 with rfl | ⟨p, pMem, children, childrenOk, nMem⟩
  · exact .inl rfl
  right
  -- The tree parent of a pending node is not pending: a pending node's children are not.
  have pNotPending : p.payloadStatus ≠ .pending := by
    intro pPending
    rw [getNodeChildren_of_pending gloas pPending, Except.ok.injEq] at childrenOk
    subst childrenOk
    rcases List.mem_cons.mp nMem with rfl | rest
    · simp at nPending
    · split at rest
      · rw [List.mem_singleton.mp rest] at nPending
        simp at nPending
      · simp at rest
  obtain ⟨-, block, parentBlock, found, parentRoot, -, -⟩ :=
    (mem_getNodeChildren_of_gloas gloas pNotPending childrenOk).mp nMem
  refine ⟨block, found, ?_⟩
  -- The tree parent is not the start, so its own tree parent is pending, at the same root.
  rcases (filterNodeTree_mem walk p pMem).2.2 with rfl | ⟨q, qMem, qChildren, qChildrenOk, pMem'⟩
  · exact absurd start pNotPending
  have qPending : q.payloadStatus = .pending := by
    by_contra qNotPending
    exact pNotPending ((mem_getNodeChildren_of_gloas gloas qNotPending qChildrenOk).mp pMem').1
  rw [getNodeChildren_of_pending gloas qPending, Except.ok.injEq] at qChildrenOk
  subst qChildrenOk
  have pRoot : p.root = q.root := by
    rcases List.mem_cons.mp pMem' with rfl | rest
    · rfl
    · split at rest
      · rw [List.mem_singleton.mp rest]
      · simp at rest
  have qEq : q = ⟨block.parentRoot, .pending⟩ := by
    obtain ⟨qRoot, qStatus⟩ := q
    simp only at qPending pRoot ⊢
    rw [qPending, parentRoot, pRoot]
  exact qEq ▸ qMem

/-- A block that descends from another root, and is not that root, has a parent.

The store holds the parent at an earlier slot, and the parent descends from that root too. -/
theorem isAncestor_parentRoot_of_ne {root ancestor : Root}
    {block : BeaconBlock preset fork}
    (found : store.blocks[root]? = some block)
    (descends : store.isAncestor { root } { root := ancestor } = .ok true)
    (ne : root ≠ ancestor) :
    ∃ parent, store.blocks[block.parentRoot]? = some parent ∧ parent.slot < block.slot ∧
      store.isAncestor { root := block.parentRoot } { root := ancestor } = .ok true := by
  obtain ⟨ancestorBlock, ancestorFound⟩ := held_of_isAncestor descends
  obtain ⟨reached, walk, reachedRoot⟩ := getAncestor_of_isAncestor ancestorFound descends
  by_cases le : block.slot ≤ ancestorBlock.slot
  · -- The walk stops at once, so it would reach the root itself.
    rw [getAncestor_of_le found le] at walk
    cases walk
    exact absurd reachedRoot ne
  -- The walk steps to the parent, which the store holds at an earlier slot.
  obtain ⟨same, sameFound, stepped⟩ := getAncestor_ok_cases walk
  obtain rfl : block = same := Option.some.inj (found.symm.trans sameFound)
  obtain ⟨-, parent, parentFound, lower, walk⟩ := stepped.resolve_left le
  refine ⟨parent, parentFound, lower, ?_⟩
  by_cases gloas : .glamsterdam ≤ fork
  · -- From Gloas the parent's pending node walks to the root that the stepped walk reaches.
    have same := getAncestor_root (store := store)
      ⟨block.parentRoot, parentPayloadStatus block parent⟩ .pending ancestorBlock.slot
    rw [walk] at same
    cases pendingWalk : store.getAncestor ⟨block.parentRoot, .pending⟩ ancestorBlock.slot with
    | error e => simp [pendingWalk, Functor.map, Except.map] at same
    | ok r =>
      simp only [pendingWalk, Functor.map, Except.map, Except.ok.injEq] at same
      simp [isAncestor, gloas, block_ok_iff.mpr ancestorFound, pendingWalk, ← same, reachedRoot,
        bind, Except.bind, pure, Except.pure]
  · -- Before Gloas the walk stays pending, so it reaches the ancestor's pending node.
    have before := Nat.lt_of_not_le gloas
    rw [parentPayloadStatus_of_lt before] at walk
    have status := getAncestor_pending_of_lt before rfl walk
    obtain ⟨reachedRoot', reachedStatus⟩ := reached
    simp only at status reachedRoot
    subst status reachedRoot
    simp [isAncestor, gloas, block_ok_iff.mpr ancestorFound, walk, bind, Except.bind, pure,
      Except.pure]

/-- Viability passes from a root to each of its ancestors, at every fork. -/
theorem viable_of_ancestor {config : Config} {root member : Root}
    {nodes : List ForkChoiceNode}
    -- The filtered tree of the store is `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The block of `root` descends from the block of `member`.
    (descends : store.isAncestor { root } { root := member } = .ok true)
    -- The justified block descends from `root`, or the pending node of `root` is in the tree.
    (viable : store.isAncestor { root := store.justifiedCheckpoint.root }
        { root } = .ok true ∨ ({ root } : ForkChoiceNode) ∈ nodes) :
    -- The justified block descends from `member`.
    store.isAncestor { root := store.justifiedCheckpoint.root } { root := member } = .ok true ∨
      -- Or the pending node of `member` is in the tree.
      ({ root := member } : ForkChoiceNode) ∈ nodes := by
  obtain ⟨memberBlock, memberFound⟩ := held_of_isAncestor descends
  rcases viable with below | inTree
  · -- The justified block descends from the root, so from the member too.
    obtain ⟨rootBlock, rootFound, -⟩ := slot_le_of_isAncestor memberFound descends
    exact .inl (isAncestor_trans rootFound memberFound below descends)
  -- The parent of a pending tree node, other than the start, has its pending node in the tree.
  have parentIn : ∀ n ∈ nodes, n.payloadStatus = .pending →
      n = ⟨store.justifiedCheckpoint.root, .pending⟩ ∨
        ∃ block, store.blocks[n.root]? = some block ∧ ⟨block.parentRoot, .pending⟩ ∈ nodes := by
    intro n mem pending
    by_cases gloas : .glamsterdam ≤ fork
    · exact filterNodeTree_parent_of_gloas gloas rfl tree n mem pending
    · rcases (filterNodeTree_parent (Nat.lt_of_not_le gloas) rfl tree n mem).2 with eq | ⟨-, rest⟩
      · exact .inl eq
      · exact .inr rest
  -- Walk down the filtered tree from the root, by the slot of the node, until the member.
  have walkDown : ∀ s, ∀ r : Root, (⟨r, .pending⟩ : ForkChoiceNode) ∈ nodes →
      ∀ block : BeaconBlock preset fork, store.blocks[r]? = some block → block.slot.toNat = s →
      store.isAncestor ⟨r, .pending⟩ ⟨member, .pending⟩ = .ok true →
      store.isAncestor ⟨store.justifiedCheckpoint.root, .pending⟩ ⟨member, .pending⟩ =
          .ok true ∨ (⟨member, .pending⟩ : ForkChoiceNode) ∈ nodes := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
    intro r mem block found atSlot rDescends
    rcases parentIn _ mem rfl with start | ⟨same, sameFound, parentMem⟩
    · -- The node is the justified block.
      simp only [ForkChoiceNode.mk.injEq, and_true] at start
      subst start
      exact .inl rDescends
    obtain rfl : block = same := Option.some.inj (found.symm.trans sameFound)
    by_cases atMember : r = member
    · -- The node is the member.
      subst atMember
      exact .inr mem
    · -- The member is below the node, so below its parent, which is in the tree too.
      obtain ⟨parent, parentFound, lower, parentDescends⟩ :=
        isAncestor_parentRoot_of_ne found rDescends atMember
      exact ih parent.slot.toNat (atSlot ▸ UInt64.lt_iff_toNat_lt.mp lower) _ parentMem parent
        parentFound rfl parentDescends
  obtain ⟨rootBlock, rootFound⟩ := (filterNodeTree_mem tree _ inTree).2.1
  exact walkDown _ _ inTree rootBlock rootFound rfl descends

/-- Before Gloas, the viable nodes below a node lie in its subtree.

Every block between that node and a viable node is viable too. -/
theorem filterNodeTree_ancestor {config : Config} {node : ForkChoiceNode}
    {nodes : List ForkChoiceNode} (before : fork < .glamsterdam)
    (walk : store.filterNodeTree config node = .ok nodes) :
    ∀ n ∈ nodes, (blockTree lower).Ancestor (some node.root) (some n.root) ∧
      ∀ a, (blockTree lower).Ancestor (some node.root) a →
        (blockTree lower).Ancestor a (some n.root) → ∃ m ∈ nodes, a = some m.root :=
  filterNodeTree_closed (some ·.root) walk fun _ _ _ childrenOk _ nMem => by
    obtain ⟨-, block, found, parentRoot⟩ := (mem_getNodeChildren before childrenOk).mp nMem
    exact blockTree_isChild_iff.mpr ⟨block, found, parentRoot⟩

/-- A viable node with no viable child is a viable leaf. -/
theorem filterNodeTree_leaf {config : Config} :
    ∀ {node : ForkChoiceNode} {nodes : List ForkChoiceNode},
      store.filterNodeTree config node = .ok nodes →
      ∀ n ∈ nodes, ∀ {children : List ForkChoiceNode}, store.getNodeChildren n = .ok children →
        (∀ child ∈ children, child ∉ nodes) → store.isViableLeaf config n = .ok true := by
  intro node
  induction hrank : store.nodeRank node using Nat.strong_induction_on generalizing node with
  | _ rank ih =>
  intro nodes walk n mem leafChildren leafOk leaf
  rw [filterNodeTree, bind_ok_iff] at walk
  obtain ⟨children, childrenOk, walk⟩ := walk
  by_cases empty : children.isEmpty
  · simp only [empty, ↓reduceIte, bind_ok_iff] at walk
    obtain ⟨isViable, viable, walk⟩ := walk
    simp only [pure, Except.pure, Except.ok.injEq] at walk
    subst walk
    cases isViable
    · cases mem
    · rw [List.mem_singleton.mp mem]
      exact viable
  simp only [empty, Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at walk
  obtain ⟨viable, viableOk, walk⟩ := walk
  simp only [pure, Except.pure, Except.ok.injEq] at walk
  subst walk
  have nonempty : viable ≠ [] := fun nil => by simp [nil] at mem
  have nodesEq : (if viable.isEmpty then [] else viable ++ [node]) = viable ++ [node] := by
    simp [List.isEmpty_iff, nonempty]
  rw [nodesEq] at mem leaf
  -- Each node below a child of the start is a viable node of the start.
  have below : ∀ x ∈ viable, ∃ child ∈ children, ∃ nodesBelow,
      store.nodeRank child < store.nodeRank node ∧
      store.filterNodeTree config child = .ok nodesBelow ∧ x ∈ nodesBelow ∧
      ∀ y ∈ nodesBelow, y ∈ viable := by
    intro x hx
    obtain ⟨child, childMem, nodesBelow, belowOk, xMem⟩ := (mem_of_flatMapM_ok viableOk x).mp hx
    split at belowOk
    · rename_i lowerRank
      refine ⟨child, childMem, nodesBelow, lowerRank, belowOk, xMem, fun y hy => ?_⟩
      exact (mem_of_flatMapM_ok viableOk y).mpr ⟨child, childMem, nodesBelow, by
        simp [lowerRank, belowOk], hy⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at belowOk
  rcases List.mem_append.mp mem with mem | same
  · obtain ⟨child, -, nodesBelow, lowerRank, belowOk, nMem, lift⟩ := below n mem
    exact ih _ (hrank ▸ lowerRank) rfl belowOk n nMem leafOk
      fun c hc inBelow => leaf c hc (List.mem_append_left _ (lift c inBelow))
  · -- The start has a viable child, so it is no leaf of the viable nodes.
    rw [List.mem_singleton.mp same, childrenOk, Except.ok.injEq] at leafOk
    subst leafOk
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨child, childMem, nodesBelow, -, belowOk, xMem, lift⟩ := below x hx
    have childIn := filterNodeTree_self belowOk (List.ne_nil_of_mem xMem)
    exact absurd (List.mem_append_left _ (lift child childIn)) (leaf child childMem)

/-- A viable leaf has a checkpoint block at the finalized epoch.

That block is the finalized block, unless the finalized epoch is genesis. -/
theorem isViableLeaf_checkpointBlock {config : Config} {node : ForkChoiceNode}
    (viable : store.isViableLeaf config node = .ok true) :
    ∃ checkpointBlock,
      store.getCheckpointBlock node.root store.finalizedCheckpoint.epoch = .ok checkpointBlock ∧
        (store.finalizedCheckpoint.epoch = GENESIS_EPOCH ∨
          store.finalizedCheckpoint.root = checkpointBlock) := by
  unfold isViableLeaf at viable
  simp only [bind_ok_iff] at viable
  obtain ⟨_, -, _, -, viable⟩ := viable
  -- Both branches of the justified check end with the finalized check.
  split at viable <;>
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at viable
  · obtain ⟨_, -, checkpointBlock, checkpointOk, -, finalized⟩ := viable
    exact ⟨checkpointBlock, checkpointOk, finalized⟩
  · obtain ⟨_, -, _, -, checkpointBlock, checkpointOk, -, finalized⟩ := viable
    exact ⟨checkpointBlock, checkpointOk, finalized⟩

/-- A viable leaf agrees with the finalized checkpoint.

Its checkpoint block at the finalized epoch is the finalized block, unless that epoch is genesis. -/
theorem isViableLeaf_finalized {config : Config} {node : ForkChoiceNode}
    (viable : store.isViableLeaf config node = .ok true) :
    store.finalizedCheckpoint.epoch = GENESIS_EPOCH ∨
      store.getCheckpointBlock node.root store.finalizedCheckpoint.epoch =
        .ok store.finalizedCheckpoint.root := by
  obtain ⟨checkpointBlock, checkpointOk, finalized⟩ := isViableLeaf_checkpointBlock viable
  rcases finalized with genesis | same
  · exact .inl genesis
  · exact .inr (same ▸ checkpointOk)

/-- A node that passes the viable-leaf test meets one of three cases.

The justified epoch of the store is the genesis epoch, or the voting source has that epoch.

Otherwise the current epoch is at most two after the epoch of the voting source. -/
theorem isViableLeaf_justified {config : Config} {node : ForkChoiceNode} {source : Checkpoint}
    {current : Epoch} (viable : store.isViableLeaf config node = .ok true)
    (sourceOk : store.getVotingSource config node.root = .ok source)
    (currentOk : store.getCurrentStoreEpoch config = .ok current) :
    store.justifiedCheckpoint.epoch = GENESIS_EPOCH ∨
      source.epoch = store.justifiedCheckpoint.epoch ∨
      current.toNat ≤ source.epoch.toNat + 2 := by
  unfold isViableLeaf at viable
  simp only [currentOk, sourceOk, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    exists_eq_left'] at viable
  split at viable
  · rename_i cases
    rcases cases with genesis | same
    · exact .inl genesis
    · exact .inr (.inl same)
  · simp only [bind_ok_iff, mapError_ok_iff] at viable
    obtain ⟨bound, boundOk, _, ⟨⟩, _, -, done⟩ := viable
    simp only [Except.ok.injEq, Bool.and_eq_true, decide_eq_true_eq] at done
    obtain ⟨fits, sum⟩ := Uint64.addChecked_ok_iff.mp boundOk
    have le := UInt64.le_iff_toNat_le.mp done.1
    exact .inr (.inr (by simp only [UInt64.toNat_ofNat] at sum fits; omega))

/-! ## The order of roots

A tie between two children goes to the greater root, read as a big-endian number.

That order is the order of roots as strings of bytes.
-/

/-- A root read as a big-endian number, and the common root of the tree as 0. -/
def rootValue : Option Root → ℕ
  | none => 0
  | some root => ByteOrder.ofBE root.toList

/-- Two roots compare, as strings of bytes, as their big-endian numbers. -/
theorem compare_eq_compare_rootValue (a b : Root) :
    compare a b = compare (rootValue (some a)) (rootValue (some b)) := by
  show Vector.compareLex compare a b = _
  rw [Vector.compareLex_eq_compareLex_toList]
  exact ByteOrder.compare_eq_compare_ofBE (by simp)

/-- Two roots with one number are equal. -/
theorem rootValue_some_injective {a b : Root} (h : rootValue (some a) = rootValue (some b)) :
    a = b := by
  simp only [rootValue] at h
  rw [← ByteOrder.toBE_ofBE a, ← ByteOrder.toBE_ofBE b, h]

private theorem _root_.UInt64.compare_eq_compare_toNat (a b : UInt64) :
    compare a b = compare a.toNat b.toNat := by
  simp only [compare, compareOfLessAndEq, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]

/-- A weighted node at least as large as another is as large by weight, root and tiebreaker. -/
theorem toLex_le_of_compareWeighted_tiebreaker {x y : WeightedNode}
    (ge : (compareWeighted x y).isGE) :
    toLex (y.weight.toNat, toLex (rootValue (some y.node.root), y.tiebreaker.toNat)) ≤
      toLex (x.weight.toNat, toLex (rootValue (some x.node.root), x.tiebreaker.toNat)) := by
  simp only [compareWeighted, compareLex, compareOn, UInt64.compare_eq_compare_toNat,
    UInt8.compare_eq_compare_toNat, compare_eq_compare_rootValue] at ge
  generalize x.weight.toNat = a, y.weight.toNat = b, rootValue (some x.node.root) = c,
    rootValue (some y.node.root) = d, x.tiebreaker.toNat = e, y.tiebreaker.toNat = f at ge ⊢
  rw [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex]
  rcases Nat.lt_trichotomy a b with lt | rfl | gt
  · rw [Nat.compare_eq_lt.mpr lt] at ge
    cases ge
  · rw [Nat.compare_eq_eq.mpr rfl] at ge
    refine .inr ⟨rfl, ?_⟩
    rcases Nat.lt_trichotomy c d with lt | rfl | gt
    · rw [Nat.compare_eq_lt.mpr lt] at ge
      cases ge
    · rw [Nat.compare_eq_eq.mpr rfl] at ge
      refine .inr ⟨rfl, ?_⟩
      rcases Nat.lt_trichotomy e f with lt | rfl | gt
      · rw [Nat.compare_eq_lt.mpr lt] at ge
        cases ge
      · exact Nat.le_refl _
      · exact Nat.le_of_lt gt
    · exact .inl gt
  · exact .inl gt

/-- A weighted node at least as large as another is at least as large in the order of the model. -/
theorem toLex_le_of_compareWeighted {x y : WeightedNode}
    (ge : (compareWeighted x y).isGE) :
    toLex (y.weight.toNat, rootValue (some y.node.root)) ≤
      toLex (x.weight.toNat, rootValue (some x.node.root)) := by
  have le := toLex_le_of_compareWeighted_tiebreaker ge
  rw [Prod.Lex.toLex_le_toLex] at le ⊢
  rcases le with lt | ⟨same, le⟩
  · exact .inl lt
  · refine .inr ⟨same, ?_⟩
    rcases Prod.Lex.toLex_le_toLex.mp le with lt | ⟨same, -⟩
    · exact Nat.le_of_lt lt
    · exact Nat.le_of_eq same

/-! ## The head -/

variable {config : Config} {state : BeaconState preset fork}

variable {tally : Except ForkChoiceError VoteTally}

variable (store) in
/-- The block that the store boosts, as a root of the tree.

The zero root means that the store boosts no block. -/
def boostedRoot : Option (Option Root) :=
  if store.proposerBoostRoot = Vector.replicate 32 0 then none
  else some (some store.proposerBoostRoot)

variable (store config) in
/-- The score of the boost as a stake: the proposer score, from the justified state. -/
def boostScore : ℕ :=
  -- The score is 0 when the store boosts no block.
  if store.proposerBoostRoot = Vector.replicate 32 0 then 0
  else
    match store.getProposerScore config with
    | .ok score => score.toNat
    -- The score is also 0 when the proposer score fails.
    --
    -- Then the weight of each node in the chain of the boosted block fails.
    --
    -- So the head fails when the walk weighs such a node.
    --
    -- Otherwise no weight reads the score.
    | .error _ => 0

/-- Before Gloas and without a boost, the store weighs a known pending node as the model does. -/
theorem getWeight_eq_weight {node : ForkChoiceNode} {block : BeaconBlock preset fork}
    {weightValue : Gwei}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The store boosts no block: its boost root is the zero root.
    (noBoost : store.proposerBoostRoot = Vector.replicate 32 0)
    -- The weights read a tally of the votes of the given state.
    (tallied : tally = .ok (store.tallyVotes state))
    -- The store holds a block at the root of the node.
    (found : store.blocks[node.root]? = some block)
    -- The node is pending.
    (pending : node.payloadStatus = .pending)
    -- The model runs over the view of a list of nodes.
    (nodes : List ForkChoiceNode)
    -- The store computes the weight `weightValue` for the node.
    (computed : store.getWeight config tally node = .ok weightValue) :
    -- That weight is the weight of the root of the node in the model.
    weightValue.toNat =
      weight (voters state) (balanceAt state) (view lower nodes) (some node.root) := by
  rw [getWeight_of_no_boost before noBoost, tallied] at computed
  exact getAttestationScore_eq_weight before found pending nodes computed

/-- Before Gloas, the weight of a known pending node is its weight in the model with the boost. -/
theorem getWeight_eq_weight_withBoost {node : ForkChoiceNode} {block : BeaconBlock preset fork}
    {weightValue : Gwei}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The weights read a tally of the votes of the given state.
    (tallied : tally = .ok (store.tallyVotes state))
    -- The store holds a block at the root of the node.
    (found : store.blocks[node.root]? = some block)
    -- The node is pending.
    (pending : node.payloadStatus = .pending)
    -- The model runs over the view of a list of nodes.
    (nodes : List ForkChoiceNode)
    -- The store computes the weight `weightValue` for the node.
    (computed : store.getWeight config tally node = .ok weightValue) :
    -- That weight is the weight of the root of the node in the model with the boost.
    weightValue.toNat =
      -- The boost is one more voter, and its stake is the score of the boost.
      weight (voters state).insertNone (boostStake (balanceAt state) (store.boostScore config))
        -- The vote of the boost is for the boosted block.
        ((view lower nodes).withBoost store.boostedRoot) (some node.root) := by
  rw [weight_withBoost]
  by_cases zero : store.proposerBoostRoot = Vector.replicate 32 0
  · rw [getWeight_eq_weight (lower := lower) before zero tallied found pending nodes
      computed]
    simp [boostedRoot, zero]
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  cases votes : store.scoreFromTally (store.tallyVotes state) node with
  | error e =>
    simp [getWeight, later, tallied, votes, bind, Except.bind, pure, Except.pure] at computed
  | ok votesValue =>
  rw [← getAttestationScore_eq_weight (lower := lower) before found pending nodes votes]
  cases check : store.isAncestor ⟨store.proposerBoostRoot, .pending⟩ node with
  | error e =>
    simp [getWeight, later, tallied, votes, zero, check, bind, Except.bind, pure,
      Except.pure] at computed
  | ok result =>
  -- The boost counts exactly when the boosted block descends from the node.
  have counts : (∃ m, store.boostedRoot = some m ∧ (blockTree lower).Ancestor (some node.root) m) ↔
      result = true := by
    simp [boostedRoot, zero, isAncestor_iff (lower := lower) found pending check]
  cases result with
  | false =>
    simp only [Bool.false_eq_true, iff_false] at counts
    simp [getWeight, later, tallied, votes, zero, check, bind, Except.bind, pure,
      Except.pure, Except.mapError] at computed
    cases add : Uint64.addChecked votesValue 0 with
    | error e => simp [add] at computed
    | ok sum =>
      simp only [add, Except.ok.injEq] at computed
      subst computed
      rw [(Uint64.addChecked_ok_iff.mp add).2, ite_eq_right counts]
      rfl
  | true =>
    simp only [iff_true] at counts
    simp [getWeight, later, tallied, votes, zero, check, bind, Except.bind, pure,
      Except.pure, Except.mapError] at computed
    cases score : store.getProposerScore config with
    | error e => simp [score] at computed
    | ok scoreValue =>
    cases add : Uint64.addChecked votesValue scoreValue with
    | error e => simp [score, add] at computed
    | ok sum =>
      simp only [score, add, Except.ok.injEq] at computed
      subst computed
      rw [(Uint64.addChecked_ok_iff.mp add).2, ite_eq_left counts, boostScore, ite_eq_right zero,
        score]

/-- The children of a node of the subtree of the justified block, in the view and in the store.

A root is a child in the view exactly when its pending node is a viable child in the store. -/
theorem mem_children_view {nodes : List ForkChoiceNode} (before : fork < .glamsterdam)
    (tree : store.getFilteredNodeTree config = .ok nodes) {node : ForkChoiceNode}
    (below : (blockTree lower).Ancestor (some store.justifiedCheckpoint.root) (some node.root))
    {children : List ForkChoiceNode} (childrenOk : store.getNodeChildren node = .ok children)
    {root : Root} :
    some root ∈ Models.ForkChoice.children (view lower nodes) (some node.root) ↔
      { root } ∈ children.filter (· ∈ nodes) := by
  have closed := filterNodeTree_ancestor (lower := lower) before tree
  have pendingNodes := filterNodeTree_parent before rfl tree
  simp only [Models.ForkChoice.mem_children, view, View.mem_ofBlocks, blockTree_isChild_iff,
    List.mem_filter, mem_getNodeChildren before childrenOk, decide_eq_true_eq, List.mem_toFinset,
    List.mem_map]
  constructor
  · rintro ⟨⟨_, ⟨n, nMem, rfl⟩, above⟩, block, found, parent⟩
    have step : (blockTree lower).parent (some root) = some node.root := by
      rw [blockTree_parent_of found, parent]
    obtain ⟨m, mMem, same⟩ := (closed n nMem).2 _ (below.trans ⟨1, step⟩) above
    cases same
    have mPending : m.payloadStatus = .pending := by
      rcases (pendingNodes m mMem).2 with rfl | ⟨mPending, -⟩
      · rfl
      · exact mPending
    refine ⟨⟨trivial, block, found, parent⟩, ?_⟩
    cases m
    simp_all
  · rintro ⟨⟨-, block, found, parent⟩, inNodes⟩
    exact ⟨⟨_, ⟨_, inNodes, rfl⟩, .refl _⟩, block, found, parent⟩

/-- Before Gloas, the walk of the store ends where LMD-GHOST ends, in a model of its weights. -/
private theorem getHeadFrom_eq_ghost_of_weights {ν : Type} {V : Finset ν} {w : ν → ℕ}
    {G : View ν (Option Root) (blockTree lower)} {nodes : List ForkChoiceNode}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The filtered tree of the store is `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The model has the blocks of the view of `nodes`.
    (blocks : G.blocks = (view lower nodes).blocks)
    -- Each known pending node weighs in the model what the store computes.
    (weighs : ∀ {node : ForkChoiceNode} {block : BeaconBlock preset fork} {weightValue : Gwei},
      store.blocks[node.root]? = some block → node.payloadStatus = .pending →
      store.getWeight config tally node = .ok weightValue →
        weightValue.toNat = weight V w G (some node.root)) :
    -- The walk starts from a pending node `start`.
    ∀ {start head : ForkChoiceNode}, start.payloadStatus = .pending →
      -- The root of `start` is in the subtree of the justified block.
      (blockTree lower).Ancestor (some store.justifiedCheckpoint.root) (some start.root) →
      -- The walk from `start` returns the node `head`.
      store.getHeadFrom config tally nodes start = .ok head →
      -- LMD-GHOST from the root of `start` ends at the root of `head`.
      ghost V w G rootValue (some start.root) = some head.root := by
  -- The model has the children of the view.
  have sameChildren : ∀ b, Models.ForkChoice.children G b =
      Models.ForkChoice.children (view lower nodes) b := by
    intro b
    unfold Models.ForkChoice.children
    rw [blocks]
  intro start
  induction start using getHeadFrom.induct store with
  | _ start ih =>
  intro head pending below walk
  rw [getHeadFrom] at walk
  cases found : store.heaviestChild config tally nodes start with
  | error e => simp [found, bind, Except.bind] at walk
  | ok result =>
  obtain ⟨children, weighted, childrenOk, weightedOk, choice⟩ := heaviestChild_eq found
  -- Every child of the view is the root of a pending node.
  have isSome : ∀ c ∈ Models.ForkChoice.children G (some start.root),
      ∃ root, c = some root := by
    intro c mem
    obtain ⟨-, notGenesis, -⟩ := Models.ForkChoice.mem_children.mp mem
    exact Option.ne_none_iff_exists'.mp notGenesis
  cases result with
  | none =>
    simp only [found, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at walk
    subst walk
    rw [chooseHeaviest_eq_none] at choice
    subst choice
    have empty := List.length_eq_zero_iff.mp (mapM_ok_length weightedOk).symm
    refine ghost_of_not_nonempty _ _ _ _ fun ⟨c, mem⟩ => ?_
    obtain ⟨root, rfl⟩ := isSome c mem
    have := (mem_children_view before tree below childrenOk).mp (sameChildren _ ▸ mem)
    rw [empty] at this
    cases this
  | some child =>
    simp only [found, bind, Except.bind] at walk
    split at walk
    swap
    · cases walk
    obtain ⟨_, _, chosen, largest⟩ := chooseHeaviest_some choice
    obtain ⟨source, sourceMem, sourceOk⟩ := mapM_ok_mem weightedOk _ chosen
    obtain ⟨same, childOk, -⟩ := weighNode_ok_iff.mp sourceOk
    replace same : source = child := same.symm
    subst same
    obtain ⟨childMem, -⟩ := List.mem_filter.mp sourceMem
    have sourceIn := sourceMem
    obtain ⟨childPending, block, childFound, parent⟩ :=
      (mem_getNodeChildren before childrenOk).mp childMem
    have childNode : source = ⟨source.root, .pending⟩ := by
      cases source
      simp_all
    have step : (blockTree lower).parent (some source.root) = some start.root := by
      rw [blockTree_parent_of childFound, parent]
    have inView : some source.root ∈ Models.ForkChoice.children G (some start.root) := by
      rw [sameChildren]
      exact (mem_children_view before tree below childrenOk).mpr (childNode ▸ sourceIn)
    -- The chosen child is above every other child, by weight and then by root.
    have largestModel : ∀ c ∈ Models.ForkChoice.children G (some start.root),
        toLex (weight V w G c, rootValue c) ≤
          toLex (weight V w G (some source.root), rootValue (some source.root)) := by
      intro c mem
      obtain ⟨root, rfl⟩ := isSome c mem
      have other := (mem_children_view before tree below childrenOk).mp (sameChildren _ ▸ mem)
      obtain ⟨y, yMem, otherOk⟩ := exists_mem_of_mapM_ok weightedOk other
      obtain ⟨otherMem, -⟩ := List.mem_filter.mp other
      obtain ⟨-, otherBlock, otherFound, -⟩ := (mem_getNodeChildren before childrenOk).mp otherMem
      obtain ⟨yNode, weighed, -⟩ := weighNode_ok_iff.mp otherOk
      have le := toLex_le_of_compareWeighted (largest _ yMem)
      rw [yNode] at le
      dsimp only at le
      rwa [weighs otherFound rfl weighed, weighs childFound childPending childOk] at le
    have injective : Set.InjOn rootValue (Models.ForkChoice.children G (some start.root)) := by
      intro a aMem b bMem same
      obtain ⟨ra, rfl⟩ := isSome a aMem
      obtain ⟨rb, rfl⟩ := isSome b bMem
      rw [rootValue_some_injective same]
    rw [ghost_of_nonempty _ _ _ _ ⟨_, inView⟩,
      Models.ForkChoice.heaviestChild_eq inView largestModel injective]
    exact ih source ‹_› childPending (below.trans ⟨1, step⟩) walk

/-- Before Gloas and without a boost, the walk of the store ends where LMD-GHOST ends. -/
theorem getHeadFrom_eq_ghost {nodes : List ForkChoiceNode}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The store boosts no block: its boost root is the zero root.
    (noBoost : store.proposerBoostRoot = Vector.replicate 32 0)
    -- The weights read a tally of the votes of the given state.
    (tallied : tally = .ok (store.tallyVotes state))
    -- The filtered tree of the store is `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes) :
    -- The walk starts from a pending node `start`.
    ∀ {start head : ForkChoiceNode}, start.payloadStatus = .pending →
      -- The root of `start` is in the subtree of the justified block.
      (blockTree lower).Ancestor (some store.justifiedCheckpoint.root) (some start.root) →
      -- The walk from `start` returns the node `head`.
      store.getHeadFrom config tally nodes start = .ok head →
      -- LMD-GHOST over the view of `nodes`, from the root of `start`, ends at the root of `head`.
      ghost (voters state) (balanceAt state) (view lower nodes) rootValue (some start.root) =
        some head.root :=
  getHeadFrom_eq_ghost_of_weights before tree rfl fun found pending computed =>
    getWeight_eq_weight before noBoost tallied found pending nodes computed

/-- Before Gloas, the walk of the store ends where LMD-GHOST with the boost ends. -/
theorem getHeadFrom_eq_ghost_withBoost {nodes : List ForkChoiceNode}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The weights read a tally of the votes of the given state.
    (tallied : tally = .ok (store.tallyVotes state))
    -- The filtered tree of the store is `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes) :
    -- The walk starts from a pending node `start`.
    ∀ {start head : ForkChoiceNode}, start.payloadStatus = .pending →
      -- The root of `start` is in the subtree of the justified block.
      (blockTree lower).Ancestor (some store.justifiedCheckpoint.root) (some start.root) →
      -- The walk from `start` returns the node `head`.
      store.getHeadFrom config tally nodes start = .ok head →
      -- In LMD-GHOST, the boost is one more voter, and its stake is the score of the boost.
      ghost (voters state).insertNone (boostStake (balanceAt state) (store.boostScore config))
        -- The vote of the boost is for the boosted block, and the model starts at `start`.
        ((view lower nodes).withBoost store.boostedRoot) rootValue (some start.root) =
        -- LMD-GHOST ends at the root of `head`.
        some head.root :=
  getHeadFrom_eq_ghost_of_weights (G := (view lower nodes).withBoost store.boostedRoot) before tree
    rfl fun found pending computed =>
      getWeight_eq_weight_withBoost before tallied found pending nodes computed

/-- Before Gloas, the head is a pending node. -/
theorem getHead_pending {head : ForkChoiceNode} (before : fork < .glamsterdam)
    (found : store.getHead config = .ok head) : head.payloadStatus = .pending := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  simp only [getHead, later, false_and, ↓reduceIte, bind, Except.bind] at found
  cases tree : store.getFilteredNodeTree config with
  | error e => simp [tree] at found
  | ok nodes =>
    simp only [tree] at found
    rcases getHeadFrom_mem found with rfl | mem
    · rfl
    · rcases (filterNodeTree_parent before rfl tree head mem).2 with rfl | ⟨pending, -⟩
      · rfl
      · exact pending

/-- The head's ancestry at a pending node reads only the head's root, at every fork. -/
theorem isAncestor_getHead_root {head : ForkChoiceNode} (found : store.getHead config = .ok head)
    (root : Root) :
    store.isAncestor head { root } =
      store.isAncestor { root := head.root } { root } := by
  by_cases gloas : .glamsterdam ≤ fork
  · exact isAncestor_head_pending gloas head root
  have pending := getHead_pending (Nat.lt_of_not_le gloas) found
  obtain ⟨headRoot, status⟩ := head
  simp only at pending
  subst pending
  rfl

/-- Before Gloas, the walk from a pending node ends at a node that descends from what it does. -/
theorem getHeadFrom_descends {nodes : List ForkChoiceNode} {ancestor : ForkChoiceNode}
    (before : fork < .glamsterdam) :
    ∀ {start head : ForkChoiceNode}, start.payloadStatus = .pending →
      store.isAncestor start ancestor = .ok true →
      store.getHeadFrom config tally nodes start = .ok head →
      store.isAncestor head ancestor = .ok true := by
  intro start
  induction start using getHeadFrom.induct store with
  | _ start ih =>
  intro head pending descends walk
  rw [getHeadFrom] at walk
  cases found : store.heaviestChild config tally nodes start with
  | error e => simp [found, bind, Except.bind] at walk
  | ok result =>
  cases result with
  | none =>
    simp only [found, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at walk
    exact walk ▸ descends
  | some child =>
    simp only [found, bind, Except.bind] at walk
    split at walk
    swap
    · cases walk
    rename_i lowerRank
    obtain ⟨children, weighted, childrenOk, weightedOk, choice⟩ := heaviestChild_eq found
    obtain ⟨_, _, chosen, -⟩ := chooseHeaviest_some choice
    obtain ⟨source, sourceMem, sourceOk⟩ := mapM_ok_mem weightedOk _ chosen
    have same : source = child := (weighNode_ok_iff.mp sourceOk).1.symm
    subst same
    obtain ⟨childPending, block, childFound, parent⟩ :=
      (mem_getNodeChildren before childrenOk).mp (List.mem_filter.mp sourceMem).1
    -- A node that has a child of lower rank is a known block below that child.
    cases startFound : store.blocks[start.root]? with
    | none => simp [nodeRank, startFound] at lowerRank
    | some startBlock =>
    have lower : startBlock.slot < block.slot := by
      simp only [nodeRank, childFound, startFound, childPending, pending, ↓reduceIte] at lowerRank
      have := block.slot.toNat_lt
      have := startBlock.slot.toNat_lt
      exact UInt64.lt_iff_toNat_lt.mpr (by omega)
    have startNode : start = ⟨block.parentRoot, .pending⟩ := by
      rw [parent, ← pending]
    have childNode : source = ⟨source.root, .pending⟩ := by
      rw [← childPending]
    have parentFound : store.blocks[block.parentRoot]? = some startBlock := by
      rw [parent]
      exact startFound
    have step := isAncestor_of_parent childFound parentFound lower (startNode ▸ descends)
    exact ih source lowerRank childPending (childNode ▸ step) walk

/-- The head is a viable leaf, or no leaf is viable and the head is a node of the justified block.

That node is pending before Gloas, and empty from Gloas. -/
theorem getHead_viable {head : ForkChoiceNode} (found : store.getHead config = .ok head) :
    store.isViableLeaf config head = .ok true ∨
      store.getFilteredNodeTree config = .ok [] ∧
        head =
          { root := store.justifiedCheckpoint.root
            payloadStatus := if .glamsterdam ≤ fork then .empty else .pending } := by
  obtain ⟨nodes, children, tree, childrenOk, leaf⟩ := getHead_leaf found
  simp only [getHead, tree, bind, Except.bind] at found
  split at found
  · rename_i empty
    simp only [pure, Except.pure, Except.ok.injEq] at found
    rw [List.isEmpty_iff.mp empty.2] at tree
    exact .inr ⟨tree, by simp [← found, empty.1]⟩
  · rename_i notEmpty
    rcases getHeadFrom_mem found with same | mem
    · cases nodes with
      | nil =>
        have later : ¬ .glamsterdam ≤ fork := fun gloas => notEmpty ⟨gloas, rfl⟩
        exact .inr ⟨tree, by simp [same, later]⟩
      | cons first rest =>
        -- A nonempty list of viable nodes holds the justified block.
        have justified := filterNodeTree_self tree (List.cons_ne_nil first rest)
        exact .inl (filterNodeTree_leaf tree head (same ▸ justified) childrenOk leaf)
    · exact .inl (filterNodeTree_leaf tree head mem childrenOk leaf)

/-- The head agrees with the finalized checkpoint when some leaf is viable.

Its checkpoint block at the finalized epoch is the finalized block, unless that epoch is genesis. -/
theorem getHead_finalized {head : ForkChoiceNode} (found : store.getHead config = .ok head)
    (someViable : store.getFilteredNodeTree config ≠ .ok []) :
    store.finalizedCheckpoint.epoch = GENESIS_EPOCH ∨
      store.getCheckpointBlock head.root store.finalizedCheckpoint.epoch =
        .ok store.finalizedCheckpoint.root :=
  isViableLeaf_finalized ((getHead_viable found).resolve_right fun ⟨noLeaf, _⟩ => someViable noLeaf)

variable (lower) in
/-- Before Gloas, with no boost and parents at earlier slots, the head is the LMD-GHOST head. -/
theorem getHead_eq_ghost {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The store boosts no block: its boost root is the zero root.
    (noBoost : store.proposerBoostRoot = Vector.replicate 32 0)
    -- The state of the justified checkpoint is `state`.
    (justifiedState : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- The filtered tree of the store is `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The head of the store is `head`.
    (found : store.getHead config = .ok head) :
    -- LMD-GHOST, on the model below, returns the root of the head.
    ghost
      -- The voters of the model are the validators active and not slashed in the justified state.
      (voters state)
      -- Their stakes are their effective balances.
      (balanceAt state)
      -- The model runs over the view of the viable nodes, where an equivocator has no vote.
      (view lower nodes)
      -- A tie goes to the greater root, as bytes.
      rootValue
      -- The model starts at the justified block.
      (some store.justifiedCheckpoint.root) = some head.root := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  simp only [getHead, later, false_and, ↓reduceIte, tree, bind, Except.bind] at found
  exact getHeadFrom_eq_ghost before noBoost (justifiedTally_of_state justifiedState) tree rfl
    (.refl _) found

variable (lower) in
/-- Before Gloas, with parents at earlier slots, the head is the LMD-GHOST head with the boost. -/
theorem getHead_eq_ghost_withBoost {nodes : List ForkChoiceNode} {head : ForkChoiceNode}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The state of the justified checkpoint is `state`.
    (justifiedState : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- The filtered tree of the store is `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The head of the store is `head`.
    (found : store.getHead config = .ok head) :
    -- LMD-GHOST with the boost, on the model below, returns the root of the head.
    ghost
      -- The voters are the validators active and not slashed in the justified state, and the boost.
      (voters state).insertNone
      -- Their stakes are their effective balances, and the stake of the boost is its score.
      (boostStake (balanceAt state) (store.boostScore config))
      -- The model runs over the view of the viable nodes, where an equivocator has no vote.
      ((view lower nodes).withBoost
        -- The boost votes for the boosted block, and has no vote without a boosted block.
        store.boostedRoot)
      -- A tie goes to the greater root, as bytes.
      rootValue
      -- The model starts at the justified block.
      (some store.justifiedCheckpoint.root) = some head.root := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  simp only [getHead, later, false_and, ↓reduceIte, tree, bind, Except.bind] at found
  exact getHeadFrom_eq_ghost_withBoost before (justifiedTally_of_state justifiedState) tree rfl
    (.refl _) found

/-- Before Gloas, the walk from a viable node reaches the slot of each viable ancestor. -/
private theorem getAncestor_ok_of_viable_ancestor {nodes : List ForkChoiceNode}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The filtered tree of the store is `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes) :
    -- The root `start` is the root of a node in the tree.
    ∀ {n : ℕ} {start : Root}, (∃ m ∈ nodes, m.root = start) →
      ∀ {root : Root} {rootBlock : BeaconBlock preset fork},
        -- The root `root` sits `n` parent steps above `start`.
        (blockTree lower).parent^[n] (some start) = some root →
        -- The store holds the block `rootBlock` at that root.
        store.blocks[root]? = some rootBlock →
        -- That root is in the subtree of the justified block.
        (blockTree lower).Ancestor (some store.justifiedCheckpoint.root) (some root) →
        -- The walk from the pending node of `start` to the slot of that block succeeds.
        ∃ ancestor, store.getAncestor { root := start } rootBlock.slot = .ok ancestor
  | 0, start, ⟨m, mMem, mRoot⟩, root, rootBlock, step, rootFound, _ => by
    cases step
    obtain ⟨-, ⟨startBlock, startFound⟩, -⟩ := filterNodeTree_mem tree m mMem
    rw [mRoot, rootFound, Option.some.injEq] at startFound
    subst startFound
    exact ⟨_, getAncestor_of_le rootFound (UInt64.le_refl _)⟩
  | n + 1, start, ⟨m, mMem, mRoot⟩, root, rootBlock, step, rootFound, belowJustified => by
    obtain ⟨-, ⟨startBlock, startFound⟩, -⟩ := filterNodeTree_mem tree m mMem
    rw [mRoot] at startFound
    by_cases le : startBlock.slot ≤ rootBlock.slot
    · exact ⟨_, getAncestor_of_le startFound le⟩
    · rw [Function.iterate_succ_apply, blockTree_parent_of startFound] at step
      have parentAbove : (blockTree lower).Ancestor (some root) (some startBlock.parentRoot) :=
        ⟨n, step⟩
      have startInNodes :
          (blockTree lower).Ancestor (some startBlock.parentRoot) (some m.root) := by
        rw [mRoot]
        exact ⟨1, blockTree_parent_of startFound⟩
      obtain ⟨p, pMem, pRoot⟩ := (filterNodeTree_ancestor (lower := lower) before tree m mMem).2
        (some startBlock.parentRoot) (belowJustified.trans parentAbove) startInNodes
      replace pRoot : p.root = startBlock.parentRoot := Option.some.inj pRoot.symm
      obtain ⟨-, ⟨parentBlock, parentFound⟩, -⟩ := filterNodeTree_mem tree p pMem
      rw [pRoot] at parentFound
      rw [getAncestor_of_gt before startFound le parentFound
        (lower start startBlock parentBlock startFound parentFound)]
      exact getAncestor_ok_of_viable_ancestor before tree ⟨p, pMem, pRoot⟩ step rootFound
        belowJustified

variable (lower) in
/-- Before Gloas, with parents at earlier slots, the head is below a block over half the weight. -/
theorem ancestor_getHead_of_majority_withBoost {nodes : List ForkChoiceNode}
    {node head : ForkChoiceNode} {score : Gwei}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The state of the justified checkpoint is `state`.
    (justifiedState : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- The filtered tree of the store is `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The node is in that tree, so it is viable.
    (viable : node ∈ nodes)
    -- The votes of the block, which leave out the boost, are counted at its node as `score`.
    (votes : store.getAttestationScore node state = .ok score)
    -- The stake and the score of the boost sum to less than twice the score of the block.
    (majority :
      -- A validator counts at its effective balance if active and unslashed in the justified state.
      Models.stake (balanceAt state) (voters state) +
        -- Without a boosted block, the score of the boost is 0.
        store.boostScore config < 2 * score.toNat)
    -- The head of the store is `head`.
    (found : store.getHead config = .ok head) :
    -- The root of the head is in the subtree of the root of the node.
    (blockTree lower).Ancestor (some node.root) (some head.root) := by
  obtain ⟨-, ⟨block, nodeFound⟩, -⟩ := filterNodeTree_mem tree node viable
  have nodePending : node.payloadStatus = .pending := by
    rcases (filterNodeTree_parent before rfl tree node viable).2 with rfl | ⟨pending, -⟩
    · rfl
    · exact pending
  have belowJustified :
      (blockTree lower).Ancestor (some store.justifiedCheckpoint.root) (some node.root) :=
    (filterNodeTree_ancestor (lower := lower) before tree node viable).1
  have inView : some node.root ∈ (view lower nodes).blocks := by
    simp only [view, View.mem_ofBlocks, List.mem_toFinset, List.mem_map]
    exact ⟨_, ⟨node, viable, rfl⟩, .refl _⟩
  rw [getAttestationScore_eq_weight (lower := lower) before nodeFound nodePending nodes votes,
    ← stake_boostStake] at majority
  -- The boost only adds to the weight of the block.
  replace majority := majority.trans_le (Nat.mul_le_mul_left 2 ((Nat.le_add_right _ _).trans_eq
    (weight_withBoost (G := view lower nodes) store.boostedRoot (store.boostScore config) _).symm))
  have model := ancestor_ghost_of_majority _ _ ((view lower nodes).withBoost store.boostedRoot)
    rootValue inView belowJustified majority
  rwa [getHead_eq_ghost_withBoost lower before justifiedState tree found] at model

/-- Before Gloas, the head descends from a viable block with over half the stake plus the boost. -/
theorem isAncestor_getHead_of_majority_withBoost {nodes : List ForkChoiceNode}
    {node head : ForkChoiceNode} {score : Gwei}
    -- Each known block whose parent is known sits at a later slot than its parent.
    (lower : store.ParentsBelow)
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The state of the justified checkpoint is `state`.
    (justifiedState : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- The filtered tree of the store is `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The node is in that tree, so it is viable.
    (viable : node ∈ nodes)
    -- The votes of the block, which leave out the boost, are counted at its node as `score`.
    (votes : store.getAttestationScore node state = .ok score)
    -- The stake and the score of the boost sum to less than twice the score of the block.
    (majority :
      -- A validator counts at its effective balance if active and unslashed in the justified state.
      Models.stake (balanceAt state) (voters state) +
        -- Without a boosted block, the score of the boost is 0.
        store.boostScore config < 2 * score.toNat)
    -- The head of the store is `head`.
    (found : store.getHead config = .ok head) :
    -- The ancestor check of the store returns true from the head back to that node.
    store.isAncestor head node = .ok true := by
  have above := ancestor_getHead_of_majority_withBoost lower before justifiedState tree viable votes
    majority found
  obtain ⟨-, ⟨nodeBlock, nodeFound⟩, -⟩ := filterNodeTree_mem tree node viable
  have nodePending : node.payloadStatus = .pending := by
    rcases (filterNodeTree_parent before rfl tree node viable).2 with rfl | ⟨pending, -⟩
    · rfl
    · exact pending
  have belowJustified :
      (blockTree lower).Ancestor (some store.justifiedCheckpoint.root) (some node.root) :=
    (filterNodeTree_ancestor (lower := lower) before tree node viable).1
  have headPending := getHead_pending before found
  have headIn : head ∈ nodes := by
    have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
    simp only [getHead, later, false_and, ↓reduceIte, tree, bind, Except.bind] at found
    rcases getHeadFrom_mem found with rfl | mem
    · exact (filterNodeTree_mem tree node viable).1
    · exact mem
  obtain ⟨n, step⟩ := above
  obtain ⟨ancestor, walk⟩ := getAncestor_ok_of_viable_ancestor (lower := lower) before tree
    ⟨head, headIn, rfl⟩ step nodeFound belowJustified
  have computed : store.isAncestor ⟨head.root, .pending⟩ node = .ok (ancestor == node) := by
    have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
    simp [isAncestor, block_ok_iff.mpr nodeFound, later, walk, bind, Except.bind, pure,
      Except.pure]
  have same :=
    (isAncestor_iff (lower := lower) nodeFound nodePending computed).mpr ⟨n, step⟩
  obtain ⟨root, status⟩ := head
  simp only at headPending
  subst headPending
  exact same ▸ computed

/-- Without a boosted block, the score of the boost is 0. -/
theorem boostScore_of_zero (noBoost : store.proposerBoostRoot = Vector.replicate 32 0) :
    store.boostScore config = 0 := by
  simp [boostScore, noBoost]

variable (lower) in
/-- When a viable block has more than half of the stake in votes, the head is in its subtree.

Each known block must sit at a later slot than its known parent. -/
theorem ancestor_getHead_of_majority {nodes : List ForkChoiceNode} {node head : ForkChoiceNode}
    {score : Gwei}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The store boosts no block: its boost root is the zero root.
    (noBoost : store.proposerBoostRoot = Vector.replicate 32 0)
    -- The state of the justified checkpoint is `state`.
    (justifiedState : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- The filtered tree of the store is `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The node is in that tree, so it is viable.
    (viable : node ∈ nodes)
    -- The votes of the block are counted at its node, as the score `score`.
    (votes : store.getAttestationScore node state = .ok score)
    -- The effective balances of the active, unslashed validators sum to less than twice the score.
    (majority : Models.stake (balanceAt state) (voters state) < 2 * score.toNat)
    -- The head of the store is `head`.
    (found : store.getHead config = .ok head) :
    -- The root of the head is in the subtree of the root of the node.
    (blockTree lower).Ancestor (some node.root) (some head.root) :=
  ancestor_getHead_of_majority_withBoost lower before justifiedState tree viable votes
    (by rw [boostScore_of_zero noBoost, Nat.add_zero]; exact majority) found

/-- When a viable block has more than half of the stake in votes, the head descends from it. -/
theorem isAncestor_getHead_of_majority {nodes : List ForkChoiceNode} {node head : ForkChoiceNode}
    {score : Gwei}
    -- Each known block whose parent is known sits at a later slot than its parent.
    (lower : store.ParentsBelow)
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The store boosts no block: its boost root is the zero root.
    (noBoost : store.proposerBoostRoot = Vector.replicate 32 0)
    -- The state of the justified checkpoint is `state`.
    (justifiedState : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- The filtered tree of the store is `nodes`.
    (tree : store.getFilteredNodeTree config = .ok nodes)
    -- The node is in that tree, so it is viable.
    (viable : node ∈ nodes)
    -- The votes of the block are counted at its node, as the score `score`.
    (votes : store.getAttestationScore node state = .ok score)
    -- The effective balances of the active, unslashed validators sum to less than twice the score.
    (majority : Models.stake (balanceAt state) (voters state) < 2 * score.toNat)
    -- The head of the store is `head`.
    (found : store.getHead config = .ok head) :
    -- The ancestor check of the store returns true from the head back to that node.
    store.isAncestor head node = .ok true :=
  isAncestor_getHead_of_majority_withBoost lower before justifiedState tree viable votes
    (by rw [boostScore_of_zero noBoost, Nat.add_zero]; exact majority) found

/-- The root of the head of a store names a block that the store holds. -/
theorem getHead_known {config : Config} {store : Store preset fork} {head : ForkChoiceNode}
    (found : store.getHead config = .ok head) :
    ∃ block, store.blocks[head.root]? = some block := by
  unfold getHead at found
  cases tree : store.getFilteredNodeTree config with
  | error fault => simp [tree, bind, Except.bind] at found
  | ok nodes =>
    -- The walk starts at the justified block, which the store holds.
    have justified := filterNodeTree_known (config := config)
      (show store.filterNodeTree config ⟨store.justifiedCheckpoint.root, .pending⟩ = .ok nodes
        from tree)
    simp only [tree, bind, Except.bind] at found
    split at found
    · simp only [pure, Except.pure, Except.ok.injEq] at found
      subst found
      exact justified
    -- The walk ends at its start, or at a viable node, which the store holds.
    · rcases getHeadFrom_mem found with rfl | member
      · exact justified
      · exact (filterNodeTree_mem tree _ member).2.1

/-- A walk that ends at a slot also ends at any higher slot. -/
private theorem getAncestor_ok_of_le {node reached : ForkChoiceNode} {low high : Slot}
    (le : low ≤ high) (walk : store.getAncestor node low = .ok reached) :
    ∃ above, store.getAncestor node high = .ok above := by
  induction walk using getAncestor_ok_induction with
  | stop node block found atMost =>
    exact ⟨node, getAncestor_of_le found (UInt64.le_trans atMost le)⟩
  | step node ancestor block parent found above parentFound lower walk ih =>
    by_cases stop : block.slot ≤ high
    · exact ⟨node, getAncestor_of_le found stop⟩
    · rw [getAncestor_step found stop parentFound lower]
      exact ih

/-- An ancestry check that returns at a block returns at each child, and only fewer nodes pass. -/
private theorem isAncestor_child_of_ok
    -- The fork is before Gloas.
    (before : fork < .glamsterdam) {node : ForkChoiceNode}
    {root : Root} {block parent : BeaconBlock preset fork}
    -- The store holds the child block.
    (found : store.blocks[root]? = some block)
    -- The store holds its parent block.
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    -- The parent sits at a lower slot than the child.
    (lower : parent.slot < block.slot) {up : Bool}
    -- The ancestry check succeeds at the parent block.
    (check : store.isAncestor node ⟨block.parentRoot, .pending⟩ = .ok up) :
    -- It succeeds at the child, and every descendant of the child descends from the parent.
    ∃ down, store.isAncestor node ⟨root, .pending⟩ = .ok down ∧
      (down = true → up = true) := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  have saved := check
  simp only [isAncestor, block_ok_iff.mpr parentFound, bind, Except.bind] at check
  cases walk : store.getAncestor node parent.slot with
  | error e => simp [walk] at check
  | ok reached =>
    obtain ⟨above, walked⟩ := getAncestor_ok_of_le (UInt64.le_of_lt lower) walk
    have value : store.isAncestor node ⟨root, .pending⟩ = .ok (above == ⟨root, .pending⟩) := by
      simp [isAncestor, block_ok_iff.mpr found, walked, later, bind, Except.bind, pure,
        Except.pure]
    refine ⟨_, value, fun yes => ?_⟩
    rw [yes] at value
    have step : store.isAncestor ⟨root, .pending⟩ ⟨block.parentRoot, .pending⟩ = .ok true := by
      refine isAncestor_of_getAncestor (slot := parent.slot) ?_
      rw [getAncestor_parent_of_slot_lt found parentFound lower, parentPayloadStatus_of_lt before]
    have both := isAncestor_trans found parentFound value step
    rw [saved] at both
    exact Except.ok.inj both

private theorem foldlM_score_child
    -- The fork is before Gloas.
    (before : fork < .glamsterdam) {root : Root}
    {block parent : BeaconBlock preset fork}
    -- The store holds the child block.
    (found : store.blocks[root]? = some block)
    -- The store holds its parent block.
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    -- The parent sits at a lower slot than the child.
    (lower : parent.slot < block.slot) :
    -- If the vote fold succeeds at the parent, it succeeds at the child with no more weight.
    ∀ (groups : List (ForkChoiceNode × Nat)) (small large total : Nat), small ≤ large →
      groups.foldlM (init := large) (fun (total : Nat) (supported, weight) => do
        if ← store.isAncestor supported ⟨block.parentRoot, .pending⟩ then
          return total + weight
        return total : Nat → ForkChoiceNode × Nat → Except ForkChoiceError Nat) = .ok total →
      ∃ below, groups.foldlM (init := small) (fun (total : Nat) (supported, weight) => do
        if ← store.isAncestor supported ⟨root, .pending⟩ then return total + weight
        return total : Nat → ForkChoiceNode × Nat → Except ForkChoiceError Nat) = .ok below ∧
        below ≤ total
  | [], small, large, total, le, run => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at run ⊢
    exact ⟨small, rfl, run ▸ le⟩
  | (supported, weight) :: rest, small, large, total, le, run => by
    rw [List.foldlM_cons] at run
    cases up : store.isAncestor supported ⟨block.parentRoot, .pending⟩ with
    | error e => simp [up, bind, Except.bind] at run
    | ok u =>
      obtain ⟨d, down, only⟩ := isAncestor_child_of_ok before found parentFound lower up
      rw [List.foldlM_cons]
      cases d with
      | false =>
        cases u <;> simp only [up, down, bind, Except.bind, pure, Except.pure, ↓reduceIte,
          Bool.false_eq_true] at run ⊢
        · exact foldlM_score_child before found parentFound lower rest small large total le run
        · exact foldlM_score_child before found parentFound lower rest small _ total (by omega) run
      | true =>
        obtain rfl := only rfl
        simp only [up, down, bind, Except.bind, pure, Except.pure, ↓reduceIte] at run ⊢
        exact foldlM_score_child before found parentFound lower rest _ _ total (by omega) run

private theorem scoreFromTally_ok_iff {tally : VoteTally} {node : ForkChoiceNode} {votes : Gwei} :
    store.scoreFromTally tally node = .ok votes ↔
      ∃ total, tally.groups.foldlM (init := 0) (fun (total : Nat) (supported, weight) => do
        if ← store.isAncestor supported node then return total + weight
        return total : Nat → ForkChoiceNode × Nat → Except ForkChoiceError Nat) = .ok total ∧
        tally.failure = none ∧ total < 2 ^ 64 ∧ votes = total.toUInt64 := by
  unfold scoreFromTally
  rw [bind_ok_iff]
  refine exists_congr fun total => and_congr_right fun _ => ?_
  cases tally.failure with
  | some e => simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  | none =>
    by_cases big : 2 ^ 64 ≤ total
    · have bigNat : (18446744073709551616 : Nat) ≤ total := big
      have notLt : ¬ total < 18446744073709551616 := Nat.not_lt.mpr bigNat
      simp [bigNat, notLt, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    · have bigNat : ¬ (18446744073709551616 : Nat) ≤ total := big
      have small : total < 18446744073709551616 := Nat.lt_of_not_le bigNat
      simp [bigNat, small, pure, Except.pure, eq_comm]

private theorem scoreFromTally_child_of_ok (before : fork < .glamsterdam) {root : Root}
    {tally : VoteTally} {block parent : BeaconBlock preset fork}
    (found : store.blocks[root]? = some block)
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    (lower : parent.slot < block.slot) {votes : Gwei}
    (score : store.scoreFromTally tally ⟨block.parentRoot, .pending⟩ = .ok votes) :
    ∃ fewer, store.scoreFromTally tally ⟨root, .pending⟩ = .ok fewer ∧ fewer ≤ votes := by
  obtain ⟨total, run, clean, fits, rfl⟩ := scoreFromTally_ok_iff.mp score
  obtain ⟨below, ran, le⟩ :=
    foldlM_score_child before found parentFound lower tally.groups 0 0 total (Nat.le_refl _) run
  refine ⟨below.toUInt64, scoreFromTally_ok_iff.mpr ⟨below, ran, clean, by omega, rfl⟩, ?_⟩
  rw [UInt64.le_iff_toNat_le]
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt fits]
  exact le

/-- Before Gloas, when a node has a weight. -/
private theorem getWeight_ok_iff_before_gloas {config : Config}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    {tally : Except ForkChoiceError VoteTally} {node : ForkChoiceNode} :
    -- The node has a weight when tally, score, and any proposer boost succeed without overflow.
    (∃ w, store.getWeight config tally node = .ok w) ↔
      ∃ t votes, tally = .ok t ∧ store.scoreFromTally t node = .ok votes ∧
        (store.proposerBoostRoot ≠ Vector.replicate 32 0 →
          ∃ d, store.isAncestor ⟨store.proposerBoostRoot, .pending⟩ node = .ok d ∧
            (d = true → ∃ s, store.getProposerScore config = .ok s ∧
              votes.toNat + s.toNat < 2 ^ 64)) := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  unfold getWeight
  simp only [later, ↓reduceIte, bind, Except.bind, pure, Except.pure, Bool.false_eq_true]
  cases tally with
  | error e => simp
  | ok t =>
  cases score : store.scoreFromTally t node with
  | error e => simp [score]
  | ok votes =>
  by_cases zero : store.proposerBoostRoot = Vector.replicate 32 0
  · simp [score, zero]
  cases check : store.isAncestor ⟨store.proposerBoostRoot, .pending⟩ node with
  | error e => simp [score, zero]
  | ok d =>
  cases d with
  | false =>
    have small : votes.toNat + (0 : UInt64).toNat < 2 ^ 64 := by
      have := votes.toNat_lt
      simpa using this
    simp [score, zero, Uint64.addChecked_of_lt small, Except.mapError]
  | true =>
    cases boost : store.getProposerScore config with
    | error e => simp [score, zero]
    | ok s =>
      by_cases fits : votes.toNat + s.toNat < 2 ^ 64
      · have fitsNat : votes.toNat + s.toNat < 18446744073709551616 := fits
        simp [score, zero, Uint64.addChecked_of_lt fits, Except.mapError, fitsNat]
      · have fitsNat : ¬ votes.toNat + s.toNat < 18446744073709551616 := fits
        have wraps : Uint64.addChecked votes s = .error .overflow :=
          Uint64.addChecked_error_iff.mpr ⟨rfl, Nat.le_of_not_lt fits⟩
        simp [score, zero, wraps, Except.mapError, fitsNat]

private theorem getWeight_child_of_ok {config : Config} (before : fork < .glamsterdam) {root : Root}
    {tally : Except ForkChoiceError VoteTally} {block parent : BeaconBlock preset fork}
    (found : store.blocks[root]? = some block)
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    (lower : parent.slot < block.slot)
    (weighs : ∃ w, store.getWeight config tally ⟨block.parentRoot, .pending⟩ = .ok w) :
    ∃ w, store.getWeight config tally ⟨root, .pending⟩ = .ok w := by
  rw [getWeight_ok_iff_before_gloas before] at weighs ⊢
  obtain ⟨t, votes, tallied, score, boosted⟩ := weighs
  obtain ⟨fewer, scored, le⟩ := scoreFromTally_child_of_ok before found parentFound lower score
  refine ⟨t, fewer, tallied, scored, fun ne => ?_⟩
  obtain ⟨u, up, enough⟩ := boosted ne
  obtain ⟨d, down, only⟩ := isAncestor_child_of_ok before found parentFound lower up
  refine ⟨d, down, fun yes => ?_⟩
  obtain ⟨s, boost, fits⟩ := enough (only yes)
  have := UInt64.le_iff_toNat_le.mp le
  exact ⟨s, boost, by omega⟩

private theorem mapM_ok_each {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ x ∈ xs, ∃ y, f x = .ok y
  | [], _, _, _, mem => by cases mem
  | x :: xs, ys, run, y, mem => by
    rw [List.mapM_cons, bind_ok_iff] at run
    obtain ⟨first, firstOk, run⟩ := run
    rw [bind_ok_iff] at run
    obtain ⟨others, othersOk, -⟩ := run
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨first, firstOk⟩
    · exact mapM_ok_each othersOk y later

private theorem flatMapM_ok_each {α β ε : Type} {f : α → Except ε (List β)} :
    ∀ {xs : List α} {ys : List β}, xs.flatMapM f = .ok ys → ∀ x ∈ xs, ∃ zs, f x = .ok zs
  | [], _, _, _, mem => by cases mem
  | x :: xs, ys, run, y, mem => by
    rw [List.flatMapM_cons, bind_ok_iff] at run
    obtain ⟨first, firstOk, run⟩ := run
    rw [bind_ok_iff] at run
    obtain ⟨others, othersOk, -⟩ := run
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨first, firstOk⟩
    · exact flatMapM_ok_each othersOk y later

/-- In a computed tree, every child of a viable node ranks below it. -/
private theorem filterNodeTree_child_rank {config : Config} :
    ∀ {node : ForkChoiceNode} {nodes : List ForkChoiceNode},
      store.filterNodeTree config node = .ok nodes → ∀ n ∈ nodes,
        ∀ {children : List ForkChoiceNode}, store.getNodeChildren n = .ok children →
          ∀ c ∈ children, store.nodeRank c < store.nodeRank n := by
  intro node
  induction hrank : store.nodeRank node using Nat.strongRecOn generalizing node with
  | _ rank ih =>
  intro nodes walk n mem nChildren nChildrenOk c cMem
  rw [filterNodeTree, bind_ok_iff] at walk
  obtain ⟨children, childrenOk, walk⟩ := walk
  by_cases empty : children.isEmpty
  · simp only [empty, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at walk
    obtain ⟨isViable, -, rfl⟩ := walk
    cases isViable
    · cases mem
    · rw [List.mem_singleton.mp mem, childrenOk, Except.ok.injEq] at nChildrenOk
      subst nChildrenOk
      rw [List.isEmpty_iff.mp empty] at cMem
      cases cMem
  simp only [empty, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at walk
  obtain ⟨viable, viableOk, rfl⟩ := walk
  by_cases none : viable.isEmpty
  · simp [none] at mem
  simp only [none, Bool.false_eq_true, ↓reduceIte] at mem
  rcases List.mem_append.mp mem with mem | same
  · obtain ⟨child, childMem, below, belowOk, nMem⟩ := (mem_of_flatMapM_ok viableOk n).mp mem
    by_cases lowerRank : store.nodeRank child < store.nodeRank node
    · simp only [lowerRank, ↓reduceDIte] at belowOk
      exact ih _ (hrank ▸ lowerRank) rfl belowOk n nMem nChildrenOk c cMem
    · simp [lowerRank, throw, throwThe, MonadExceptOf.throw] at belowOk
  · rw [List.mem_singleton.mp same, childrenOk, Except.ok.injEq] at nChildrenOk
    subst nChildrenOk
    rw [List.mem_singleton.mp same]
    obtain ⟨below, belowOk⟩ := flatMapM_ok_each viableOk c cMem
    by_cases lowerRank : store.nodeRank c < store.nodeRank node
    · exact lowerRank
    · simp [lowerRank, throw, throwThe, MonadExceptOf.throw] at belowOk

/-- A child that ranks below its parent sits at a later slot. -/
private theorem slot_lt_of_nodeRank_lt {root : Root} {block parent : BeaconBlock preset fork}
    (found : store.blocks[root]? = some block)
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    (rank : store.nodeRank ⟨root, .pending⟩ < store.nodeRank ⟨block.parentRoot, .pending⟩) :
    parent.slot < block.slot := by
  simp only [nodeRank, found, parentFound, ↓reduceIte] at rank
  rw [UInt64.lt_iff_toNat_lt]
  have := block.slot.toNat_lt
  have := parent.slot.toNat_lt
  omega

/-- Below a viable node that has a weight, the walk always returns. -/
private theorem getHeadFrom_ok_of_weight {config : Config} (before : fork < .glamsterdam)
    {tally : Except ForkChoiceError VoteTally} {start : ForkChoiceNode}
    {nodes : List ForkChoiceNode} (tree : store.filterNodeTree config start = .ok nodes) :
    ∀ (head : ForkChoiceNode), head ∈ nodes → head.payloadStatus = .pending →
      (∃ w, store.getWeight config tally head = .ok w) →
      ∃ result, store.getHeadFrom config tally nodes head = .ok result := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  intro head
  induction head using getHeadFrom.induct store with
  | _ head ih =>
  intro mem pending weighs
  obtain ⟨root, status⟩ := head
  simp only at pending
  subst pending
  obtain ⟨-, ⟨parent, parentFound⟩, -⟩ := filterNodeTree_mem tree _ mem
  obtain ⟨children, childrenOk⟩ :
      ∃ children, store.getNodeChildren ⟨root, .pending⟩ = .ok children := by
    simp [getNodeChildren, later, pure, Except.pure]
  have each : ∀ c ∈ children, c.payloadStatus = .pending ∧
      ∃ w, store.getWeight config tally c = .ok w := by
    intro c cMem
    obtain ⟨cPending, block, found, up⟩ := (mem_getNodeChildren before childrenOk).mp cMem
    have rank := filterNodeTree_child_rank tree _ mem childrenOk c cMem
    obtain ⟨cRoot, cStatus⟩ := c
    simp only at cPending found up
    subst cPending up
    exact ⟨rfl, getWeight_child_of_ok before found parentFound
      (slot_lt_of_nodeRank_lt found parentFound rank) weighs⟩
  obtain ⟨weighted, weightedOk⟩ : ∃ weighted,
      (children.filter (· ∈ nodes)).mapM (store.weighNode config tally) = .ok weighted := by
    refine mapM_exists_ok fun c cMem => ?_
    obtain ⟨w, wOk⟩ := (each c (List.mem_filter.mp cMem).1).2
    exact ⟨{ node := c, weight := w, tiebreaker := 0 }, weighNode_ok_iff.mpr
      ⟨rfl, wOk, by simp [tiebreaker, later, pure, Except.pure]⟩⟩
  have heaviest : store.heaviestChild config tally nodes ⟨root, .pending⟩ =
      .ok (chooseHeaviest weighted) := by
    simp [heaviestChild, childrenOk, weightedOk, bind, Except.bind, pure, Except.pure]
  rw [getHeadFrom, heaviest]
  cases choice : chooseHeaviest weighted with
  | none => exact ⟨⟨root, .pending⟩, by simp [bind, Except.bind, pure, Except.pure]⟩
  | some child =>
    obtain ⟨w, tb, kMem, -⟩ := chooseHeaviest_some choice
    obtain ⟨c, cMem, cWeighed⟩ := mapM_ok_mem weightedOk _ kMem
    obtain ⟨rfl, -, -⟩ := weighNode_ok_iff.mp cWeighed
    obtain ⟨cIn, cViable⟩ := List.mem_filter.mp cMem
    have rank := filterNodeTree_child_rank tree _ mem childrenOk _ cIn
    simp only [bind, Except.bind, rank, ↓reduceDIte]
    exact ih _ rank (by simpa using cViable) (each _ cIn).1 (each _ cIn).2

/-- The walk from the start of the tree fails exactly as its first comparison does. -/
private theorem getHeadFrom_error_iff {config : Config} (before : fork < .glamsterdam)
    {tally : Except ForkChoiceError VoteTally} {root : Root} {nodes : List ForkChoiceNode}
    (tree : store.filterNodeTree config ⟨root, .pending⟩ = .ok nodes) {e : ForkChoiceError} :
    store.getHeadFrom config tally nodes ⟨root, .pending⟩ = .error e ↔
      store.heaviestChild config tally nodes ⟨root, .pending⟩ = .error e := by
  rw [getHeadFrom]
  cases first : store.heaviestChild config tally nodes ⟨root, .pending⟩ with
  | error f => simp [bind, Except.bind]
  | ok choice =>
  cases choice with
  | none => simp [bind, Except.bind, pure, Except.pure]
  | some child =>
    have got := first
    simp only [heaviestChild, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at got
    obtain ⟨children, childrenOk, weighted, weightedOk, choice⟩ := got
    obtain ⟨w, tb, kMem, -⟩ := chooseHeaviest_some choice
    obtain ⟨c, cMem, cWeighed⟩ := mapM_ok_mem weightedOk _ kMem
    obtain ⟨rfl, weight, -⟩ := weighNode_ok_iff.mp cWeighed
    obtain ⟨cIn, cViable⟩ := List.mem_filter.mp cMem
    have viable : child ∈ nodes := by simpa using cViable
    have rank := filterNodeTree_child_rank tree _ (filterNodeTree_self tree
      (List.ne_nil_of_mem viable)) childrenOk _ cIn
    obtain ⟨result, done⟩ := getHeadFrom_ok_of_weight before tree child viable
      ((mem_getNodeChildren before childrenOk).mp cIn).1 ⟨_, weight⟩
    simp [bind, Except.bind, rank, done]

/-- The first comparison returns exactly when each viable child of its node has a weight. -/
private theorem heaviestChild_ok_iff {config : Config} (before : fork < .glamsterdam)
    {tally : Except ForkChoiceError VoteTally} {root : Root} {nodes : List ForkChoiceNode}
    (tree : store.filterNodeTree config ⟨root, .pending⟩ = .ok nodes) :
    (∃ c, store.heaviestChild config tally nodes ⟨root, .pending⟩ = .ok c) ↔
      ∀ child ∈ nodes, ∀ block, store.blocks[child.root]? = some block →
        block.parentRoot = root → ∃ w, store.getWeight config tally child = .ok w := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  obtain ⟨children, childrenOk⟩ :
      ∃ children, store.getNodeChildren ⟨root, .pending⟩ = .ok children := by
    simp [getNodeChildren, later, pure, Except.pure]
  constructor
  · rintro ⟨c, run⟩ child viable block found up
    simp only [heaviestChild, bind_ok_iff] at run
    obtain ⟨same, sameOk, weighted, weightedOk, -⟩ := run
    rw [childrenOk, Except.ok.injEq] at sameOk
    subst sameOk
    have pending : child.payloadStatus = .pending := by
      rcases (filterNodeTree_parent before rfl tree child viable).2 with rfl | ⟨pending, -⟩
      · rfl
      · exact pending
    have isChild := (mem_getNodeChildren before childrenOk).mpr ⟨pending, block, found, up⟩
    obtain ⟨weighed, weighedOk⟩ :=
      mapM_ok_each weightedOk child (List.mem_filter.mpr ⟨isChild, by simpa using viable⟩)
    exact ⟨_, (weighNode_ok_iff.mp weighedOk).2.1⟩
  · intro each
    obtain ⟨weighted, weightedOk⟩ : ∃ weighted,
        (children.filter (· ∈ nodes)).mapM (store.weighNode config tally) = .ok weighted := by
      refine mapM_exists_ok fun c cMem => ?_
      obtain ⟨cIn, cViable⟩ := List.mem_filter.mp cMem
      obtain ⟨-, block, found, up⟩ := (mem_getNodeChildren before childrenOk).mp cIn
      obtain ⟨w, wOk⟩ := each c (by simpa using cViable) block found up
      exact ⟨{ node := c, weight := w, tiebreaker := 0 }, weighNode_ok_iff.mpr
        ⟨rfl, wOk, by simp [tiebreaker, later, pure, Except.pure]⟩⟩
    exact ⟨chooseHeaviest weighted, by
      simp [heaviestChild, childrenOk, weightedOk, bind, Except.bind, pure, Except.pure]⟩

/-- Before Gloas, `getHead` fails exactly when the viable tree or its first comparison fails. -/
theorem getHead_error_iff_before_gloas {config : Config} {store : Store preset fork}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The error returned by `getHead`.
    (e : ForkChoiceError) :
    -- `getHead` fails with `e` when the viable tree fails, or the first comparison does.
    store.getHead config = .error e ↔
      store.getFilteredNodeTree config = .error e ∨
      ∃ nodes, store.getFilteredNodeTree config = .ok nodes ∧
        store.heaviestChild config store.justifiedTally nodes
          ⟨store.justifiedCheckpoint.root, .pending⟩ = .error e := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  cases tree : store.getFilteredNodeTree config with
  | error f =>
    have head : store.getHead config = .error f := by
      simp [getHead, tree, bind, Except.bind]
    simp [head]
  | ok nodes =>
    have head : store.getHead config =
        store.getHeadFrom config store.justifiedTally nodes
          ⟨store.justifiedCheckpoint.root, .pending⟩ := by
      simp [getHead, tree, later, bind, Except.bind]
    rw [head, getHeadFrom_error_iff before tree]
    constructor
    · exact fun h => .inr ⟨nodes, rfl, h⟩
    · rintro (h | ⟨same, sameOk, h⟩)
      · cases h
      · cases sameOk
        exact h

/-- Before Gloas, `getHead` succeeds exactly when the tree builds and each viable child weighs. -/
theorem getHead_ok_iff_before_gloas {config : Config} {store : Store preset fork}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam) :
    -- `getHead` returns a head when the tree builds and every viable child can be weighed.
    (∃ head, store.getHead config = .ok head) ↔
      ∃ nodes, store.getFilteredNodeTree config = .ok nodes ∧
        ∀ child ∈ nodes, ∀ block, store.blocks[child.root]? = some block →
          block.parentRoot = store.justifiedCheckpoint.root →
          ∃ tally votes, store.justifiedTally = .ok tally ∧
            store.scoreFromTally tally child = .ok votes ∧
            (store.proposerBoostRoot ≠ Vector.replicate 32 0 →
              ∃ descends,
                store.isAncestor ⟨store.proposerBoostRoot, .pending⟩ child = .ok descends ∧
                (descends = true → ∃ boost, store.getProposerScore config = .ok boost ∧
                  votes.toNat + boost.toNat < 2 ^ 64)) := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  cases tree : store.getFilteredNodeTree config with
  | error f =>
    have head : store.getHead config = .error f := by
      simp [getHead, tree, bind, Except.bind]
    simp [head]
  | ok nodes =>
    have head : store.getHead config =
        store.getHeadFrom config store.justifiedTally nodes
          ⟨store.justifiedCheckpoint.root, .pending⟩ := by
      simp [getHead, tree, later, bind, Except.bind]
    have fails := fun e =>
      getHeadFrom_error_iff (config := config) (tally := store.justifiedTally) before tree (e := e)
    have count := heaviestChild_ok_iff (config := config) (tally := store.justifiedTally)
      before tree
    simp only [getWeight_ok_iff_before_gloas before] at count
    rw [head]
    constructor
    · rintro ⟨result, done⟩
      refine ⟨nodes, rfl, count.mp ?_⟩
      cases first : store.heaviestChild config store.justifiedTally nodes
          ⟨store.justifiedCheckpoint.root, .pending⟩ with
      | ok c => exact ⟨c, rfl⟩
      | error e =>
        rw [(fails e).mpr first] at done
        cases done
    · rintro ⟨same, sameOk, each⟩
      cases sameOk
      obtain ⟨c, first⟩ := count.mpr each
      cases done : store.getHeadFrom config store.justifiedTally nodes
          ⟨store.justifiedCheckpoint.root, .pending⟩ with
      | ok r => exact ⟨r, rfl⟩
      | error e =>
        rw [(fails e).mp done] at first
        cases first

end Store

end EthLib.Consensus
