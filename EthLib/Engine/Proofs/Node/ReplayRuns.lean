module

public import EthLib.Engine.Proofs.Node.Ancestry
import all EthLib.Engine.Proofs.Node.Ancestry
import all EthLib.Engine.Proofs.Node.Grounded
import EthLib.Execution.Proofs.Blocks.Transition

/-!
# Proofs: the valid blocks of an execution node run on the chain of their parent

Each valid block of a node reached from a starting block is from Paris.

The transition on the chain of its valid parent gives its stored state.

The exception is the starting block, with its given state and no transaction.

The head of the node is valid.

It assumes that the node knows no block under the parent hash of the starting block.
-/

public section

namespace EthLib.Engine

open EthLib.Base
open EthLib.Execution.Blocks (Block BlockChain RecentBlock runBody stateTransition)
open EthLib.Execution.Transactions (Transaction)

namespace Node

variable {node : Node}

/-! ## A body that passes the transition runs -/

/-- A block that passes the transition has a body that runs on its chain. -/
private theorem runBody_of_stateTransition {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : Execution.State.State}
    (h : stateTransition chain block checkSeal = .ok post) : ∃ r, runBody chain block = .ok r := by
  obtain ⟨run, -⟩ := Execution.Blocks.stateTransition_steps h
  exact ⟨run.body, run.bodyOk⟩

/-! ## Each accepted block is the block of its kept request -/

/-- Each accepted block of a node is the block that the node decodes from its kept request. -/
private def Decodes (node : Node) : Prop :=
  ∀ (hash : Hash32) b version params, node.blocks[hash]? = some b →
    b.validity = .accepted version params → ∃ checked : CheckedBlock version,
      checkNewPayload node.config version params = .ok (.ok checked) ∧
        b.full = ⟨checked.fork, checked.block⟩

/-- Recording a block that is not accepted, or the block of its request, keeps the property. -/
private theorem Decodes.recordBlock {hash : Hash32} {b : KnownBlock} (hd : node.Decodes)
    (hb : ∀ version params, b.validity = .accepted version params →
      ∃ checked : CheckedBlock version,
        checkNewPayload node.config version params = .ok (.ok checked) ∧
          b.full = ⟨checked.fork, checked.block⟩) :
    (node.recordBlock hash b).Decodes := by
  intro x c version params hc hval
  by_cases hx : x = hash
  · subst hx
    simp only [Node.recordBlock, Std.TreeMap.getElem?_insert_self, Option.some.injEq] at hc
    subst hc
    exact hb version params hval
  · rw [recordBlock_lookup_of_ne _ _ hx] at hc
    exact hd x c version params hc hval

/-- A run keeps the property. -/
private theorem Decodes.executeOn {hash : Hash32}
    {block : (fork : Fork) × Block fork Transaction} {post : Execution.State.State}
    {version : Nat} {params : Lean.Json} (hd : node.Decodes) :
    (node.executeOn hash block post version params).2.Decodes := by
  simp only [Node.executeOn]
  split
  · exact hd
  · simp only [recordExecution]
    split
    · exact hd.recordBlock fun _ _ h => by cases h
    · split
      · exact hd.recordBlock fun _ _ h => by cases h
      · exact hd

/-- The answer by the parent to the block of a request keeps the property. -/
private theorem Decodes.newPayloadOnParent {hash : Hash32} {version : Nat} {params : Lean.Json}
    {checked : CheckedBlock version} (hd : node.Decodes)
    (hC : checkNewPayload node.config version params = .ok (.ok checked)) :
    (node.newPayloadOnParent hash ⟨checked.fork, checked.block⟩ version params).2.Decodes := by
  simp only [Node.newPayloadOnParent]
  split
  · split
    · exact hd.executeOn
    · exact hd.recordBlock fun v p h => by cases h; exact ⟨checked, hC, rfl⟩
  · exact hd.recordBlock fun v p h => by cases h; exact ⟨checked, hC, rfl⟩
  · exact hd.recordBlock fun _ _ h => by cases h
  · exact hd

/-- A step of `engine_newPayload` keeps the property. -/
private theorem Decodes.newPayloadStep {version : Nat} {params : Lean.Json} (hd : node.Decodes) :
    (node.newPayloadStep version params).2.Decodes := by
  unfold Node.newPayloadStep
  split
  · exact hd
  · exact hd
  · rename_i checked hC
    dsimp only
    split
    · exact hd
    · split
      · exact hd
      · exact hd
      · exact hd.newPayloadOnParent hC

/-- Validation keeps the property. -/
private theorem Decodes.validateChain (hd : node.Decodes) (fuel : Nat) (hash : Hash32) :
    (node.validateChain fuel hash).Decodes := by
  induction fuel generalizing node hash with
  | zero => exact hd
  | succ fuel ih =>
    simp only [Node.validateChain]
    split
    · rename_i block pow v p hb
      have hd' := ih hd block.2.header.parentHash
      split
      · exact hd'.executeOn
      · exact hd'.recordBlock fun _ _ h => by cases h
      · exact hd'
    · exact hd

/-- A step of `engine_forkchoiceUpdated` keeps the property. -/
private theorem Decodes.forkchoiceUpdatedStep {version : Nat} {params : Lean.Json}
    (hd : node.Decodes) : (node.forkchoiceUpdatedStep version params).2.Decodes := by
  have hh : (node.validateHead version params).Decodes := by
    simp only [Node.validateHead]
    split
    · exact hd.validateChain _ _
    · exact hd
  simp only [Node.forkchoiceUpdatedStep]
  split
  · exact hh
  · simp only [forkchoiceUpdatedOnValidatedHead]
    split
    · exact hh
    · exact hh

/-! ## Each valid block runs again on the chain of its parent -/

/-- From Paris, the transition on the parent gives the stored state, except at the anchor. -/
private def RunsAt (node : Node) (anchor : RecentBlock) (initial : Execution.State.State)
    (b : KnownBlock) (post : Execution.State.State) : Prop :=
  (∃ before, node.validPostState b.full.2.header.parentHash = some before ∧
    .paris ≤ b.full.1 ∧
    stateTransition (node.chainAt b.full.2.header.parentHash before) b.full.2 false = .ok post) ∨
  (b.toRecentBlock = anchor ∧ post = initial ∧ b.full.2.transactions = [])

/-- Every valid block is the starting block or has passed the transition on its parent. -/
private def Runs (node : Node) (anchor : RecentBlock) (initial : Execution.State.State) : Prop :=
  ∀ (hash : Hash32) b post, node.blocks[hash]? = some b → b.validity = .valid post →
    node.RunsAt anchor initial b post

variable {anchor : RecentBlock} {initial : Execution.State.State}

/-- A block that runs in a node runs the same in a later node without the anchor's parent. -/
private theorem RunsAt.keeps {later : Node} {b : KnownBlock} {post : Execution.State.State}
    (hv : node.ValidParents anchor.header.parentHash) (hk : Keeps node later)
    (hRoot : later.blocks[anchor.header.parentHash]? = none)
    (h : node.RunsAt anchor initial b post) : later.RunsAt anchor initial b post := by
  rcases h with ⟨before, hs, hParis, hr⟩ | h
  · exact .inl ⟨before, hk.validPostState hs, hParis, by rw [hk.chainAt_eq hv hRoot hs]; exact hr⟩
  · exact .inr h

/-- A later node whose valid blocks are known as such before keeps the property. -/
private theorem Runs.mono {later : Node} (hR : node.Runs anchor initial)
    (hv : node.ValidParents anchor.header.parentHash) (hk : Keeps node later)
    (hRoot : later.blocks[anchor.header.parentHash]? = none)
    (hNew : ∀ (hash : Hash32) b post, later.blocks[hash]? = some b → b.validity = .valid post →
      node.blocks[hash]? = some b) : later.Runs anchor initial :=
  fun hash b post hb hval => (hR hash b post (hNew hash b post hb hval) hval).keeps hv hk hRoot

/-- Recording a block over a new or accepted hash keeps the property.

A valid recorded block must run on the chain of its parent, or be the starting block. -/
private theorem Runs.recordBlock {hash : Hash32} {b : KnownBlock} (hR : node.Runs anchor initial)
    (hv : node.ValidParents anchor.header.parentHash)
    (hFresh : ∀ c, node.blocks[hash]? = some c → c.validity.isAccepted = true)
    (hRoot : (node.recordBlock hash b).blocks[anchor.header.parentHash]? = none)
    (hb : ∀ post, b.validity = .valid post → node.RunsAt anchor initial b post) :
    (node.recordBlock hash b).Runs anchor initial := by
  intro x c post hc hval
  refine RunsAt.keeps hv (keeps_recordBlock hFresh) hRoot ?_
  by_cases hx : x = hash
  · subst hx
    simp only [Node.recordBlock, Std.TreeMap.getElem?_insert_self, Option.some.injEq] at hc
    subst hc
    exact hb post hval
  · rw [recordBlock_lookup_of_ne _ _ hx] at hc
    exact hR x c post hc hval

/-- A run of the block of its request, on a valid parent, over a new or accepted hash, keeps it. -/
private theorem Runs.executeOn {hash : Hash32} {version : Nat} {params : Lean.Json}
    {checked : CheckedBlock version} {post : Execution.State.State}
    -- Each valid block runs on its valid parent's chain, or is the starting block.
    (hR : node.Runs anchor initial)
    -- Each valid block of the node sits on a known valid parent, or on the anchor's parent hash.
    (hv : node.ValidParents anchor.header.parentHash)
    -- The hash is new or that of an accepted block.
    (hFresh : ∀ c, node.blocks[hash]? = some c → c.validity.isAccepted = true)
    -- The request passes the checks, as the block `checked`, the one that runs and is recorded.
    (hC : checkNewPayload node.config version params = .ok (.ok checked))
    -- The node knows the parent as valid, with the state `post` after it.
    (hp : node.validPostState checked.block.header.parentHash = some post) :
    -- Suppose the node after the run knows no block under the anchor's parent hash.
    (node.executeOn hash ⟨checked.fork, checked.block⟩ post version params).2.blocks[
        anchor.header.parentHash]? = none →
      -- Then each valid block of that node runs on its parent's chain, or is the starting block.
      (node.executeOn hash ⟨checked.fork, checked.block⟩ post version params).2.Runs
        anchor initial := by
  simp only [Node.executeOn]
  cases hN : newPayloadOnChain node.transition
      (node.totalDifficulty checked.block.header.parentHash)
      (node.chainAt checked.block.header.parentHash post) version params with
  | error e => exact fun _ => hR
  | ok res =>
    obtain ⟨status, reason, next⟩ := res
    cases next with
    | none =>
      simp only [recordExecution]
      split
      · exact fun hRoot => hR.recordBlock hv hFresh hRoot fun _ h => by cases h
      · exact fun _ => hR
    | some p =>
      obtain ⟨blk, post'⟩ := p
      obtain ⟨-, checked', hC', hST, -⟩ := of_newPayloadOnChain_some hN
      -- The chain has the configuration of the node, so the request gives the same block.
      rw [show (node.chainAt checked.block.header.parentHash post).config = node.config from rfl,
        hC] at hC'
      cases hC'
      intro hRoot
      exact hR.recordBlock hv hFresh hRoot fun _ h => by
        cases h
        exact .inl ⟨post, hp,
          ((exists_acceptsNewPayloadFork_iff checked.fork).mp ⟨_, checked.accepted⟩).1, hST⟩

/-- The answer to a payload over a new or accepted hash keeps the transitions of valid blocks. -/
private theorem Runs.newPayloadOnParent {hash : Hash32} {version : Nat} {params : Lean.Json}
    -- The payload has passed the checks before execution.
    {checked : CheckedBlock version}
    -- Each valid block is the anchor or has passed the transition on its parent.
    (hR : node.Runs anchor initial)
    -- Each valid block has a valid parent or names the parent hash of the anchor.
    (hv : node.ValidParents anchor.header.parentHash)
    -- The hash is new or names an accepted block.
    (hFresh : ∀ c, node.blocks[hash]? = some c → c.validity.isAccepted = true)
    -- The request decodes to that payload.
    (hC : checkNewPayload node.config version params = .ok (.ok checked)) :
    -- Suppose the parent hash of the anchor still names no known block.
    (node.newPayloadOnParent hash ⟨checked.fork, checked.block⟩ version params).2.blocks[
        anchor.header.parentHash]? = none →
      -- Each valid block is still the anchor or has passed the transition on its parent.
      (node.newPayloadOnParent hash ⟨checked.fork, checked.block⟩ version params).2.Runs
        anchor initial := by
  simp only [Node.newPayloadOnParent]
  split
  · rename_i blk pow post hp
    split
    · exact hR.executeOn hv hFresh hC (validPostState_eq_some_iff.mpr ⟨_, hp, rfl⟩)
    · exact fun hRoot => hR.recordBlock hv hFresh hRoot fun _ h => by cases h
  · exact fun hRoot => hR.recordBlock hv hFresh hRoot fun _ h => by cases h
  · exact fun hRoot => hR.recordBlock hv hFresh hRoot fun _ h => by cases h
  · exact fun _ => hR

/-- A step of `engine_newPayload` keeps the property. -/
private theorem Runs.newPayloadStep {version : Nat} {params : Lean.Json}
    (hR : node.Runs anchor initial)
    (hv : node.ValidParents anchor.header.parentHash) :
    (node.newPayloadStep version params).2.blocks[anchor.header.parentHash]? = none →
      (node.newPayloadStep version params).2.Runs anchor initial := by
  unfold Node.newPayloadStep
  split
  · exact fun _ => hR
  · exact fun _ => hR
  · rename_i checked hC
    dsimp only
    split
    · exact fun _ => hR
    · split
      · exact fun _ => hR
      · exact fun _ => hR
      · rename_i hNotValid hNotInvalid
        -- The payload is neither valid nor invalid, so it is new or accepted.
        refine hR.newPayloadOnParent hv (fun ⟨blk, pow, v⟩ hk => ?_) hC
        cases v with
        | valid post => exact absurd hk (hNotValid blk pow post)
        | invalid => exact absurd hk (hNotInvalid blk pow)
        | accepted v' p' => rfl

/-- Validation keeps the property. -/
private theorem Runs.validateChain (hR : node.Runs anchor initial)
    (hv : node.ValidParents anchor.header.parentHash) (hd : node.Decodes)
    (fuel : Nat) (hash : Hash32) :
    (node.validateChain fuel hash).blocks[anchor.header.parentHash]? = none →
      (node.validateChain fuel hash).Runs anchor initial := by
  induction fuel generalizing node hash with
  | zero => exact fun _ => hR
  | succ fuel ih =>
    simp only [Node.validateChain]
    split
    · rename_i block pow v p hb
      -- The accepted block is the block of its request.
      obtain ⟨checked, hC, hfull⟩ := hd hash _ v p hb rfl
      dsimp only at hfull
      subst hfull
      have hv' := hv.validateChain fuel checked.block.header.parentHash
      -- The block is still accepted after the validation of the chain of its parent.
      have hk : (node.validateChain fuel checked.block.header.parentHash).blocks[hash]? =
          some _ := validateChain_lookup_accepted hb rfl fuel
      have hFresh : ∀ c,
          (node.validateChain fuel checked.block.header.parentHash).blocks[hash]? = some c →
            c.validity.isAccepted = true := by
        intro c hc
        rw [hk] at hc
        cases hc
        rfl
      have hC' : checkNewPayload (node.validateChain fuel checked.block.header.parentHash).config
          v p = .ok (.ok checked) := by
        rw [validateChain_config]
        exact hC
      split
      · rename_i post hp
        intro hRoot
        have hRootM := (keeps_executeOn hFresh).lookup_eq_none hRoot
        exact (ih hR hv hd checked.block.header.parentHash hRootM).executeOn hv' hFresh hC'
          (validPostState_eq_some_iff.mpr ⟨_, hp, rfl⟩) hRoot
      · intro hRoot
        have hRootM := (keeps_recordBlock hFresh).lookup_eq_none hRoot
        exact (ih hR hv hd checked.block.header.parentHash hRootM).recordBlock hv' hFresh hRoot
          fun _ h => by cases h
      · exact ih hR hv hd _
    · exact fun _ => hR

/-- A step of `engine_forkchoiceUpdated` keeps the property. -/
private theorem Runs.forkchoiceUpdatedStep {version : Nat} {params : Lean.Json}
    (hR : node.Runs anchor initial)
    (hv : node.ValidParents anchor.header.parentHash) (hd : node.Decodes) :
    (node.forkchoiceUpdatedStep version params).2.blocks[anchor.header.parentHash]? = none →
      (node.forkchoiceUpdatedStep version params).2.Runs anchor initial := by
  have hh : (node.validateHead version params).blocks[anchor.header.parentHash]? = none →
      (node.validateHead version params).Runs anchor initial := by
    simp only [Node.validateHead]
    split
    · exact hR.validateChain hv hd _ _
    · exact fun _ => hR
  simp only [Node.forkchoiceUpdatedStep]
  split
  · exact hh
  · simp only [forkchoiceUpdatedOnValidatedHead]
    split
    · exact hh
    · exact hh

/-! ## Every reached node -/

/-- A step of `engine_newPayload` keeps the forkchoice state. -/
private theorem newPayloadStep_forkchoice (node : Node) (version : Nat) (params : Lean.Json) :
    (node.newPayloadStep version params).2.forkchoice = node.forkchoice :=
  (congrArg Node.forkchoice (newPayloadStep_with_blocks node version params) :)

/-- A known block that is valid has a state after it. -/
private theorem validPostState_of_isValid {hash : Hash32} {b : KnownBlock}
    (hb : node.blocks[hash]? = some b) (hv : b.validity.isValid = true) :
    ∃ s, node.validPostState hash = some s := by
  obtain ⟨full, pow, v⟩ := b
  cases v with
  | valid p => exact ⟨p, validPostState_eq_some_iff.mpr ⟨_, hb, rfl⟩⟩
  | invalid => simp [Validity.isValid] at hv
  | accepted _ _ => simp [Validity.isValid] at hv

/-- Every node that the steps reach from a node that starts from a block has a valid head. -/
private theorem Reachable.head_valid {config : ChainConfig} {transition : TransitionConfiguration}
    {anchor : RecentBlock} {post : Execution.State.State} {total : Nat} {start : Node}
    (hStart : Node.ofAnchor config transition anchor post total = some start)
    (hr : Reachable start node) : ∃ s, node.validPostState
        node.forkchoice.headBlockHash = some s := by
  induction hr with
  | refl =>
    obtain ⟨hash, pow, hb, hh⟩ := blocks_of_ofAnchor hStart
    rw [hh]
    refine ⟨post, ?_⟩
    unfold Node.validPostState
    rw [hb]
    simp
  | newPayload version params _ ih =>
    obtain ⟨s, hs⟩ := ih
    rw [newPayloadStep_forkchoice]
    exact ⟨s, (Reachable.newPayload version params .refl).validPostState hs⟩
  | @forkchoiceUpdated n version params _ ih =>
    obtain ⟨s, hs⟩ := ih
    rcases forkchoiceUpdatedStep_head_valid n version params with h | ⟨b, hb, hv⟩
    · rw [h]
      exact ⟨s, (Reachable.forkchoiceUpdated version params .refl).validPostState hs⟩
    · exact validPostState_of_isValid hb hv
  | @forkchoiceUpdatedBuild n builder version params _ ih =>
    obtain ⟨s, hs⟩ := ih
    rw [(forkchoiceUpdatedBuildStep_keeps _ _ _ _).2.2, validPostState_of_blocks_eq
      (forkchoiceUpdatedBuildStep_keeps _ _ _ _).1]
    rcases forkchoiceUpdatedStep_head_valid n version params with h | ⟨b, hb, hv⟩
    · rw [h]
      exact ⟨s, (Reachable.forkchoiceUpdated version params .refl).validPostState hs⟩
    · exact validPostState_of_isValid hb hv
  | getPayload setup version id _ ih => exact ih
  | adoptCustody columns _ ih => exact ih

/-- In every node reached from a starting block, each accepted block is the block of its request. -/
private theorem Reachable.decodes {config : ChainConfig} {transition : TransitionConfiguration}
    {anchor : RecentBlock} {post : Execution.State.State} {total : Nat} {start : Node}
    (hStart : Node.ofAnchor config transition anchor post total = some start)
    (hr : Reachable start node) : node.Decodes := by
  induction hr with
  | refl =>
    obtain ⟨hash, pow, hb, -⟩ := blocks_of_ofAnchor hStart
    intro x c v p hc hval
    rw [hb] at hc
    cases ByHash.eq_of_getElem?_insert_empty hc
    cases hval
  | newPayload version params _ ih => exact ih.newPayloadStep
  | forkchoiceUpdated version params _ ih => exact ih.forkchoiceUpdatedStep
  | forkchoiceUpdatedBuild builder version params _ ih =>
    intro x c v p hc hval
    rw [(forkchoiceUpdatedBuildStep_keeps _ _ _ _).1] at hc
    rw [(forkchoiceUpdatedBuildStep_keeps _ _ _ _).2.1]
    exact ih.forkchoiceUpdatedStep x c v p hc hval
  | getPayload setup version id _ ih => exact ih
  | adoptCustody columns _ ih => exact ih

/-- In a node reached from a starting block, the transition gives each valid block's state.

Each such block is from Paris and runs on the chain of its parent.

The exception is the starting block with its given state and no transactions.

It assumes that the node knows no block under the parent hash of the starting block. -/
private theorem Reachable.runs {config : ChainConfig} {transition : TransitionConfiguration}
    {anchor : RecentBlock} {post : Execution.State.State} {total : Nat} {start : Node}
    (hStart : Node.ofAnchor config transition anchor post total = some start)
    (hr : Reachable start node) (hRoot : node.blocks[anchor.header.parentHash]? = none) :
    node.Runs anchor post := by
  have hv₀ := validParents_of_ofAnchor hStart
  induction hr with
  | refl =>
    obtain ⟨hash, pow, hb, -⟩ := blocks_of_ofAnchor hStart
    intro x c v hc hval
    rw [hb] at hc
    cases ByHash.eq_of_getElem?_insert_empty hc
    cases hval
    exact .inr ⟨rfl, rfl, rfl⟩
  | newPayload version params hr' ih =>
    have hPrev := (Reachable.newPayload version params .refl).lookup_eq_none hRoot
    exact (ih hPrev).newPayloadStep (hr'.validParents hv₀) hRoot
  | forkchoiceUpdated version params hr' ih =>
    have hPrev := (Reachable.forkchoiceUpdated version params .refl).lookup_eq_none hRoot
    exact (ih hPrev).forkchoiceUpdatedStep (hr'.validParents hv₀) (hr'.decodes hStart) hRoot
  | @forkchoiceUpdatedBuild n builder version params hr' ih =>
    have hPrev := (Reachable.forkchoiceUpdatedBuild builder version params .refl).lookup_eq_none
      hRoot
    obtain ⟨hb, hc, -⟩ := forkchoiceUpdatedBuildStep_keeps n builder version params
    have hRootF :
        (n.forkchoiceUpdatedStep version params).2.blocks[anchor.header.parentHash]? = none := by
      rw [← hb]
      exact hRoot
    have hF := (ih hPrev).forkchoiceUpdatedStep (hr'.validParents hv₀) (hr'.decodes hStart)
      hRootF
    exact hF.mono ((hr'.validParents hv₀).forkchoiceUpdatedStep) (keeps_of_blocks_eq hb hc) hRoot
      fun x b _ h _ => by rw [← hb]; exact h
  | getPayload setup version id _ ih => exact ih hRoot
  | adoptCustody columns _ ih => exact ih hRoot

end Node

end EthLib.Engine
