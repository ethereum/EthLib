module

public import EthLib.Engine.Proofs.Node.Agreement
public import EthLib.Engine.Proofs.Node.Custody
import all EthLib.Engine.Proofs.Node.Agreement
import all EthLib.Engine.Proofs.Node.Ancestry
import all EthLib.Engine.Proofs.Node.Grounded
import all EthLib.Engine.Proofs.Node.ReplayRuns

/-!
# Proofs: execution of accepted blocks during a forkchoice update

The node keeps the full blocks and runs each newly valid block on its parent's chain.

After later calls, an accepted block ran on its parent's chain or collides with its replacement.

See [payload validation, step 1][validation] and [the update, step 4][update].

[validation]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#payload-validation
[update]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#specification-1
-/

public section

namespace EthLib.Engine.Node

open EthLib.Base EthLib.Execution.Blocks

variable {node next : Node} {hash : Hash32} {b : KnownBlock}
  {post : Execution.State.State} {builder : Builder} {version : Nat} {params : Lean.Json}

/-- Validation preserves the full block under each hash. -/
private theorem full_validateChain (node : Node) (fuel : Nat) (head x : Hash32) :
    ((node.validateChain fuel head).blocks[x]?).map KnownBlock.full =
      (node.blocks[x]?).map KnownBlock.full := by
  cases found : (node.validateChain fuel head).blocks[x]? with
  | none => rw [(keeps_validateChain fuel head).lookup_eq_none found]
  | some c =>
    obtain ⟨d, old, same⟩ := validateChain_full node fuel head x c found
    rw [old, Option.map_some, Option.map_some, same]

/-- Two nodes with the same full block at each hash have the same recent blocks. -/
private theorem recent_of_full {one two : Node}
    (same : ∀ y : Hash32,
      (one.blocks[y]?).map KnownBlock.full = (two.blocks[y]?).map KnownBlock.full)
    (y : Hash32) :
    (one.blocks[y]?).map KnownBlock.toRecentBlock =
      (two.blocks[y]?).map KnownBlock.toRecentBlock := by
  simpa only [Option.map_map] using! congrArg (Option.map fun full =>
    ({ fork := full.1, header := full.2.header, ommers := full.2.ommers } : RecentBlock)) (same y)

/-- The recent blocks depend only on the full blocks that validation keeps. -/
private theorem chainAt_validateChain (node : Node) (fuel : Nat) (head x : Hash32)
    (s : Execution.State.State) :
    (node.validateChain fuel head).chainAt x s = node.chainAt x s :=
  chainAt_congr (validateChain_config node fuel head)
    (recent_of_full (full_validateChain node fuel head)) x s

/-- If validation settles an accepted block as valid, its own request ran on its parent. -/
-- Unlike the invariant of reachable runs, this proof allows a block at the anchor's parent hash.
private theorem ran_validateChain
    -- The node can decode each kept request to the block that it holds.
    (decodes : node.Decodes)
    -- The node holds the block before validation.
    (held : node.blocks[hash]? = some b)
    -- The node has accepted it without execution.
    (accepted : b.validity.isAccepted = true)
    -- The head and the bound on the length of the walk.
    (fuel : Nat) (head : Hash32)
    -- The block has a state after this validation.
    (valid : (node.validateChain fuel head).validPostState hash = some post) :
    -- The node keeps the parent state.
    ∃ pre, (node.validateChain fuel head).validPostState b.full.2.header.parentHash = some pre ∧
      -- The transition on that state gives the recorded result.
      stateTransition (node.chainAt b.full.2.header.parentHash pre) b.full.2 false = .ok post := by
  obtain ⟨c, found, good⟩ := validPostState_eq_some_iff.mp valid
  have different : node.blocks[hash]? ≠ some c := by
    rw [held, ne_eq, Option.some.injEq]
    rintro rfl
    rw [good] at accepted
    cases accepted
  clear valid
  induction fuel generalizing head with
  | zero => exact absurd found different
  | succ fuel ih =>
    simp only [validateChain] at found ⊢
    split at found
    · rename_i block pow v p old
      let parent := block.2.header.parentHash
      let prior := node.validateChain fuel parent
      -- Validating the parent leaves this entry accepted, even in a cycle.
      have kept : prior.blocks[head]? = some _ := validateChain_lookup_accepted old rfl fuel
      have fresh : ∀ d, prior.blocks[head]? = some d → d.validity.isAccepted = true := by
        intro d hd
        rw [kept] at hd
        cases hd
        rfl
      -- A write at a different hash keeps the result of the recursive validation.
      have other {later : Node} (k : prior.Keeps later)
          (lookup : later.blocks[hash]? = prior.blocks[hash]?)
          (hc : later.blocks[hash]? = some c) :
          ∃ pre, later.validPostState b.full.2.header.parentHash = some pre ∧
            stateTransition (node.chainAt b.full.2.header.parentHash pre) b.full.2 false =
              .ok post := by
        obtain ⟨pre, known, ran⟩ := ih parent (lookup.symm.trans hc)
        exact ⟨pre, k.validPostState known, ran⟩
      split at found
      · rename_i pre hp
        by_cases key : hash = head
        · subst head
          rw [held] at old
          cases old
          obtain ⟨checked, check, same⟩ := decodes hash _ v p held rfl
          dsimp only at same
          subst block
          refine ⟨pre, (keeps_executeOn fresh).validPostState
            (validPostState_eq_some_iff.mpr ⟨_, hp, rfl⟩), ?_⟩
          -- Only an import can replace this accepted entry with a valid state.
          simp only [executeOn] at found
          split at found
          · rw [kept] at found
            cases found
            cases good
          · rename_i result onChain
            obtain ⟨st, reason, imported⟩ := result
            cases imported with
            | none =>
              simp only [recordExecution] at found
              split at found
              · rw [recorded] at found
                cases found
                cases good
              · rw [kept] at found
                cases found
                cases good
            | some item =>
              obtain ⟨recent, after⟩ := item
              simp only [recordExecution, recorded, Option.some.injEq] at found
              subst c
              cases good
              obtain ⟨-, _, again, ran, -⟩ := of_newPayloadOnChain_some onChain
              rw [chainAt_validateChain] at again ran
              change checkNewPayload node.config v p = _ at again
              rw [check] at again
              cases again
              exact ran
        · exact other (keeps_executeOn fresh) (executeOn_lookup_of_ne _ _ _ _ _ key) found
      · by_cases key : hash = head
        · subst head
          rw [recorded] at found
          cases found
          cases good
        · exact other (keeps_recordBlock fresh) (recordBlock_lookup_of_ne _ _ key) found
      · exact ih parent found
    · exact absurd found different

variable {reply : Except EngineError ForkchoiceUpdatedResponse} {state : ForkchoiceState}
  {attributes : Option Lean.Json}

/-- An update holds the blocks of the validation of its head. -/
private theorem blocks_of_update
    (step : node.forkchoiceUpdatedCustodyStep builder version params = (reply, next)) :
    next.blocks = (node.validateHead version params).blocks := by
  have blocks := forkchoiceUpdatedCustodyStep_blocks node builder version params
  rwa [step] at blocks

/-- A forkchoice update keeps every full block at its hash, whatever the answer. -/
theorem full_of_forkchoiceUpdatedCustodyStep
    (step : node.forkchoiceUpdatedCustodyStep builder version params = (reply, next))
    (x : Hash32) :
    (next.blocks[x]?).map KnownBlock.full = (node.blocks[x]?).map KnownBlock.full := by
  rw [blocks_of_update step, validateHead]
  split
  · exact full_validateChain _ _ _ _
  · rfl

/-- A valid answer gives a stored state at the requested head, even without a head change. -/
theorem validPostState_of_forkchoiceUpdatedCustodyStep
    -- The parameters name this forkchoice state.
    (decoded : forkchoiceUpdatedParams version params = .ok (state, attributes))
    -- The response of the update.
    {answer : ForkchoiceUpdatedResponse}
    -- The call returns this answer and the next node.
    (step : node.forkchoiceUpdatedCustodyStep builder version params = (.ok answer, next))
    -- The response reports a valid payload.
    (valid : answer.payloadStatus.status = .valid) :
    -- The resulting node holds the state after that payload.
    ∃ s, next.validPostState state.headBlockHash = some s := by
  rw [validPostState_of_blocks_eq (blocks_of_update step)]
  have response := congrArg Prod.fst step
  rw [forkchoiceUpdatedCustodyStep_answer] at response
  cases pending : (node.validateHead version params).headAccepted version params with
  | true =>
    rw [forkchoiceUpdatedStep_of_headAccepted _ _ _ pending] at response
    cases response
    cases valid
  | false =>
    rw [forkchoiceUpdatedStep_answer _ _ _ pending] at response
    let checked := node.validateHead version params
    cases call : forkchoiceUpdatedCall checked.config checked.transition version
        checked.payloadTree checked.finalized params with
    | error e => rw [call] at response; cases response
    | ok result =>
      rw [call] at response
      cases response
      obtain ⟨_, _, status, head, parsed, update, eq, -⟩ := forkchoiceUpdatedCall_ok_cases call
      rw [decoded] at parsed
      cases parsed
      have known : ∃ p, checked.payloadTree[state.headBlockHash]? = some p ∧ p.valid = true := by
        cases head with
        | some h =>
          obtain ⟨rfl, found⟩ := valid_of_forkchoiceUpdated update
          exact found
        | none =>
          -- Step 2 can answer valid without applying the requested head.
          change result.payloadStatus.status = .valid at valid
          rw [eq] at valid
          exact (forkchoiceUpdated_valid_none_iff.mp ⟨update, valid, rfl⟩).1
      obtain ⟨_, lookup, ok⟩ := known
      rw [payloadTree_lookup] at lookup
      obtain ⟨_, found, rfl⟩ := Option.map_eq_some_iff.mp lookup
      exact validPostState_of_isValid found ok

/-- A block that becomes valid during an update ran on the stored state of its parent. -/
theorem stateTransition_of_forkchoiceUpdatedCustodyStep
    -- The execution anchor and its initial state.
    {config : ChainConfig} {transition : TransitionConfiguration} {anchor : RecentBlock}
    {initial : Execution.State.State} {total : Nat} {start : Node}
    -- The starting node holds the anchor.
    (made : Node.ofAnchor config transition anchor initial total = some start)
    -- The steps reach the node of the update, so each accepted request decodes.
    (prior : Reachable start node)
    -- The node holds this full block.
    (held : node.blocks[hash]? = some b)
    -- The node has accepted it without execution.
    (accepted : b.validity.isAccepted = true)
    -- One update takes the node to its next state.
    (step : node.forkchoiceUpdatedCustodyStep builder version params = (reply, next))
    -- The node now holds a state after the block.
    (valid : next.validPostState hash = some post) :
    -- The node holds a state after the parent.
    ∃ pre, next.validPostState b.full.2.header.parentHash = some pre ∧
      -- The transition on the parent's chain gives the state after the block.
      stateTransition (next.chainAt b.full.2.header.parentHash pre) b.full.2 false = .ok post := by
  have blocks := blocks_of_update step
  -- The update keeps every full block, so every chain stays the same.
  have chain (x : Hash32) (s : Execution.State.State) : next.chainAt x s = node.chainAt x s := by
    have config := forkchoiceUpdatedCustodyStep_config node builder version params
    rw [step] at config
    exact chainAt_congr config (recent_of_full (full_of_forkchoiceUpdatedCustodyStep step)) x s
  simp only [validPostState_of_blocks_eq blocks, chain, validateHead] at valid ⊢
  split at valid
  · exact ran_validateChain (prior.decodes made) held accepted _ _ valid
  · obtain ⟨_, found, good⟩ := validPostState_eq_some_iff.mp valid
    rw [held] at found
    cases found
    rw [good] at accepted
    cases accepted

/-- A later valid state gives the accepted block's transition or a collision at its hash. -/
theorem Reachable.stateTransition_or_collision_of_accepted
    -- The anchor and its initial state.
    {config : ChainConfig} {transition : TransitionConfiguration} {anchor : RecentBlock}
    {initial : Execution.State.State} {total : Nat} {start : Node}
    -- The node starts at the anchor.
    (made : Node.ofAnchor config transition anchor initial total = some start)
    -- The steps reach the node that holds the accepted block.
    (prior : Reachable start node)
    -- Any Engine calls may follow.
    (later : Reachable node next)
    -- Assumed: the final node knows no block under the parent hash of the anchor (no hash cycle).
    (root : next.blocks[anchor.header.parentHash]? = none)
    -- The earlier node holds this block under the hash.
    (held : node.blocks[hash]? = some b)
    -- The block awaits validation.
    (accepted : b.validity.isAccepted = true)
    -- The final node holds a valid state under that hash.
    (valid : next.validPostState hash = some post) :
    -- The parent has a valid state in the final node.
    (∃ pre, next.validPostState b.full.2.header.parentHash = some pre ∧
      -- Running the accepted block on that chain gives the stored result.
      stateTransition (next.chainAt b.full.2.header.parentHash pre) b.full.2 false = .ok post) ∨
    -- Or the block that replaced it gives a Keccak-256 collision with it.
    ∃ c, next.blocks[hash]? = some c ∧ BlockCollision b c := by
  obtain ⟨c, found, good⟩ := validPostState_eq_some_iff.mp valid
  have earlier := (sound_of_ofAnchor made).reach prior
  have final := earlier.reach later
  have named := prior.consistent (consistent_of_ofAnchor made)
  -- Compare only the two entries at the accepted hash.
  rcases one_block earlier final named (later.consistent named) later.config held found with
    same | clash
  · obtain ⟨_, history⟩ := final.valid hash c post found good
    cases history with
    | anchor base known =>
      -- The anchor was already valid, so it could never have been accepted.
      have kept := prior.lookup base (by simp [known, Validity.isAccepted])
      rw [held] at kept
      cases kept
      rw [known] at accepted
      cases accepted
    | child _ _ stored validBlock _ _ ran =>
      rw [found] at stored
      cases stored
      rw [good] at validBlock
      cases validBlock
      obtain ⟨pre, known, -, passed⟩ := ran.here root
      rw [same]
      exact .inl ⟨pre, known, passed⟩
  · exact .inr ⟨c, found, clash⟩

end EthLib.Engine.Node
