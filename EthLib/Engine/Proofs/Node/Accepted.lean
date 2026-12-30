module

public import EthLib.Engine.Proofs.Node.Custody
import all EthLib.Engine.Proofs.Node.Agreement
import all EthLib.Engine.Proofs.Node.Ancestry
import all EthLib.Engine.Proofs.Node.Grounded
import all EthLib.Engine.Proofs.Node.ReplayRuns

/-!
# Proofs: execution of accepted blocks during a forkchoice update

The node keeps the bodies and runs each newly valid block on its parent's chain.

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

/-- The recent blocks depend only on the bodies and headers that validation keeps. -/
private theorem chainAt_validateChain (node : Node) (fuel : Nat) (head x : Hash32)
    (s : Execution.State.State) :
    (node.validateChain fuel head).chainAt x s = node.chainAt x s := by
  let after := node.validateChain fuel head
  have recent (y : Hash32) :
      (after.blocks[y]?).map KnownBlock.toRecentBlock =
        (node.blocks[y]?).map KnownBlock.toRecentBlock := by
    simpa only [Option.map_map] using! congrArg (Option.map fun full =>
      ({ fork := full.1, header := full.2.header, ommers := full.2.ommers } : RecentBlock))
      (full_validateChain node fuel head y)
  have walk (n : Nat) (y : Hash32) :
      ancestors after.payloadTree n y = ancestors node.payloadTree n y := by
    induction n generalizing y with
    | zero => rfl
    | succ n ih =>
      have eq := recent y
      simp only [ancestors, payloadTree_lookup]
      cases ha : after.blocks[y]? <;> cases hb : node.blocks[y]? <;>
        simp only [ha, hb, Option.map_some, Option.map_none, Option.some.injEq] at eq ⊢
      · cases eq
      · cases eq
      · simp only [KnownBlock.toKnownPayload, ih]
        rw [eq]
  unfold chainAt recentTo
  rw [validateChain_config, walk]
  congr 2
  exact filterMap_congr fun y _ => recent y

/-- If validation settles an accepted block as valid, its own request ran on its parent. -/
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

/-- Building a payload and adopting custody leave the validation's blocks and configuration. -/
private theorem validation_of_update
    (step : node.forkchoiceUpdatedCustodyStep builder version params = (reply, next)) :
    next.blocks = (node.validateHead version params).blocks ∧
      next.config = (node.validateHead version params).config := by
  obtain ⟨blocks, config, -⟩ := update_shape node version params
  obtain ⟨kept, same, -⟩ := forkchoiceUpdatedBuildStep_keeps node builder version params
  rw [forkchoiceUpdatedCustodyStep_eq] at step
  cases step
  exact ⟨kept.trans blocks, same.trans config⟩

/-- A forkchoice update keeps every full block at its hash, whatever the answer. -/
theorem full_of_forkchoiceUpdatedCustodyStep
    (step : node.forkchoiceUpdatedCustodyStep builder version params = (reply, next))
    (x : Hash32) :
    (next.blocks[x]?).map KnownBlock.full = (node.blocks[x]?).map KnownBlock.full := by
  rw [(validation_of_update step).1, validateHead]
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
  rw [validPostState_of_blocks_eq (validation_of_update step).1]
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
theorem stateTransition_of_accepted
    -- The execution anchor and its initial state.
    {config : ChainConfig} {transition : TransitionConfiguration} {anchor : RecentBlock}
    {initial : Execution.State.State} {total : Nat} {start : Node}
    -- The starting node holds the anchor.
    (made : Node.ofAnchor config transition anchor initial total = some start)
    -- The steps reach the node that receives the update.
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
  obtain ⟨blocks, config⟩ := validation_of_update step
  rw [validPostState_of_blocks_eq blocks] at valid
  have chain (x : Hash32) (s : Execution.State.State) :
      next.chainAt x s = (node.validateHead version params).chainAt x s := by
    simp only [chainAt, recentTo, payloadTree, blocks, config]
  simp only [validPostState_of_blocks_eq blocks, chain, validateHead] at valid ⊢
  split at valid
  · obtain ⟨pre, known, ran⟩ := ran_validateChain (prior.decodes made) held accepted _ _ valid
    exact ⟨pre, known, by rw [chainAt_validateChain]; exact ran⟩
  · obtain ⟨_, found, good⟩ := validPostState_eq_some_iff.mp valid
    rw [held] at found
    cases found
    rw [good] at accepted
    cases accepted

end EthLib.Engine.Node
