module

public import EthLib.Engine.Proofs.Node
public import EthLib.Execution.Proofs.Blocks.NeverAborts
import EthLib.Engine.Proofs.Node.Custody
import all EthLib.Engine.Proofs.Node.ReplayRuns

/-!
# Proofs: settling a branch of deferred payloads in one forkchoice update

A node may hold a chain of accepted payloads above a valid base block.

A forkchoice update whose head reaches that base runs the branch from the base up to the head.

Under code availability, supply room and word bounds, no run aborts.

So every block on the branch ends valid or invalid, and the update does not answer syncing.

See [the update, step 4][update] and [payload validation, step 1][validation].

[update]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#specification-1
[validation]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#payload-validation
-/

public section

namespace EthLib.Engine.Node

open EthLib.Base EthLib.Engine
open EthLib.Execution.Blocks
open EthLib.Execution.Evm (SupplyRoom)
open EthLib.Execution.State (State)

variable {node start : Node} {version : Nat} {params : Lean.Json}

/-- A settled verdict is valid or invalid, and a valid one carries the facts its child needs. -/
private abbrev Settled (z : Validity) (bound : Nat) : Prop :=
  z.isAccepted = false ∧ ∀ s, z = .valid s → s.HasCodes ∧ s.supply ≤ bound

/-- Executing a checked block over a bounded parent records a settled verdict. -/
private theorem executeOn_settles {c : CheckedBlock version} {parentBlock : KnownBlock}
    {parentState : State} {bound : Nat}
    -- The request passes the checks before execution.
    (check : checkNewPayload node.config version params = .ok (.ok c))
    -- The node holds the parent block.
    (hb : node.blocks[c.block.header.parentHash]? = some parentBlock)
    -- The parent header hashes to the parent hash.
    (hh : parentBlock.toRecentBlock.header.hash = .ok c.block.header.parentHash)
    -- The parent state has all account code and bounded supply.
    (codes : parentState.HasCodes) (small : parentState.supply ≤ bound)
    -- The bound plus the wei that the block creates leaves room for every credit.
    (room : SupplyRoom c.fork (bound + createdWei c.block))
    -- The block environment numbers fit in EVM words.
    (fit : ∀ hashes, (blockEnvironment node.config hashes c.block.header).WordsFit)
    (hash : Hash32) :
    -- Execution records a settled verdict and extends the supply bound.
    ∃ z, (node.executeOn hash ⟨c.fork, c.block⟩ parentState version params).2 =
      node.recordBlock hash
      { full := ⟨c.fork, c.block⟩, powTotalDifficulty := none, validity := z } ∧
      Settled z (bound + createdWei c.block) := by
  let chain := node.chainAt c.block.header.parentHash parentState
  let parentDifficulty := node.totalDifficulty c.block.header.parentHash
  have last := (chainAt_last parentState hb).1
  have hc : checkNewPayload chain.config version params = .ok (.ok c) := check
  cases ht : passesTerminalCheck node.transition parentDifficulty parentBlock.toRecentBlock with
  | false =>
    refine ⟨.invalid, ?_, rfl, fun _ h => by cases h⟩
    dsimp [parentDifficulty] at ht
    simp [executeOn, newPayloadOnChain, check, recentTo_getLast? hb, hh, ht,
      bind, Except.bind, pure, Except.pure, Except.toOption, recordExecution, chainAt]
  | true =>
    cases he : stateTransition chain c.block false with
    | ok post =>
      have h := newPayloadOnChain_of_stateTransition_ok hc last hh ht he
      refine ⟨.valid post, ?_, rfl, ?_⟩
      · dsimp only [executeOn]
        rw [h]
        rfl
      · intro s eq
        cases eq
        obtain ⟨_, _, _, _, _, _, supply⟩ := stateTransition_supply_eq he
        change _ = parentState.supply + _ at supply
        exact ⟨stateTransition_hasCodes codes he, by omega⟩
    | error e =>
      have noAbort := (stateTransition_eq_error_invalid (chain := chain) (block := c.block) codes
        (room.mono (Nat.add_le_add_right small _)) fit he).1
      have h := newPayloadOnChain_of_stateTransition_error hc last hh ht he noAbort
      refine ⟨.invalid, ?_, rfl, fun _ eq => by cases eq⟩
      dsimp only [executeOn]
      rw [h]
      rfl

/-- The wei that the blocks of a branch create, summed. -/
private abbrev totalCreated (branch : List (Hash32 × KnownBlock)) : Nat :=
  (branch.map fun e => createdWei e.2.full.2).sum

/-- Chain validation settles a bounded branch of accepted blocks from its valid base to its top. -/
private theorem validateChain_settles_branch {config : ChainConfig}
    {transition : TransitionConfiguration}
    {anchor : RecentBlock} {initial : State} {total : Nat}
    -- The node is reachable from an anchor.
    (anchored : ofAnchor config transition anchor initial total = some start)
    (reached : Reachable start node) {branch : List (Hash32 × KnownBlock)} {base top : Hash32}
    -- The valid base supplies the starting state with all code.
    {baseState : State} {fuel cap : Nat} (par : node.validPostState base = some baseState)
    (codes : baseState.HasCodes)
    -- The walk reaches the base within the validator fuel.
    (path : branch.map Prod.fst ++ [base] <+: ancestors node.payloadTree fuel top)
    -- One cap bounds supply along the branch.
    (budget : baseState.supply + totalCreated branch ≤ cap)
    -- The node holds every entry as accepted, and each meets the bounds at its fork.
    (ready : ∀ e ∈ branch, node.blocks[e.1]? = some e.2 ∧ e.2.validity.isAccepted ∧
      SupplyRoom e.2.full.1 cap ∧ ∀ hashes,
        (blockEnvironment node.config hashes e.2.full.2.header).WordsFit) :
    -- Validating up to the top settles the top and every entry on the branch.
    let m := node.validateChain fuel top
    ∃ b, m.blocks[top]? = some b ∧ b.toRecentBlock.header.hash = .ok top ∧
      Settled b.validity (baseState.supply + totalCreated branch) ∧
      ∀ e ∈ branch, ∃ d, m.blocks[e.1]? = some d ∧ d.validity.isAccepted = false := by
  have cons := reached.consistent (consistent_of_ofAnchor anchored)
  induction branch generalizing fuel top with
  | nil =>
    obtain ⟨d, hd, hv⟩ := validPostState_eq_some_iff.mp par
    cases fuel with
    | zero => simp [ancestors] at path
    | succ fuel =>
      cases hk : node.payloadTree[top]?
      · simp [ancestors, hk] at path
      simp only [ancestors, hk, List.map_nil, List.nil_append] at path
      obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp path
      refine ⟨d, validateChain_lookup hd (by simp [hv, Validity.isAccepted]),
        (cons _ d hd).1, ?_, by simp⟩
      simp [Settled, hv, Validity.isAccepted, codes, totalCreated]
  | cons e rest ih =>
    obtain ⟨held, a, room, fit⟩ := ready e (by simp)
    obtain ⟨x, blk, pow, z⟩ := e
    cases z with
    | valid | invalid => cases a
    | accepted w j =>
      obtain ⟨c, check, eq⟩ := reached.decodes anchored x _ w j held rfl
      dsimp only at eq held room fit
      subst blk
      cases fuel with
      | zero => simp [ancestors] at path
      | succ fuel =>
        cases hk : node.payloadTree[top]?
        · simp [ancestors, hk] at path
        simp only [List.map_cons, List.cons_append, ancestors, hk] at path
        obtain ⟨rfl, trail⟩ := List.cons_prefix_cons.mp path
        rw [payloadTree_lookup, held] at hk
        cases hk
        -- The bound for the tail omits the credits of the block about to run.
        let entry : KnownBlock :=
          { full := ⟨c.fork, c.block⟩, powTotalDifficulty := pow, validity := .accepted w j }
        have sum : baseState.supply + totalCreated ((x, entry) :: rest) =
            baseState.supply + totalCreated rest + createdWei c.block := by
          simp only [totalCreated, entry, List.map_cons, List.sum_cons]
          rw [Nat.add_comm (createdWei c.block), Nat.add_assoc]
        rw [sum] at budget ⊢
        let m := node.validateChain fuel c.block.header.parentHash
        obtain ⟨d, hd, hashed, good, doneTail⟩ := ih trail (by omega) (fun e h =>
          ready e (List.mem_cons_of_mem _ h))
        change m.blocks[c.block.header.parentHash]? = some d at hd
        let record := fun verdict => m.recordBlock x
          { full := ⟨c.fork, c.block⟩, powTotalDifficulty := none, validity := verdict }
        have next : ∃ verdict, node.validateChain (fuel + 1) x = record verdict ∧
            Settled verdict (baseState.supply + totalCreated rest + createdWei c.block) := by
          obtain ⟨full, work, val⟩ := d
          rw [validateChain, held]
          dsimp only
          rw [hd]
          cases val with
          | invalid => exact ⟨.invalid, rfl, rfl, fun _ h => by cases h⟩
          | accepted => cases good.1
          | valid post =>
            obtain ⟨available, small⟩ := good.2 post rfl
            have cm : m.config = node.config := validateChain_config _ _ _
            exact executeOn_settles (node := m) (c := c) (version := w) (params := j)
              (cm.symm ▸ check) hd hashed available small (room.mono budget) (by rwa [cm]) x
        obtain ⟨verdict, next, ok⟩ := next
        simp only [next]
        have stored : (record verdict).blocks[x]? = some _ := Std.TreeMap.getElem?_insert_self
        refine ⟨_, stored, (cons _ _ held).1, ok, ?_⟩
        intro e he
        by_cases hx : e.1 = x
        · rw [hx]
          exact ⟨_, stored, ok.1⟩
        rw [recordBlock_lookup_of_ne _ _ hx]
        rcases List.mem_cons.mp he with rfl | he
        · exact absurd rfl hx
        exact doneTail e he

/-- One forkchoice update over a bounded branch of accepted payloads settles every block on it. -/
theorem forkchoiceUpdatedCustodyStep_settled_of_branch
    {config : ChainConfig} {transition : TransitionConfiguration} {anchor : RecentBlock}
    {initial baseState : State} {total : Nat} {base : Hash32}
    {state : ForkchoiceState} {attributes : Option Lean.Json}
    (builder : Builder) (branch : List (Hash32 × KnownBlock))
    -- The node is reachable from an anchored starting block.
    (anchored : ofAnchor config transition anchor initial total = some start)
    (reached : Reachable start node)
    -- The update parameters decode.
    (hp : forkchoiceUpdatedParams version params = .ok (state, attributes))
    -- The branch hashes lead from the requested head to the base.
    (path : branch.map Prod.fst ++ [base] <+: chainOf node.payloadTree state.headBlockHash)
    -- The base is valid and its state holds the code of every account.
    (par : node.validPostState base = some baseState) (codes : baseState.HasCodes)
    -- The node holds every listed block as accepted.
    (held : ∀ e ∈ branch, node.blocks[e.1]? = some e.2 ∧ e.2.validity.isAccepted)
    -- Each fork allows credits at the base supply plus all wei created on the branch.
    (room : ∀ e ∈ branch, SupplyRoom e.2.full.1
      (baseState.supply + (branch.map fun d => createdWei d.2.full.2).sum))
    -- Each block environment fits its numbers in EVM words for any list of hashes.
    (fit : ∀ e ∈ branch, ∀ hashes,
      (blockEnvironment node.config hashes e.2.full.2.header).WordsFit) :
    -- After the update, every block on the branch is valid or invalid.
    ∀ e ∈ branch, ∃ d,
      (node.forkchoiceUpdatedCustodyStep builder version params).2.blocks[e.1]? = some d ∧
        d.validity.isAccepted = false := by
  simp only [chainOf, payloadTree, Std.TreeMap.size_map] at path
  obtain ⟨-, -, -, -, doneAll⟩ :=
    validateChain_settles_branch anchored reached par codes path (Nat.le_refl _)
      (fun e h => ⟨(held e h).1, (held e h).2, room e h, fit e h⟩)
  have val : node.validateHead version params =
      node.validateChain node.blocks.size state.headBlockHash := by
    simp [validateHead, hp]
  rw [← val] at doneAll
  rw [forkchoiceUpdatedCustodyStep_blocks]
  exact doneAll

/-- A forkchoice update over a bounded branch of accepted payloads does not answer syncing. -/
theorem forkchoiceUpdatedCustodyStep_status_ne_syncing_of_branch
    {config : ChainConfig} {transition : TransitionConfiguration} {anchor : RecentBlock}
    {initial baseState : State} {total : Nat} {base : Hash32}
    {state : ForkchoiceState} {attributes : Option Lean.Json}
    {response : ForkchoiceUpdatedResponse}
    (builder : Builder) (branch : List (Hash32 × KnownBlock))
    -- The node is reachable from an anchored starting block.
    (anchored : ofAnchor config transition anchor initial total = some start)
    (reached : Reachable start node)
    -- The update parameters decode.
    (hp : forkchoiceUpdatedParams version params = .ok (state, attributes))
    -- The branch hashes lead from the requested head to the base.
    (path : branch.map Prod.fst ++ [base] <+: chainOf node.payloadTree state.headBlockHash)
    -- The base is valid and its state holds the code of every account.
    (par : node.validPostState base = some baseState) (codes : baseState.HasCodes)
    -- The node holds every listed block as accepted.
    (held : ∀ e ∈ branch, node.blocks[e.1]? = some e.2 ∧ e.2.validity.isAccepted)
    -- Each fork allows credits at the base supply plus all wei created on the branch.
    (room : ∀ e ∈ branch, SupplyRoom e.2.full.1
      (baseState.supply + (branch.map fun d => createdWei d.2.full.2).sum))
    -- Each block environment fits its numbers in EVM words for any list of hashes.
    (fit : ∀ e ∈ branch, ∀ hashes,
      (blockEnvironment node.config hashes e.2.full.2.header).WordsFit)
    -- The update returns a response.
    (hr : (node.forkchoiceUpdatedCustodyStep builder version params).1 = .ok response) :
    -- Its payload status is not syncing.
    response.payloadStatus.status ≠ .syncing := by
  simp only [chainOf, payloadTree, Std.TreeMap.size_map] at path
  obtain ⟨headBlock, hb, -, doneHead, -⟩ :=
    validateChain_settles_branch anchored reached par codes path (Nat.le_refl _)
      (fun e h => ⟨(held e h).1, (held e h).2, room e h, fit e h⟩)
  have val : node.validateHead version params =
      node.validateChain node.blocks.size state.headBlockHash := by
    simp [validateHead, hp]
  rw [← val] at hb
  rw [forkchoiceUpdatedCustodyStep_answer] at hr
  exact forkchoiceUpdatedStep_ne_syncing_of_settled hp hb doneHead.1 hr

end EthLib.Engine.Node
