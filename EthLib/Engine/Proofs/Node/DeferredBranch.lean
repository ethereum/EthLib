module

public import EthLib.Engine.Node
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
open EthLib.Execution.Transactions (Transaction)

variable {n start : Node} {x : Hash32} {b : KnownBlock} {v : Nat} {p : Lean.Json}

/-- A valid result carries the two state invariants needed to run its child. -/
private abbrev Settled (z : Validity) (bound : Nat) : Prop :=
  z.isAccepted = false ∧ ∀ s, z = .valid s → s.HasCodes ∧ s.supply ≤ bound

/-- Executing a checked block over a bounded parent records a settled verdict. -/
private theorem executeOn_settles {c : CheckedBlock v} {st : State} {bound : Nat}
    -- The stored request passes pre-execution checks.
    (check : checkNewPayload n.config v p = .ok (.ok c))
    -- The node holds the parent block.
    (hb : n.blocks[c.block.header.parentHash]? = some b)
    -- The parent header hashes to the parent hash.
    (hh : b.toRecentBlock.header.hash = .ok c.block.header.parentHash)
    -- The parent state has all account code and bounded supply.
    (codes : st.HasCodes) (small : st.supply ≤ bound)
    -- Credits fit after adding everything the block creates.
    (room : SupplyRoom c.fork (bound + createdWei c.block))
    -- The block environment numbers fit in EVM words.
    (fit : ∀ hashes, (blockEnvironment n.config hashes c.block.header).WordsFit) (x : Hash32) :
    -- Execution records a settled verdict and extends the supply bound.
    ∃ z, (n.executeOn x ⟨c.fork, c.block⟩ st v p).2 = n.recordBlock x
      { full := ⟨c.fork, c.block⟩, powTotalDifficulty := none, validity := z } ∧
      Settled z (bound + createdWei c.block) := by
  let chain := n.chainAt c.block.header.parentHash st
  let td := n.totalDifficulty c.block.header.parentHash
  have last := (chainAt_last st hb).1
  have hc : checkNewPayload chain.config v p = .ok (.ok c) := check
  cases ht : passesTerminalCheck n.transition td b.toRecentBlock with
  | false =>
    refine ⟨.invalid, ?_, rfl, fun _ h => by cases h⟩
    dsimp [td] at ht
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
        change _ = st.supply + _ at supply
        exact ⟨stateTransition_hasCodes codes he, by omega⟩
    | error e =>
      have noAbort := (stateTransition_eq_error_invalid codes
        (room.mono (Nat.add_le_add_right small _)) fit he).1
      have h := newPayloadOnChain_of_stateTransition_error hc last hh ht he noAbort
      refine ⟨.invalid, ?_, rfl, fun _ eq => by cases eq⟩
      dsimp only [executeOn]
      rw [h]
      rfl

private abbrev totalCreated (q : List (Hash32 × KnownBlock)) : Nat :=
  (q.map fun e => createdWei e.2.full.2).sum

/-- Chain validation settles a bounded branch of accepted blocks from its valid base up to top. -/
private theorem validateChain_settles {cfg : ChainConfig} {tc : TransitionConfiguration}
    {anchor : RecentBlock} {initial : State} {td : Nat}
    -- The node is reachable from an anchor.
    (hs : ofAnchor cfg tc anchor initial td = some start)
    (reach : Reachable start n) {q : List (Hash32 × KnownBlock)} {base top : Hash32}
    -- The valid base supplies the starting state with all code.
    {st : State} {fuel cap : Nat} (par : n.validPostState base = some st) (codes : st.HasCodes)
    -- The walk reaches the base within the validator fuel.
    (path : q.map Prod.fst ++ [base] <+: ancestors n.payloadTree fuel top)
    -- One cap bounds supply along the branch.
    (budget : st.supply + totalCreated q ≤ cap)
    -- Every entry is accepted and meets the bounds at its fork.
    (ready : ∀ e ∈ q, n.blocks[e.1]? = some e.2 ∧ e.2.validity.isAccepted ∧
      SupplyRoom e.2.full.1 cap ∧ ∀ hashes,
        (blockEnvironment n.config hashes e.2.full.2.header).WordsFit) :
    -- Validating up to the top settles the top and every entry on the branch.
    let m := n.validateChain fuel top
    ∃ b, m.blocks[top]? = some b ∧ b.toRecentBlock.header.hash = .ok top ∧
      Settled b.validity (st.supply + totalCreated q) ∧
      ∀ e ∈ q, ∃ d, m.blocks[e.1]? = some d ∧ d.validity.isAccepted = false := by
  have cons := reach.consistent (consistent_of_ofAnchor hs)
  induction q generalizing fuel top with
  | nil =>
    obtain ⟨d, hd, hv⟩ := validPostState_eq_some_iff.mp par
    cases fuel with
    | zero => simp [ancestors] at path
    | succ fuel =>
      cases hk : n.payloadTree[top]?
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
      obtain ⟨c, check, eq⟩ := reach.decodes hs x _ w j held rfl
      dsimp only at eq held room fit
      subst blk
      cases fuel with
      | zero => simp [ancestors] at path
      | succ fuel =>
        cases hk : n.payloadTree[top]?
        · simp [ancestors, hk] at path
        simp only [List.map_cons, List.cons_append, ancestors, hk] at path
        obtain ⟨rfl, trail⟩ := List.cons_prefix_cons.mp path
        rw [payloadTree_lookup, held] at hk
        cases hk
        -- The bound for the tail omits the credits of the block about to run.
        let entry : KnownBlock :=
          { full := ⟨c.fork, c.block⟩, powTotalDifficulty := pow, validity := .accepted w j }
        have sum : st.supply + totalCreated ((x, entry) :: rest) =
            st.supply + totalCreated rest + createdWei c.block := by
          simp only [totalCreated, entry, List.map_cons, List.sum_cons]
          rw [Nat.add_comm (createdWei c.block), Nat.add_assoc]
        rw [sum] at budget ⊢
        let m := n.validateChain fuel c.block.header.parentHash
        obtain ⟨d, hd, hash, good, doneTail⟩ := ih trail (by omega) (fun e h =>
          ready e (List.mem_cons_of_mem _ h))
        change (n.validateChain fuel c.block.header.parentHash).blocks[c.block.header.parentHash]? =
          some d at hd
        let record := fun v => m.recordBlock x
          { full := ⟨c.fork, c.block⟩, powTotalDifficulty := none, validity := v }
        have next : ∃ v, n.validateChain (fuel + 1) x = record v ∧
            Settled v (st.supply + totalCreated rest + createdWei c.block) := by
          obtain ⟨full, work, val⟩ := d
          rw [validateChain, held]
          dsimp only
          rw [hd]
          cases val with
          | invalid => exact ⟨.invalid, rfl, rfl, fun _ h => by cases h⟩
          | accepted => cases good.1
          | valid post =>
            obtain ⟨available, small⟩ := good.2 post rfl
            have cm : m.config = n.config := validateChain_config _ _ _
            exact executeOn_settles (n := m) (c := c) (v := w) (p := j) (cm.symm ▸ check) hd hash
              available small (room.mono budget) (by rwa [cm]) x
        obtain ⟨v, next, ok⟩ := next
        simp only [next]
        have stored : (record v).blocks[x]? = some _ := Std.TreeMap.getElem?_insert_self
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
    {cfg : ChainConfig} {tc : TransitionConfiguration} {anchor : RecentBlock}
    {initial st : State} {td : Nat} {start n : Node} {base : Hash32}
    {v : Nat} {p : Lean.Json} {state : ForkchoiceState} {attr : Option Lean.Json}
    (builder : Builder) (q : List (Hash32 × KnownBlock))
    -- The node is reachable from an anchored starting block.
    (hs : ofAnchor cfg tc anchor initial td = some start) (reach : Reachable start n)
    -- The update parameters decode.
    (hp : forkchoiceUpdatedParams v p = .ok (state, attr))
    -- The branch hashes lead from the requested head to the base.
    (path : q.map Prod.fst ++ [base] <+: chainOf n.payloadTree state.headBlockHash)
    -- The base is valid and its state holds the code of every account.
    (par : n.validPostState base = some st) (codes : st.HasCodes)
    -- The node holds every listed block as accepted.
    (held : ∀ e ∈ q, n.blocks[e.1]? = some e.2 ∧ e.2.validity.isAccepted)
    -- Each fork allows credits at the base supply plus all wei created on the branch.
    (room : ∀ e ∈ q, SupplyRoom e.2.full.1
      (st.supply + (q.map fun d => createdWei d.2.full.2).sum))
    -- Each block environment fits its numbers in EVM words for any list of hashes.
    (fit : ∀ e ∈ q, ∀ hashes, (blockEnvironment n.config hashes e.2.full.2.header).WordsFit) :
    -- After the update, every block on the branch is valid or invalid.
    ∀ e ∈ q, ∃ d, (n.forkchoiceUpdatedCustodyStep builder v p).2.blocks[e.1]? = some d ∧
      d.validity.isAccepted = false := by
  simp only [chainOf, payloadTree, Std.TreeMap.size_map] at path
  obtain ⟨b, hb, _, doneHead, doneAll⟩ := validateChain_settles hs reach par codes path
    (Nat.le_refl _) (fun e h => ⟨(held e h).1, (held e h).2, room e h, fit e h⟩)
  have val : n.validateHead v p = n.validateChain n.blocks.size state.headBlockHash := by
    simp [validateHead, hp]
  rw [← val] at doneAll
  rw [forkchoiceUpdatedCustodyStep_blocks]
  exact doneAll

/-- A forkchoice update over a bounded branch of accepted payloads does not answer syncing. -/
theorem forkchoiceUpdatedCustodyStep_status_ne_syncing_of_branch
    {cfg : ChainConfig} {tc : TransitionConfiguration} {anchor : RecentBlock}
    {initial st : State} {td : Nat} {start n : Node} {base : Hash32}
    {v : Nat} {p : Lean.Json} {state : ForkchoiceState} {attr : Option Lean.Json}
    {{r : ForkchoiceUpdatedResponse}} (builder : Builder) (q : List (Hash32 × KnownBlock))
    -- The node is reachable from an anchored starting block.
    (hs : ofAnchor cfg tc anchor initial td = some start) (reach : Reachable start n)
    -- The update parameters decode.
    (hp : forkchoiceUpdatedParams v p = .ok (state, attr))
    -- The branch hashes lead from the requested head to the base.
    (path : q.map Prod.fst ++ [base] <+: chainOf n.payloadTree state.headBlockHash)
    -- The base is valid and its state holds the code of every account.
    (par : n.validPostState base = some st) (codes : st.HasCodes)
    -- The node holds every listed block as accepted.
    (held : ∀ e ∈ q, n.blocks[e.1]? = some e.2 ∧ e.2.validity.isAccepted)
    -- Each fork allows credits at the base supply plus all wei created on the branch.
    (room : ∀ e ∈ q, SupplyRoom e.2.full.1
      (st.supply + (q.map fun d => createdWei d.2.full.2).sum))
    -- Each block environment fits its numbers in EVM words for any list of hashes.
    (fit : ∀ e ∈ q, ∀ hashes, (blockEnvironment n.config hashes e.2.full.2.header).WordsFit)
    -- The update returns a response.
    (hr : (n.forkchoiceUpdatedCustodyStep builder v p).1 = .ok r) :
    -- Its payload status is not syncing.
    r.payloadStatus.status ≠ .syncing := by
  simp only [chainOf, payloadTree, Std.TreeMap.size_map] at path
  obtain ⟨b, hb, _, doneHead, doneAll⟩ := validateChain_settles hs reach par codes path
    (Nat.le_refl _) (fun e h => ⟨(held e h).1, (held e h).2, room e h, fit e h⟩)
  have val : n.validateHead v p = n.validateChain n.blocks.size state.headBlockHash := by
    simp [validateHead, hp]
  rw [← val] at hb
  rw [forkchoiceUpdatedCustodyStep_answer] at hr
  exact forkchoiceUpdatedStep_ne_syncing_of_settled hp hb doneHead.1 hr

end EthLib.Engine.Node
