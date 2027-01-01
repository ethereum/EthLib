module

public import EthLib.Engine.Node
public import EthLib.Engine.Proofs.Node
public import EthLib.Execution.Proofs.Blocks.NeverAborts
import EthLib.Engine.Proofs.Node.Custody
import all EthLib.Engine.Proofs.Node.Grounded
import EthLib.Engine.Proofs.Node.LatestValid

/-!
# Proofs: settling a branch of deferred payloads in one forkchoice update

A node may hold a chain of accepted payloads above a valid base block.

A single forkchoice update whose head reaches that base executes the branch from base to head.

Under supply room and word bounds, any response is not syncing.

Every block on the branch then gets a permanent status and latest valid hash for later nodes.
-/

@[expose] public section

namespace EthLib.Engine.Node

open EthLib.Base EthLib.Engine
open EthLib.Execution.Blocks
open EthLib.Execution.Evm (SupplyRoom)
open EthLib.Execution.State (State)
open EthLib.Execution.Transactions (Transaction)

variable {n start : Node} {x : Hash32} {b : KnownBlock} {v : Nat} {p : Lean.Json}

/-- Recording a settled block cannot create a new accepted entry. -/
private theorem accepted_before_record {y : Hash32} {c : KnownBlock}
    (a : b.validity = .accepted v p)
    (hc : c.validity.isAccepted = false) (h : (n.recordBlock y c).blocks[x]? = some b) :
    n.blocks[x]? = some b := by
  by_cases e : x = y
  · subst y
    simp only [recordBlock, Std.TreeMap.getElem?_insert_self, Option.some.injEq] at h
    subst c
    simp [a, Validity.isAccepted] at hc
  rwa [recordBlock_lookup_of_ne _ _ e] at h

/-- Executing a block against a parent state cannot create a new accepted entry. -/
private theorem accepted_before_execution (a : b.validity = .accepted v p) {y : Hash32}
    {blk : (f : Fork) × Block f Transaction} {st : State} {w : Nat} {j : Lean.Json}
    (h : (n.executeOn y blk st w j).2.blocks[x]? = some b) : n.blocks[x]? = some b := by
  dsimp only [executeOn] at h
  generalize newPayloadOnChain _ _ _ _ _ = call at h
  cases call with
  | error => exact h
  | ok answer =>
    cases hi : answer.imported <;> simp only [recordExecution, hi] at h
    · split at h
      · exact accepted_before_record a rfl h
      · exact h
    · exact accepted_before_record a rfl h

/-- Chain validation cannot create a new accepted entry. -/
private theorem accepted_before_validation {y : Hash32} {fuel : Nat}
    (a : b.validity = .accepted v p)
    (h : (n.validateChain fuel y).blocks[x]? = some b) : n.blocks[x]? = some b := by
  induction fuel generalizing y with
  | zero => exact h
  | succ fuel ih =>
    rcases hy : n.blocks[y]? with _ | ⟨blk, _, z⟩ <;> rw [validateChain, hy] at h
    · exact h
    cases z with
    | valid | invalid => exact h
    | accepted w j =>
      dsimp only at h
      let parent := blk.2.header.parentHash
      rcases hp : (n.validateChain fuel parent).blocks[parent]? with _ | ⟨_, _, status⟩ <;>
        rw [hp] at h
      · exact ih h
      cases status with
      | valid => exact ih (accepted_before_execution a h)
      | invalid => exact ih (accepted_before_record a rfl h)
      | accepted => exact ih h

/-- A forkchoice update step keeps the block map produced by validating its head. -/
private theorem blocks_after_update (n : Node) (v : Nat) (p : Lean.Json) :
    (n.forkchoiceUpdatedStep v p).2.blocks = (n.validateHead v p).blocks := by
  dsimp only [forkchoiceUpdatedStep, forkchoiceUpdatedOnValidatedHead]
  split
  · rfl
  cases (n.validateHead v p).appliedForkchoiceState v p <;> rfl

/-- A forkchoice update step cannot create a new accepted entry. -/
private theorem accepted_before_update (a : b.validity = .accepted v p) {w : Nat} {j : Lean.Json}
    (h : (n.forkchoiceUpdatedStep w j).2.blocks[x]? = some b) : n.blocks[x]? = some b := by
  rcases hp : forkchoiceUpdatedParams w j with _ | ⟨state, attr⟩ <;>
    rw [blocks_after_update, validateHead, hp] at h
  · exact h
  exact accepted_before_validation a h

/-- Only a successful request check can introduce an accepted block into a reachable node. -/
private theorem accepted_request {cfg : ChainConfig} {tc : TransitionConfiguration}
    {anchor : RecentBlock} {initial : State} {td : Nat}
    (hs : ofAnchor cfg tc anchor initial td = some start)
    (reach : Reachable start n) (hb : n.blocks[x]? = some b) (a : b.validity = .accepted v p) :
    ∃ c, checkNewPayload n.config v p = .ok (.ok c) ∧ b.full = ⟨c.fork, c.block⟩ := by
  induction reach with
  | refl =>
    unfold ofAnchor at hs
    simp only [Option.bind_eq_bind, Option.pure_def] at hs
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp hs
    split at h <;> simp only [Option.bind_none, Option.bind_some, reduceCtorEq] at h
    repeat' split at h
    all_goals cases h
    all_goals cases ByHash.eq_of_getElem?_insert_empty hb
    all_goals cases a
  | @newPayload node w j _ ih =>
    rw [newPayloadStep_config]
    rcases check : checkNewPayload node.config w j with _ | (_ | c) <;>
      rw [newPayloadStep, check] at hb
    · exact ih hb
    · exact ih hb
    dsimp only at hb
    rcases hh : c.block.header.hash with _ | y <;> rw [hh] at hb
    · exact ih hb
    dsimp only at hb
    let entry : KnownBlock :=
      { full := ⟨c.fork, c.block⟩, powTotalDifficulty := none, validity := .accepted w j }
    have accept : (node.recordBlock y entry).blocks[x]? = some b →
        ∃ d, checkNewPayload node.config v p = .ok (.ok d) ∧ b.full = ⟨d.fork, d.block⟩ := by
      intro h
      by_cases e : x = y
      · subst y
        simp only [recordBlock, Std.TreeMap.getElem?_insert_self, Option.some.injEq] at h
        subst b
        cases a
        exact ⟨c, check, rfl⟩
      rw [recordBlock_lookup_of_ne _ _ e] at h
      exact ih h
    have fromParent : (node.newPayloadOnParent y ⟨c.fork, c.block⟩ w j).2.blocks[x]? = some b →
        ∃ d, checkNewPayload node.config v p = .ok (.ok d) ∧ b.full = ⟨d.fork, d.block⟩ := by
      intro h
      dsimp only [newPayloadOnParent] at h
      rcases hp : node.blocks[c.block.header.parentHash]? with _ | ⟨_, _, z⟩ <;> rw [hp] at h
      · exact ih h
      cases z with
      | valid post =>
        dsimp only at h
        split at h
        · exact ih (accepted_before_execution a h)
        · exact accept h
      | invalid => exact ih (accepted_before_record a rfl h)
      | accepted => exact accept h
    rcases hy : node.blocks[y]? with _ | ⟨_, _, z⟩ <;> rw [hy] at hb
    · exact fromParent hb
    cases z with
    | valid | invalid => exact ih hb
    | accepted => exact fromParent hb
  | forkchoiceUpdated w j _ ih =>
    rw [forkchoiceUpdatedStep_config]
    exact ih (accepted_before_update a hb)
  | forkchoiceUpdatedBuild builder w j _ ih =>
    rw [(forkchoiceUpdatedBuildStep_keeps _ _ _ _).1] at hb
    rw [(forkchoiceUpdatedBuildStep_keeps _ _ _ _).2.1, forkchoiceUpdatedStep_config]
    exact ih (accepted_before_update a hb)
  | getPayload _ _ _ _ ih => exact ih hb
  | adoptCustody _ _ ih => exact ih hb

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
      obtain ⟨c, check, eq⟩ := accepted_request hs reach held (v := w) (p := j) rfl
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

/-- A forkchoice update whose validated head is settled does not reply syncing. -/
private theorem ne_syncing_of_settled {state : ForkchoiceState} {attr : Option Lean.Json}
    (hp : forkchoiceUpdatedParams v p = .ok (state, attr))
    (hb : (n.validateHead v p).blocks[state.headBlockHash]? = some b)
    (ha : b.validity.isAccepted = false) {r : ForkchoiceUpdatedResponse}
    (hr : (n.forkchoiceUpdatedStep v p).1 = .ok r) : r.payloadStatus.status ≠ .syncing := by
  have hn : (n.validateHead v p).headAccepted v p = false := by
    simp [headAccepted, hp, hb, ha]
  rw [forkchoiceUpdatedStep_answer _ _ _ hn] at hr
  generalize hc : forkchoiceUpdatedCall _ _ _ _ _ _ = call at hr
  cases call with
  | error e => cases hr
  | ok a =>
    cases hr
    obtain ⟨_, _, _, _, h, result, eq, _⟩ := forkchoiceUpdatedCall_ok_cases hc
    rw [hp] at h
    cases h
    simp [forkchoiceUpdatedResponse, eq, forkchoiceUpdated_syncing_iff result,
      payloadTree_lookup, hb]

/-- A forkchoice update over a bounded branch of accepted payloads does not return syncing. -/
theorem forkchoiceUpdatedCustodyStep_status_ne_syncing_of_branch
    {cfg : ChainConfig} {tc : TransitionConfiguration} {anchor : RecentBlock}
    {initial st : State} {td : Nat} {start n : Node} {base : Hash32}
    {v : Nat} {p : Lean.Json} {state : ForkchoiceState} {attr : Option Lean.Json}
    {r : ForkchoiceUpdatedResponse}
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
    (fit : ∀ e ∈ q, ∀ hashes, (blockEnvironment n.config hashes e.2.full.2.header).WordsFit)
    -- The forkchoice update returns a response.
    (hr : (n.forkchoiceUpdatedCustodyStep builder v p).1 = .ok r) :
    -- Its payload status is not syncing.
    r.payloadStatus.status ≠ .syncing := by
  simp only [chainOf, payloadTree, Std.TreeMap.size_map] at path
  obtain ⟨b, hb, _, doneHead, _⟩ := validateChain_settles hs reach par codes path
    (Nat.le_refl _) (fun e h => ⟨(held e h).1, (held e h).2, room e h, fit e h⟩)
  have val : n.validateHead v p = n.validateChain n.blocks.size state.headBlockHash := by
    simp [validateHead, hp]
  rw [← val] at hb
  rw [forkchoiceUpdatedCustodyStep_answer] at hr
  exact ne_syncing_of_settled hp hb doneHead.1 hr

/-- One forkchoice update fixes the payload status of every accepted block on a bounded branch. -/
theorem newPayloadStep_settled_of_forkchoiceUpdatedCustodyStep_branch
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
    -- Every block on the branch has a fixed status and latest valid hash after the update.
    ∀ e ∈ q, ∃ (w : Nat) (j : Lean.Json) (status : PayloadStatus), e.2.validity = .accepted w j ∧
      (status = { status := .valid, latestValidHash := some e.1 } ∨
        status = { status := .invalid,
                   latestValidHash :=
                     latestValidHash (n.forkchoiceUpdatedCustodyStep builder v p).2.payloadTree
                       e.1 }) ∧
      -- Retrying the stored request on any later reachable node returns that status unchanged.
      ∀ later, Reachable (n.forkchoiceUpdatedCustodyStep builder v p).2 later →
        later.newPayloadStep w j = (.ok { payloadStatus := status, reason := none }, later) := by
  simp only [chainOf, payloadTree, Std.TreeMap.size_map] at path
  obtain ⟨_, _, _, _, doneAll⟩ := validateChain_settles hs reach par codes path
    (Nat.le_refl _) (fun e h => ⟨(held e h).1, (held e h).2, room e h, fit e h⟩)
  have val : n.validateHead v p = n.validateChain n.blocks.size state.headBlockHash := by
    simp [validateHead, hp]
  rw [← val] at doneAll
  let m := (n.forkchoiceUpdatedCustodyStep builder v p).2
  have step : Reachable n m := Reachable.forkchoiceUpdatedCustody builder v p .refl
  intro e mem
  obtain ⟨d, hd, doneBlock⟩ := doneAll e mem
  have hm : m.blocks[e.1]? = some d := by
    unfold m
    rw [forkchoiceUpdatedCustodyStep_eq]
    exact ((forkchoiceUpdatedBuildStep_keeps _ _ _ _).1.trans (blocks_after_update n v p)) ▸ hd
  obtain ⟨he, ha⟩ := held e mem
  obtain ⟨w, j, a⟩ : ∃ w j, e.2.validity = .accepted w j := by
    cases h : e.2.validity <;> simp [h, Validity.isAccepted] at ha ⊢
  obtain ⟨c, check, eq⟩ := accepted_request hs reach he a
  have hash : c.block.header.hash = .ok e.1 := by
    have hh := (reach.consistent (consistent_of_ofAnchor hs) _ _ he).1
    exact (congrArg (fun f => f.2.header.hash) eq).symm.trans hh
  have laterCheck : ∀ k, Reachable m k → checkNewPayload k.config w j = .ok (.ok c) := by
    intro k hk
    rw [(step.trans hk).config, check]
  cases hv : d.validity with
  | accepted => simp [hv, Validity.isAccepted] at doneBlock
  | valid post =>
    exact ⟨w, j, { status := .valid, latestValidHash := some e.1 }, a, .inl rfl,
      fun k hk => newPayloadStep_of_known_valid (laterCheck k hk) hash (hk.lookup hm doneBlock) hv⟩
  | invalid =>
    -- Fix the hash in the node returned by the update, before choosing a later node.
    have g := (reach.trans step).grounded (grounded_of_ofAnchor hs) (consistent_of_ofAnchor hs)
    refine ⟨w, j, { status := .invalid, latestValidHash := latestValidHash m.payloadTree e.1 },
      a, .inr rfl, ?_⟩
    intro k hk
    rw [newPayloadStep_of_known_invalid (laterCheck k hk) hash (hk.invalid hm hv) hv,
      Reachable.latestValidHash g hm hv hk]

end EthLib.Engine.Node
