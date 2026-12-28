module

public import EthLib.Execution.Rpc.Simulate.Blocks
import EthLib.Base.Proofs.ChainConfig.Basic
import EthLib.Base.Proofs.Except
import EthLib.Execution.Proofs.Rpc.Simulate

/-!
# Proofs: explicit gap blocks in `eth_simulateV1`

Any prefix of a gap before a planned block can be replaced by explicit empty requests.

The block count, expanded schedule and order-check success stay unchanged.

`simulateBlocks` and `simulate` agree iff the block limit masks both plans or order checks agree.
-/

@[expose] public section

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Rpc
open EthLib.Serialization.JsonRpc

namespace EthLib.Execution.Rpc

/-- Insert up to `k b` default block requests in the gap before each planned block `b`. -/
def explicitGapRequests (dt n t : Nat) (k : PlannedBlock → Nat)
    (calls : List BlockStateCall) : List BlockStateCall :=
  (planBlocks dt n t calls).flatMap fun b =>
    List.replicate (min (k b) b.gap) ({} : BlockStateCall) ++ [b.request]

/-- An empty planned block one step after `(n, t)` with step `dt`. -/
private def emptyAt (dt n t : Nat) : PlannedBlock :=
  { gap := 0, number := n + 1, time := t + dt, request := {} }

/-- The `(number, time)` points of `g` gap blocks starting after `(n, t)`. -/
private def gapTimes (dt n t g : Nat) : List (Nat × Nat) :=
  (List.range g).map fun i => (n + 1 + i, t + dt * (i + 1))

/-- Peeling one gap block off the front of `gapTimes`. -/
private theorem gapTimes_succ (dt n t g : Nat) :
    gapTimes dt n t (g + 1) =
      (n + 1, t + dt) :: gapTimes dt (n + 1) (t + dt) g := by
  simp only [gapTimes, List.range_succ_eq_map, List.map_cons, List.map_map,
    Nat.add_zero, Nat.zero_add, Nat.mul_one]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one]
  congr 1 <;> omega

/-! ## One execution step -/

/-- Run one planned block from an already-checked simulation step. -/
private def execute (cfg : ChainConfig) (base : RecentBlock) (validate : Bool)
    (dt : Nat) (start : Except RpcError SimulateStep) (b : PlannedBlock) (f : Fork) :
    Except RpcError SimulateStep :=
  start >>= fun s => s.simulateNextBlock cfg base validate dt (b, f)

/-- A successful execution step ends at the planned block's number and timestamp. -/
private theorem execute_end {cfg : ChainConfig} {base : RecentBlock} {validate : Bool}
    {dt : Nat} {start : Except RpcError SimulateStep} {b : PlannedBlock} {f : Fork}
    {s : SimulateStep} (h : execute cfg base validate dt start b f = .ok s) :
    s.number = b.number ∧ s.time = b.time := by
  unfold execute at h
  obtain ⟨x, _, h⟩ := bind_ok_iff.mp h
  simp only [SimulateStep.simulateNextBlock] at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_iff.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst s
  exact ⟨rfl, rfl⟩

/-- Executing a block with `gap + 1` gap blocks equals running one empty block first. -/
private theorem execute_peel (cfg : ChainConfig) (base : RecentBlock) (validate : Bool)
    (dt : Nat) (s : SimulateStep) (b : PlannedBlock) (f g : Fork)
    (hg : cfg.activeFork (s.number + 1) (s.time + dt) = some g) :
    execute cfg base validate dt (.ok s) { b with gap := b.gap + 1 } f =
      execute cfg base validate dt
        (execute cfg base validate dt (.ok s) (emptyAt dt s.number s.time) g) b f := by
  have times := gapTimes_succ dt s.number s.time b.gap
  unfold gapTimes at times
  simp only [execute, ok_bind, SimulateStep.simulateNextBlock, emptyAt, times, List.range_zero,
    List.map_nil, List.foldlM_nil, List.foldlM_cons, pure_bind, bind_assoc, hg,
    setsPrecompileCode, List.any_nil, Bool.or_false]

/-! ## All fork and move checks precede the first execution error -/

/-- Tag a planned block with its active fork and check its state-override moves. -/
private def tag (cfg : ChainConfig) (b : PlannedBlock) :
    Except RpcError (PlannedBlock × Fork) := do
  let some f := cfg.activeFork b.number b.time
    | throw (callInternalError "no fork for the block")
  checkMoves f b.request.stateOverrides
  return (b, f)

/-- The delayed start lets the whole list be checked before a failed step is returned. -/
private def runPlan (cfg : ChainConfig) (base : RecentBlock) (validate : Bool)
    (dt : Nat) (start : Except RpcError SimulateStep) (xs : List PlannedBlock) :
    Except RpcError SimulateStep := do
  let ys ← xs.mapM (tag cfg)
  let s ← start
  ys.foldlM (SimulateStep.simulateNextBlock cfg base validate dt) s

/-- Unrolling `runPlan` on a cons list. -/
private theorem runPlan_cons (cfg : ChainConfig) (base : RecentBlock) (validate : Bool)
    (dt : Nat) (start : Except RpcError SimulateStep) (b : PlannedBlock)
    (bs : List PlannedBlock) :
    runPlan cfg base validate dt start (b :: bs) =
      (tag cfg b >>= fun y =>
        runPlan cfg base validate dt (execute cfg base validate dt start y.1 y.2) bs) := by
  simp only [runPlan, List.mapM_cons, execute, bind_assoc, pure_bind, List.foldlM_cons]

/-- Running an explicit empty block advances `start` by one empty step. -/
private theorem runPlan_empty (cfg : ChainConfig) (base : RecentBlock) (validate : Bool)
    (dt n t : Nat) (start : Except RpcError SimulateStep) (bs : List PlannedBlock)
    (f : Fork) (hf : cfg.activeFork (n + 1) (t + dt) = some f) :
    runPlan cfg base validate dt start (emptyAt dt n t :: bs) =
      runPlan cfg base validate dt (execute cfg base validate dt start (emptyAt dt n t) f)
        bs := by
  have h : tag cfg (emptyAt dt n t) = .ok (emptyAt dt n t, f) := by
    simp only [tag, emptyAt, hf]
    rfl
  rw [runPlan_cons, h, ok_bind]

/-- Peeling one gap block off the head of a plan preserves `runPlan`. -/
private theorem runPlan_peel (cfg : ChainConfig) (base : RecentBlock) (validate : Bool)
    (dt n t : Nat) (start : Except RpcError SimulateStep)
    -- Any successful initial step starts at `(n, t)`.
    (hs : ∀ s, start = .ok s → s.number = n ∧ s.time = t)
    (b : PlannedBlock) (bs : List PlannedBlock) (g : Fork)
    -- The first gap block has an active fork `g`.
    (hg : cfg.activeFork (n + 1) (t + dt) = some g) :
    -- Peeling one gap block off the head leaves `runPlan` unchanged.
    runPlan cfg base validate dt start ({ b with gap := b.gap + 1 } :: bs) =
      runPlan cfg base validate dt (execute cfg base validate dt start (emptyAt dt n t) g)
        (b :: bs) := by
  rw [runPlan_cons, runPlan_cons]
  simp only [tag]
  cases h : cfg.activeFork b.number b.time with
  | none => rfl
  | some f =>
    simp only [bind_assoc, pure_bind]
    congr 1
    funext u
    cases start with
    | error => rfl
    | ok s =>
      obtain ⟨rfl, rfl⟩ := hs s rfl
      rw [execute_peel _ _ _ _ _ _ f g hg]

/-! ## Replacing a prefix of each gap -/

/-- Two plans share a schedule and run alike whenever its points have active forks. -/
private def Agree (dt n t : Nat) (xs ys : List PlannedBlock) : Prop :=
  PlannedBlock.count xs = PlannedBlock.count ys ∧
  expandBlocks dt n t xs = expandBlocks dt n t ys ∧
  ∀ (cfg : ChainConfig) (base : RecentBlock) (validate : Bool)
    (start : Except RpcError SimulateStep),
    (∀ s, start = .ok s → s.number = n ∧ s.time = t) →
    (∀ z ∈ expandBlocks dt n t xs, ∃ f, cfg.activeFork z.1 z.2 = some f) →
    runPlan cfg base validate dt start xs = runPlan cfg base validate dt start ys

/-- Keeping a shared head block preserves `Agree`. -/
private theorem agree_keep {dt n t : Nat} {b : PlannedBlock} {xs ys : List PlannedBlock}
    (h : Agree dt b.number b.time xs ys) :
    Agree dt n t (b :: xs) (b :: ys) := by
  obtain ⟨hc, he, hr⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simp only [PlannedBlock.count, List.map_cons, List.sum_cons] at hc ⊢
    rw [hc]
  · rw [expandBlocks, expandBlocks, he]
  · intro cfg base validate start _ active
    rw [runPlan_cons, runPlan_cons]
    unfold tag
    split
    · simp only [bind_assoc, pure_bind]
      congr 1
      funext u
      refine hr cfg base validate _ (fun _ h => execute_end h) ?_
      intro z hz
      rw [expandBlocks] at active
      exact active z (List.mem_append_right _ (.tail _ hz))
    · rfl

/-- Converting one implicit gap block into an explicit empty block preserves `Agree`. -/
private theorem agree_peel {dt n t : Nat} {b : PlannedBlock} {xs ys : List PlannedBlock}
    (h : Agree dt (n + 1) (t + dt) (b :: xs) ys) :
    Agree dt n t ({ b with gap := b.gap + 1 } :: xs) (emptyAt dt n t :: ys) := by
  obtain ⟨hc, he, hr⟩ := h
  have hs : expandBlocks dt n t ({ b with gap := b.gap + 1 } :: xs) =
      (n + 1, t + dt) :: expandBlocks dt (n + 1) (t + dt) (b :: xs) := by
    have times := gapTimes_succ dt n t b.gap
    unfold gapTimes at times
    rw [expandBlocks, times, expandBlocks, List.cons_append]
  refine ⟨?_, ?_, ?_⟩
  · simp only [PlannedBlock.count, emptyAt, List.map_cons, List.sum_cons] at hc ⊢
    omega
  · rw [hs, he]
    rfl
  · intro cfg base validate start hstart active
    rw [hs] at active
    obtain ⟨g, hg⟩ := active _ (.head _)
    rw [runPlan_peel cfg base validate dt n t start hstart b xs g hg,
      runPlan_empty cfg base validate dt n t start ys g hg]
    exact hr cfg base validate _ (fun _ h => execute_end h)
      (fun z hz => active z (.tail _ hz))

/-- Prepending `m` explicit empty calls within a block's gap preserves `Agree`. -/
private theorem agree_copies {dt n t num stamp : Nat} {c : BlockStateCall}
    {xs ys : List BlockStateCall}
    -- The tails after `(num, stamp)` already agree.
    (h : Agree dt num stamp (planBlocks dt num stamp xs) (planBlocks dt num stamp ys))
    -- Insert `m` empty calls before `c`, whose planned number is `num`.
    (m : Nat) (hn : c.blockOverrides.number.getD (n + 1) = num)
    -- The planned timestamp of `c` is `stamp`.
    (ht : c.blockOverrides.time.getD (t + dt * (num - (n + 1) + 1)) = stamp)
    -- At most the gap length of empty calls are inserted.
    (hm : m ≤ num - (n + 1)) :
    -- The two plans starting at `(n, t)` agree.
    Agree dt n t (planBlocks dt n t (c :: xs))
      (planBlocks dt n t (List.replicate m ({} : BlockStateCall) ++ c :: ys)) := by
  induction m generalizing n t with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, planBlocks, hn, ht]
    exact agree_keep h
  | succ m ih =>
    -- A positive gap forces an explicit block number.
    have hn' : c.blockOverrides.number.getD (n + 1 + 1) = num := by
      cases he : c.blockOverrides.number <;> simp [he] at hn ⊢ <;> omega
    have hg : num - (n + 1) = num - (n + 1 + 1) + 1 := by omega
    have ht' : c.blockOverrides.time.getD
        (t + dt + dt * (num - (n + 1 + 1) + 1)) = stamp := by
      rw [hg, Nat.mul_succ] at ht
      rw [Nat.add_assoc, Nat.add_comm dt]
      exact ht
    have tail := ih hn' ht' (by omega)
    rw [planBlocks, hn'] at tail
    dsimp only at tail
    rw [ht'] at tail
    rw [planBlocks, hn]
    dsimp only
    rw [ht, hg, List.replicate_succ, List.cons_append, planBlocks]
    dsimp only [Option.getD_none]
    rw [Nat.sub_self, Nat.zero_add, Nat.mul_one]
    exact agree_peel tail

/-- Replacing a prefix of every gap with explicit empty requests satisfies `Agree`. -/
private theorem agree_explicitGapRequests (dt n t : Nat) (k : PlannedBlock → Nat)
    (xs : List BlockStateCall) :
    Agree dt n t (planBlocks dt n t xs)
      (planBlocks dt n t (explicitGapRequests dt n t k xs)) := by
  induction xs generalizing n t with
  | nil => exact ⟨rfl, rfl, fun _ _ _ _ _ _ => rfl⟩
  | cons c cs ih =>
    simp only [explicitGapRequests, planBlocks, List.flatMap_cons, List.append_assoc,
      List.cons_append, List.nil_append]
    exact agree_copies (c := c) (n := n) (t := t) (ih _ _) _ rfl rfl (Nat.min_le_right _ _)

/-! ## The public calls -/

/-- Build the initial `SimulateStep` for a resolved canonical base block. -/
private def initial (v : ChainView) (base : BlockRecord) (choices : SimulateChoices) :
    Except RpcError SimulateStep := do
  let some i := v.canonical.findFinIdx? (·.hash == base.hash)
    | throw (invalidInput.toRpcError (some "base block not canonical"))
  return {
    chain := v.chainAt i i.2
    budget := choices.gasCap
    number := base.block.header.number
    time := base.block.header.timestamp.toNat
    blocks := [] }

/-- A successful initial step starts at the base block's number and timestamp. -/
private theorem initial_point (v : ChainView) (base : BlockRecord) (choices : SimulateChoices)
    (s : SimulateStep) (hs : initial v base choices = .ok s) :
    s.number = base.block.header.number ∧ s.time = base.block.header.timestamp.toNat := by
  unfold initial at hs
  split at hs
  · simp only [pure, Except.pure, Except.ok.injEq] at hs
    subst s
    exact ⟨rfl, rfl⟩
  · contradiction

/-- The recent block hashes used by `simulateBlocks` for a resolved base block. -/
private def recentOf (v : ChainView) (base : BlockRecord) : RecentBlock :=
  match v.canonical.findFinIdx? (·.hash == base.hash) with
  | some i => v.canonical[i].recent
  | none => base.recent

/-- Rewrite `simulateBlocks` through `runPlan` once the base block resolves. -/
private theorem simulateBlocks_resolved {v : ChainView} {base : BlockRecord} {p : BlockParam}
    -- The block parameter resolves to `base`.
    (h : v.resolve p = .ok (some base)) (payload : SimulatePayload)
    (choices : SimulateChoices) :
    -- Abbreviate the block time, base point, and planned blocks.
    let dt := choices.blockTime
    let n := base.block.header.number
    let t := base.block.header.timestamp.toNat
    let ps := planBlocks dt n t payload.blockStateCalls
    -- `simulateBlocks` checks the block limit and order, then runs `runPlan`.
    v.simulateBlocks payload p choices = (do
      ensure (PlannedBlock.count ps ≤ choices.maxBlocks)
        (clientLimitExceeded.toRpcError (some "too many blocks"))
      checkOrder dt n t ps
      let s ← runPlan v.config (recentOf v base) payload.validation dt (initial v base choices) ps
      return s.blocks) := by
  simp only [ChainView.simulateBlocks, ChainView.planSimulate, h, ok_bind, bind_assoc,
    pure_bind, runPlan, initial, recentOf]
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext _
  cases v.canonical.findFinIdx? (·.hash == base.hash) <;> rfl

/-- Two gated computations with equal counts and outcomes on success agree iff capped or equal. -/
private theorem gate_iff {α : Type} {count other cap : Nat} {xs ys : Except RpcError Unit}
    {left right : Except RpcError α}
    -- Both sides charge the same block count.
    (same : count = other)
    -- Both order checks pass together.
    (h : xs = .ok () ↔ ys = .ok ())
    -- When the order check passes, both continuations agree.
    (run : xs = .ok () → left = right) :
    -- The two gated computations agree iff capped or their order checks agree.
    ((do
      ensure (count ≤ cap) (clientLimitExceeded.toRpcError (some "too many blocks"))
      xs
      left) = (do
      ensure (other ≤ cap) (clientLimitExceeded.toRpcError (some "too many blocks"))
      ys
      right)) ↔ cap < count ∨ xs = ys := by
  subst other
  let e := clientLimitExceeded.toRpcError (some "too many blocks")
  by_cases hc : count ≤ cap
  · have pass : ensure (count ≤ cap) e = .ok () := ensure_ok_iff.mpr hc
    rw [pass, ok_bind, ok_bind, or_iff_right (Nat.not_lt.mpr hc)]
    cases hx : xs with
    | ok u =>
      cases u
      rw [h.mp hx]
      exact iff_of_true (run hx) rfl
    | error a =>
      cases hy : ys with
      | ok u =>
        cases u
        have nope := h.mpr hy
        rw [hx] at nope
        contradiction
      | error b => simp [bind, Except.bind]
  · have fail : ensure (count ≤ cap) e = .error e := ensure_eq_error_iff.mpr ⟨hc, rfl⟩
    rw [fail]
    exact iff_of_true rfl (Or.inl (Nat.lt_of_not_le hc))

/-- Every point of a valid expanded schedule has an active fork when the base block does. -/
private theorem active_schedule {cfg : ChainConfig} {n t dt : Nat}
    {xs : List BlockStateCall} {f : Fork} (hf : cfg.activeFork n t = some f)
    (hd : 0 < dt) (ho : checkOrder dt n t (planBlocks dt n t xs) = .ok ()) :
    ∀ z ∈ expandBlocks dt n t (planBlocks dt n t xs),
      ∃ g, cfg.activeFork z.1 z.2 = some g := by
  obtain ⟨h, _⟩ := (checkOrder_planBlocks_iff hd n t xs).mp ho
  intro z hz
  obtain ⟨hn, ht⟩ := (List.pairwise_cons.mp h).1 z hz
  obtain ⟨g, hg, _⟩ := ChainConfig.activeFork_mono hf (Nat.le_of_lt hn) (Nat.le_of_lt ht)
  exact ⟨g, hg⟩

/-- Shared observation equivalence for `simulateBlocks` and `simulate`. -/
private theorem projected_iff {α : Type} {v : ChainView} {base : BlockRecord}
    {p : BlockParam} {f : Fork}
    -- The block parameter resolves to `base`.
    (h : v.resolve p = .ok (some base))
    -- The chain configuration has an active fork at `base`.
    (hf : v.config.activeFork base.block.header.number base.block.header.timestamp.toNat =
      some f)
    (payload : SimulatePayload) (choices : SimulateChoices) (ys : List BlockStateCall)
    (observe : List SimulatedBlock → Except RpcError α)
    -- The original and rewritten plans agree.
    (ha : Agree choices.blockTime base.block.header.number base.block.header.timestamp.toNat
      (planBlocks choices.blockTime base.block.header.number base.block.header.timestamp.toNat
        payload.blockStateCalls)
      (planBlocks choices.blockTime base.block.header.number base.block.header.timestamp.toNat
        ys)) :
    -- Abbreviate the block time, base point, and both planned block lists.
    let dt := choices.blockTime
    let n := base.block.header.number
    let t := base.block.header.timestamp.toNat
    let ps := planBlocks dt n t payload.blockStateCalls
    let qs := planBlocks dt n t ys
    -- Observed replies agree iff capped by `maxBlocks` or the order checks agree.
    (v.simulateBlocks payload p choices >>= observe) =
      (v.simulateBlocks { payload with blockStateCalls := ys } p choices >>= observe) ↔
      choices.maxBlocks < PlannedBlock.count ps ∨
        checkOrder dt n t ps = checkOrder dt n t qs := by
  obtain ⟨count, times, runs⟩ := ha
  simp only [simulateBlocks_resolved h, bind_assoc, pure_bind]
  apply gate_iff count
  · rw [checkOrder_planBlocks_iff choices.blockTime_pos,
      checkOrder_planBlocks_iff choices.blockTime_pos, times]
  · intro order
    rw [runs v.config (recentOf v base) payload.validation _ (initial_point v base choices)
      (active_schedule hf choices.blockTime_pos order)]

/-- Making any prefix of each gap explicit leaves the planned block count unchanged. -/
theorem count_planBlocks_explicitGapRequests (dt n t : Nat) (k : PlannedBlock → Nat)
    (calls : List BlockStateCall) :
    -- The total number of blocks charged to the limit is unchanged.
    PlannedBlock.count (planBlocks dt n t calls) =
      PlannedBlock.count (planBlocks dt n t (explicitGapRequests dt n t k calls)) :=
  (agree_explicitGapRequests dt n t k calls).1

/-- Making any prefix of each gap explicit leaves the expanded schedule unchanged. -/
theorem expandBlocks_planBlocks_explicitGapRequests (dt n t : Nat) (k : PlannedBlock → Nat)
    (calls : List BlockStateCall) :
    -- The expanded `(number, time)` schedule is unchanged.
    expandBlocks dt n t (planBlocks dt n t calls) =
      expandBlocks dt n t (planBlocks dt n t (explicitGapRequests dt n t k calls)) :=
  (agree_explicitGapRequests dt n t k calls).2.1

/-- Making any prefix of each gap explicit preserves whether the order check passes. -/
theorem checkOrder_planBlocks_explicitGapRequests_iff {dt : Nat} (hdt : 0 < dt)
    (n t : Nat) (k : PlannedBlock → Nat) (calls : List BlockStateCall) :
    -- The original plan passes the order check iff the expanded-gap plan passes it.
    checkOrder dt n t (planBlocks dt n t calls) = .ok () ↔
      checkOrder dt n t (planBlocks dt n t (explicitGapRequests dt n t k calls)) = .ok () := by
  rw [checkOrder_planBlocks_iff hdt, checkOrder_planBlocks_iff hdt,
    expandBlocks_planBlocks_explicitGapRequests]

/-- `simulateBlocks` agrees after making gap prefixes explicit iff capped or order checks agree. -/
theorem simulateBlocks_explicitGapRequests_iff {v : ChainView} {p : BlockParam}
    {base : BlockRecord} {f : Fork}
    -- The block parameter resolves to `base`.
    (resolved : v.resolve p = .ok (some base))
    -- The chain configuration has an active fork at `base`.
    (active : v.config.activeFork base.block.header.number
      base.block.header.timestamp.toNat = some f)
    -- Take the simulation payload, choices, and per-block count of explicit empty requests.
    (payload : SimulatePayload) (choices : SimulateChoices) (k : PlannedBlock → Nat) :
    -- Abbreviate the block time, base point, rewritten calls, and both plans.
    let dt := choices.blockTime
    let n := base.block.header.number
    let t := base.block.header.timestamp.toNat
    let ps := planBlocks dt n t payload.blockStateCalls
    let ys := explicitGapRequests dt n t k payload.blockStateCalls
    let qs := planBlocks dt n t ys
    -- The two `simulateBlocks` replies agree.
    v.simulateBlocks payload p choices =
        v.simulateBlocks { payload with blockStateCalls := ys } p choices ↔
      -- Either the block limit masks both plans.
      choices.maxBlocks < PlannedBlock.count ps ∨
        -- Or the two order checks give the same result.
        checkOrder dt n t ps = checkOrder dt n t qs := by
  have hr := projected_iff resolved active payload choices
    (explicitGapRequests choices.blockTime base.block.header.number
      base.block.header.timestamp.toNat k payload.blockStateCalls)
    pure (agree_explicitGapRequests _ _ _ k payload.blockStateCalls)
  simpa only [bind_pure] using hr

/-- `simulate` agrees after making gap prefixes explicit iff capped or order checks agree. -/
theorem simulate_explicitGapRequests_iff {v : ChainView} {p : BlockParam}
    {base : BlockRecord} {f : Fork}
    -- The block parameter resolves to `base`.
    (resolved : v.resolve p = .ok (some base))
    -- The chain configuration has an active fork at `base`.
    (active : v.config.activeFork base.block.header.number
      base.block.header.timestamp.toNat = some f)
    -- Take the simulation payload, choices, and per-block count of explicit empty requests.
    (payload : SimulatePayload) (choices : SimulateChoices) (k : PlannedBlock → Nat) :
    -- Abbreviate the block time, base point, rewritten calls, and both plans.
    let dt := choices.blockTime
    let n := base.block.header.number
    let t := base.block.header.timestamp.toNat
    let ps := planBlocks dt n t payload.blockStateCalls
    let ys := explicitGapRequests dt n t k payload.blockStateCalls
    let qs := planBlocks dt n t ys
    -- The two `simulate` JSON replies agree.
    v.simulate payload p choices =
        v.simulate { payload with blockStateCalls := ys } p choices ↔
      -- Either the block limit masks both plans.
      choices.maxBlocks < PlannedBlock.count ps ∨
        -- Or the two order checks give the same result.
        checkOrder dt n t ps = checkOrder dt n t qs :=
by
  unfold ChainView.simulate
  exact projected_iff resolved active payload choices
    (explicitGapRequests choices.blockTime base.block.header.number
      base.block.header.timestamp.toNat k payload.blockStateCalls)
    (fun blocks : List SimulatedBlock => do
      let items ← blocks.mapM
        (·.json payload.returnFullTransactions payload.validation payload.traceTransfers)
      return Lean.Json.arr items.toArray)
    (agree_explicitGapRequests _ _ _ k payload.blockStateCalls)

end EthLib.Execution.Rpc
