module

public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Transactions.Depth
public import EthLib.Execution.Rpc.Trace
public import EthLib.Execution.Proofs.Blocks.Unfold

/-!
# Proofs: the opcode trace

The opcode logger changes nothing in the run of a transaction, for every configuration.

A transaction or a block has a trace whenever it runs, at every fork.

An entry holds storage only at an SLOAD or SSTORE that runs, and a failed step changes no slot.

Each entry has a depth from 1 to 1025, since no frame is deeper than the limit.

A step limit keeps the first entries of the trace with no limit.
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState)
open EthLib.Execution.Transactions

/-- A run with the opcode logger gives what the run with no observer gives.

It holds for every configuration and every bound on the entries. -/
theorem traceRun_output {fork : Fork} (config : TraceConfig) (env : BlockEnvironment fork)
    (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules) :
    Prod.fst <$> traceRun config env block included tx precompiles lifted =
      processTransaction env block included tx precompiles lifted :=
  processTransactionWith_modify (fun event => Tracer.observe config event)
    Tracer.authorize env block included tx precompiles lifted {}

/-- The end of a message leaves the opcode logger as it is. -/
theorem Tracer.observe_ended {fork : Fork} {Meter : Type} [GasMeter Meter] (config : TraceConfig)
    (child : Evm fork Meter) (tracer : Tracer) :
    Tracer.observe config (.ended child) tracer = tracer :=
  rfl

/-- A transaction that the body of a block runs has a trace, and its receipt comes last.

From Byzantium, the receipt says it succeeded exactly when the trace says it did not fail. -/
private theorem traceTransaction_receipt {fork : Fork} (config : TraceConfig)
    (env : BlockEnvironment fork) {index : Nat} {before after : BodyOutput fork}
    {tx : Transaction} (since : Fork.byzantium ≤ fork)
    (h : applyTransaction env index before tx = .ok after) :
    ∃ trace, traceTransaction config env index before tx = .ok trace ∧
      ∃ receipt, after.receipts = before.receipts ++ [(tx.type, receipt)] ∧
        receipt.outcome = .status since (!trace.failed) := by
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps h
  have hrun := traceRun_output config env before.block txRun.included tx some {}
  rw [txRun.outOk] at hrun
  obtain ⟨⟨out', tracer⟩, htr, hfst⟩ := map_ok_iff.mp hrun
  have hinc := txRun.includedOk
  dsimp only at hfst hinc
  refine ⟨.ofRun out' tracer, ?_, ?_⟩
  · simp only [traceTransaction, hinc, htr, bind, Except.bind, Except.mapError, pure,
      Except.pure]
  refine ⟨_, rfl, ?_⟩
  -- From Byzantium the outcome is the status of the run, which the trace gives.
  simp only [makeReceipt, TransactionTrace.ofRun, txRun.outcomeOk since, ← hfst]
  cases out'.error <;> rfl

/-- A transaction that the body of a block runs has a trace, at every fork. -/
theorem traceTransaction_ok {fork : Fork} (config : TraceConfig) (env : BlockEnvironment fork)
    {index : Nat} {before after : BodyOutput fork} {tx : Transaction}
    (h : applyTransaction env index before tx = .ok after) :
    ∃ trace, traceTransaction config env index before tx = .ok trace := by
  obtain ⟨txRun, -⟩ := applyTransaction_steps h
  have hrun := traceRun_output config env before.block txRun.included tx some {}
  rw [txRun.outOk] at hrun
  obtain ⟨⟨out', tracer⟩, htr, -⟩ := map_ok_iff.mp hrun
  have hinc := txRun.includedOk
  dsimp only at hinc
  exact ⟨.ofRun out' tracer, by
    simp only [traceTransaction, hinc, htr, bind, Except.bind, Except.mapError, pure,
      Except.pure]⟩

/-- From Byzantium, a receipt says its transaction succeeded exactly when its trace did not fail.

The receipt is the one that the body of the block adds for the transaction. -/
theorem traceTransaction_failed {fork : Fork} (config : TraceConfig)
    (env : BlockEnvironment fork) {index : Nat} {before after : BodyOutput fork}
    {tx : Transaction} {trace : TransactionTrace} (since : Fork.byzantium ≤ fork)
    (h : applyTransaction env index before tx = .ok after)
    (htrace : traceTransaction config env index before tx = .ok trace) :
    ∃ receipt, after.receipts = before.receipts ++ [(tx.type, receipt)] ∧
      receipt.outcome = .status since (!trace.failed) := by
  obtain ⟨trace', h', hr⟩ := traceTransaction_receipt config env since h
  rw [htrace] at h'
  cases h'
  exact hr

/-! ## The trace of a block -/

/-- The fold of the block trace runs the transactions as the body does, and adds their traces. -/
private theorem foldlM_trace {fork : Fork} {α : Type}
    -- The tracer of a transaction is `trace`.
    (trace : TransactionTracer fork α)
    -- The environment of the block is `env`.
    (env : BlockEnvironment fork) :
    -- The transactions with their indices, the outputs at the start and at the end, and traces.
    ∀ (pairs : List (Transaction × Nat)) (before after : BodyOutput fork)
      (traces traces' : List α),
      -- The fold of the block trace goes from `before` and `traces` to `after` and `traces'`.
      pairs.foldlM (fun (before, traces) (tx, index) => do
          -- Each step first traces the transaction on the output before it.
          let t ← trace env index before tx
          -- The step then applies the transaction to that output, as the body does.
          let after ← applyTransaction env index before tx
          return (after, traces ++ [t])) (before, traces) = .ok (after, traces') →
      -- The fold of the body goes from `before` to `after`.
      pairs.foldlM (fun before (tx, index) => applyTransaction env index before tx) before =
          .ok after ∧
        -- The traces `traces'` are `traces` with a list `added` after them.
        ∃ added, traces' = traces ++ added ∧
          -- That list has one trace per transaction.
          added.length = pairs.length ∧
          -- The parts below hold for each trace `t` at a position `i` of `added`.
          ∀ i t, added[i]? = some t →
            -- The pair at that position is a transaction `tx` with its index.
            ∃ tx index mid, pairs[i]? = some (tx, index) ∧
            -- The transactions before it run in the body from `before` to `mid`.
            (pairs.take i).foldlM (fun before (tx, index) => applyTransaction env index before tx)
              before = .ok mid ∧
            -- The trace `t` is the trace of `tx` after them.
            trace env index mid tx = .ok t := by
  intro pairs
  induction pairs with
  | nil =>
    intro before after traces traces' h
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, [], by simp, rfl, fun i t h => by simp at h⟩
  | cons p rest ih =>
    intro before after traces traces' h
    obtain ⟨tx, index⟩ := p
    rw [List.foldlM_cons, bind_ok_iff] at h
    obtain ⟨⟨mid, ts⟩, first, h⟩ := h
    obtain ⟨t, htrace, first⟩ := bind_ok_iff.mp first
    obtain ⟨next, hnext, first⟩ := bind_ok_iff.mp first
    cases first
    obtain ⟨hrest, added, rfl, hlen, hget⟩ := ih _ _ _ _ h
    refine ⟨?_, t :: added, by simp, by simp [hlen], ?_⟩
    · rw [List.foldlM_cons]
      exact bind_ok_iff.mpr ⟨mid, hnext, hrest⟩
    · intro i t' hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact ⟨tx, index, before, rfl, rfl, htrace⟩
      | succ i =>
        obtain ⟨tx', index', mid', hp, hf, ht⟩ := hget i t' (by simpa using hi)
        refine ⟨tx', index', mid', by simpa using hp, ?_, ht⟩
        rw [List.take_succ_cons, List.foldlM_cons]
        exact bind_ok_iff.mpr ⟨mid, hnext, hf⟩

/-- A fold of the body that runs has a fold of the block trace, from any traces. -/
private theorem foldlM_trace_of_ok {fork : Fork} {α : Type}
    -- The tracer of a transaction is `trace`, and the environment of the block is `env`.
    {trace : TransactionTracer fork α}
    {env : BlockEnvironment fork}
    -- The trace of a transaction succeeds whenever the body runs it.
    (traces_ok : ∀ {index before after tx}, applyTransaction env index before tx = .ok after →
      ∃ t, trace env index before tx = .ok t) :
    -- The transactions with their indices, the outputs at the start and at the end, and traces.
    ∀ (pairs : List (Transaction × Nat)) (before after : BodyOutput fork) (traces : List α),
      -- The fold of the body goes from `before` to `after`.
      pairs.foldlM (fun before (tx, index) => applyTransaction env index before tx) before =
          .ok after →
      -- The fold of the block trace goes from `before` and `traces` to `after` and some traces.
      ∃ traces', pairs.foldlM (fun (before, traces) (tx, index) => do
          let t ← trace env index before tx
          let after ← applyTransaction env index before tx
          return (after, traces ++ [t])) (before, traces) = .ok (after, traces') := by
  intro pairs
  induction pairs with
  | nil =>
    intro before after traces h
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨traces, rfl⟩
  | cons p rest ih =>
    intro before after traces h
    obtain ⟨tx, index⟩ := p
    rw [List.foldlM_cons, bind_ok_iff] at h
    obtain ⟨next, hnext, h⟩ := h
    obtain ⟨t, htrace⟩ := traces_ok hnext
    obtain ⟨traces', h'⟩ := ih next after (traces ++ [t]) h
    refine ⟨traces', ?_⟩
    rw [List.foldlM_cons]
    refine bind_ok_iff.mpr ⟨_, ?_, h'⟩
    simp only [htrace, hnext, bind, Except.bind, pure, Except.pure]

/-- A block trace that succeeds has one entry per transaction, for any tracer of a transaction.

Each entry is the trace of that transaction alone, after the transactions before it. -/
theorem traceBlockWith_eq_ok {chain : BlockChain} {fork : Fork} {α : Type}
    {block : Block fork Transaction}
    {trace : TransactionTracer fork α}
    {traces : List α} (h : traceBlockWith chain block trace = .ok traces) :
    traces.length = block.transactions.length ∧
      ∀ i (hi : i < traces.length),
        traceTransactionAtWith chain block i trace = .ok (some traces[i]) := by
  unfold traceBlockWith at h
  obtain ⟨⟨env, body⟩, hstart, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨last, found⟩, hfold, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨-, added, htraces, hlen, hget⟩ := foldlM_trace trace env _ _ _ _ _ hfold
  rw [List.nil_append] at htraces
  subst htraces
  rw [List.length_zipIdx] at hlen
  refine ⟨hlen, fun i hi => ?_⟩
  have hlt : i < block.transactions.length := hlen ▸ hi
  obtain ⟨tx, index, mid, hp, hf, ht⟩ := hget i _ (List.getElem?_eq_getElem hi)
  rw [List.getElem?_zipIdx, List.getElem?_eq_getElem hlt] at hp
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Nat.zero_add] at hp
  obtain ⟨rfl, rfl⟩ := hp
  have happly : applyTransactions env body (block.transactions.take i) = .ok mid := by
    rw [applyTransactions_unfold]
    rw [zipIdx_take]
    exact hf
  simp only [traceTransactionAtWith, List.getElem?_eq_getElem hlt, hstart, happly, ht, bind,
    Except.bind, Functor.map, Except.map]

/-- A block trace that succeeds has one entry per transaction.

Each entry is the trace of that transaction alone, after the transactions before it. -/
theorem traceBlock_eq_ok (config : TraceConfig) {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {traces : List TransactionTrace}
    (h : traceBlock config chain block = .ok traces) :
    traces.length = block.transactions.length ∧
      ∀ i (hi : i < traces.length),
        traceTransactionAt config chain block i = .ok (some traces[i]) :=
  traceBlockWith_eq_ok h

/-- A block whose transactions run after the start of its body has a trace. -/
theorem traceBlockWith_ok {chain : BlockChain} {fork : Fork} {α : Type}
    -- The block, the tracer, the environment, the body state and the output are given.
    {block : Block fork Transaction}
    {trace : TransactionTracer fork α}
    {env : BlockEnvironment fork} {body : BodyState} {output : BodyOutput fork}
    -- The tracer of a transaction succeeds whenever the body runs that transaction.
    (traces_ok : ∀ {index before after tx}, applyTransaction env index before tx = .ok after →
      ∃ t, trace env index before tx = .ok t)
    -- The start of the body gives the environment `env` and the body state `body`.
    (start : bodyStart chain block = .ok (env, body))
    -- The transactions of the block run from `body` to `output`.
    (h : applyTransactions env body block.transactions = .ok output) :
    -- The trace of the block succeeds.
    ∃ traces, traceBlockWith chain block trace = .ok traces := by
  have hfold : block.transactions.zipIdx.foldlM
      (fun before (tx, index) => applyTransaction env index before tx)
      ⟨body, .zero, 0, [], [], []⟩ = .ok output := h
  obtain ⟨traces, ht⟩ := foldlM_trace_of_ok traces_ok _ _ _ [] hfold
  exact ⟨traces, bind_ok_iff.mpr ⟨_, start, bind_ok_iff.mpr ⟨_, ht, rfl⟩⟩⟩

/-- A block whose transactions run after the start of its body has a trace. -/
theorem traceBlock_ok (config : TraceConfig) {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {env : BlockEnvironment fork} {body : BodyState}
    {output : BodyOutput fork} (start : bodyStart chain block = .ok (env, body))
    (h : applyTransactions env body block.transactions = .ok output) :
    ∃ traces, traceBlock config chain block = .ok traces :=
  traceBlockWith_ok (traceTransaction_ok config env) start h

/-- A map of each transaction trace commutes with the fold of the block trace. -/
private theorem foldlM_traceBlockWith_map {fork : Fork} {α β : Type} (f : α → β)
    (env : BlockEnvironment fork) (trace₁ : TransactionTracer fork α)
    (trace₂ : TransactionTracer fork β)
    -- The map turns each transaction trace of the first tracer into that of the second.
    (same : ∀ index before tx, f <$> trace₁ env index before tx = trace₂ env index before tx)
    (pairs : List (Transaction × Nat)) (before : BodyOutput fork) (traces : List α) :
    -- Mapping the traces after the fold is folding from the mapped traces with the second tracer.
    Prod.map id (List.map f) <$>
        pairs.foldlM (init := (before, traces)) (fun (before, traces) (tx, index) => do
          let t ← trace₁ env index before tx
          let after ← applyTransaction env index before tx
          return (after, traces ++ [t])) =
      pairs.foldlM (init := (before, traces.map f)) (fun (before, traces) (tx, index) => do
        let t ← trace₂ env index before tx
        let after ← applyTransaction env index before tx
        return (after, traces ++ [t])) := by
  induction pairs generalizing before traces with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨tx, index⟩ := head
    rw [List.foldlM_cons, List.foldlM_cons]
    dsimp only
    rw [← same index before tx]
    cases trace₁ env index before tx with
    | error => rfl
    | ok t =>
      cases applyTransaction env index before tx with
      | error => rfl
      | ok after =>
        have next := ih after (traces ++ [t])
        rw [List.map_append] at next
        exact next

/-- A map of each transaction trace from one tracer to another maps the block trace.

When one block trace fails, the other fails with the same error. -/
theorem traceBlockWith_map {chain : BlockChain} {fork : Fork} {α β : Type}
    (block : Block fork Transaction) (f : α → β)
    (trace₁ : TransactionTracer fork α) (trace₂ : TransactionTracer fork β)
    -- The map turns each transaction trace of the first tracer into that of the second.
    (same : ∀ env index before tx, f <$> trace₁ env index before tx = trace₂ env index before tx) :
    List.map f <$> traceBlockWith chain block trace₁ = traceBlockWith chain block trace₂ := by
  unfold traceBlockWith
  cases bodyStart chain block with
  | error => rfl
  | ok started =>
    obtain ⟨env, body⟩ := started
    have fold := foldlM_traceBlockWith_map f env trace₁ trace₂ (same env)
      block.transactions.zipIdx
      { body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := [],
        transactionResults := [] } []
    rw [List.map_nil] at fold
    rw [ok_bind, ok_bind]
    dsimp only
    rw [← fold]
    cases block.transactions.zipIdx.foldlM (m := Except BlockError) _ _ with
    | error => rfl
    | ok => rfl

/-- A map of each transaction trace from one tracer to another maps the trace at an index.

When one trace fails, the other fails with the same error. -/
theorem traceTransactionAtWith_map {chain : BlockChain} {fork : Fork} {α β : Type}
    (block : Block fork Transaction) (index : Nat) (f : α → β)
    (trace₁ : TransactionTracer fork α) (trace₂ : TransactionTracer fork β)
    -- The map turns each transaction trace of the first tracer into that of the second.
    (same : ∀ env index before tx, f <$> trace₁ env index before tx = trace₂ env index before tx) :
    Option.map f <$> traceTransactionAtWith chain block index trace₁ =
      traceTransactionAtWith chain block index trace₂ := by
  unfold traceTransactionAtWith
  cases block.transactions[index]? with
  | none => rfl
  | some tx =>
    dsimp only
    cases bodyStart chain block with
    | error => rfl
    | ok started =>
      obtain ⟨env, body⟩ := started
      rw [ok_bind, ok_bind]
      dsimp only
      cases applyTransactions env body (block.transactions.take index) with
      | error => rfl
      | ok before =>
        rw [ok_bind, ok_bind, ← same env index before tx]
        cases trace₁ env index before tx with
        | error => rfl
        | ok => rfl

/-- A block that passes its transition has a trace, with one entry per receipt of its body. -/
theorem stateTransition_traceBlock (config : TraceConfig) {chain : BlockChain} {fork : Fork}
    -- The block, whether the seal is checked, and the state after the block.
    {block : Block fork Transaction} {checkSeal : Bool} {post : State.State}
    -- The transition of the block succeeds with `post`.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The trace of the block succeeds with `traces`.
    ∃ traces result, traceBlock config chain block = .ok traces ∧
      -- The run of its body succeeds with `result`.
      runBody chain block = .ok result ∧
      -- The body has one receipt per entry of the trace.
      result.output.receipts.length = traces.length ∧
      -- From Byzantium, take the entry at a position `i` of the trace.
      ∀ (since : .byzantium ≤ fork) i (hi : i < traces.length),
        -- Its receipt says success exactly when the entry did not fail.
        result.output.receipts[i]?.map (·.2.outcome) =
          some (.status since (!traces[i].failed)) := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨hashes, hHashes, hBody, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨state, body, txs, hdao, hsys, htxs, hrec⟩ := applyBody_receipts hBody
  have hstart :
      bodyStart chain block = .ok (blockEnvironment chain.config hashes block.header, body) := by
    simp only [bodyStart, hHashes, hdao, hsys, bind, Except.bind, Except.mapError, pure,
      Except.pure]
  obtain ⟨traces, ht⟩ := traceBlock_ok config hstart htxs
  obtain ⟨hlen, hat⟩ := traceBlock_eq_ok config ht
  refine ⟨traces, run.body, ht, run.bodyOk, ?_, ?_⟩
  · rw [hrec, applyTransactions_receipts_length htxs, hlen]
  intro since i hi
  have hlt : i < block.transactions.length := hlen ▸ hi
  -- Each transaction extends the receipts of the body before it.
  obtain ⟨-, steps⟩ := applyTransactions_steps
    (fun a b : BodyOutput fork => a.receipts <+: b.receipts) (fun _ => List.prefix_refl _)
    (fun hab hbc => hab.trans hbc)
    (fun hstep => by
      obtain ⟨_, _, -, hr, -⟩ := applyTransaction_status since hstep
      exact ⟨_, hr.symm⟩) htxs
  obtain ⟨before, next, hb, hn, hpre⟩ := steps i hlt
  -- The trace of the block at `i` is the trace of that transaction after those before it.
  have htrace : traceTransaction config (blockEnvironment chain.config hashes block.header) i
      before block.transactions[i] = .ok traces[i] := by
    have hi' := hat i hi
    simp only [traceTransactionAt, traceTransactionAtWith, List.getElem?_eq_getElem hlt, hstart,
      hb, bind, Except.bind, Functor.map, Except.map] at hi'
    split at hi' <;> simp_all
  obtain ⟨receipt, hnr, hout⟩ := traceTransaction_failed config _ since hn htrace
  have hbl : before.receipts.length = i := by
    rw [applyTransactions_receipts_length hb, List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
  have hget : next.receipts[i]? = some (block.transactions[i].type, receipt) := by
    rw [hnr, List.getElem?_append_right (Nat.le_of_eq hbl), hbl, Nat.sub_self]
    rfl
  obtain ⟨rest, hrest⟩ := hpre
  show (run.body.output.receipts[i]?).map (·.2.outcome) = _
  rw [hrec, ← hrest, List.getElem?_append_left (by rw [hnr]; simp [hbl]), hget]
  simp [hout]

/-- The counter after an event of a run: one more at a step of a frame with code. -/
def countSteps {fork : Fork} {Meter : Type} [GasMeter Meter] : RunEvent fork Meter → Nat → Nat
  | .step evm _, n => if evm.code.size = 0 then n else n + 1
  | .ended _, n => n

/-- With no bound, the trace has one entry for each step of a frame with code.

That count of steps comes from the same run, observed by a counter. -/
theorem traceRun_count {fork : Fork} (config : TraceConfig) (unbounded : config.limit = 0)
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules) :
    (fun p => (p.1, p.2.logs.size)) <$> traceRun config env block included tx precompiles lifted =
      (processTransactionWith (M := StateT Nat (Except EvmError))
        (fun event => modify (countSteps event)) env block included tx precompiles
        lifted).run 0 := by
  refine processTransactionWith_map (fun tracer : Tracer => tracer.logs.size)
    (fun event => Tracer.observe config event) (fun event => countSteps event)
    (fun event tracer => ?_) Tracer.authorize (fun _ n => n) (fun _ _ => rfl) env block
    included tx precompiles lifted {}
  rcases event with ⟨evm, result⟩ | child
  · by_cases empty : evm.code.size = 0 <;>
      simp [Tracer.observe, Tracer.record, countSteps, unbounded, empty]
  · rfl

/-- Below the limit, a step changes the logger as it would with no limit. -/
private theorem record_limit_of_lt {fork : Fork} {Meter : Type} [GasMeter Meter]
    (config : TraceConfig) (limit : Nat) (evm : Evm fork Meter)
    (result : Except EvmError (StepResult fork Meter)) (tracer : Tracer)
    (below : tracer.logs.size < limit) :
    Tracer.record { config with limit } evm result tracer =
      Tracer.record { config with limit := 0 } evm result tracer := by
  unfold Tracer.record
  have h : ¬ (limit ≠ 0 ∧ limit ≤ tracer.logs.size) := fun h => by omega
  simp only [h, ne_eq, not_true_eq_false, false_and, or_false]

/-- The invariant of the pair of loggers: the limited one keeps the first entries. -/
private def LimitPair (limit : Nat) (p : Tracer × Tracer) : Prop :=
  p.1.logs.size ≤ limit ∧ p.1.logs.toList = p.2.logs.toList.take limit ∧
    (p.1.logs.size < limit → p.1 = p.2)

/-- A step keeps the invariant of the pair of loggers. -/
private theorem limitPair_record {fork : Fork} {Meter : Type} [GasMeter Meter]
    (config : TraceConfig) {limit : Nat} (positive : 0 < limit) (evm : Evm fork Meter)
    (result : Except EvmError (StepResult fork Meter)) (p : Tracer × Tracer)
    (h : LimitPair limit p) :
    LimitPair limit (Tracer.record { config with limit } evm result p.1,
      Tracer.record { config with limit := 0 } evm result p.2) := by
  obtain ⟨hle, htake, heq⟩ := h
  obtain ⟨a, b⟩ := p
  dsimp only at *
  by_cases empty : evm.code.size = 0
  · have e1 : Tracer.record { config with limit } evm result a = a := by
      unfold Tracer.record; simp [empty]
    have e2 : Tracer.record { config with limit := 0 } evm result b = b := by
      unfold Tracer.record; simp [empty]
    rw [e1, e2]
    exact ⟨hle, htake, heq⟩
  by_cases below : a.logs.size < limit
  · obtain rfl := heq below
    rw [record_limit_of_lt config limit evm result a below]
    have hs : (Tracer.record { config with limit := 0 } evm result a).logs.size ≤ limit := by
      unfold Tracer.record
      simp only [empty, false_or, ne_eq, not_true_eq_false, false_and, ite_false, Array.size_push]
      omega
    refine ⟨hs, ?_, fun _ => rfl⟩
    exact (List.take_of_length_le (by simpa using hs)).symm
  · have hfull : a.logs.size = limit := by omega
    have e1 : Tracer.record { config with limit } evm result a = a := by
      unfold Tracer.record; simp [hfull, Nat.pos_iff_ne_zero.mp positive]
    have e2 : (Tracer.record { config with limit := 0 } evm result b).logs.toList.take limit =
        b.logs.toList.take limit := by
      unfold Tracer.record
      simp only [empty, false_or, ne_eq, not_true_eq_false, false_and, ite_false]
      rw [Array.toList_push, List.take_append_of_le_length]
      have hlen : (b.logs.toList.take limit).length = limit := by
        rw [← htake]; simpa using hfull
      simp only [List.length_take, Array.length_toList] at hlen ⊢
      omega
    rw [e1]
    exact ⟨hle, by rw [e2]; exact htake, fun h => absurd h below⟩

/-- A positive step limit keeps the first entries of the trace with no limit, and the run goes on.

The [opcode tracer schema][src] says: "The limit counts StructLog entries."

At the limit, "execution continues but no further StructLog entries are recorded."

[src]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/opcode-tracer.yaml#L93-L100 -/
theorem traceRun_limit {fork : Fork} (config : TraceConfig) {limit : Nat}
    -- The limit records at least one entry; a limit of 0 sets no bound.
    (positive : 0 < limit)
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules) :
    -- With the limit, the run gives the output and the first `limit` entries of the unbounded run.
    --
    -- It fails with the same error when that run fails.
    (fun p => (p.1, p.2.logs)) <$>
        traceRun { config with limit } env block included tx precompiles lifted =
      (fun p => (p.1, p.2.logs.take limit)) <$>
        traceRun { config with limit := 0 } env block included tx precompiles lifted := by
  -- Run the two loggers together from empty loggers, and project onto each.
  have h1 := processTransactionWith_map (σ := Tracer × Tracer) Prod.fst
    (fun event p => (Tracer.observe { config with limit } event p.1,
      Tracer.observe { config with limit := 0 } event p.2))
    (fun event => Tracer.observe { config with limit } event) (fun _ _ => rfl)
    (fun refund p => (Tracer.authorize refund p.1, Tracer.authorize refund p.2))
    Tracer.authorize (fun _ _ => rfl) env block included tx precompiles lifted ({}, {})
  have h2 := processTransactionWith_map (σ := Tracer × Tracer) Prod.snd
    (fun event p => (Tracer.observe { config with limit } event p.1,
      Tracer.observe { config with limit := 0 } event p.2))
    (fun event => Tracer.observe { config with limit := 0 } event) (fun _ _ => rfl)
    (fun refund p => (Tracer.authorize refund p.1, Tracer.authorize refund p.2))
    Tracer.authorize (fun _ _ => rfl) env block included tx precompiles lifted ({}, {})
  unfold traceRun
  dsimp only [StateT.run] at h1 h2 ⊢
  rw [← h1, ← h2]
  generalize hP : processTransactionWith (M := StateT (Tracer × Tracer) (Except EvmError))
    (fun event => modify fun p => (Tracer.observe { config with limit } event p.1,
      Tracer.observe { config with limit := 0 } event p.2)) env block included tx precompiles
    lifted (fun refund => modify fun p => (Tracer.authorize refund p.1,
      Tracer.authorize refund p.2)) ({}, {}) = P
  cases P with
  | error e => rfl
  | ok r =>
    obtain ⟨out, a, b⟩ := r
    have inv := processTransactionWith_inv_of_depth_le (LimitPair limit)
      (fun event p => (Tracer.observe { config with limit } event p.1,
        Tracer.observe { config with limit := 0 } event p.2))
      (fun evm result s _ h => limitPair_record config positive evm result s h)
      (fun _ s h => h) env block included tx precompiles lifted
      (fun refund p => (Tracer.authorize refund p.1, Tracer.authorize refund p.2))
      (fun _ s h => ⟨h.1, h.2.1, fun lt => by rw [h.2.2 lt]⟩)
      (s := ({}, {})) ⟨by simp, by simp, fun _ => rfl⟩ hP
    obtain ⟨-, htake, -⟩ := inv
    have : a.logs = (b.logs.take limit) := by
      apply Array.ext'
      simpa using htake
    simp [Functor.map, Except.map, this]

/-- A step that touches a slot is an SLOAD or SSTORE that runs without an error. -/
theorem touchedSlot_isSome {fork : Fork} {Meter : Type} [GasMeter Meter] {op : Option Op}
    {evm : Evm fork Meter} {result : Except EvmError (StepResult fork Meter)}
    (h : (touchedSlot op evm result).isSome) :
    (op = some .sload ∨ op = some .sstore) ∧ stepError result = none := by
  unfold touchedSlot at h
  split at h
  · rename_i after
    split at h
    · rename_i hrun
      obtain ⟨hop, hnone⟩ := hrun
      refine ⟨hop, ?_⟩
      simp [stepError, Option.isNone_iff_eq_none.mp hnone]
    · simp at h
  · simp at h

/-- An entry of the logger holds storage only at an SLOAD or SSTORE step that runs.

A step that fails runs no opcode, so its entry has no storage. -/
theorem record_storage {fork : Fork} {Meter : Type} [GasMeter Meter] (config : TraceConfig)
    (evm : Evm fork Meter) (result : Except EvmError (StepResult fork Meter)) (tracer : Tracer) :
    (tracer.record config evm result).logs = tracer.logs ∨
      ∃ entry, (tracer.record config evm result).logs = tracer.logs.push entry ∧
        (entry.storage.isSome →
          (stepOp evm = some .sload ∨ stepOp evm = some .sstore) ∧ stepError result = none) := by
  unfold Tracer.record
  split
  · exact .inl rfl
  · refine .inr ⟨_, rfl, fun hs => touchedSlot_isSome (evm := evm) ?_⟩
    cases h : touchedSlot (stepOp evm) evm result <;> simp_all

/-- A step that fails leaves the slots that the logger has seen for each account as they were.

Only the order of the accounts may change. -/
theorem record_slots_of_stepError {fork : Fork} {Meter : Type} [GasMeter Meter]
    (config : TraceConfig) (evm : Evm fork Meter) (result : Except EvmError (StepResult fork Meter))
    (tracer : Tracer) (h : (stepError result).isSome) (a : Address) :
    ((tracer.record config evm result).slots.lookup a).getD [] =
      (tracer.slots.lookup a).getD [] := by
  -- A step that fails touches no slot.
  have ht : touchedSlot (stepOp evm) evm result = none := by
    cases hts : touchedSlot (stepOp evm) evm result with
    | none => rfl
    | some _ =>
      have := (touchedSlot_isSome (evm := evm) (op := stepOp evm) (by rw [hts]; rfl)).2
      rw [this] at h
      cases h
  unfold Tracer.record
  split
  · rfl
  · simp only [ht]
    split
    · rename_i hop
      -- This branch updates the slots, so the configuration enables the storage.
      have hd : config.disableStorage = false := hop.1
      by_cases ha : a = evm.message.currentTarget
      · subst ha
        simp [List.lookup, hd]
      · have hne : (a == evm.message.currentTarget) = false := by simpa using ha
        simp [List.lookup, hne, List.lookup_filter_bne_of_ne _ ha]
    · rfl

/-- With the storage disabled, a step leaves the slots that the logger has seen as they were. -/
theorem record_slots_of_disableStorage {fork : Fork} {Meter : Type} [GasMeter Meter]
    (config : TraceConfig) (evm : Evm fork Meter) (result : Except EvmError (StepResult fork Meter))
    (tracer : Tracer) (h : config.disableStorage = true) :
    (tracer.record config evm result).slots = tracer.slots := by
  unfold Tracer.record
  split <;> simp [h]

/-- With the storage disabled, the entries and the refunds of a step do not read the seen slots. -/
theorem record_logs_of_disableStorage {fork : Fork} {Meter : Type} [GasMeter Meter]
    (config : TraceConfig) (evm : Evm fork Meter) (result : Except EvmError (StepResult fork Meter))
    (tracer : Tracer) (h : config.disableStorage = true)
    (slots : List (Address × List (Bytes32 × U256))) :
    ({ tracer with slots }.record config evm result).logs = (tracer.record config evm result).logs ∧
      ({ tracer with slots }.record config evm result).refunds =
        (tracer.record config evm result).refunds := by
  unfold Tracer.record
  simp only [h, ite_true, true_or]
  -- The two tracers have the same entries, so the step adds an entry to both or to neither.
  by_cases c : evm.code.size = 0 ∨ (config.limit ≠ 0 ∧ config.limit ≤ tracer.logs.size)
  · simp only [c, ite_true]; constructor <;> trivial
  · simp only [c, ite_false]; constructor <;> trivial

/-- A step keeps the refund of the authorizations that the logger holds. -/
theorem record_authorizationRefund {fork : Fork} {Meter : Type} [GasMeter Meter]
    (config : TraceConfig)
    (evm : Evm fork Meter) (result : Except EvmError (StepResult fork Meter)) (tracer : Tracer) :
    (Tracer.record config evm result tracer).authorizationRefund = tracer.authorizationRefund := by
  unfold Tracer.record
  split <;> rfl

/-- A step of a frame within the depth limit adds only an entry of depth from 1 to 1025. -/
private theorem depth_mem_record {fork : Fork} {Meter : Type} [GasMeter Meter]
    (config : TraceConfig) (evm : Evm fork Meter) (result : Except EvmError (StepResult fork Meter))
    (tracer : Tracer) (within : evm.message.depth ≤ STACK_DEPTH_LIMIT)
    (kept : ∀ log ∈ tracer.logs, 1 ≤ log.depth ∧ log.depth ≤ STACK_DEPTH_LIMIT + 1) :
    ∀ log ∈ (Tracer.record config evm result tracer).logs,
      1 ≤ log.depth ∧ log.depth ≤ STACK_DEPTH_LIMIT + 1 := by
  unfold Tracer.record
  split
  · exact kept
  · intro log mem
    rcases Array.mem_push.mp mem with mem | rfl
    · exact kept log mem
    · exact ⟨Nat.le_add_left _ _, Nat.add_le_add_right within 1⟩

/-- Each entry of the opcode trace of a transaction has a depth from 1 to 1025.

The depth of an entry is that of its frame plus one. -/
theorem depth_mem_traceRun {fork : Fork} {config : TraceConfig} {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction}
    {precompiles : Address → Option Address} {lifted : LiftedRules}
    {output : TransactionOutput} {tracer : Tracer}
    (run : traceRun config env block included tx precompiles lifted = .ok (output, tracer)) :
    ∀ log ∈ tracer.logs, 1 ≤ log.depth ∧ log.depth ≤ STACK_DEPTH_LIMIT + 1 :=
  processTransactionWith_inv_of_depth_le
    (fun tracer : Tracer => ∀ log ∈ tracer.logs, 1 ≤ log.depth ∧ log.depth ≤ STACK_DEPTH_LIMIT + 1)
    (fun event tracer => Tracer.observe config event tracer)
    (fun evm result tracer within kept => depth_mem_record config evm result tracer within kept)
    (fun _ _ kept => kept) env block included tx precompiles lifted Tracer.authorize
    (fun _ _ kept => kept)
    (fun _ mem => by simp at mem) run

/-! ## The choice of fields -/

/-- The configuration that records every field it can leave out, with the same step limit. -/
def TraceConfig.withAllFields (config : TraceConfig) : TraceConfig :=
  { config with
    disableStack := false
    enableMemory := true
    enableReturnData := true
    disableStorage := false }

/-- An entry with only the optional fields that the configuration records.

The [opcode tracer schema][src] gives one option for each of the four fields, to keep or omit it.

[src]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/opcode-tracer.yaml#L61-L92 -/
def StructLog.keepFields (config : TraceConfig) (log : StructLog) : StructLog :=
  { log with
    stack := if config.disableStack then none else log.stack
    storage := if config.disableStorage then none else log.storage
    memory := if config.enableMemory then log.memory else none
    returnData := if config.enableReturnData then log.returnData else none }

/-- A transaction trace whose entries keep only the optional fields that the configuration records.
-/
def TransactionTrace.keepFields (config : TraceConfig) (trace : TransactionTrace) :
    TransactionTrace :=
  { trace with structLogs := trace.structLogs.map (StructLog.keepFields config) }

/-- The logger with the chosen fields in each entry, and no seen slot without the storage. -/
private def Tracer.keepFields (config : TraceConfig) (tracer : Tracer) : Tracer :=
  { tracer with
    logs := tracer.logs.map (StructLog.keepFields config)
    slots := if config.disableStorage then [] else tracer.slots }

/-- A step with every field, then the choice of fields, gives the step under the configuration. -/
private theorem Tracer.keepFields_record (config : TraceConfig) {fork : Fork} {Meter : Type}
    [GasMeter Meter] (evm : Evm fork Meter) (result : Except EvmError (StepResult fork Meter))
    (tracer : Tracer) :
    Tracer.keepFields config (Tracer.record config.withAllFields evm result tracer) =
      Tracer.record config evm result (Tracer.keepFields config tracer) := by
  by_cases stop : evm.code.size = 0 ∨ (config.limit ≠ 0 ∧ config.limit ≤ tracer.logs.size)
  · simp -iota only [Tracer.record, TraceConfig.withAllFields, Tracer.keepFields,
      Array.size_map, stop, ↓reduceIte]
  · cases h : config.disableStorage <;>
      simp -iota only [Tracer.record, TraceConfig.withAllFields, Tracer.keepFields,
        Array.size_map, stop, ↓reduceIte, Array.map_push, StructLog.keepFields, h,
        Bool.true_eq_false, Bool.false_eq_true, false_or, true_or, false_and, true_and]

/-- A run with every field, then the choice of fields, gives the run under the configuration. -/
private theorem traceRun_keepFields (config : TraceConfig) {fork : Fork}
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules) :
    Prod.map id (Tracer.keepFields config) <$>
        traceRun config.withAllFields env block included tx precompiles lifted =
      traceRun config env block included tx precompiles lifted := by
  have h := processTransactionWith_map (Tracer.keepFields config)
    (fun event => Tracer.observe config.withAllFields event)
    (fun event => Tracer.observe config event)
    (fun event tracer => by
      cases event with
      | ended _ => rfl
      | step evm result => exact Tracer.keepFields_record config evm result tracer)
    Tracer.authorize Tracer.authorize (fun _ _ => rfl) env block included tx precompiles lifted {}
  rw [show Tracer.keepFields config {} = {} by simp [Tracer.keepFields]] at h
  exact h

/-- The trace of a transaction with every field gives its trace under any choice of fields

Both traces have the same step limit. -/
theorem traceTransaction_keepFields (config : TraceConfig) {fork : Fork}
    (env : BlockEnvironment fork) (index : Nat) (before : BodyOutput fork) (tx : Transaction) :
    -- Keeping the chosen fields of the trace with every field, at the same step limit,
    TransactionTrace.keepFields config <$>
        traceTransaction config.withAllFields env index before tx =
      -- gives the trace under the configuration, with the same error when it fails.
      traceTransaction config env index before tx := by
  unfold traceTransaction
  cases (checkInclusion env.chainId env before.gas (.ofBlock before.block) tx).mapError
      (BlockError.invalidTransaction index) with
  | error => rfl
  | ok included =>
    dsimp only [bind, Except.bind]
    rw [← traceRun_keepFields config env before.block included tx some {}]
    cases traceRun config.withAllFields env before.block included tx with
    | error => rfl
    | ok => rfl

/-- The trace of a block with every field gives its trace under any choice of fields

Both traces have the same step limit. -/
theorem traceBlock_keepFields (config : TraceConfig) (chain : BlockChain) {fork : Fork}
    (block : Block fork Transaction) :
    -- Keeping the chosen fields of each transaction trace, at the same step limit,
    List.map (TransactionTrace.keepFields config) <$>
        traceBlock config.withAllFields chain block =
      -- gives the block trace under the configuration, with the same error when it fails.
      traceBlock config chain block :=
  traceBlockWith_map block _ _ _ (traceTransaction_keepFields config)

/-- The trace at an index with every field gives its trace under any choice of fields

Both traces have the same step limit. -/
theorem traceTransactionAt_keepFields (config : TraceConfig) (chain : BlockChain) {fork : Fork}
    (block : Block fork Transaction) (index : Nat) :
    -- Keeping the chosen fields of the trace with every field, at the same step limit,
    Option.map (TransactionTrace.keepFields config) <$>
        traceTransactionAt config.withAllFields chain block index =
      -- gives the trace under the configuration, with the same error when it fails.
      traceTransactionAt config chain block index :=
  traceTransactionAtWith_map block index _ _ _ (traceTransaction_keepFields config)

end EthLib.Execution.Rpc
