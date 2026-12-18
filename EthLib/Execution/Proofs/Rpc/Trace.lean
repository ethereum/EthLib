module

public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Transactions.Depth
public import EthLib.Execution.Rpc.Trace
public import EthLib.Execution.Proofs.Blocks.Unfold
public import EthLib.Execution.Proofs.Transactions.Inclusion

/-!
# Proofs: the opcode trace

The opcode logger changes nothing in the run of a transaction, for every configuration.

A transaction or a block has a trace whenever it runs, at every fork.

An entry holds storage only at an SLOAD or SSTORE that runs, and a failed step changes no slot.

Each entry has a depth from 1 to 1025, since no frame is deeper than the limit.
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
        receipt.outcome? = some (.status since (!trace.failed)) := by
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
      receipt.outcome? = some (.status since (!trace.failed)) := by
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

/-- A run of transactions, each with its one call, is the run that the body makes. -/
private theorem foldlM_applyBodyTransaction {fork : Fork} {env : BlockEnvironment fork} :
    ∀ (l : List (Transaction × Nat)) (init out : BodyOutput fork),
      l.foldlM (fun before (tx, index) => applyTransaction env index before tx) init = .ok out →
      l.foldlM (fun before (tx, index) => applyBodyTransaction env index before tx) init =
        .ok out
  | [], _, _, h => h
  | (tx, index) :: rest, init, out, h => by
    rw [List.foldlM_cons] at h ⊢
    obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp h
    dsimp only at h1 ⊢
    -- A transaction that passes the checks of one call is no frame transaction.
    have hnf : tx.isFrame = false := by
      obtain ⟨txRun, -⟩ := applyTransaction_steps h1
      obtain ⟨run, -⟩ := checkInclusion_steps txRun.includedOk
      exact validateTransaction_not_frame run.intrinsicGasOk
    rw [applyBodyTransaction_of_not_frame _ _ _ _ hnf]
    exact bind_ok_iff.mpr ⟨mid, h1, foldlM_applyBodyTransaction rest mid out h2⟩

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
    exact foldlM_applyBodyTransaction _ _ _ hf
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

/-- A block whose transactions run after the start of its body has a trace.

The tracer of a transaction must succeed whenever the body runs that transaction.

From Hegotá, the block must hold no frame transaction, which has no trace yet. -/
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
    (regular : fork < .hegota ∨ ∀ tx ∈ block.transactions, tx.isFrame = false)
    -- The transactions of the block run from `body` to `output`.
    (h : applyTransactions env body block.transactions = .ok output) :
    -- The trace of the block succeeds.
    ∃ traces, traceBlockWith chain block trace = .ok traces := by
  have hfold := applyTransactions_fold_regular regular h
  obtain ⟨traces, ht⟩ := foldlM_trace_of_ok traces_ok _ _ _ [] hfold
  exact ⟨traces, bind_ok_iff.mpr ⟨_, start, bind_ok_iff.mpr ⟨_, ht, rfl⟩⟩⟩

/-- A block whose transactions run after the start of its body has a trace.

From Hegotá, the block must hold no frame transaction, which has no trace yet. -/
theorem traceBlock_ok (config : TraceConfig) {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {env : BlockEnvironment fork} {body : BodyState}
    {output : BodyOutput fork} (start : bodyStart chain block = .ok (env, body))
    (regular : fork < .hegota ∨ ∀ tx ∈ block.transactions, tx.isFrame = false)
    (h : applyTransactions env body block.transactions = .ok output) :
    ∃ traces, traceBlock config chain block = .ok traces :=
  traceBlockWith_ok (traceTransaction_ok config env) start regular h

/-- A block that passes its transition has a trace, with one entry per receipt of its body. -/
theorem stateTransition_traceBlock (config : TraceConfig) {chain : BlockChain} {fork : Fork}
    -- The block, whether the seal is checked, and the state after the block.
    {block : Block fork Transaction}
    (regular : fork < .hegota ∨ ∀ tx ∈ block.transactions, tx.isFrame = false)
    {checkSeal : Bool} {post : State.State}
    -- The transition of the block succeeds with `post`.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The trace of the block succeeds with `traces`.
    ∃ traces result, traceBlock config chain block = .ok traces ∧
      -- The body has one receipt per entry of the trace.
      runBody chain block = .ok result ∧ result.output.receipts.length = traces.length ∧
      -- From Byzantium, take the entry at a position `i` of the trace.
      ∀ (since : .byzantium ≤ fork) i (hi : i < traces.length),
        -- Its receipt says success exactly when the entry did not fail.
        result.output.receipts[i]?.bind (·.2.outcome?) =
          some (.status since (!traces[i].failed)) := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨hashes, hHashes, hBody, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨state, body, txs, hdao, hsys, htxs, hrec⟩ := applyBody_receipts hBody
  have hstart :
      bodyStart chain block = .ok (blockEnvironment chain.config hashes block.header
          (verifiers := chain.verifiers), body) := by
    simp only [bodyStart, hHashes, hdao, hsys, bind, Except.bind, Except.mapError, pure,
      Except.pure]
  obtain ⟨traces, ht⟩ := traceBlock_ok config hstart regular htxs
  obtain ⟨hlen, hat⟩ := traceBlock_eq_ok config ht
  refine ⟨traces, run.body, ht, run.bodyOk, ?_, ?_⟩
  · rw [hrec, applyTransactions_receipts_length htxs, hlen]
  intro since i hi
  have hlt : i < block.transactions.length := hlen ▸ hi
  -- Each transaction extends the receipts of the body before it.
  obtain ⟨-, steps⟩ := applyTransactions_steps_regular regular
    (fun a b : BodyOutput fork => a.receipts <+: b.receipts) (fun _ => List.prefix_refl _)
    (fun hab hbc => hab.trans hbc)
    (fun hstep => by
      obtain ⟨_, _, _, _, -, hr⟩ := applyTransaction_status since hstep
      exact ⟨_, hr.symm⟩) htxs
  obtain ⟨before, next, hb, -, hn, hpre⟩ := steps i hlt
  -- The trace of the block at `i` is the trace of that transaction after those before it.
  have htrace : traceTransaction config (blockEnvironment chain.config hashes block.header
      none chain.verifiers) i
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
  show (run.body.output.receipts[i]?).bind (·.2.outcome?) = _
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
  · simp only [c, ite_true]; constructor <;> first | trivial | rfl
  · simp only [c, ite_false]; constructor <;> first | trivial | rfl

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

end EthLib.Execution.Rpc
