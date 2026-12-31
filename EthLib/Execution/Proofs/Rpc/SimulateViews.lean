module

public import Batteries.Data.List.Basic
public import EthLib.Execution.Rpc.Simulate.Blocks
import EthLib.Base.Proofs.Except
import EthLib.Base.Proofs.MapM
import EthLib.Execution.Proofs.Rpc.Simulate
import EthLib.Execution.Proofs.Rpc.SimulateBlocks
import EthLib.Execution.Proofs.Rpc.Transaction
import EthLib.Execution.Proofs.Rpc.TransactionInfo
import EthLib.Execution.Proofs.Rpc.Block

/-!
# Switching transaction views in `eth_simulateV1`

A client can get the compact reply from the full one by reading one hash per transaction.

Every other field, including all the calls, keeps its value.

On success the two replies agree exactly when the request contains no calls.
-/

@[expose] public section

open Lean (Json)
open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Rpc
open EthLib.Execution.Transactions
open EthLib.Serialization.JsonRpc

namespace EthLib.Execution.Rpc

/-! ## Which transactions reach the answer? -/

private def Aligned (b : SimulatedBlock) : Prop :=
  b.record.block.transactions.length = b.senders.length

private def EmptyBlocks (blocks : List SimulatedBlock) : Prop :=
  ∀ b ∈ blocks, b.record.block.transactions = []

private theorem empty_append {xs : List SimulatedBlock} {b : SimulatedBlock} :
    EmptyBlocks (xs ++ [b]) ↔ EmptyBlocks xs ∧ b.record.block.transactions = [] := by
  simp only [EmptyBlocks, List.forall_mem_append, List.forall_mem_singleton]

private theorem empty_fold {α β γ : Type} {g : α → β → Except RpcError α}
    (out : α → List γ) (add : ∀ a x a', g a x = .ok a' → ∃ y, out a' = out a ++ [y])
    {xs : List β} {s t : α} (h : xs.foldlM g s = .ok t) :
    out t = [] ↔ out s = [] ∧ xs = [] := by
  induction xs generalizing s with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    simp [h]
  | cons x xs ih =>
    rw [List.foldlM_cons, bind_ok_iff] at h
    obtain ⟨u, step, rest⟩ := h
    obtain ⟨y, eq⟩ := add s x u step
    simp [ih rest, eq]

private def Ready (s : SimulateStep) : Prop :=
  ∀ b ∈ s.blocks, Aligned b

-- A gap filler and an explicit block both reduce to this step.
private theorem one_block (config : ChainConfig) (base : RecentBlock) (validation : Bool)
    (dt : Nat) (s : SimulateStep) (fork : Fork) (n time : Nat) (request : BlockStateCall)
    (hs : Ready s) (t : SimulateStep)
    (h : s.simulateNextBlock config base validation dt
      ({ gap := 0, number := n, time := time, request := request }, fork) = .ok t) :
    Ready t ∧ (EmptyBlocks t.blocks ↔ EmptyBlocks s.blocks ∧ request.calls = []) := by
  simp only [SimulateStep.simulateNextBlock, List.range_zero, List.map_nil, List.foldlM_nil,
    pure, Except.pure, ok_bind] at h
  obtain ⟨⟨_, _, b⟩, built, eq⟩ := bind_ok_iff.mp h
  cases Except.ok.inj eq
  simp only [simulateBlock] at built
  cases parent : s.chain.recent.getLast? with
  | none => rw [parent] at built; contradiction
  | some parentBlock =>
    rw [parent] at built
    dsimp only at built
    simp only [bind_ok_iff, mapError_ok_iff] at built
    obtain ⟨_, -, _, -, _, -, _, -, _, -, ⟨txs, rest⟩, made, _, -, _, -, eq⟩ := built
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at eq
    obtain ⟨-, -, rfl⟩ := eq
    have empty : txs = [] ↔ request.calls = [] := by
      unfold fillCalls at made
      obtain ⟨⟨before, txs, cost⟩, folded, h⟩ := bind_ok_iff.mp made
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have same := empty_fold (fun s : BodyOutput fork × List (Transaction × Address) × Nat =>
        s.2.1) (by
          intro a x b step
          cases validation
          · obtain ⟨_, -, step⟩ := bind_ok_iff.mp step
            obtain ⟨_, -, step⟩ := bind_ok_iff.mp step
            obtain ⟨_, -, step⟩ := bind_ok_iff.mp step
            cases Except.ok.inj step
            exact ⟨_, rfl⟩
          · obtain ⟨_, -, step⟩ := bind_ok_iff.mp step
            obtain ⟨_, -, step⟩ := bind_ok_iff.mp step
            obtain ⟨_, -, step⟩ := bind_ok_iff.mp step
            obtain ⟨_, -, step⟩ := bind_ok_iff.mp step
            cases Except.ok.inj step
            exact ⟨_, rfl⟩) folded
      simpa using same
    exact ⟨by simpa only [Ready, List.forall_mem_append, List.forall_mem_singleton,
      Aligned, List.length_map, and_true] using hs, by simp only [empty_append,
      List.map_eq_nil_iff, empty]⟩

private theorem next_blocks {config : ChainConfig} {base : RecentBlock} {validation : Bool}
    {dt : Nat} {s t : SimulateStep} {planned : PlannedBlock × Fork}
    (hs : Ready s)
    (h : s.simulateNextBlock config base validation dt planned = .ok t) :
    Ready t ∧
      (EmptyBlocks t.blocks ↔ EmptyBlocks s.blocks ∧ planned.1.request.calls = []) := by
  unfold SimulateStep.simulateNextBlock at h
  obtain ⟨mid, gaps, h⟩ := bind_ok_iff.mp h
  have keep := foldlM_ok_invariant
    (fun u => Ready u ∧ (EmptyBlocks u.blocks ↔ EmptyBlocks s.blocks)) (by
      rintro u ⟨n, time⟩ v inv step
      dsimp only at step
      cases active : config.activeFork n time with
      | none => rw [active] at step; contradiction
      | some fork =>
        rw [active] at step
        obtain ⟨⟨_, _, b⟩, made, eq⟩ := bind_ok_iff.mp step
        cases Except.ok.inj eq
        have hb := one_block config base validation dt u fork n time {} inv.1
        simp only [SimulateStep.simulateNextBlock, List.range_zero, List.map_nil, List.foldlM_nil,
          pure, Except.pure, ok_bind, made] at hb
        obtain ⟨ready, empty⟩ := hb _ rfl
        exact ⟨ready, empty.trans (by simpa using inv.2)⟩) ⟨hs, Iff.rfl⟩ gaps
  have hb := one_block config base validation dt mid planned.2 planned.1.number
    planned.1.time planned.1.request keep.1 t (by
      simpa only [SimulateStep.simulateNextBlock, List.range_zero, List.map_nil, List.foldlM_nil,
        pure, Except.pure, ok_bind] using h)
  exact ⟨hb.1, hb.2.trans (and_congr keep.2 Iff.rfl)⟩

private theorem plan_requests {v : ChainView} {payload : SimulatePayload} {p : BlockParam}
    {choices : SimulateChoices} {plan : SimulatePlan}
    (h : v.planSimulate payload p choices = .ok plan) :
    plan.blocks.map (fun b => b.1.request) = payload.blockStateCalls := by
  unfold ChainView.planSimulate at h
  obtain ⟨base, -, h⟩ := bind_ok_iff.mp h
  cases base with
  | none => contradiction
  | some base =>
    obtain ⟨-, h⟩ := bind_unit_ok_iff.mp h
    obtain ⟨-, h⟩ := bind_unit_ok_iff.mp h
    obtain ⟨blocks, tagged, h⟩ := bind_ok_iff.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst plan
    refine (map_of_mapM_ok (fun x y ok => ?_) tagged).trans (planBlocks_request _ _ _ _)
    cases active : v.config.activeFork x.number x.time with
    | none => rw [active] at ok; contradiction
    | some fork =>
      rw [active] at ok
      obtain ⟨-, ok⟩ := bind_unit_ok_iff.mp ok
      simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst y
      rfl

private theorem blocks_fold {config : ChainConfig} {base : RecentBlock}
    {validation : Bool} {dt : Nat} {s t : SimulateStep} {plan : List (PlannedBlock × Fork)}
    (hs : Ready s)
    (h : plan.foldlM (SimulateStep.simulateNextBlock config base validation dt) s = .ok t) :
    Ready t ∧ (EmptyBlocks t.blocks ↔ EmptyBlocks s.blocks ∧
      ∀ x ∈ plan, x.1.request.calls = []) := by
  induction plan generalizing s with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst t
    simp [hs]
  | cons x plan ih =>
    rw [List.foldlM_cons, bind_ok_iff] at h
    obtain ⟨u, step, rest⟩ := h
    obtain ⟨hu, eq⟩ := next_blocks hs step
    obtain ⟨ht, endEq⟩ := ih hu rest
    exact ⟨ht, by simp [endEq, eq, and_assoc]⟩

private theorem simulated_blocks {v : ChainView} {payload : SimulatePayload} {p : BlockParam}
    {choices : SimulateChoices} {bs : List SimulatedBlock}
    (h : v.simulateBlocks payload p choices = .ok bs) :
    (∀ b ∈ bs, Aligned b) ∧
      (EmptyBlocks bs ↔ ∀ r ∈ payload.blockStateCalls, r.calls = []) := by
  unfold ChainView.simulateBlocks at h
  obtain ⟨plan, made, h⟩ := bind_ok_iff.mp h
  cases ix : v.canonical.findFinIdx? (·.hash == plan.base.hash) with
  | none => rw [ix] at h; contradiction
  | some i =>
    rw [ix] at h
    obtain ⟨s, folded, h⟩ := bind_ok_iff.mp h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst bs
    obtain ⟨hs, eq⟩ := blocks_fold (by simp [Ready]) folded
    refine ⟨hs, eq.trans ?_⟩
    rw [← plan_requests made, List.forall_mem_map]
    simp [EmptyBlocks]

/-! ## Reading the same hashes from the two transaction arrays -/

private theorem read_field (xs : List (String × Json)) (k : String) :
    (Json.mkObj xs).getObjVal? k =
      ((xs.reverse.lookup k).map Except.ok).getD (.error s!"property not found: {k}") := by
  have fn : (fun p : String × Json => if compare p.1 k = Ordering.eq then some p.2 else none) =
      (fun p => if k == p.1 then some p.2 else none) := by
    funext p
    simp only [beq_iff_eq, Std.LawfulEqOrd.compare_eq_iff_eq]
    by_cases h : p.1 = k
    · simp [h]
    · simp [h, Ne.symm h]
  simp only [EthLib.Base.Toolchain.Json.mkObj_eq, EthLib.Base.Toolchain.Json.getObjVal?_eq,
    Std.TreeMap.Raw.get?_eq_getElem?, Std.TreeMap.Raw.ofList_eq_insertMany_empty,
    Std.TreeMap.Raw.getElem?_insertMany_list Std.TreeMap.Raw.WF.emptyc,
    Std.TreeMap.Raw.getElem?_emptyc, Option.or_none, List.findSomeRev?_eq_findSome?_reverse, fn,
    ← List.lookup_eq_findSome?]
  cases xs.reverse.lookup k <;> rfl

private theorem hash_field (info : TransactionInfo) :
    (transactionInfoJson info).getObjVal? "hash" = .ok (hash32Json info.hash) := by
  have absent : (transactionFields info.gasPrice info.tx).reverse.lookup "hash" = none := by
    rw [List.lookup_eq_none_iff]
    cases info with
    | mk blockHash number time index sender hash gp tx =>
      cases tx with
      | legacy tx =>
        by_cases h : 35 ≤ tx.v.toNat <;> simp [transactionFields, h]
      | _ => simp [transactionFields, typedFields]
  rw [transactionInfoJson, read_field, List.reverse_append, List.lookup_append, absent,
    Option.none_or]
  rfl

private def members (r : BlockRecord) (header : List (String × Json))
    (size : Nat) (calls txs : Json) :
    List (String × Json) :=
  header ++ blockFields size [] txs r.block.withdrawals ++
    [("calls", calls)]

private theorem transactions (r : BlockRecord) (header : List (String × Json))
    (size : Nat) (calls txs : Json) :
    (Json.mkObj (members r header size calls txs)).getObjVal? "transactions" = .ok txs := by
  rw [read_field]
  by_cases h : Fork.shapella ≤ r.fork <;>
    simp [members, blockFields, sinceField, h, List.lookup_cons]

private theorem keep_field (r : BlockRecord) (header : List (String × Json))
    (size : Nat) (calls a b : Json)
    (name : String) (other : name ≠ "transactions") :
    (Json.mkObj (members r header size calls a)).getObjVal? name =
      (Json.mkObj (members r header size calls b)).getObjVal? name := by
  rw [read_field, read_field]
  have same : (name == "transactions") = false := by simp [other]
  simp only [members, blockFields, List.reverse_append, List.lookup_append]
  simp [List.lookup_cons, same]

private def Projection (full compact : Json) : Prop :=
  (∀ k, k ≠ "transactions" → full.getObjVal? k = compact.getObjVal? k) ∧
    ∃ objs hashes : List Json,
      full.getObjVal? "transactions" = .ok (.arr objs.toArray) ∧
      compact.getObjVal? "transactions" = .ok (.arr hashes.toArray) ∧
      objs.mapM (fun tx => tx.getObjVal? "hash") = .ok hashes

private theorem object_pair (r : BlockRecord) (header : List (String × Json))
    (size : Nat) (calls : Json)
    (infos : List TransactionInfo) :
    let emit := fun xs => Json.mkObj (members r header size calls xs)
    let full := emit (listJson transactionInfoJson infos)
    let compact := emit (listJson hash32Json (infos.map (·.hash)))
    Projection full compact ∧ (full = compact ↔ infos = []) := by
  intro emit full compact
  have left := transactions r header size calls (listJson transactionInfoJson infos)
  have right := transactions r header size calls (listJson hash32Json (infos.map (·.hash)))
  constructor
  · refine ⟨keep_field _ _ _ _ _ _, infos.map transactionInfoJson,
      (infos.map (·.hash)).map hash32Json, ?_, ?_, ?_⟩
    · simpa only [full, emit, listJson, List.map_toArray] using left
    · simpa only [compact, emit, listJson, List.map_toArray] using right
    · clear left right
      induction infos with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.mapM_cons, hash_field, ok_bind]
        rw [ih]
        rfl
  · constructor
    · intro eq
      have pair := left.symm.trans ((congrArg (fun j : Json => j.getObjVal? "transactions")
        eq).trans right)
      have same := Except.ok.inj pair
      simp only [listJson, List.map_toArray, Json.arr.injEq] at same
      have sameList := List.toArray_inj same
      cases infos with
      | nil => rfl
      | cons x xs =>
        have item := (List.cons.inj sameList).1
        rw [transactionInfoJson, EthLib.Base.Toolchain.Json.mkObj_eq] at item
        contradiction
    · intro empty
      subst infos
      simp only [full, compact, listJson, List.map_toArray, List.map_nil]

/-! ## One block and one list of blocks -/

private def hashTx (tx : Transaction) : Except RpcError Hash32 :=
  (transactionHash tx).mapError fun _ => BlockRecord.encodingError "transaction hash"

private def makeInfo (r : BlockRecord) (validation : Bool)
    (input : (Transaction × Address) × Nat) : Except RpcError TransactionInfo := do
  let ((tx, sender), index) := input
  let hash ← hashTx tx
  return { blockHash := r.hash, blockNumber := r.block.header.number
           blockTimestamp := r.block.header.timestamp.toNat, index, sender, hash
           gasPrice := effectiveGasPrice
             (if !validation && tx.maxFeePerGas == 0 then 0 else r.baseFee) tx, tx }

-- Equal lengths prevent the full writer's zip from dropping a transaction.
private theorem hashes_project (r : BlockRecord) (validation : Bool)
    (txs : List Transaction) (senders : List Address) (start : Nat)
    (paired : txs.length = senders.length) :
    txs.mapM hashTx =
      List.map TransactionInfo.hash <$>
        ((txs.zip senders).zipIdx start).mapM (makeInfo r validation) := by
  induction txs generalizing senders start with
  | nil => rfl
  | cons tx txs ih =>
    cases senders with
    | nil => simp at paired
    | cons sender senders =>
      simp only [List.zip_cons_cons, List.zipIdx_cons, List.mapM_cons]
      rw [ih senders (start + 1) (Nat.succ.inj paired)]
      cases hh : hashTx tx <;>
        cases ((txs.zip senders).zipIdx (start + 1)).mapM (makeInfo r validation) <;>
        simp only [makeInfo, hh, bind, Except.bind, Functor.map, Except.map, pure,
          Except.pure, List.map_cons]

private def Paired {α : Type} (rel : α → α → Prop) (empty : Prop)
    (full compact : Except RpcError α) : Prop :=
  (∃ e, full = .error e ∧ compact = .error e) ∨
    ∃ a b, full = .ok a ∧ compact = .ok b ∧ rel a b ∧ (a = b ↔ empty)

private def infosOf (b : SimulatedBlock) (validation : Bool) :
    Except RpcError (List TransactionInfo) :=
  (b.record.block.transactions.zip b.senders).zipIdx.mapM (makeInfo b.record validation)

-- The choice of header fields and the size computation are common to both modes.
private def emitBlock (b : SimulatedBlock) (header : List (String × Json))
    (measure : Except RpcError Nat) (full validation trace : Bool) : Except RpcError Json := do
  let size ← measure
  let txs ← if full then listJson transactionInfoJson <$> infosOf b validation
    else listJson hash32Json <$> b.record.transactionHashes
  let calls ← b.callsJson trace
  return Json.mkObj (members b.record header size calls txs)

private theorem pair_emit (b : SimulatedBlock) (validation trace : Bool) (h : Aligned b)
    {header : List (String × Json)} {measure : Except RpcError Nat} :
    Paired Projection (b.record.block.transactions = [])
      (emitBlock b header measure true validation trace)
      (emitBlock b header measure false validation trace) := by
  have hh : b.record.transactionHashes = List.map TransactionInfo.hash <$> infosOf b validation :=
    hashes_project _ _ _ _ 0 h
  unfold emitBlock
  rw [hh]
  cases sz : measure with
  | error e => exact .inl ⟨e, rfl, rfl⟩
  | ok size =>
    cases hs : infosOf b validation with
    | error e => exact .inl ⟨e, rfl, rfl⟩
    | ok infos =>
      cases hc : b.callsJson trace with
      | error e => exact .inl ⟨e, rfl, rfl⟩
      | ok calls =>
        obtain ⟨project, equal⟩ := object_pair b.record header size calls infos
        have count : infos.length = b.record.block.transactions.length := by
          unfold infosOf at hs
          simpa only [List.length_zipIdx, List.length_zip, ← show
            b.record.block.transactions.length = b.senders.length from h, Nat.min_self]
            using mapM_ok_length hs
        exact .inr ⟨_, _, rfl, rfl, project, equal.trans (by
          rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, count])⟩

private theorem pair_block (b : SimulatedBlock) (validation trace : Bool) (h : Aligned b) :
    Paired Projection (b.record.block.transactions = [])
      (b.json true validation trace) (b.json false validation trace) := by
  unfold SimulatedBlock.json
  exact pair_emit b validation trace h

private theorem pair_blocks (blocks : List SimulatedBlock) (validation trace : Bool)
    (ready : ∀ b ∈ blocks, Aligned b) :
    Paired (List.Forall₂ Projection) (EmptyBlocks blocks)
      (blocks.mapM (·.json true validation trace))
      (blocks.mapM (·.json false validation trace)) := by
  induction blocks with
  | nil => exact .inr ⟨[], [], rfl, rfl, .nil, by simp [EmptyBlocks]⟩
  | cons b bs ih =>
    obtain ⟨hb, tail⟩ := List.forall_mem_cons.mp ready
    rw [List.mapM_cons, List.mapM_cons]
    rcases pair_block b validation trace hb with ⟨e, he, he'⟩ | ⟨x, y, hx, hy, xy, equal⟩
    · rw [he, he']
      exact .inl ⟨e, rfl, rfl⟩
    rw [hx, hy, ok_bind, ok_bind]
    rcases ih tail with ⟨e, he, he'⟩ | ⟨xs, ys, hxs, hys, ps, eqs⟩
    · rw [he, he']
      exact .inl ⟨e, rfl, rfl⟩
    rw [hxs, hys]
    exact .inr ⟨x :: xs, y :: ys, rfl, rfl, .cons xy ps, by
      rw [List.cons.injEq, equal, eqs]
      simp only [EmptyBlocks, List.forall_mem_cons]⟩

/-- Recover each compact simulation reply by reading the transaction hashes in order.

The two successful replies coincide exactly when the request contains no calls. -/
theorem simulate_returnFullTransactions (v : ChainView) (payload : SimulatePayload)
    (p : BlockParam) (choices : SimulateChoices) :
    -- Use the same view, payload and choices with either transaction format.
    let run := fun flag => v.simulate { payload with returnFullTransactions := flag } p choices
    -- Both calls report the same error,
    (∃ e, run true = .error e ∧ run false = .error e) ∨
    -- or they return arrays of corresponding blocks.
    ∃ xs ys : List Json,
      run true = .ok (.arr xs.toArray) ∧ run false = .ok (.arr ys.toArray) ∧
      -- Pair the blocks in response order.
      List.Forall₂ (fun full compact =>
        -- All other fields, including the call results, agree.
        (∀ k, k ≠ "transactions" → full.getObjVal? k = compact.getObjVal? k) ∧
        -- Each full transaction supplies exactly one hash in the compact reply.
        ∃ objs hashes : List Json,
          full.getObjVal? "transactions" = .ok (.arr objs.toArray) ∧
          compact.getObjVal? "transactions" = .ok (.arr hashes.toArray) ∧
          objs.mapM (fun tx => tx.getObjVal? "hash") = .ok hashes) xs ys ∧
      -- Equality detects an empty call list in every requested block.
      (run true = run false ↔ ∀ r ∈ payload.blockStateCalls, r.calls = []) := by
  intro run
  have same (flag : Bool) :
      v.simulateBlocks { payload with returnFullTransactions := flag } p choices =
        v.simulateBlocks payload p choices := rfl
  cases h : v.simulateBlocks payload p choices with
  | error e =>
    exact .inl ⟨e, by simp only [run, ChainView.simulate, same, h, bind, Except.bind],
      by simp only [run, ChainView.simulate, same, h, bind, Except.bind]⟩
  | ok blocks =>
    obtain ⟨ready, empty⟩ := simulated_blocks h
    have reply (flag : Bool) : run flag =
        (do
          let items ← blocks.mapM (·.json flag payload.validation payload.traceTransfers)
          return Json.arr items.toArray) := by
      simp only [run, ChainView.simulate, same, h, ok_bind]
    rw [reply true, reply false]
    rcases pair_blocks blocks payload.validation payload.traceTransfers ready with
      ⟨e, he, he'⟩ | ⟨xs, ys, hxs, hys, pairs, eqs⟩
    · rw [he, he']
      exact .inl ⟨e, rfl, rfl⟩
    rw [hxs, hys, ok_bind, ok_bind]
    refine .inr ⟨xs, ys, rfl, rfl, pairs, ?_⟩
    rw [← empty, ← eqs]
    exact ⟨fun he => List.toArray_inj (Json.arr.inj (Except.ok.inj he)), by
      rintro rfl
      rfl⟩

end EthLib.Execution.Rpc
