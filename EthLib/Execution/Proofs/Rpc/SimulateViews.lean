module

public import Batteries.Data.List.Basic
public import EthLib.Execution.Rpc.Simulate.Blocks
import EthLib.Base.Proofs.Json.Object
import EthLib.Execution.Proofs.Rpc.SimulateBlocks

/-!
# Proofs: full and compact transactions in `eth_simulateV1`

A client can get the compact reply from the full one by reading one hash per transaction.

Every other field, including all the calls, keeps its value.
-/

@[expose] public section

open Lean (Json)
open EthLib.Base
open EthLib.Base.Json (getObjVal?_mkObj_eq_lookup)
open EthLib.Execution.Blocks
open EthLib.Execution.Rpc
open EthLib.Execution.Transactions
open EthLib.Serialization.JsonRpc

namespace EthLib.Execution.Rpc

/-! ## Each simulated transaction has a sender -/

-- Each simulated block has one sender per transaction, so the full reply drops no transaction.
private theorem aligned_of_simulateBlock {chain chain' : BlockChain} {base : RecentBlock}
    {fork : Fork} {number time budget budget' : Nat} {request : BlockStateCall}
    {validation precompileCode : Bool} {b : SimulatedBlock}
    (h : simulateBlock chain base fork number time request validation precompileCode budget =
      .ok (chain', budget', b)) : b.record.block.transactions.length = b.senders.length := by
  simp only [simulateBlock] at h
  split at h
  · simp only [bind_ok_iff, mapError_ok_iff] at h
    obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, hEq⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hEq
    obtain ⟨-, -, rfl⟩ := hEq
    simp
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-! ## Reading the same hashes from the two transaction arrays -/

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
  rw [transactionInfoJson, getObjVal?_mkObj_eq_lookup, List.reverse_append, List.lookup_append,
    absent, Option.none_or]
  rfl

-- The fields of a simulated block object, as the full and compact replies build them.
private def members (r : BlockRecord) (header : List (String × Json)) (size : Nat)
    (calls txs : Json) : List (String × Json) :=
  header ++ blockFields size [] txs r.block.withdrawals ++ [("calls", calls)]

private theorem transactions (r : BlockRecord) (header : List (String × Json))
    (size : Nat) (calls txs : Json) :
    (Json.mkObj (members r header size calls txs)).getObjVal? "transactions" = .ok txs := by
  rw [getObjVal?_mkObj_eq_lookup]
  by_cases h : Fork.shapella ≤ r.fork <;>
    simp [members, blockFields, sinceField, h, List.lookup_cons]

private theorem keep_field (r : BlockRecord) (header : List (String × Json))
    (size : Nat) (calls a b : Json)
    (name : String) (other : name ≠ "transactions") :
    (Json.mkObj (members r header size calls a)).getObjVal? name =
      (Json.mkObj (members r header size calls b)).getObjVal? name := by
  rw [getObjVal?_mkObj_eq_lookup, getObjVal?_mkObj_eq_lookup]
  have same : (name == "transactions") = false := by simp [other]
  simp only [members, blockFields, List.reverse_append, List.lookup_append]
  simp [List.lookup_cons, same]

-- The compact object is the full one with each transaction object cut to its hash.
private def Projection (full compact : Json) : Prop :=
  (∀ k, k ≠ "transactions" → full.getObjVal? k = compact.getObjVal? k) ∧
    ∃ objs hashes : List Json,
      full.getObjVal? "transactions" = .ok (.arr objs.toArray) ∧
      compact.getObjVal? "transactions" = .ok (.arr hashes.toArray) ∧
      objs.mapM (fun tx => tx.getObjVal? "hash") = .ok hashes

private theorem object_pair (r : BlockRecord) (header : List (String × Json))
    (size : Nat) (calls : Json) (infos : List TransactionInfo) :
    Projection (Json.mkObj (members r header size calls (listJson transactionInfoJson infos)))
      (Json.mkObj (members r header size calls
        (listJson hash32Json (infos.map (·.hash))))) := by
  refine ⟨keep_field _ _ _ _ _ _, infos.map transactionInfoJson,
    (infos.map (·.hash)).map hash32Json, ?_, ?_, ?_⟩
  · simpa only [listJson, List.map_toArray] using transactions r header size calls _
  · simpa only [listJson, List.map_toArray] using transactions r header size calls _
  · induction infos with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.mapM_cons, hash_field, ok_bind]
      rw [ih]
      rfl

/-! ## One block and one list of blocks -/

private theorem hashes_project
    {step : (Transaction × Address) × Nat → Except RpcError TransactionInfo}
    -- Each step keeps the hash of its transaction.
    (keeps : ∀ x, TransactionInfo.hash <$> step x =
      (transactionHash x.1.1).mapError fun _ => BlockRecord.encodingError "transaction hash")
    (txs : List Transaction) (senders : List Address) (start : Nat)
    -- Each transaction has one sender.
    (paired : txs.length = senders.length) :
    -- Then the hashes of the transactions are the hashes of the steps, in order.
    txs.mapM (fun tx => (transactionHash tx).mapError fun _ =>
        BlockRecord.encodingError "transaction hash") =
      List.map TransactionInfo.hash <$> ((txs.zip senders).zipIdx start).mapM step := by
  induction txs generalizing senders start with
  | nil => rfl
  | cons tx txs ih =>
    cases senders with
    | nil => simp at paired
    | cons sender senders =>
      simp only [List.zip_cons_cons, List.zipIdx_cons, List.mapM_cons]
      rw [ih senders (start + 1) (Nat.succ.inj paired), ← keeps ((tx, sender), start)]
      cases step ((tx, sender), start) <;>
        cases ((txs.zip senders).zipIdx (start + 1)).mapM step <;> rfl

-- Both runs fail with the same error, or both succeed with related values.
private def Paired {α : Type} (rel : α → α → Prop) (full compact : Except RpcError α) : Prop :=
  (∃ e, full = .error e ∧ compact = .error e) ∨
    ∃ a b, full = .ok a ∧ compact = .ok b ∧ rel a b

private theorem pair_block (b : SimulatedBlock) (validation trace : Bool)
    (h : b.record.block.transactions.length = b.senders.length) :
    Paired Projection (b.json true validation trace) (b.json false validation trace) := by
  have hashes : b.record.transactionHashes =
      List.map TransactionInfo.hash <$> b.transactionInfos validation := by
    refine hashes_project (fun ⟨⟨tx, _⟩, _⟩ => ?_) _ _ 0 h
    dsimp only
    cases transactionHash tx <;> rfl
  simp only [SimulatedBlock.json, ite_true, Bool.false_eq_true, ite_false, hashes]
  cases b.size with
  | error e => exact .inl ⟨e, rfl, rfl⟩
  | ok size =>
    cases b.transactionInfos validation with
    | error e => exact .inl ⟨e, rfl, rfl⟩
    | ok infos =>
      cases b.callsJson trace with
      | error e => exact .inl ⟨e, rfl, rfl⟩
      | ok calls => exact .inr ⟨_, _, rfl, rfl, object_pair b.record _ size calls infos⟩

private theorem pair_blocks (blocks : List SimulatedBlock) (validation trace : Bool)
    (ready : ∀ b ∈ blocks, b.record.block.transactions.length = b.senders.length) :
    Paired (List.Forall₂ Projection)
      (blocks.mapM (·.json true validation trace))
      (blocks.mapM (·.json false validation trace)) := by
  induction blocks with
  | nil => exact .inr ⟨[], [], rfl, rfl, .nil⟩
  | cons b bs ih =>
    obtain ⟨hb, tail⟩ := List.forall_mem_cons.mp ready
    rw [List.mapM_cons, List.mapM_cons]
    rcases pair_block b validation trace hb with ⟨e, he, he'⟩ | ⟨x, y, hx, hy, xy⟩
    · rw [he, he']
      exact .inl ⟨e, rfl, rfl⟩
    rw [hx, hy, ok_bind, ok_bind]
    rcases ih tail with ⟨e, he, he'⟩ | ⟨xs, ys, hxs, hys, ps⟩
    · rw [he, he']
      exact .inl ⟨e, rfl, rfl⟩
    rw [hxs, hys]
    exact .inr ⟨x :: xs, y :: ys, rfl, rfl, .cons xy ps⟩

/-- The compact simulation reply is the full one with each transaction cut to its hash. -/
theorem simulate_returnFullTransactions (v : ChainView) (payload : SimulatePayload)
    (p : BlockParam) (choices : SimulateChoices) :
    -- With the same view, payload and choices, full and compact replies report the same error,
    (∃ e, v.simulate { payload with returnFullTransactions := true } p choices = .error e ∧
      v.simulate { payload with returnFullTransactions := false } p choices = .error e) ∨
    -- or they return arrays of corresponding blocks.
    ∃ xs ys : List Json,
      v.simulate { payload with returnFullTransactions := true } p choices =
        .ok (.arr xs.toArray) ∧
      v.simulate { payload with returnFullTransactions := false } p choices =
        .ok (.arr ys.toArray) ∧
      -- The blocks pair up in response order.
      List.Forall₂ (fun full compact =>
        -- All other fields, including the call results, agree.
        (∀ k, k ≠ "transactions" → full.getObjVal? k = compact.getObjVal? k) ∧
        -- The compact transactions are the hashes of the full ones, in order.
        ∃ objs hashes : List Json,
          full.getObjVal? "transactions" = .ok (.arr objs.toArray) ∧
          compact.getObjVal? "transactions" = .ok (.arr hashes.toArray) ∧
          objs.mapM (fun tx => tx.getObjVal? "hash") = .ok hashes) xs ys := by
  have same (flag : Bool) :
      v.simulateBlocks { payload with returnFullTransactions := flag } p choices =
        v.simulateBlocks payload p choices := rfl
  cases h : v.simulateBlocks payload p choices with
  | error e =>
    exact .inl ⟨e, by simp only [ChainView.simulate, same, h, bind, Except.bind, and_self]⟩
  | ok blocks =>
    have ready : ∀ b ∈ blocks, b.record.block.transactions.length = b.senders.length :=
      fun b hb => by
        obtain ⟨_, _, _, _, _, _, _, _, _, hBlk⟩ := simulateBlocks_mem_exists h b hb
        exact aligned_of_simulateBlock hBlk
    have reply (flag : Bool) :
        v.simulate { payload with returnFullTransactions := flag } p choices = do
          let items ← blocks.mapM (·.json flag payload.validation payload.traceTransfers)
          return Json.arr items.toArray := by
      simp only [ChainView.simulate, same, h, ok_bind]
    rw [reply true, reply false]
    rcases pair_blocks blocks payload.validation payload.traceTransfers ready with
      ⟨e, he, he'⟩ | ⟨xs, ys, hxs, hys, pairs⟩
    · rw [he, he']
      exact .inl ⟨e, rfl, rfl⟩
    rw [hxs, hys, ok_bind, ok_bind]
    exact .inr ⟨xs, ys, rfl, rfl, pairs⟩

end EthLib.Execution.Rpc
