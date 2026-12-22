module

public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Proofs.Rpc.Trace
public import EthLib.Execution.Proofs.Rpc.TransactionInfo
public import EthLib.Execution.Rpc.TraceView

/-!
# Proofs: debug trace methods

The transaction trace method agrees with the block trace method on every transaction it finds.

When a block traces without error, tracing one of its transactions returns that entry.
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open Lean (Json)
open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions
open EthLib.Serialization.JsonRpc

/-- A hash check that succeeds over a prefix also succeeds over any shorter prefix. -/
private theorem checkHashes_of_le {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {m n : Nat} (le : m ≤ n)
    (ok : ChainView.checkHashes chain block n = .ok ()) :
    ChainView.checkHashes chain block m = .ok () := by
  unfold ChainView.checkHashes at ok ⊢
  cases start : bodyStart chain block with
  | error e =>
    simp only [start, bind, Except.bind] at ok ⊢
    exact ok
  | ok pair =>
    obtain ⟨env, body⟩ := pair
    simp only [start, bind, Except.bind] at ok ⊢
    unfold applyTransactionsWith at ok ⊢
    cases run : (List.zipIdx (block.transactions.take m)).foldlM
        (fun before (tx, index) => applyTransactionWith hashGuardedBody env index before tx)
        { body := body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := [],
          transactionResults := [] } with
    | ok out => simp
    | error e =>
      have hsplit : block.transactions.take n =
          block.transactions.take m ++ (block.transactions.take n).drop m := by
        have h := List.take_append_drop m (block.transactions.take n)
        rw [List.take_take, Nat.min_eq_left le] at h
        exact h.symm
      rw [hsplit, List.zipIdx_append, List.foldlM_append, run] at ok
      exact ok

/-- Tracing a block with any rendered tracer yields the same entry as tracing one transaction. -/
private theorem traceTransactionAtWith_of_traceBlockWith {α : Type} {chain : BlockChain}
    {fork : Fork} {block : Block fork Transaction} {trace : TransactionTracer fork α}
    {render : α → Json} {out : List Json} {index : Nat}
    -- Tracing the whole block and rendering each entry succeeds.
    (traced : (traceBlockWith chain block trace).map (fun l => l.map render) = .ok out)
    -- The index lies within the transactions of the block.
    (inRange : index < block.transactions.length) :
    -- The entry at that index matches tracing that single transaction.
    ∃ entry, out[index]? = some entry ∧
      (traceTransactionAtWith chain block index trace).map (fun o => o.map render) =
        .ok (some entry) := by
  obtain ⟨raws, hwhole, rfl⟩ := Base.map_ok_iff.mp traced
  obtain ⟨hlen, heach⟩ := traceBlockWith_eq_ok hwhole
  have hlt : index < raws.length := hlen ▸ inRange
  refine ⟨render raws[index], ?_, ?_⟩
  · simp [List.getElem?_map, List.getElem?_eq_getElem hlt]
  · rw [heach index hlt]
    rfl

/-- Tracing a transaction by hash agrees with the block trace that contains it.

It holds for both the opcode logger and the call tracer whenever the block trace succeeds. -/
theorem ChainView.traceTransactionByHash_eq_of_traceBlockRecord {v : ChainView}
    {choice : TracerChoice} {r : BlockRecord} {hash : Hash32} {tx : Transaction} {index : Nat}
    {pairs : List (Hash32 × Json)}
    -- The view locates the transaction in this block record at this index.
    (found : v.findTransaction hash = some (r, tx, index))
    -- Tracing the whole block record succeeds with this list of hash-and-trace pairs.
    (whole : v.traceBlockRecord choice r = .ok pairs) :
    -- The entry at that index carries the transaction hash and matches tracing it alone.
    ∃ entry, pairs[index]? = some entry ∧ entry.1 = hash ∧
      v.traceTransactionByHash choice hash = .ok entry.2 := by
  unfold ChainView.traceBlockRecord at whole
  obtain ⟨chain, hchain, whole⟩ := Base.bind_ok_iff.mp whole
  obtain ⟨_, hguard, whole⟩ := Base.bind_ok_iff.mp whole
  obtain ⟨traces, htraced, whole⟩ := Base.bind_ok_iff.mp whole
  obtain ⟨hashes, hhashed, whole⟩ := Base.bind_ok_iff.mp whole
  simp only [pure, Except.pure, Except.ok.injEq] at whole
  obtain ⟨_, hget, hhash⟩ := ChainView.findTransaction_some found
  obtain ⟨hlt, htx⟩ := List.getElem?_eq_some_iff.mp hget
  have hhashLen : hashes.length = r.block.transactions.length :=
    Base.mapM_ok_length hhashed
  have hhashAt : hashes[index]? = some hash := by
    have hmem := Base.mapM_ok_getElem hhashed (i := index) hlt
    rw [htx] at hmem
    have hok := Base.mapError_ok_iff.mp hmem
    rw [hhash, Except.ok.injEq] at hok
    rw [List.getElem?_eq_getElem (hhashLen ▸ hlt), hok]
  have htraced' : choice.traceBlock chain r.block = .ok traces :=
    Base.mapError_ok_iff.mp htraced
  obtain ⟨entry, hentry, hone⟩ : ∃ entry, traces[index]? = some entry ∧
      choice.traceTransactionAt chain r.block index = .ok (some entry) := by
    cases choice with
    | opcode config =>
      exact traceTransactionAtWith_of_traceBlockWith (render := transactionTraceJson) htraced' hlt
    | call config =>
      exact traceTransactionAtWith_of_traceBlockWith (render := callFrameJson) htraced' hlt
  refine ⟨(hash, entry), ?_, rfl, ?_⟩
  · subst whole
    exact List.getElem?_zip_eq_some.mpr ⟨hhashAt, hentry⟩
  · unfold ChainView.traceTransactionByHash
    rw [found]
    simp only [hchain, checkHashes_of_le hlt hguard, hone, Except.mapError, bind, Except.bind,
      pure, Except.pure]

end EthLib.Execution.Rpc
