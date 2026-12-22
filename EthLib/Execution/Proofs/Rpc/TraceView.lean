module

public import EthLib.Execution.Proofs.Rpc.CallTracer
public import EthLib.Execution.Proofs.Rpc.Trace
public import EthLib.Execution.Proofs.Rpc.TransactionInfo
public import EthLib.Execution.Rpc.TraceView

/-!
# Proofs: debug trace methods

When a block traces without error, tracing one of its transactions by hash gives its entry.

For that, the trace of a block has one entry per transaction, with the tracer of a request.
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open Lean (Json)
open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions

/-- A hash check that succeeds over a prefix also succeeds over any shorter prefix. -/
private theorem ChainView.checkHashes_eq_ok_of_le {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {m n : Nat} (le : m ≤ n)
    (ok : ChainView.checkHashes chain block n = .ok ()) :
    ChainView.checkHashes chain block m = .ok () := by
  have split : block.transactions.take n =
      block.transactions.take m ++ (block.transactions.take n).drop m := by
    have whole := List.take_append_drop m (block.transactions.take n)
    rw [List.take_take, Nat.min_eq_left le] at whole
    exact whole.symm
  unfold ChainView.checkHashes applyTransactionsWith at ok ⊢
  cases start : bodyStart chain block with
  | error e => simpa only [start, bind, Except.bind] using ok
  | ok pair =>
    obtain ⟨env, body⟩ := pair
    simp only [start, bind, Except.bind] at ok ⊢
    rw [split, List.zipIdx_append, List.foldlM_append] at ok
    split
    · rename_i run
      simpa only [run, bind, Except.bind] using ok
    · rfl

/-- The traces of a block with the tracer of a request have one entry per transaction.

Each entry is the trace of that transaction, after the transactions before it. -/
theorem TracerChoice.traceBlock_eq_ok {choice : TracerChoice} {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {traces : List Json}
    (h : choice.traceBlock chain block = .ok traces) :
    traces.length = block.transactions.length ∧
      ∀ i (hi : i < traces.length),
        choice.traceTransactionAt chain block i = .ok (some traces[i]) := by
  cases choice with
  | opcode config =>
    obtain ⟨raw, whole, rfl⟩ := map_ok_iff.mp h
    obtain ⟨length, each⟩ := Rpc.traceBlock_eq_ok config whole
    refine ⟨by rw [List.length_map, length], fun i hi => ?_⟩
    simp [TracerChoice.traceTransactionAt, each i (by simpa using hi), Except.map]
  | call config =>
    obtain ⟨raw, whole, rfl⟩ := map_ok_iff.mp h
    obtain ⟨length, each⟩ := callTraceBlock_eq_ok config whole
    refine ⟨by rw [List.length_map, length], fun i hi => ?_⟩
    simp [TracerChoice.traceTransactionAt, each i (by simpa using hi), Except.map]

/-- Tracing a transaction by hash gives the trace at its index in the traces of its block.

The block is the one where the view finds the transaction, and the trace of that block succeeds.

It holds for both the opcode logger and the call tracer. -/
theorem ChainView.traceTransactionByHash_of_traceBlockRecord {v : ChainView}
    {choice : TracerChoice} {r : BlockRecord} {hash : Hash32} {tx : Transaction} {index : Nat}
    {pairs : List (Hash32 × Json)}
    -- The view locates the transaction in this block record at this index.
    (found : v.findTransaction hash = some (r, tx, index))
    -- Tracing the whole block record succeeds with this list of hash-and-trace pairs.
    (whole : v.traceBlockRecord choice r = .ok pairs) :
    -- The pair at that index holds the hash, and its trace is the answer of the trace by hash.
    ∃ trace, pairs[index]? = some (hash, trace) ∧
      v.traceTransactionByHash choice hash = .ok trace := by
  unfold ChainView.traceBlockRecord at whole
  obtain ⟨chain, hchain, whole⟩ := bind_ok_iff.mp whole
  obtain ⟨_, hguard, whole⟩ := bind_ok_iff.mp whole
  obtain ⟨traces, htraced, whole⟩ := bind_ok_iff.mp whole
  obtain ⟨hashes, hhashed, whole⟩ := bind_ok_iff.mp whole
  simp only [pure, Except.pure, Except.ok.injEq] at whole
  obtain ⟨_, hget, hhash⟩ := ChainView.findTransaction_some found
  obtain ⟨hlt, htx⟩ := List.getElem?_eq_some_iff.mp hget
  have hhashLen : hashes.length = r.block.transactions.length := mapM_ok_length hhashed
  have hhashAt : hashes[index]? = some hash := by
    have hmem := mapM_ok_getElem hhashed (i := index) hlt
    rw [htx] at hmem
    have hok := mapError_ok_iff.mp hmem
    rw [hhash, Except.ok.injEq] at hok
    rw [List.getElem?_eq_getElem (hhashLen ▸ hlt), hok]
  obtain ⟨hlen, heach⟩ := TracerChoice.traceBlock_eq_ok (mapError_ok_iff.mp htraced)
  have htlt : index < traces.length := hlen ▸ hlt
  refine ⟨traces[index], ?_, ?_⟩
  · subst whole
    exact List.getElem?_zip_eq_some.mpr ⟨hhashAt, List.getElem?_eq_getElem htlt⟩
  · unfold ChainView.traceTransactionByHash
    rw [found]
    simp only [hchain, ChainView.checkHashes_eq_ok_of_le hlt hguard, heach index htlt,
      Except.mapError, bind, Except.bind, pure, Except.pure]

end EthLib.Execution.Rpc
