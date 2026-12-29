module

public import EthLib.Execution.Rpc.Raw
public import EthLib.Execution.Rpc.Methods
public import EthLib.Execution.Proofs.Rpc.Block
public import EthLib.Execution.Proofs.Rpc.Header
public import EthLib.Execution.Proofs.Rpc.TransactionInfo
public import EthLib.Execution.Proofs.Blocks.Block
public import EthLib.Execution.Proofs.Blocks.Header
public import EthLib.Execution.Proofs.Blocks.TypedRoots
public import EthLib.Serialization.Proofs.Ssz.Codec.JsonLaws
import EthLib.Base.Proofs.ChainConfig.Basic
import EthLib.Execution.Proofs.Blocks.Ommers

/-!
# Proofs: the raw getters

The bytes of a transaction hash to the hash that names it in the request.

In a valid view, a raw header hashes to the hash that the block objects report.

A raw block decodes back to the block.

This holds when each ommer is at the fork that the decoder gives its own number.

In a valid view, the raw receipts of a canonical block after the lowest have its receipts root.
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Serialization.Rlp (Codec)
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions
open EthLib.Cryptography.Hash.Keccak (keccak256)

namespace ChainView

/-- A getter of a block gives a value exactly when the parameter names a block that gives it. -/
theorem ofBlock_eq_ok {α : Type} {v : ChainView} {p : BlockParam}
    {f : BlockRecord → Except Serialization.JsonRpc.RpcError α} {a : α} :
    v.ofBlock p f = .ok a ↔ ∃ r, v.resolve p = .ok (some r) ∧ f r = .ok a := by
  unfold ofBlock
  rcases v.resolve p with e | _ | r <;> simp [bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]

/-- A pruning-aware lookup gives a value exactly when the parameter names a block that gives it. -/
theorem ofBlockOrPruned_eq_ok {α : Type} {v : ChainView} {p : BlockParam}
    {f : BlockRecord → Except Serialization.JsonRpc.RpcError α} {a : α} :
    v.ofBlockOrPruned p f = .ok a ↔ ∃ r, v.resolve p = .ok (some r) ∧ f r = .ok a := by
  unfold ofBlockOrPruned
  rcases v.resolve p with e | _ | r <;> simp [bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]

/-- A pruning-aware lookup answers 4444 for a number below the lowest block that names no block.

The four raw getters and the proof query use this lookup. -/
theorem ofBlockOrPruned_of_lt_lowest {α : Type} {v : ChainView}
    {f : BlockRecord → Except Serialization.JsonRpc.RpcError α} {n : Nat}
    -- The number is below that of the lowest block that the node holds.
    (hlt : n < v.lowest.block.header.number)
    -- No canonical block has that number.
    (hnone : v.byNumber n = none) :
    -- The answer is the error of pruned history, with no data.
    v.ofBlockOrPruned (.number n) f = .error (prunedHistoryUnavailable.toRpcError none) := by
  simp [ofBlockOrPruned, resolve, hnone, missingBlockError, hlt, bind, Except.bind, throw,
    throwThe, MonadExceptOf.throw]

/-- In a valid view, a pruning-aware lookup answers 4444 for every number below the lowest block. -/
theorem Valid.ofBlockOrPruned_of_lt_lowest {α : Type} {v : ChainView} {checkSeal : Bool}
    {f : BlockRecord → Except Serialization.JsonRpc.RpcError α} {n : Nat}
    -- The view follows the state transition, with the seal checked or not.
    (hv : v.Valid checkSeal)
    -- The number is below that of the lowest block that the node holds.
    (hlt : n < v.lowest.block.header.number) :
    -- The answer is the error of pruned history, with no data.
    v.ofBlockOrPruned (.number n) f = .error (prunedHistoryUnavailable.toRpcError none) :=
  ChainView.ofBlockOrPruned_of_lt_lowest hlt (hv.byNumber_eq_none_of_lt hlt)

/-- A pruning-aware lookup answers -32001 for an unknown number at or above the lowest block.

Such a number is above the head, or names a block that the node does not hold. -/
theorem ofBlockOrPruned_of_lowest_le {α : Type} {v : ChainView}
    {f : BlockRecord → Except Serialization.JsonRpc.RpcError α} {n : Nat}
    -- The number is at or above that of the lowest block that the node holds.
    (hle : v.lowest.block.header.number ≤ n)
    -- No canonical block has that number.
    (hnone : v.byNumber n = none) :
    -- The answer is the error of an unknown block.
    v.ofBlockOrPruned (.number n) f = .error (unknownResourceError "block") := by
  simp [ofBlockOrPruned, resolve, hnone, missingBlockError, Nat.not_lt.mpr hle, bind,
    Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- The bytes of a transaction hash to the hash that names it in the request. -/
theorem keccak256_rawTransaction {v : ChainView} {hash : Hash32} {raw : ByteArray}
    (h : v.rawTransaction hash = .ok raw) : keccak256 raw = hash := by
  unfold rawTransaction at h
  rcases hf : v.findTransaction hash with _ | ⟨r, tx, index⟩
  · simp [hf] at h
  · simp only [hf] at h
    obtain ⟨-, -, hhash⟩ := findTransaction_some hf
    have he := mapError_ok_iff.mp h
    simp only [transactionHash, he, bind, Except.bind, pure, Except.pure] at hhash
    exact Except.ok.inj hhash

/-- The header object of a block reports the hash that the node keeps for it. -/
theorem getObjVal_hash_headerObject (r : BlockRecord) :
    (headerObject r).getObjVal? "hash" = .ok (hash32Json r.hash) :=
  Base.Json.getObjVal?_mkObj (names_distinct_headerFields r.hash r.block.header)
    (by simp [headerFields])

end ChainView

namespace BlockRecord

/-- When the kept hash of a block is the hash of its header, the raw header hashes to it.

The raw header also decodes back to the header. -/
theorem rawHeader_of_hash {r : BlockRecord} (h : r.block.header.hash = .ok r.hash) :
    ∃ raw, r.rawHeader = .ok raw ∧ keccak256 raw = r.hash ∧
      Codec.decode raw = .ok r.block.header := by
  obtain ⟨raw, hraw, hk⟩ := Header.hash_eq_ok_iff.mp h
  exact ⟨raw, by simp [rawHeader, hraw, Except.mapError], hk, Codec.decode_encode hraw⟩

/-- The raw block decodes back to the block, with each transaction as its item in a body.

Each ommer must be at the fork that the decoder gives its own number. -/
theorem decode_rawBlock (forkOf : Nat → Fork) {r : BlockRecord} {raw : ByteArray}
    (hOmmers : ∀ ommer ∈ r.block.ommers, ommer.1 = forkOf ommer.2.number)
    (h : r.rawBlock = .ok raw) :
    ∃ items, bodyItems r.block = .ok items ∧ Block.decode forkOf raw = .ok items := by
  unfold rawBlock at h
  obtain ⟨items, hitems, h⟩ := bind_ok_iff.mp h
  have hitems := mapError_ok_iff.mp hitems
  -- The body items keep the ommers of the block.
  have hom : items.ommers = r.block.ommers := by
    unfold bodyItems at hitems
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp hitems
    cases h
    rfl
  exact ⟨items, hitems, Block.decode_encode forkOf (hom ▸ hOmmers) (mapError_ok_iff.mp h)⟩

end BlockRecord

namespace ChainView

/-- In a valid view, every block that the node holds, and its pending block, has a raw header.

It hashes to the hash that the node keeps for the block, and decodes back to the header. -/
theorem Valid.rawHeader {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {r : BlockRecord} (hr : r ∈ v.canonical ++ v.side ∨ v.pending = some r) :
    ∃ raw, r.rawHeader = .ok raw ∧ keccak256 raw = r.hash ∧
      Codec.decode raw = .ok r.block.header := by
  rcases hr with hr | hr
  · exact BlockRecord.rawHeader_of_hash (hv.hash r hr)
  · exact BlockRecord.rawHeader_of_hash (hv.pending r hr).1

/-- In a valid view, the raw header that the getter returns is that of the block it resolves to.

It hashes to the hash that the node keeps for that block, and decodes back to its header. -/
theorem Valid.rawHeader_eq_ok {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {p : BlockParam} {raw : ByteArray} (h : v.rawHeader p = .ok raw) :
    ∃ r, v.resolve p = .ok (some r) ∧ keccak256 raw = r.hash ∧
      Codec.decode raw = .ok r.block.header := by
  obtain ⟨r, hr, hraw⟩ := ofBlockOrPruned_eq_ok.mp h
  obtain ⟨raw', hraw', hk, hd⟩ := hv.rawHeader (resolve_mem hr)
  obtain rfl : raw = raw' := Except.ok.inj (hraw.symm.trans hraw')
  exact ⟨r, hr, hk, hd⟩

/-- In a valid view, the raw header of a block hashes to the hash of its block object. -/
theorem Valid.hash_blockByNumber_rawHeader {v : ChainView} {checkSeal : Bool}
    (hv : v.Valid checkSeal) {p : BlockParam} {raw : ByteArray} {full : Bool} {j : Lean.Json}
    (h : v.rawHeader p = .ok raw) (hb : v.blockByNumber p full = .ok j) :
    j.getObjVal? "hash" = .ok (hash32Json (keccak256 raw)) := by
  obtain ⟨r, hr, hk, -⟩ := hv.rawHeader_eq_ok h
  simp only [blockByNumber, hr, bind, Except.bind] at hb
  rw [Rpc.getObjVal_blockJson hb (by simp [headerNames]), getObjVal_hash_headerObject, hk]

/-- In a valid view, the raw receipts of a canonical block after the lowest have its receipts root.

The root is that of the trie that keys each receipt by its index.

The receipts of the lowest block, of side blocks and of the pending block are inputs of the view.

So no root binds them. -/
theorem Valid.rawReceipts_root {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {i : Nat} (hi : i + 1 < v.canonical.length) :
    ∃ raws, v.canonical[i + 1].rawReceipts = .ok raws ∧
      indexedRoot raws = .ok v.canonical[i + 1].block.header.receiptRoot := by
  obtain ⟨hst, result, hbody, hreceipts, -⟩ := hv.follows i hi
  obtain ⟨run, -⟩ := stateTransition_steps hst
  -- The transition and the record ran the same body.
  obtain rfl : run.body = result := Except.ok.inj (run.bodyOk.symm.trans hbody)
  have hroot := receiptsRoot_of_runBody hbody run.outputChecksOk
  rw [hreceipts] at hroot
  obtain ⟨raws, hraws, hindexed⟩ := receiptsRoot_eq_ok_iff.mp hroot
  refine ⟨raws, ?_, hindexed⟩
  unfold BlockRecord.rawReceipts
  -- Each receipt encodes as the root saw it, so the getter reads the same bytes.
  have key : ∀ (l : List (TxType × Receipt v.canonical[i + 1].fork)) (out : List ByteArray),
      l.mapM (fun (type, r) => encodeReceipt type r) = .ok out →
      l.mapM (fun (type, receipt) => (encodeReceipt type receipt).mapError
        fun _ => BlockRecord.encodingError "receipt") = .ok out := by
    intro l
    induction l with
    | nil =>
      intro out h
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h ⊢
      exact h
    | cons x l ih =>
      intro out h
      obtain ⟨b, rest, hb, hrest, rfl⟩ := mapM_cons_ok.mp h
      exact mapM_cons_ok.mpr ⟨b, rest, mapError_ok_iff.mpr hb, ih _ hrest, rfl⟩
  exact key _ _ hraws

/-- In a valid view, take a parameter that resolves to a canonical block after the lowest.

The raw receipts that the getter returns have the receipts root of that block. -/
theorem Valid.rawReceipts_eq_ok {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal)
    {p : BlockParam} {i : Nat} (hi : i + 1 < v.canonical.length)
    (hp : v.resolve p = .ok (some v.canonical[i + 1])) {raws : List ByteArray}
    (h : v.rawReceipts p = .ok raws) :
    indexedRoot raws = .ok v.canonical[i + 1].block.header.receiptRoot := by
  obtain ⟨r, hr, hraws⟩ := ofBlockOrPruned_eq_ok.mp h
  obtain rfl : v.canonical[i + 1] = r := Option.some.inj (Except.ok.inj (hp.symm.trans hr))
  obtain ⟨raws', hraws', hroot⟩ := hv.rawReceipts_root hi
  obtain rfl : raws = raws' := Except.ok.inj (hraws.symm.trans hraws')
  exact hroot

/-- In a valid view, the raw block of a canonical block after the lowest decodes back.

It gives its body items, with each ommer at the fork that the chain activates at its number.

This needs every fork before Paris to activate by block number, as on mainnet. -/
theorem Valid.decode_rawBlock {v : ChainView} {checkSeal : Bool}
    -- The view is valid.
    (hv : v.Valid checkSeal)
    -- Every fork of the chain before Paris activates by block number.
    (hcfg : ∀ g a, (g, a) ∈ v.config.activations → g < .paris → ∃ k, a = .block k)
    -- A canonical block index after the lowest block of the view.
    {i : Nat} (hi : i + 1 < v.canonical.length)
    -- The raw block bytes returned for that canonical block.
    {raw : ByteArray} (h : v.canonical[i + 1].rawBlock = .ok raw) :
    -- Its body items encode and decode back under the block-number fork lookup of the chain.
    ∃ items, bodyItems v.canonical[i + 1].block = .ok items ∧
      Block.decode (fun n => (v.config.activeFork n 0).getD .frontier) raw = .ok items := by
  obtain ⟨hst, -⟩ := hv.follows i hi
  obtain ⟨run, -⟩ := stateTransition_steps hst
  refine BlockRecord.decode_rawBlock _ ?_ h
  intro ommer hm
  by_cases hp : v.canonical[i + 1].fork < .paris
  · obtain ⟨hact, hlt⟩ := validateOmmers_activeFork (checkBlock_validateOmmers hp run.checksOk)
      ommer hm
    have hz : v.config.activeFork ommer.2.number 0 = some ommer.1 :=
      ChainConfig.activeFork_of_le_time hact (Nat.zero_le _) (hcfg _ · · hlt)
    show ommer.1 = (v.config.activeFork ommer.2.number 0).getD .frontier
    rw [hz]
    rfl
  · rw [(checkBlock_paris hp run.checksOk).1] at hm
    cases hm

end ChainView

end EthLib.Execution.Rpc
