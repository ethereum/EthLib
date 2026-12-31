module

public import EthLib.Execution.Proofs.Blocks.Supply
public import EthLib.Execution.Proofs.Rpc.Receipt

/-!
# Proofs: recovering the change in ether supply from RPC receipts

EIP-1559 burns the base fee on charged gas, and EIP-4844 adds the blob fee.

From Glamsterdam, EIP-7778 and EIP-8037 separate header gas from charged gas.

EIP-8246 removes the other losses, and EIP-4895 credits withdrawals in Gwei.
-/

@[expose] public section

open EthLib.Base
open EthLib.Execution
open EthLib.Execution.Blocks
open EthLib.Execution.Evm
open EthLib.Execution.Transactions
open EthLib.Execution.Rpc
open EthLib.Execution.Rpc.ChainView

namespace EthLib.Execution.Rpc.ChainView

/-- Resolve a canonical block at index `i` by its own block number. -/
private theorem at_height {v : ChainView} {checkSeal : Bool} (valid : v.Valid checkSeal)
    {i : Nat} (hi : i < v.canonical.length) :
    v.resolve (.number v.canonical[i].block.header.number) = .ok (some v.canonical[i]) := by
  have head : v.head = v.canonical[v.canonical.length - 1] := v.head_eq_getElem
  obtain ⟨r, h⟩ := valid.resolve_number (n := v.canonical[i].block.header.number)
    (by rw [valid.number i hi]; omega)
    (by rw [head, valid.number, valid.number]; omega)
  obtain ⟨mem, number⟩ := resolve_number h
  obtain ⟨j, hj, eq⟩ := List.getElem_of_mem mem
  rw [← eq, valid.number, valid.number] at number
  have : j = i := by omega
  subst j
  rw [← eq] at h
  exact h

/-- Compute the blob fee in wei recorded on one receipt object. -/
private def blobWei (info : ReceiptInfo) : Nat :=
  (info.blob.map fun item => item.1 * item.2).getD 0

/-- Align receipt-object cumulative gas and blob fees with block receipts and transactions. -/
private theorem receipt_columns {r : BlockRecord} {config : ChainConfig}
    {infos : List ReceiptInfo} (ok : r.receiptInfos config = .ok infos)
    (regular : ∀ tx ∈ r.block.transactions, tx.type.since ≤ .glamsterdam) :
    infos.map (·.cumulativeGasUsed) = r.receipts.map (·.2.cumulativeGasUsed) ∧
    (infos.map blobWei).sum = (r.block.transactions.map calculateTotalBlobGas).sum *
      r.blobGasPrice config := by
  obtain ⟨count, num, atIndex⟩ := BlockRecord.receiptInfos_eq_ok ok
  constructor
  · apply List.ext_getElem (by simp [count])
    intro i hi _
    obtain ⟨tx, rc, _, rci, made⟩ := atIndex i (by simpa using hi)
    obtain ⟨item, get, rfl⟩ := Option.map_eq_some_iff.mp rci
    obtain ⟨_, ei⟩ := List.getElem?_eq_some_iff.mp get
    rw [List.getElem_map, List.getElem_map, ei, (BlockRecord.receiptInfo_eq_ok made).2.2.1]
  · rw [← sum_map_mul_right]
    apply congrArg List.sum
    apply List.ext_getElem (by simp [count, num])
    intro i hi _
    obtain ⟨tx, _, get, _, made⟩ := atIndex i (by simpa using hi)
    have since := regular tx (List.mem_of_getElem? get)
    obtain ⟨_, eq⟩ := List.getElem?_eq_some_iff.mp get
    rw [List.getElem_map, List.getElem_map, eq, blobWei, BlockRecord.receiptInfo_blob made]
    have zero : 0 = 0 * r.blobGasPrice config := (Nat.zero_mul _).symm
    have limit := Nat.not_succ_le_self Fork.glamsterdam.ctorIdx
    cases tx <;> solve_by_elim only [Eq.refl, zero, False.elim, limit, since]

/-- The last receipt cumulative gas equals the output cumulative gas through Glamsterdam. -/
private theorem last_gas {fork : Fork} {env : BlockEnvironment fork}
    {body : BodyState} {txs : List Transaction} {out : BodyOutput fork}
    (regular : ∀ tx ∈ txs, tx.type.since ≤ .glamsterdam)
    (run : applyTransactions env body txs = .ok out) :
    (out.receipts.map (·.2.cumulativeGasUsed)).getLast?.getD 0 = out.cumulativeGasUsed := by
  rw [applyTransactions_unfold] at run
  refine foldlM_ok_invariant_of_mem (fun b : BodyOutput fork =>
    (b.receipts.map (·.2.cumulativeGasUsed)).getLast?.getD 0 = b.cumulativeGasUsed) ?_ rfl run
  rintro before ⟨tx, k⟩ after mem _ step
  -- EIP-8141 frames only enter after the forks considered here.
  have reg := regular _ (List.fst_mem_of_mem_zipIdx mem)
  have h : applyTransaction env k before tx = .ok after := by
    have limit := Nat.not_succ_le_self Fork.glamsterdam.ctorIdx
    cases tx <;> solve_by_elim only [step, False.elim, limit, reg]
  obtain ⟨_, _, added⟩ := applyTransaction_receipts h
  rw [added, List.map_append, List.map_singleton, List.getLast?_concat]
  rfl

/-- Compute the base and blob fees burned by a block from its receipt objects. -/
private def burned (r : BlockRecord) (infos : List ReceiptInfo) : Nat :=
  (infos.map (·.gasUsed)).sum * r.baseFee + (infos.map blobWei).sum

/-- Relate one block supply change to the fees read from its RPC receipts. -/
private theorem step {v : ChainView} {checkSeal : Bool}
    -- The canonical chain consists of accepted transitions.
    (valid : v.Valid checkSeal)
    -- Index `i + 1` is a canonical block after the opening block.
    {i : Nat} (hi : i + 1 < v.canonical.length)
    -- The block fork is at or before Glamsterdam.
    (upto : v.canonical[i + 1].fork ≤ .glamsterdam) :
    -- The block at index `i + 1`.
    let r := v.canonical[i + 1]
    -- Looking up the block by number returns its receipts.
    ∃ infos, v.blockReceipts (.number r.block.header.number) = .ok (some infos) ∧
      -- Before Glamsterdam, receipt gas matches the header gas used.
      (r.fork < .glamsterdam → (infos.map (·.gasUsed)).sum = r.block.header.gasUsed) ∧
      -- Closing supply plus burned fees is at most opening supply plus created wei.
      r.postState.supply + burned r infos ≤ v.canonical[i].postState.supply + createdWei r.block ∧
      -- From Glamsterdam onward, the balance is exact.
      (.glamsterdam ≤ r.fork → r.postState.supply + burned r infos =
        v.canonical[i].postState.supply + createdWei r.block) := by
  let r := v.canonical[i + 1]
  obtain ⟨infos, ok⟩ := valid.exists_receiptInfos hi
  refine ⟨infos, ?_, ?_⟩
  · rw [blockReceipts_of_resolve (at_height valid hi), ok]
    rfl
  obtain ⟨transition, result, body, receipts, -⟩ := valid.follows i hi
  obtain ⟨hashes, output, losses, history, run, cert, supply⟩ :=
    stateTransition_supply_eq transition
  obtain ⟨_, hashEq, runEq, -⟩ := runBody_eq_ok.mp body
  cases Except.ok.inj (hashEq.symm.trans history)
  have sameReceipts : output.receipts = r.receipts := by
    rw [← Except.ok.inj (runEq.symm.trans run)]
    exact receipts
  have regular : ∀ tx ∈ r.block.transactions, tx.type.since ≤ .glamsterdam :=
    fun tx mem => Nat.le_trans (stateTransition_type_since_le transition tx mem) upto
  obtain ⟨cumulative, blobs⟩ := receipt_columns ok regular
  obtain ⟨txRun, out⟩ := applyBody_steps run
  have gas := valid.sum_gasUsed hi ok
  rw [cumulative, ← sameReceipts, out] at gas
  have g := gas.trans (last_gas (out := txRun.txs) regular txRun.txsOk)
  refine ⟨?_, ?_⟩
  · intro old
    obtain ⟨checked, -⟩ := stateTransition_steps transition
    have same := Except.ok.inj (checked.bodyOk.symm.trans body)
    have checks := checked.outputChecksOk
    rw [same, Except.ok.inj (runEq.symm.trans run), out] at checks
    have gasHeader := (of_outputChecks checks).1
    change txRun.txs.gas.gasUsed = r.block.header.gasUsed at gasHeader
    rw [BlockGas.gasUsed, applyTransactions_state_of_lt old txRun.txsOk,
      applyTransactions_execution_of_lt old txRun.txsOk, Nat.max_eq_left (Nat.zero_le _)]
      at gasHeader
    exact g.trans gasHeader
  rw [out, burnedWei] at supply
  have combined : r.postState.supply + burned r infos + losses.total =
      v.canonical[i].postState.supply + createdWei r.block := by
    unfold burned
    rw [g, blobs, ← applyTransactions_blob_eq_sum txRun.txsOk]
    exact supply
  constructor
  · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq combined)
  · intro glam
    rwa [cert.total_eq_zero_of_glamsterdam glam, Nat.add_zero] at combined

/-- Slice the `k` canonical blocks following index `i`. -/
private def segment (v : ChainView) (i k : Nat) : List BlockRecord :=
  (v.canonical.drop (i + 1)).take k

/-- Append one canonical block when extending a segment by one. -/
private theorem grow {v : ChainView} {i k : Nat} (hi : i + k + 1 < v.canonical.length) :
    segment v i (k + 1) = segment v i k ++ [v.canonical[i + k + 1]] := by
  have hk : k < (v.canonical.drop (i + 1)).length := by rw [List.length_drop]; omega
  unfold segment
  rw [List.take_succ_eq_append_getElem hk, List.getElem_drop]
  simp [show i + 1 + k = i + k + 1 by omega]

/-- Read the base and blob fees burned by a block from its RPC receipt lookup. -/
private def billed (v : ChainView) (r : BlockRecord) : Nat :=
  burned r ((v.blockReceipts (.number r.block.header.number)).toOption.join.getD [])

/-- Compute the ether created by a block. -/
private def created (r : BlockRecord) : Nat := createdWei r.block

/-- Accumulate receipt availability and supply balance across `k` consecutive blocks. -/
private theorem interval {v : ChainView} {checkSeal : Bool}
    -- The canonical chain consists of accepted transitions.
    (valid : v.Valid checkSeal)
    -- Index `i + k` stays inside the canonical chain.
    {i k : Nat} (hi : i + k < v.canonical.length)
    -- Every block in the slice is at or before Glamsterdam.
    (upto : ∀ r ∈ segment v i k, r.fork ≤ .glamsterdam) :
    -- Every block in the slice returns its RPC receipts by number.
    (∀ r ∈ segment v i k, ∃ infos,
      v.blockReceipts (.number r.block.header.number) = .ok (some infos) ∧
        (r.fork < .glamsterdam → (infos.map (·.gasUsed)).sum = r.block.header.gasUsed)) ∧
    -- Closing supply plus receipt fees is at most opening supply plus created wei.
    (v.canonical[i + k].postState.supply + ((segment v i k).map (billed v)).sum ≤
      v.canonical[i].postState.supply + ((segment v i k).map created).sum) ∧
    -- When every block is at or after Glamsterdam, the balance is exact.
    ((∀ r ∈ segment v i k, .glamsterdam ≤ r.fork) →
      v.canonical[i + k].postState.supply + ((segment v i k).map (billed v)).sum =
      v.canonical[i].postState.supply + ((segment v i k).map created).sum) := by
  induction k with
  | zero => simp [segment]
  | succ k ih =>
    have endIndex : i + k + 1 < v.canonical.length := hi
    have oldIndex : i + k < v.canonical.length := by omega
    rw [grow endIndex] at upto ⊢
    simp only [List.forall_mem_append, List.forall_mem_singleton, List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton] at upto ⊢
    obtain ⟨oldReceipts, le, eq⟩ := ih oldIndex upto.1
    obtain ⟨infos, someInfos, oldHeader, bound, exactFee⟩ := step valid endIndex upto.2
    have use : billed v v.canonical[i + k + 1] = burned v.canonical[i + k + 1] infos := by
      rw [billed, someInfos]
      rfl
    refine ⟨⟨oldReceipts, infos, someInfos, oldHeader⟩, ?_, ?_⟩
    · rw [use]
      unfold created at le ⊢
      simp only [← Nat.add_assoc i k 1]
      omega
    · rintro ⟨previous, last⟩
      rw [use]
      have previousExact := eq previous
      have lastExact := exactFee last
      unfold created at previousExact ⊢
      simp only [← Nat.add_assoc i k 1]
      omega

/-- Compute the withdrawal amount in wei for a block from Shapella onward. -/
private def withdrawals (r : BlockRecord) : Nat :=
  if h : .shapella ≤ r.fork then withdrawnWei (r.block.withdrawals h) else 0

/-- From Glamsterdam onward, ether creation equals withdrawals. -/
private theorem created_eq_withdrawals (xs : List BlockRecord)
    (glam : ∀ r ∈ xs, .glamsterdam ≤ r.fork) :
    xs.map created = xs.map withdrawals := by
  apply List.map_congr_left
  intro r hr
  have paris : .paris ≤ r.fork :=
    Nat.le_trans (by decide : Fork.paris ≤ Fork.glamsterdam) (glam r hr)
  simp only [created, createdWei, rewardWei, paris, ↓reduceIte, Nat.add_zero, withdrawals]

/-- Total base and blob fees read from RPC block receipts across a list of canonical blocks. -/
def receiptFees (v : ChainView) (blocks : List BlockRecord) : Nat :=
  (blocks.map fun r =>
    let infos := (v.blockReceipts (.number r.block.header.number)).toOption.join.getD []
    (infos.map (·.gasUsed)).sum * r.baseFee +
      (infos.map fun info => (info.blob.map fun item => item.1 * item.2).getD 0).sum).sum

/-- Each canonical block through Glamsterdam returns its RPC receipts by number.

Before Glamsterdam, the sum of receipt gas used equals the block header gas used. -/
theorem Valid.blockReceipts_gasUsed_sum {v : ChainView} {checkSeal : Bool}
    -- The canonical chain consists of accepted transitions after its lowest block.
    (valid : v.Valid checkSeal)
    -- Start after block `i` and take `k` following blocks.
    {i k : Nat} (hi : i + k < v.canonical.length)
    -- Every block in the slice is at or before Glamsterdam.
    (upto : ∀ r ∈ (v.canonical.drop (i + 1)).take k, r.fork ≤ .glamsterdam)
    -- Any block in the slice.
    {r : BlockRecord} (hr : r ∈ (v.canonical.drop (i + 1)).take k) :
    -- Looking up the block by number succeeds and returns its receipt objects.
    ∃ infos, v.blockReceipts (.number r.block.header.number) = .ok (some infos) ∧
      -- Before Glamsterdam, the sum of receipt gas matches the header gas used.
      (r.fork < .glamsterdam → (infos.map (·.gasUsed)).sum = r.block.header.gasUsed) :=
  (interval valid hi upto).1 r hr

/-- Through Glamsterdam, supply plus receipt fees stays at most opening supply plus issuance. -/
theorem Valid.supply_add_receiptFees_le {v : ChainView} {checkSeal : Bool}
    -- The canonical chain consists of accepted transitions after its lowest block.
    (valid : v.Valid checkSeal)
    -- Start after block `i` and take `k` following blocks.
    (i k : Nat) (hi : i + k < v.canonical.length)
    -- Every block in the slice is at or before Glamsterdam.
    (upto : ∀ r ∈ (v.canonical.drop (i + 1)).take k, r.fork ≤ .glamsterdam) :
    -- The `k` canonical blocks following index `i`.
    let blocks := (v.canonical.drop (i + 1)).take k
    -- The opening record at index `i`.
    let start := v.canonical[i]'(Nat.lt_of_le_of_lt (Nat.le_add_right i k) hi)
    -- Closing supply plus receipt-burned fees is at most opening supply plus created wei.
    v.canonical[i + k].postState.supply + v.receiptFees blocks ≤
      start.postState.supply + (blocks.map fun r => createdWei r.block).sum :=
  (interval valid hi upto).2.1

/-- Over Glamsterdam blocks, supply plus receipt fees equals opening supply plus withdrawals. -/
theorem Valid.supply_add_receiptFees_eq {v : ChainView} {checkSeal : Bool}
    -- The canonical chain consists of accepted transitions after its lowest block.
    (valid : v.Valid checkSeal)
    -- Start after block `i` and take `k` following blocks.
    (i k : Nat) (hi : i + k < v.canonical.length)
    -- Every block in the slice is at or before Glamsterdam.
    (upto : ∀ r ∈ (v.canonical.drop (i + 1)).take k, r.fork ≤ .glamsterdam)
    -- Every block in the slice is at or after Glamsterdam.
    (glam : ∀ r ∈ (v.canonical.drop (i + 1)).take k, .glamsterdam ≤ r.fork) :
    -- The `k` canonical blocks following index `i`.
    let blocks := (v.canonical.drop (i + 1)).take k
    -- The opening record at index `i`.
    let start := v.canonical[i]'(Nat.lt_of_le_of_lt (Nat.le_add_right i k) hi)
    -- Closing supply plus receipt-burned fees equals opening supply plus withdrawals in wei.
    v.canonical[i + k].postState.supply + v.receiptFees blocks =
      start.postState.supply + (blocks.map fun r =>
        if h : .shapella ≤ r.fork then withdrawnWei (r.block.withdrawals h) else 0).sum := by
  have eq := (interval valid hi upto).2.2 glam
  rw [created_eq_withdrawals (segment v i k) glam] at eq
  exact eq

end EthLib.Execution.Rpc.ChainView
