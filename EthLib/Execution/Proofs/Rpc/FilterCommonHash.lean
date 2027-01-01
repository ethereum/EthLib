module

public import EthLib.Execution.Proofs.Blocks.Roots
public import EthLib.Execution.Proofs.Rpc.Filter

/-!
# Proofs: a common canonical block hash fixes log ranges across valid views

Take two valid RPC views with one chain configuration and one shared canonical checkpoint hash.

Take a numeric range that ends at or before that checkpoint and starts above both lowest blocks.

Both views return the same ordered logs for it, or a search names a Keccak-256 collision.

The search reads the canonical records of both views that share a hash.
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Serialization.Rlp (Codec RlpError)

namespace BlockRecord

/-- The first Keccak-256 collision of two records, in their headers, transactions or receipts. -/
def findCollision (r s : BlockRecord) : Option (ByteArray × ByteArray) :=
  -- The two header encodings, when they differ and share one hash, even at two forks.
  (do
    let x ← (Codec.encode r.block.header).toOption
    let y ← (Codec.encode s.block.header).toOption
    if x ≠ y ∧ keccak256 x = keccak256 y then some (x, y) else none).or <|
  -- Otherwise, a collision in the proofs of the two transaction lists.
  (do
    let xs ← (r.block.transactions.mapM encodeTransaction).toOption
    let ys ← (s.block.transactions.mapM encodeTransaction).toOption
    findIndexedCollision keccak256 xs ys).or <|
  -- Otherwise, a collision in the proofs of the two receipt lists.
  (do
    let xs ← (r.receipts.mapM fun (p : TxType × Receipt r.fork) =>
      encodeReceipt p.1 p.2).toOption
    let ys ← (s.receipts.mapM fun (p : TxType × Receipt s.fork) =>
      encodeReceipt p.1 p.2).toOption
    findIndexedCollision keccak256 xs ys)

/-- Every pair that the search returns is a Keccak-256 collision. -/
theorem findCollision_valid {r s : BlockRecord} {pair : ByteArray × ByteArray}
    (found : r.findCollision s = some pair) : IsCollision keccak256 pair := by
  simp only [findCollision, Option.or_eq_some_iff, bind, Option.bind_eq_some_iff] at found
  rcases found with ⟨x, -, y, -, found⟩ |
    ⟨-, ⟨xs, -, ys, -, found⟩ | ⟨-, xs, -, ys, -, found⟩⟩
  · split at found
    · cases found
      assumption
    · cases found
  · exact findIndexedCollision_valid _ found
  · exact findIndexedCollision_valid _ found

/-- A record compared with itself has no collision. -/
theorem findCollision_self (r : BlockRecord) : r.findCollision r = none := by
  simp only [findCollision, Option.or_eq_none_iff, bind, Option.bind_eq_none_iff]
  refine ⟨fun a ha b hb => ?_, fun xs hx ys hy => ?_, fun xs hx ys hy => ?_⟩
  · obtain rfl := Option.some.inj (ha.symm.trans hb)
    simp
  · obtain rfl := Option.some.inj (hx.symm.trans hy)
    exact findIndexedCollision_self _ _
  · obtain rfl := Option.some.inj (hx.symm.trans hy)
    exact findIndexedCollision_self _ _

/-- Without a collision, equal hashes give equal encodings and no indexed collision. -/
private theorem checks_of_findCollision_none {r s : BlockRecord}
    -- The record search finds no collision for this pair.
    (absent : r.findCollision s = none) :
    -- Two header encodings with one hash are equal.
    (∀ x y, Codec.encode r.block.header = .ok x → Codec.encode s.block.header = .ok y →
      keccak256 x = keccak256 y → x = y) ∧
    -- The transaction proofs have no indexed collision.
    (∀ xs ys, r.block.transactions.mapM encodeTransaction = .ok xs →
      s.block.transactions.mapM encodeTransaction = .ok ys →
      findIndexedCollision keccak256 xs ys = none) ∧
    -- The receipt proofs have no indexed collision.
    (∀ xs ys, r.receipts.mapM (fun p => encodeReceipt p.1 p.2) = .ok xs →
      s.receipts.mapM (fun p => encodeReceipt p.1 p.2) = .ok ys →
      findIndexedCollision keccak256 xs ys = none) := by
  simp only [findCollision, Option.or_eq_none_iff, bind, Option.bind_eq_none_iff] at absent
  obtain ⟨headers, txs, receipts⟩ := absent
  refine ⟨fun x y hx hy hash => Classical.byContradiction fun ne => ?_,
    fun xs ys hx hy => txs xs (by rw [hx]; rfl) ys (by rw [hy]; rfl),
    fun xs ys hx hy => receipts xs (by rw [hx]; rfl) ys (by rw [hy]; rfl)⟩
  have := headers x (by rw [hx]; rfl) y (by rw [hy]; rfl)
  simp [ne, hash] at this

end BlockRecord

namespace ChainView

/-- The first collision of two canonical records with one hash, one record from each view. -/
def findCollision (v w : ChainView) : Option (ByteArray × ByteArray) :=
  v.canonical.findSome? fun r =>
    w.canonical.findSome? fun s => if r.hash = s.hash then r.findCollision s else none

/-- Every pair that the search returns is a Keccak-256 collision. -/
theorem findCollision_valid {v w : ChainView} {pair : ByteArray × ByteArray}
    (found : v.findCollision w = some pair) : IsCollision keccak256 pair := by
  obtain ⟨r, -, inner⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨s, -, step⟩ := List.exists_of_findSome?_eq_some inner
  split at step
  · exact BlockRecord.findCollision_valid step
  · cases step

/-- Without a collision, the record search finds nothing for two canonical records with one hash. -/
private theorem findCollision_none {v w : ChainView} (absent : v.findCollision w = none)
    {r s : BlockRecord} (hr : r ∈ v.canonical) (hs : s ∈ w.canonical) (same : r.hash = s.hash) :
    r.findCollision s = none := by
  have inner := List.findSome?_eq_none_iff.mp absent r hr
  have step := List.findSome?_eq_none_iff.mp inner s hs
  simpa only [same, ↓reduceIte] using step

/-- When the indexed search finds no collision, a root binding disjunction gives its first case. -/
private theorem of_binding {u v : Except RlpError (List ByteArray)} {P : Prop}
    (check : ∀ xs ys, u = .ok xs → v = .ok ys → findIndexedCollision keccak256 xs ys = none)
    (binding : P ∨ ∃ xs ys pair, u = .ok xs ∧ v = .ok ys ∧
      findIndexedCollision keccak256 xs ys = some pair ∧ IsCollision keccak256 pair) : P := by
  rcases binding with h | ⟨xs, ys, pair, hu, hv, found, -⟩
  · exact h
  · rw [check xs ys hu hv] at found
    contradiction

/-- A record that follows a chain is at its header's active fork and holds its two roots. -/
private theorem roots_of_follows {chain : BlockChain} {c : Bool} {r : BlockRecord}
    (h : Follows chain c r) :
    chain.config.activeFork r.block.header.number r.block.header.timestamp.toNat = some r.fork ∧
    transactionsRoot r.block.transactions = .ok r.block.header.transactionsRoot ∧
    receiptsRoot r.receipts = .ok r.block.header.receiptRoot := by
  obtain ⟨step, out, body, receipts, -⟩ := h
  obtain ⟨run, -⟩ := stateTransition_steps step
  obtain rfl := Except.ok.inj (body.symm.trans run.bodyOk)
  refine ⟨run.activeOk, transactionsRoot_of_runBody run.bodyOk run.outputChecksOk, ?_⟩
  rw [← receipts]
  exact receiptsRoot_of_runBody run.bodyOk run.outputChecksOk

/-- One hash fixes height and parent, and for two records that follow chains, the receipts. -/
private theorem agree_of_hash_eq {r s : BlockRecord}
    -- Both stored hashes are the hashes of their headers.
    (hr : r.block.header.hash = .ok r.hash) (hs : s.block.header.hash = .ok s.hash)
    -- The hashes coincide and the record search finds no collision for this pair.
    (same : r.hash = s.hash) (check : r.findCollision s = none) :
    -- Height and parent agree without any assumption on how the records were obtained.
    r.block.header.number = s.block.header.number ∧
    r.block.header.parentHash = s.block.header.parentHash ∧
    -- For two records that follow chains with one configuration, the receipt objects agree.
    ∀ {c d : BlockChain} {x y : Bool}, Follows c x r → Follows d y s →
      c.config = d.config → r.receiptInfos c.config = s.receiptInfos d.config := by
  obtain ⟨headerCheck, txCheck, receiptCheck⟩ := BlockRecord.checks_of_findCollision_none check
  obtain ⟨u, hu, ku⟩ := Header.hash_eq_ok_iff.mp hr
  obtain ⟨v, hv, kv⟩ := Header.hash_eq_ok_iff.mp hs
  obtain rfl := headerCheck u v hu hv (ku.trans (same.trans kv.symm))
  obtain ⟨num, time, parent⟩ := Header.number_timestamp_parentHash_of_encode_eq hu hv
  refine ⟨num, parent, ?_⟩
  intro c d x y fr fs cfg
  obtain ⟨activeR, tr, rr⟩ := roots_of_follows fr
  obtain ⟨activeS, ts, rs⟩ := roots_of_follows fs
  rw [cfg, num, time, activeS] at activeR
  have fork := Option.some.inj activeR
  -- Once the forks agree, both the headers and the typed receipt lists have a common type.
  cases r
  cases s
  dsimp only at fork
  cases fork
  dsimp only at hu hv tr rr ts rs same
  have headers := Codec.encode_injective hu hv
  rw [headers] at tr rr
  have txs := of_binding txCheck (transactionsRoot_binding tr ts)
  have receipts := of_binding receiptCheck (receiptsRoot_binding rr rs)
  dsimp only at txs receipts
  simp only [BlockRecord.receiptInfos, cfg, txs, receipts]
  split
  · refine congrFun (congrFun (congrFun (congrFun ?_ _) _) _) _
    funext index before firstLog pairs
    induction pairs generalizing index before firstLog with
    | nil => rfl
    | cons p pairs ih =>
      cases p
      simp only [BlockRecord.receiptInfosFrom, ih, BlockRecord.receiptInfo,
        BlockRecord.transactionInfo, BlockRecord.blobGasPrice, BlockRecord.baseFee,
        BlockRecord.logInfos, headers, same]
  · rfl

/-- Membership of a block number in an inclusive numeric range. -/
private abbrev inRange (lo hi : Nat) (r : BlockRecord) : Bool :=
  lo ≤ r.block.header.number && r.block.header.number ≤ hi

/-- When the block at an index is below the lower bound, no block up to it is selected. -/
private theorem filter_take_eq_nil_of_below {v : ChainView} {c : Bool} (hv : v.Valid c)
    {i lo hi : Nat} (li : i < v.canonical.length)
    (below : v.canonical[i].block.header.number < lo) :
    (v.canonical.take (i + 1)).filter (inRange lo hi) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp hr
  rw [hv.number i li] at below
  simp only [inRange, hv.number, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Two canonical records with one hash have one height and give the same in-range receipts. -/
private theorem receiptInfos_prefix_eq {v w : ChainView} {cv cw : Bool} (hv : v.Valid cv)
    (hw : w.Valid cw)
    -- The views use one chain configuration.
    (cfg : v.config = w.config)
    -- The record search finds no collision between canonical records with one hash.
    (absent : ∀ r ∈ v.canonical, ∀ s ∈ w.canonical, r.hash = s.hash →
      r.findCollision s = none)
    {lo hi : Nat}
    -- Both lists retain a predecessor for every selected block.
    (left : v.lowest.block.header.number < lo) (right : w.lowest.block.header.number < lo)
    -- The checkpoints may occupy different positions.
    {i j : Nat} (li : i < v.canonical.length) (lj : j < w.canonical.length)
    -- The records at those positions have one hash.
    (same : v.canonical[i].hash = w.canonical[j].hash) :
    -- They have one height, and the in-range blocks up to them give the same receipt objects.
    v.canonical[i].block.header.number = w.canonical[j].block.header.number ∧
    ∃ infos, ((v.canonical.take (i + 1)).filter (inRange lo hi)).mapM (·.receiptInfos v.config) =
        .ok infos ∧
      ((w.canonical.take (j + 1)).filter (inRange lo hi)).mapM (·.receiptInfos w.config) =
        .ok infos := by
  -- Walk back in lockstep by hash, not by absolute index in either retained list.
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    have ha := List.getElem_mem li
    have hb := List.getElem_mem lj
    obtain ⟨num, parent, eqInfos⟩ := agree_of_hash_eq (hv.hash _ (List.mem_append_left _ ha))
      (hw.hash _ (List.mem_append_left _ hb)) same (absent _ ha _ hb same)
    refine ⟨num, ?_⟩
    by_cases below : v.canonical[i].block.header.number < lo
    · rw [filter_take_eq_nil_of_below hv li below,
        filter_take_eq_nil_of_below hw lj (num ▸ below)]
      exact ⟨[], rfl, rfl⟩
    have ni := hv.number i li
    have nj := hw.number j lj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := i) (by omega)
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := j) (by omega)
    rw [hv.parentHash k li, hw.parentHash l lj] at parent
    obtain ⟨-, infos, pv, pw⟩ := ih k (Nat.lt_succ_self k) (by omega) (j := l) (by omega) parent
    have select : inRange lo hi v.canonical[k + 1] = inRange lo hi w.canonical[l + 1] := by
      simp only [inRange, num]
    rw [List.take_succ_eq_append_getElem li, List.take_succ_eq_append_getElem lj,
      List.filter_append, List.filter_append, List.filter_cons, List.filter_cons,
      List.filter_nil, select]
    cases inRange lo hi w.canonical[l + 1] with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact ⟨infos, pv, pw⟩
    | true =>
      have equal : v.canonical[k + 1].receiptInfos v.config =
          w.canonical[l + 1].receiptInfos w.config :=
        eqInfos (hv.follows k li) (hw.follows l lj) cfg
      obtain ⟨row, ok⟩ := hv.exists_receiptInfos li
      simp only [↓reduceIte, List.mapM_append, pv, pw, List.mapM_cons, List.mapM_nil,
        ← equal, ok, bind, Except.bind, pure, Except.pure]
      exact ⟨infos ++ [row], rfl, rfl⟩

/-- A numeric range ending at or before a canonical checkpoint selects only from its prefix. -/
private theorem filterBlocks_range_eq_take {v : ChainView} {c : Bool} (hv : v.Valid c)
    {lo hi i : Nat} (li : i < v.canonical.length) (low : v.lowest.block.header.number < lo)
    (order : lo ≤ hi) (top : hi ≤ v.canonical[i].block.header.number) :
    v.filterBlocks (.range (some (.number lo)) (some (.number hi))) =
      .ok ((v.canonical.take (i + 1)).filter (inRange lo hi)) := by
  rw [hv.number i li] at top
  have high : hi ≤ v.head.block.header.number := by
    rw [head_eq_getElem, hv.number]
    simp only [headIndex]
    omega
  refine filterBlocks_range_eq_ok_iff.mpr ⟨lo, hi, rfl, rfl, Nat.le_of_lt low, order, high, ?_⟩
  -- The view may continue past the checkpoint, but none of that suffix is selected.
  have tail : (v.canonical.drop (i + 1)).filter (inRange lo hi) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.mem_drop_iff_getElem.mp hr
    simp only [inRange, hv.number, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have h := congrArg (List.filter (inRange lo hi)) (List.take_append_drop (i + 1) v.canonical)
  rwa [List.filter_append, tail, List.append_nil] at h

/-- A common canonical hash fixes every numeric log range above both lowest blocks through it. -/
theorem getLogs_range_eq_of_common_hash {v w : ChainView} {cv cw : Bool}
    -- Both views are valid.
    (hv : v.Valid cv) (hw : w.Valid cw)
    -- Both views use the same chain configuration.
    (cfg : v.config = w.config)
    -- The two canonical checkpoints have one hash.
    {a b : BlockRecord} (ha : a ∈ v.canonical) (hb : b ∈ w.canonical) (same : a.hash = b.hash)
    -- The filter asks for blocks `lo` through `hi` by number, both included.
    {f : Filter} {lo hi : Nat} (mode : f.blocks = .range (some (.number lo)) (some (.number hi)))
    -- The range starts above each lowest block, whose receipts no transition checks.
    (left : v.lowest.block.header.number < lo) (right : w.lowest.block.header.number < lo)
    -- The range is ordered and ends no later than the checkpoint.
    (order : lo ≤ hi) (top : hi ≤ a.block.header.number) :
    -- Case 1: both queries succeed with exactly the same ordered list of log objects.
    (∃ logs, v.getLogs f = .ok logs ∧ w.getLogs f = .ok logs) ∨
      -- Case 2: the search over canonical records with one hash returns a Keccak-256 collision.
      ∃ pair, v.findCollision w = some pair ∧ IsCollision keccak256 pair := by
  cases found : v.findCollision w with
  | some pair => exact .inr ⟨pair, rfl, findCollision_valid found⟩
  | none =>
    left
    obtain ⟨i, li, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨j, lj, rfl⟩ := List.mem_iff_getElem.mp hb
    obtain ⟨num, infos, pv, pw⟩ := receiptInfos_prefix_eq hv hw cfg
      (fun _ hr _ hs same => findCollision_none found hr hs same) left right li lj same
      (hi := hi)
    have bv := filterBlocks_range_eq_take hv li left order top
    have bw := filterBlocks_range_eq_take hw lj right order (num ▸ top)
    rw [← mode] at bv bw
    exact ⟨_, getLogs_eq bv pv, getLogs_eq bw pw⟩

end ChainView

end EthLib.Execution.Rpc
