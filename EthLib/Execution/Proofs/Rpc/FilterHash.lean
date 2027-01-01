module

public import EthLib.Execution.Proofs.Blocks.Roots
public import EthLib.Execution.Proofs.Rpc.Filter

/-!
# Proofs: a common canonical block hash fixes log ranges across valid views

Take two valid RPC views with one chain configuration and one shared canonical checkpoint hash.

Suppose finite Keccak-256 non-collision checks pass for every equal-hash canonical pair.

Then both views return the same ordered logs for any retained numeric range up to that checkpoint.
-/

@[expose] public section

namespace EthLib.Execution.Rpc.ChainView

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Serialization.Rlp (Codec RlpError)

/-- No indexed Keccak-256 collision exists between two encoded lists. -/
private abbrev NoPair (u v : Except RlpError (List ByteArray)) : Prop :=
  ∀ xs ∈ u.toOption, ∀ ys ∈ v.toOption, findIndexedCollision keccak256 xs ys = none

/-- Finite Keccak-256 non-collision checks for one pair of block records. -/
private abbrev Checked (r s : BlockRecord) : Prop :=
  (∀ x ∈ (Codec.encode r.block.header).toOption, ∀ y ∈ (Codec.encode s.block.header).toOption,
    ¬ IsCollision keccak256 (x, y)) ∧
  NoPair (r.block.transactions.mapM encodeTransaction)
    (s.block.transactions.mapM encodeTransaction) ∧
  NoPair (r.receipts.mapM fun p => encodeReceipt p.1 p.2)
    (s.receipts.mapM fun p => encodeReceipt p.1 p.2)

/-- Discharge the collision disjunct of an indexed root binding theorem. -/
private theorem of_binding {u v : Except RlpError (List ByteArray)} {P : Prop} (check : NoPair u v)
    (binding : P ∨ ∃ xs ys pair, u = .ok xs ∧ v = .ok ys ∧
      findIndexedCollision keccak256 xs ys = some pair ∧ IsCollision keccak256 pair) : P := by
  rcases binding with h | ⟨xs, ys, pair, rfl, rfl, found, -⟩
  · exact h
  · rw [check xs rfl ys rfl] at found
    contradiction

/-- The first fifteen header fields have fixed positions even across different forks. -/
private theorem headerFields {f g : Fork} {a : Header f} {b : Header g}
    (items : Codec.toItem a = Codec.toItem b) :
    a.number = b.number ∧ a.timestamp = b.timestamp ∧ a.parentHash = b.parentHash := by
  rw [Header.toItem_eq, Header.toItem_eq] at items
  have fields := EthLib.Serialization.Rlp.Item.list.inj items
  exact ⟨Codec.toItem_injective (Option.some.inj (congrArg (·[8]?) fields)),
    Codec.toItem_injective (Option.some.inj (congrArg (·[11]?) fields)),
    Codec.toItem_injective (Option.some.inj (congrArg (·[0]?) fields))⟩

/-- A record following a chain commits to its fork, transactions root and receipts root. -/
private theorem commitments {chain : BlockChain} {c : Bool} {r : BlockRecord}
    (h : Follows chain c r) :
    chain.config.activeFork r.block.header.number r.block.header.timestamp.toNat = some r.fork ∧
    transactionsRoot r.block.transactions = .ok r.block.header.transactionsRoot ∧
    receiptsRoot r.receipts = .ok r.block.header.receiptRoot := by
  obtain ⟨step, out, body, receipts, -⟩ := h
  obtain ⟨run, -⟩ := stateTransition_steps step
  obtain rfl := Except.ok.inj (body.symm.trans run.bodyOk)
  obtain ⟨_, -, -, roots⟩ := runBody_eq_ok.mp run.bodyOk
  refine ⟨run.activeOk, ?_, ?_⟩
  · rw [outputRoots_transactions roots, outputChecks_transactions run.outputChecksOk]
  · rw [← receipts]
    exact receiptsRoot_of_runBody run.bodyOk run.outputChecksOk

/-- The hash fixes the link to the parent, and above the lowest block it fixes the receipts. -/
private theorem agreement {r s : BlockRecord}
    -- Both stored hashes are the hashes of their headers.
    (hr : r.block.header.hash = .ok r.hash) (hs : s.block.header.hash = .ok s.hash)
    -- The hashes coincide and the three checks pass for this pair.
    (same : r.hash = s.hash) (check : Checked r s) :
    -- Height and parent agree without any assumption on how the records were obtained.
    r.block.header.number = s.block.header.number ∧
    r.block.header.parentHash = s.block.header.parentHash ∧
    -- For two checked transitions on the same config, the receipt objects agree too.
    ∀ {c d : BlockChain} {x y : Bool}, Follows c x r → Follows d y s →
      c.config = d.config → r.receiptInfos c.config = s.receiptInfos d.config := by
  obtain ⟨u, hu, ku⟩ := Header.hash_eq_ok_iff.mp hr
  obtain ⟨v, hv, kv⟩ := Header.hash_eq_ok_iff.mp hs
  have bytes : u = v := Classical.byContradiction fun ne =>
    check.1 u (by rw [hu]; rfl) v (by rw [hv]; rfl) ⟨ne, ku.trans (same.trans kv.symm)⟩
  subst v
  have items := EthLib.Serialization.Rlp.encode_injective (Codec.toItem r.block.header)
    (Codec.toItem s.block.header) u hu hv
  obtain ⟨num, time, parent⟩ := headerFields items
  refine ⟨num, parent, ?_⟩
  intro c d x y fr fs cfg
  obtain ⟨activeR, tr, rr⟩ := commitments fr
  obtain ⟨activeS, ts, rs⟩ := commitments fs
  rw [cfg, num, time, activeS] at activeR
  have fork := Option.some.inj activeR
  -- Once the forks agree, both the headers and the typed receipt lists have a common type.
  cases r
  cases s
  dsimp only at fork
  cases fork
  dsimp only at items tr rr ts rs same
  have headers := Codec.toItem_injective items
  rw [headers] at tr rr
  have txs := of_binding check.2.1 (transactionsRoot_binding tr ts)
  have receipts := of_binding check.2.2 (receiptsRoot_binding rr rs)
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

/-- No block at or before a height below the lower bound is selected. -/
private theorem belowRange {v : ChainView} {c : Bool} (hv : v.Valid c) {i lo hi : Nat}
    (li : i < v.canonical.length) (below : v.canonical[i].block.header.number < lo) :
    (v.canonical.take (i + 1)).filter (inRange lo hi) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp hr
  rw [hv.number i li] at below
  simp only [inRange, hv.number, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Walk back in lockstep by hash, not by absolute index in either retained list. -/
private theorem sharedInfos {v w : ChainView} {cv cw : Bool} (hv : v.Valid cv) (hw : w.Valid cw)
    -- The views use one chain configuration.
    (cfg : v.config = w.config)
    -- The checks cover every pair reached by following parent links.
    (safe : ∀ r ∈ v.canonical, ∀ s ∈ w.canonical, r.hash = s.hash → Checked r s)
    {lo hi : Nat}
    -- Both lists retain a predecessor for every selected block.
    (left : v.lowest.block.header.number < lo) (right : w.lowest.block.header.number < lo)
    -- The checkpoints may occupy different positions.
    {i j : Nat} (li : i < v.canonical.length) (lj : j < w.canonical.length)
    -- They identify the same hash.
    (same : v.canonical[i].hash = w.canonical[j].hash) :
    -- They have the same height and yield the same receipt objects up to that height.
    v.canonical[i].block.header.number = w.canonical[j].block.header.number ∧
    ∃ infos, ((v.canonical.take (i + 1)).filter (inRange lo hi)).mapM (·.receiptInfos v.config) =
        .ok infos ∧
      ((w.canonical.take (j + 1)).filter (inRange lo hi)).mapM (·.receiptInfos w.config) =
        .ok infos := by
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    have ha := List.getElem_mem li
    have hb := List.getElem_mem lj
    obtain ⟨num, parent, eqInfos⟩ := agreement (hv.hash _ (List.mem_append_left _ ha))
      (hw.hash _ (List.mem_append_left _ hb)) same (safe _ ha _ hb same)
    refine ⟨num, ?_⟩
    by_cases below : v.canonical[i].block.header.number < lo
    · rw [belowRange hv li below, belowRange hw lj (num ▸ below)]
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
private theorem rangeBlocks {v : ChainView} {c : Bool} (hv : v.Valid c) {lo hi i : Nat}
    (li : i < v.canonical.length) (low : v.lowest.block.header.number < lo)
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

/-- A common canonical hash fixes every retained numeric log range through that checkpoint. -/
theorem getLogs_eq_of_common_hash {v w : ChainView} {cv cw : Bool}
    -- Both views are valid.
    (hv : v.Valid cv) (hw : w.Valid cw)
    -- Both views use the same chain configuration.
    (cfg : v.config = w.config)
    -- Only the hashes of the two canonical checkpoints are assumed equal.
    {a b : BlockRecord} (ha : a ∈ v.canonical) (hb : b ∈ w.canonical) (same : a.hash = b.hash)
    -- Check the header bytes and both indexed lists only for equal-hash canonical pairs.
    (safe : ∀ r ∈ v.canonical, ∀ s ∈ w.canonical, r.hash = s.hash →
      (∀ x ∈ (Codec.encode r.block.header).toOption, ∀ y ∈ (Codec.encode s.block.header).toOption,
        ¬ IsCollision keccak256 (x, y)) ∧
      (∀ xs ∈ (r.block.transactions.mapM encodeTransaction).toOption,
        ∀ ys ∈ (s.block.transactions.mapM encodeTransaction).toOption,
          findIndexedCollision keccak256 xs ys = none) ∧
      (∀ xs ∈ (r.receipts.mapM fun p => encodeReceipt p.1 p.2).toOption,
        ∀ ys ∈ (s.receipts.mapM fun p => encodeReceipt p.1 p.2).toOption,
          findIndexedCollision keccak256 xs ys = none))
    -- Both endpoints are explicit block numbers, included in the query.
    {f : Filter} {lo hi : Nat} (mode : f.blocks = .range (some (.number lo)) (some (.number hi)))
    -- The lowest records are inputs, so exclude their unchecked receipts.
    (left : v.lowest.block.header.number < lo) (right : w.lowest.block.header.number < lo)
    -- The range is ordered and ends no later than the checkpoint.
    (order : lo ≤ hi) (top : hi ≤ a.block.header.number) :
    -- Both queries succeed with exactly the same ordered list of log objects.
    ∃ logs, v.getLogs f = .ok logs ∧ w.getLogs f = .ok logs := by
  obtain ⟨i, li, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, lj, rfl⟩ := List.mem_iff_getElem.mp hb
  obtain ⟨num, infos, pv, pw⟩ := sharedInfos hv hw cfg safe left right li lj same (hi := hi)
  have bv := rangeBlocks hv li left order top
  have bw := rangeBlocks hw lj right order (num ▸ top)
  rw [← mode] at bv bw
  exact ⟨_, getLogs_eq bv pv, getLogs_eq bw pw⟩

end EthLib.Execution.Rpc.ChainView
