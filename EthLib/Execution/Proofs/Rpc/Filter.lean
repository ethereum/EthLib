module

public import EthLib.Execution.Rpc.Methods
public import EthLib.Execution.Proofs.Rpc.Receipt
public import EthLib.Execution.Proofs.Blocks.Bloom
public import EthLib.Execution.Proofs.Blocks.Unfold
import EthLib.Base.Proofs.Except
import EthLib.Execution.Proofs.Rpc.Base
import EthLib.Serialization.Proofs.JsonRpc

/-!
# Proofs: the log filters

A JSON object reads as a filter exactly when its members, its topic count and its blocks read.

The logs that a filter returns are exactly the matching logs of the blocks that it reads.

A range reads the canonical blocks between its bounds.

It lies between the lowest block that the node holds and the head.

In a valid view, take a canonical block after the lowest.

Suppose that its Bloom filter excludes the addresses or a topic position of a filter.

Then the block has no log that the filter selects.
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions
open EthLib.Serialization.JsonRpc

/-! ## Reading a filter -/

/-- A position of the topic list reads exactly from `null`, one topic or an array of topics. -/
theorem filterTopic_eq_ok_iff {j : Lean.Json} {o : Option (List Hash32)} :
    filterTopic j = .ok o ↔
      (j = .null ∧ o = none) ∨
      ∃ topics, o = some topics ∧
        (j = .arr (topics.map fun t => .str (hexString t.toList)).toArray ∨
          ∃ t, topics = [t] ∧ j = .str (hexString t.toList)) := by
  cases j with
  | null => cases o <;> simp [filterTopic, pure, Except.pure]
  | arr items =>
    simp only [filterTopic, map_ok_iff, array_eq_ok_iff_of fun _ _ => hash32_eq_ok_iff]
    constructor
    · rintro ⟨l, h, rfl⟩
      exact .inr ⟨l, rfl, .inl h⟩
    · rintro (⟨h, -⟩ | ⟨l, rfl, h | ⟨t, -, h⟩⟩)
      · cases h
      · exact ⟨l, h, rfl⟩
      · cases h
  | _ =>
    simp only [filterTopic, map_ok_iff, hash32_eq_ok_iff]
    constructor
    · rintro ⟨t, h, rfl⟩
      exact .inr ⟨[t], rfl, .inr ⟨t, rfl, h⟩⟩
    · rintro (⟨h, -⟩ | ⟨l, rfl, h | ⟨t, rfl, h⟩⟩)
      · cases h
      · cases h
      · exact ⟨t, h, rfl⟩

/-- The addresses of a filter read exactly from `null`, one address or an array of addresses. -/
theorem filterAddress_eq_ok_iff {j : Lean.Json} {o : Option (List Address)} :
    -- The reader gives `o` exactly when the value has one of the forms below.
    filterAddress j = .ok o ↔
      -- The value is `null`, and the filter takes any address.
      (j = .null ∧ o = none) ∨
      -- Or it takes addresses, each written `0x` and 40 hex digits, two per byte, in either case.
      ∃ addresses, o = some addresses ∧
        -- The value is an array with one such string for each address, in order.
        ((∃ items : Array Lean.Json, j = .arr items ∧
          ∃ h : addresses.length = items.size, ∀ (i : Nat) (hi : i < items.size),
            ∃ ds : List Char, items[i] = .str ("0x" ++ String.ofList ds) ∧
              ds.map Char.toLower = addresses[i].toList.flatMap byteHexDigits) ∨
          -- Or the value is one such string, and the list holds just that address.
          ∃ a ds, addresses = [a] ∧ j = .str ("0x" ++ String.ofList ds) ∧
            ds.map Char.toLower = a.toList.flatMap byteHexDigits) := by
  cases j with
  | null => cases o <;> simp [filterAddress, pure, Except.pure]
  | arr items =>
    simp only [filterAddress, map_ok_iff, array_eq_ok_iff, address_eq_ok_iff_map_toLower]
    constructor
    · rintro ⟨l, ⟨items', h, hl, hi⟩, rfl⟩
      exact .inr ⟨l, rfl, .inl ⟨items', h, hl, hi⟩⟩
    · rintro (⟨h, -⟩ | ⟨l, rfl, h | ⟨a, ds, -, h, -⟩⟩)
      · cases h
      · exact ⟨l, h, rfl⟩
      · cases h
  | _ =>
    simp only [filterAddress, map_ok_iff, address_eq_ok_iff_map_toLower]
    constructor
    · rintro ⟨a, ⟨ds, h, hd⟩, rfl⟩
      exact .inr ⟨[a], rfl, .inr ⟨a, ds, rfl, h, hd⟩⟩
    · rintro (⟨h, -⟩ | ⟨l, rfl, ⟨items, h, -⟩ | ⟨a, ds, rfl, h, hd⟩⟩)
      · cases h
      · cases h
      · exact ⟨a, ⟨ds, h, hd⟩, rfl⟩

/-- A JSON value reads as a filter exactly when its members read as below, other members ignored. -/
theorem filterOfJson_eq_ok_iff {j : Lean.Json} {f : Filter} :
    -- The reader gives the filter `f` exactly when the facts below hold.
    filterOfJson j = .ok f ↔
      -- The value is an object with the members `fs`.
      ∃ fs, fields "filter" j = .ok fs ∧
        -- A member `address` reads as the addresses; without it, the filter takes any address.
        (match fs.lookup "address" with
          | some a => filterAddress a = .ok f.address
          | none => f.address = none) ∧
        -- A member `topics` reads as an array of topic positions; without it, there is none.
        (match fs.lookup "topics" with
          | some t => array "topics" filterTopic t = .ok f.topics
          | none => f.topics = []) ∧
        -- The filter has at most four topic positions.
        f.topics.length ≤ 4 ∧
        -- The blocks come from a member `blockHash` if there is one, else from the bounds.
        match fs.lookup "blockHash" with
        -- A block hash comes with no bound, is the lowercase hex of a hash, and names that block.
        | some h => fs.lookup "fromBlock" = none ∧ fs.lookup "toBlock" = none ∧
            ∃ hash, h = .str (hexString hash.toList) ∧ f.blocks = .hash hash
        -- Without it, each bound present reads as a number or tag, and the range uses them.
        | none => ∃ fromBlock toBlock,
            (fs.lookup "fromBlock").mapM (blockNumberOrTagForRange "fromBlock") = .ok fromBlock ∧
            (fs.lookup "toBlock").mapM (blockNumberOrTagForRange "toBlock") = .ok toBlock ∧
            f.blocks = .range fromBlock toBlock := by
  unfold filterOfJson
  simp only [bind_ok_iff]
  refine exists_congr fun fs => and_congr_right fun _ => ?_
  obtain ⟨blocks, address, topics⟩ := f
  -- Each member is absent or present, and each case reads as the statement says.
  cases fs.lookup "address" <;> cases fs.lookup "topics" <;> cases fs.lookup "blockHash" <;>
    cases fs.lookup "fromBlock" <;> cases fs.lookup "toBlock" <;>
    simp [pure, Except.pure, Option.mapM, map_ok_iff, bind_ok_iff, hash32_eq_ok_iff,
      ite_error_bind_eq_ok_iff]
  all_goals grind

/-- A transaction that enters the body adds one receipt, and its logs to those of the body. -/
private theorem applyTransaction_logs {fork : Fork} {env : Evm.BlockEnvironment fork}
    {index : Nat} {before after : BodyOutput fork} {tx : Transaction}
    (h : applyTransaction env index before tx = .ok after) :
    ∃ outcome logs, after.receipts =
      before.receipts ++ [(tx.type, makeReceipt outcome after.cumulativeGasUsed logs)] ∧
      after.logs = before.logs ++ logs := by
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps h
  exact ⟨txRun.outcome, txRun.out.logs.toList, rfl, rfl⟩

/-- The logs of the receipts of the transactions of a body are the logs of the body. -/
private theorem applyTransactions_logs {fork : Fork} {env : Evm.BlockEnvironment fork}
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) :
    output.receipts.flatMap (·.2.logs) = output.logs := by
  obtain ⟨hR, -⟩ := applyTransactions_steps
    (fun a b : BodyOutput fork =>
      a.receipts.flatMap (·.2.logs) = a.logs → b.receipts.flatMap (·.2.logs) = b.logs)
    (fun _ => id) (fun h₁ h₂ x => h₂ (h₁ x))
    (fun {index before after tx} hstep hinv => by
      obtain ⟨outcome, logs, hr, hl⟩ := applyTransaction_logs hstep
      rw [hr, hl, List.flatMap_append, hinv]
      simp [makeReceipt]) h
  exact hR rfl

/-- A log with fewer topics than a filter has topic positions does not match it.

This holds whatever each position takes. -/
theorem Filter.selects_eq_false_of_length_lt {f : Filter} {log : Log}
    (h : log.topics.length < f.topics.length) : f.selects log = false := by
  simp [Filter.selects, Nat.not_le.mpr h]

/-- Each log object of a receipt object of a block holds a log of the receipts of that block. -/
private theorem log_mem_receipts {r : BlockRecord} {config : ChainConfig}
    {infos : List ReceiptInfo} (h : r.receiptInfos config = .ok infos) {info : ReceiptInfo}
    (hinfo : info ∈ infos) {l : LogInfo} (hl : l ∈ info.logs) :
    l.log ∈ r.receipts.flatMap (·.2.logs) := by
  obtain ⟨hlen, -, hall⟩ := BlockRecord.receiptInfos_eq_ok h
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hinfo
  obtain ⟨tx, receipt, -, hrec, hri⟩ := hall k hk
  obtain ⟨-, -, -, -, -, hlogs, -⟩ := BlockRecord.receiptInfo_eq_ok hri
  have hk' : k < r.receipts.length := by omega
  have hrp : receipt = r.receipts[k].2 := by
    simp [List.getElem?_eq_getElem hk'] at hrec
    exact hrec.symm
  refine List.mem_flatMap.mpr ⟨r.receipts[k], List.getElem_mem hk', ?_⟩
  rw [← hrp, ← hlogs]
  exact List.mem_map_of_mem hl

/-- A block holds a log that a filter selects when one of its stored receipts does. -/
theorem Filter.selectsIn_eq_true {f : Filter} {r : BlockRecord} {log : Log}
    (hl : log ∈ r.receipts.flatMap (·.2.logs)) (hs : f.selects log = true) :
    f.selectsIn r = true := by
  obtain ⟨p, hp, hlp⟩ := List.mem_flatMap.mp hl
  simp only [Filter.selectsIn, List.any_eq_true]
  exact ⟨p, hp, log, hlp, hs⟩

/-- A block that holds no selected log adds no selected log object, once its objects are built. -/
private theorem filter_logs_eq_nil {f : Filter} {r : BlockRecord} {config : ChainConfig}
    {infos : List ReceiptInfo} (h : r.receiptInfos config = .ok infos)
    (hs : f.selectsIn r = false) :
    (infos.flatMap (·.logs)).filter (f.selects ·.log) = [] := by
  refine List.filter_eq_nil_iff.mpr fun l hl hsel => ?_
  obtain ⟨info, hinfo, hlinfo⟩ := List.mem_flatMap.mp hl
  have := Filter.selectsIn_eq_true (log_mem_receipts h hinfo hlinfo) (by simpa using hsel)
  rw [hs] at this
  cases this

/-- Building the receipt objects of the selected blocks only keeps the selected log objects. -/
private theorem mapM_filter_selectsIn {f : Filter} {config : ChainConfig} :
    ∀ {blocks : List BlockRecord} {infos : List (List ReceiptInfo)},
      blocks.mapM (·.receiptInfos config) = .ok infos →
      ∃ kept, (blocks.filter f.selectsIn).mapM (·.receiptInfos config) = .ok kept ∧
        (kept.flatten.flatMap (·.logs)).filter (f.selects ·.log) =
          (infos.flatten.flatMap (·.logs)).filter (f.selects ·.log)
  | [], _, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨[], rfl, rfl⟩
  | r :: rest, _, h => by
    obtain ⟨is, others, hr, hrest, rfl⟩ := mapM_cons_ok.mp h
    obtain ⟨kept, hkept, heq⟩ := mapM_filter_selectsIn (f := f) hrest
    cases hs : f.selectsIn r with
    | true =>
      refine ⟨is :: kept, ?_, ?_⟩
      · simp only [List.filter_cons, hs, ↓reduceIte]
        exact mapM_cons_ok.mpr ⟨is, kept, hr, hkept, rfl⟩
      · simp only [List.flatten_cons, List.flatMap_append, List.filter_append, heq]
    | false =>
      refine ⟨kept, ?_, ?_⟩
      · simpa only [List.filter_cons, hs, Bool.false_eq_true, ↓reduceIte] using hkept
      · simp only [List.flatten_cons, List.flatMap_append, List.filter_append,
          filter_logs_eq_nil hr hs, List.nil_append, heq]

namespace ChainView

/-- The matching logs of some blocks are those among the receipt objects of the blocks.

Only the blocks with a log that the filter selects build their objects.

The logs come in the order of the blocks, then of the logs in each block. -/
theorem matchingLogs_eq_ok {v : ChainView} {f : Filter} {blocks : List BlockRecord}
    {logs : List LogInfo} (h : v.matchingLogs f blocks = .ok logs) :
    ∃ infos, (blocks.filter f.selectsIn).mapM (·.receiptInfos v.config) = .ok infos ∧
      logs = (infos.flatten.flatMap (·.logs)).filter (f.selects ·.log) := by
  unfold matchingLogs at h
  obtain ⟨infos, hi, h⟩ := bind_ok_iff.mp h
  exact ⟨infos, hi, by simpa [pure, Except.pure] using h.symm⟩

/-- The logs that the method returns are the matching logs of the blocks that the filter reads. -/
private theorem getLogs_eq_ok_matchingLogs {v : ChainView} {f : Filter} {logs : List LogInfo}
    (h : v.getLogs f = .ok logs) :
    ∃ blocks, v.filterBlocks f.blocks = .ok blocks ∧ v.matchingLogs f blocks = .ok logs :=
  bind_ok_iff.mp h

/-- The logs that the method returns are the matching ones among the receipt objects of blocks.

Those blocks are the blocks that it reads with a log that the filter selects.

They come in the order of the blocks, then of the logs in each block. -/
theorem getLogs_eq_ok {v : ChainView} {f : Filter} {logs : List LogInfo}
    (h : v.getLogs f = .ok logs) :
    ∃ blocks infos, v.filterBlocks f.blocks = .ok blocks ∧
      (blocks.filter f.selectsIn).mapM (·.receiptInfos v.config) = .ok infos ∧
      logs = (infos.flatten.flatMap (·.logs)).filter (f.selects ·.log) := by
  obtain ⟨blocks, hb, h⟩ := getLogs_eq_ok_matchingLogs h
  obtain ⟨infos, hi, rfl⟩ := matchingLogs_eq_ok h
  exact ⟨blocks, infos, hb, hi, rfl⟩

/-- When every block that a filter reads builds its receipt objects, the answer is unchanged.

It is then the selected logs of the objects of all those blocks. -/
theorem getLogs_eq {v : ChainView} {f : Filter} {blocks : List BlockRecord}
    {infos : List (List ReceiptInfo)} (hb : v.filterBlocks f.blocks = .ok blocks)
    (hi : blocks.mapM (·.receiptInfos v.config) = .ok infos) :
    v.getLogs f = .ok ((infos.flatten.flatMap (·.logs)).filter (f.selects ·.log)) := by
  obtain ⟨kept, hkept, heq⟩ := mapM_filter_selectsIn (f := f) hi
  simp only [getLogs, matchingLogs, hb, hkept, heq, bind, Except.bind, pure, Except.pure]

/-- When the blocks resolve but the method fails, a block with a selected log fails its objects.

The error is that of its receipt objects. -/
theorem getLogs_eq_error {v : ChainView} {f : Filter} {blocks : List BlockRecord}
    {e : Serialization.JsonRpc.RpcError}
    (hb : v.filterBlocks f.blocks = .ok blocks) (h : v.getLogs f = .error e) :
    ∃ r ∈ blocks, f.selectsIn r = true ∧ r.receiptInfos v.config = .error e := by
  simp only [getLogs, matchingLogs, hb, bind, Except.bind] at h
  cases hm : (blocks.filter f.selectsIn).mapM (·.receiptInfos v.config) with
  | ok infos => simp [hm, pure, Except.pure] at h
  | error e' =>
    rw [hm] at h
    cases h
    obtain ⟨r, hr, hre⟩ := exists_mem_of_mapM_error hm
    obtain ⟨hr, hs⟩ := List.mem_filter.mp hr
    exact ⟨r, hr, hs, hre⟩

/-- Each log object of a receipt object of a block has the hash of that block. -/
private theorem receiptInfo_blockHash {r : BlockRecord} {config : ChainConfig}
    {index before firstLog : Nat} {tx : Transaction} {receipt : Receipt r.fork}
    {info : ReceiptInfo} (h : r.receiptInfo config index before firstLog tx receipt = .ok info) :
    ∀ l ∈ info.logs, l.blockHash = r.hash := by
  unfold BlockRecord.receiptInfo BlockRecord.logInfos at h
  obtain ⟨ti, hti, h⟩ := bind_ok_iff.mp h
  obtain ⟨sender, hash, -, -, rfl⟩ := BlockRecord.transactionInfo_eq_ok.mp hti
  cases hto : tx.to <;> simp only [hto] at h <;>
    obtain ⟨address, -, h⟩ := bind_ok_iff.mp h <;> cases Except.ok.inj h
  all_goals
    simp only [List.mem_map, Prod.exists]
    rintro l ⟨x, i, -, rfl⟩
    rfl

/-- A number bound above the head makes the range invalid, whatever the other bound. -/
theorem filterBlocks_aboveHead {v : ChainView} {fromBlock toBlock : Option BlockParam} {n : Nat}
    (hn : v.head.block.header.number < n)
    (hb : fromBlock = some (.number n) ∨ toBlock = some (.number n)) :
    v.filterBlocks (.range fromBlock toBlock) = .error (invalidRange "beyond the head") := by
  have hA : (v.aboveHead fromBlock || v.aboveHead toBlock) = true := by
    rcases hb with rfl | rfl <;> simp [aboveHead, hn]
  unfold filterBlocks
  simp [hA, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- A range whose bounds resolve above the head or out of order is invalid.

A pruned block does not change that error. -/
theorem filterBlocks_invalid {v : ChainView} {fromBlock toBlock : Option BlockParam}
    {first last : Nat} (h1 : v.boundNumber fromBlock = .ok first)
    (h2 : v.boundNumber toBlock = .ok last)
    (hl : v.head.block.header.number < last ∨ last < first) :
    ∃ reason, v.filterBlocks (.range fromBlock toBlock) = .error (invalidRange reason) := by
  unfold filterBlocks
  by_cases hA : (v.aboveHead fromBlock || v.aboveHead toBlock) = true
  · refine ⟨"beyond the head", ?_⟩
    simp [hA, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · by_cases hh : v.head.block.header.number < last
    · refine ⟨"beyond the head", ?_⟩
      simp [hA, h1, h2, hh, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    · have hl : last < first := hl.resolve_left hh
      refine ⟨"the first bound is above the last", ?_⟩
      simp [hA, h1, h2, hh, hl, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- A range is valid exactly when its bounds resolve to numbers in order. -/
theorem filterBlocks_range_eq_ok_iff {v : ChainView} {fromBlock toBlock : Option BlockParam}
    -- Take the blocks that the range reads.
    {blocks : List BlockRecord} :
    -- The range reads `blocks` exactly when the facts below hold.
    v.filterBlocks (.range fromBlock toBlock) = .ok blocks ↔
      -- The first bound resolves to the number `first`.
      ∃ first last, v.boundNumber fromBlock = .ok first ∧
        -- The last bound resolves to the number `last`.
        v.boundNumber toBlock = .ok last ∧
        -- The first is at least the number of the lowest block.
        v.lowest.block.header.number ≤ first ∧
        -- The first is at most the last, so two equal bounds make a valid range.
        first ≤ last ∧
        -- The last is at most the number of the head, which it may equal.
        last ≤ v.head.block.header.number ∧
        -- The range reads the canonical blocks numbered from the first to the last.
        blocks = v.canonical.filter fun r =>
          first ≤ r.block.header.number && r.block.header.number ≤ last := by
  constructor
  · intro h
    unfold filterBlocks at h
    by_cases hA : (v.aboveHead fromBlock || v.aboveHead toBlock) = true
    · simp [hA, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp only [hA, ite_false, Bool.false_eq_true, bind, Except.bind] at h
      obtain ⟨first, h1, h⟩ := bind_ok_iff.mp h
      obtain ⟨last, h2, h⟩ := bind_ok_iff.mp h
      by_cases hh : v.head.block.header.number < last
      · simp [hh, throw, throwThe, MonadExceptOf.throw] at h
      · by_cases hl : last < first
        · simp [hh, hl, throw, throwThe, MonadExceptOf.throw] at h
        · by_cases hp : first < v.lowest.block.header.number
          · simp [hh, hl, hp, throw, throwThe, MonadExceptOf.throw] at h
          · simp only [hh, hl, hp, ite_false, pure, Except.pure] at h
            cases h
            exact ⟨first, last, h1, h2, by omega, by omega, by omega, rfl⟩
  · rintro ⟨first, last, h1, h2, hp, hl, hh, rfl⟩
    have hA : ∀ {p : Option BlockParam} {n : Nat}, v.boundNumber p = .ok n →
        n ≤ v.head.block.header.number → v.aboveHead p = false := by
      intro p n hb hn
      rcases p with _ | ⟨_ | _ | _⟩ <;> simp_all [aboveHead, boundNumber]
    have hA1 := hA h1 (by omega)
    have hA2 := hA h2 hh
    unfold filterBlocks
    simp [hA1, hA2, h1, h2, Nat.not_lt.mpr hh, Nat.not_lt.mpr hl, Nat.not_lt.mpr hp, bind,
      Except.bind, pure, Except.pure]

/-- A range reads exactly the canonical blocks between its two bounds.

Its first bound is at least the lowest block, and at most its last, which is at most the head. -/
theorem filterBlocks_range {v : ChainView} {fromBlock toBlock : Option BlockParam}
    {blocks : List BlockRecord} (h : v.filterBlocks (.range fromBlock toBlock) = .ok blocks) :
    ∃ first last, v.boundNumber fromBlock = .ok first ∧ v.boundNumber toBlock = .ok last ∧
      v.lowest.block.header.number ≤ first ∧ first ≤ last ∧ last ≤ v.head.block.header.number ∧
      blocks = v.canonical.filter fun r =>
        first ≤ r.block.header.number && r.block.header.number ≤ last :=
  filterBlocks_range_eq_ok_iff.mp h

/-- A block hash reads the one block of that hash that the node holds. -/
theorem filterBlocks_hash {v : ChainView} {hash : Hash32} {blocks : List BlockRecord}
    (h : v.filterBlocks (.hash hash) = .ok blocks) :
    ∃ r, blocks = [r] ∧ r ∈ v.canonical ++ v.side ∧ r.hash = hash := by
  unfold filterBlocks at h
  rcases hf : v.byHash hash with _ | r
  · simp [hf] at h
  · simp only [hf] at h
    cases h
    have := List.find?_some (p := fun r : BlockRecord => r.hash == hash) hf
    exact ⟨r, rfl, List.mem_of_find?_eq_some hf, by simpa using this⟩

/-- Soundness of the match: every matching log of some blocks matches the filter.

It is a log of the receipt object of a transaction of one of the blocks. -/
theorem matchingLogs_sound {v : ChainView} {f : Filter} {blocks : List BlockRecord}
    {logs : List LogInfo} (h : v.matchingLogs f blocks = .ok logs) :
    ∀ l ∈ logs, f.selects l.log = true ∧
      ∃ r ∈ blocks, ∃ infos, r.receiptInfos v.config = .ok infos ∧
        ∃ info ∈ infos, l ∈ info.logs := by
  obtain ⟨infos, hi, rfl⟩ := matchingLogs_eq_ok h
  intro l hl
  obtain ⟨hl, hs⟩ := List.mem_filter.mp hl
  refine ⟨by simpa using hs, ?_⟩
  obtain ⟨info, hinfo, hlinfo⟩ := List.mem_flatMap.mp hl
  obtain ⟨is, his, hinfo⟩ := List.mem_flatten.mp hinfo
  obtain ⟨r, hr, hri⟩ := mapM_ok_mem hi is his
  exact ⟨r, (List.mem_filter.mp hr).1, is, hri, info, hinfo, hlinfo⟩

/-- Completeness of the match: every log object of one of the blocks that matches is kept.

That holds whenever the match succeeds. -/
theorem matchingLogs_complete {v : ChainView} {f : Filter} {blocks : List BlockRecord}
    {logs : List LogInfo} (h : v.matchingLogs f blocks = .ok logs) {r : BlockRecord}
    (hr : r ∈ blocks) {infos : List ReceiptInfo} (hi : r.receiptInfos v.config = .ok infos)
    {info : ReceiptInfo} (hinfo : info ∈ infos) {l : LogInfo} (hl : l ∈ info.logs)
    (hs : f.selects l.log = true) : l ∈ logs := by
  obtain ⟨infos', hi', rfl⟩ := matchingLogs_eq_ok h
  have hsel := Filter.selectsIn_eq_true (log_mem_receipts hi hinfo hl) hs
  obtain ⟨is, his, hris⟩ := exists_mem_of_mapM_ok hi' (List.mem_filter.mpr ⟨hr, hsel⟩)
  obtain rfl : infos = is := Except.ok.inj (hi.symm.trans hris)
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨info, List.mem_flatten.mpr ⟨infos, his, hinfo⟩, hl⟩, by simpa using hs⟩

/-- Completeness of the match for the logs of a block: each matching log of its receipts is kept.

It comes as an object of the block that it is a log of.

That holds whenever the match succeeds. -/
theorem matchingLogs_complete_log {v : ChainView} {f : Filter} {blocks : List BlockRecord}
    {logs : List LogInfo} (h : v.matchingLogs f blocks = .ok logs) {r : BlockRecord}
    (hr : r ∈ blocks) {log : Log} (hl : log ∈ r.receipts.flatMap (·.2.logs))
    (hs : f.selects log = true) :
    ∃ l ∈ logs, l.log = log ∧ l.blockHash = r.hash := by
  obtain ⟨infos', hi', -⟩ := matchingLogs_eq_ok h
  have hsel := Filter.selectsIn_eq_true hl hs
  obtain ⟨is, -, hris⟩ := exists_mem_of_mapM_ok hi' (List.mem_filter.mpr ⟨hr, hsel⟩)
  obtain ⟨hlen, -, hall⟩ := BlockRecord.receiptInfos_eq_ok hris
  obtain ⟨p, hp, hlp⟩ := List.mem_flatMap.mp hl
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
  have hk' : k < is.length := by omega
  obtain ⟨tx, receipt, -, hrec, hri⟩ := hall k hk'
  obtain ⟨-, -, -, -, -, hlogs, -⟩ := BlockRecord.receiptInfo_eq_ok hri
  have hrp : receipt = r.receipts[k].2 := by
    simp [List.getElem?_eq_getElem hk] at hrec
    exact hrec.symm
  rw [hrp] at hlogs
  obtain ⟨l, hlmem, hll⟩ := List.mem_map.mp (hlogs ▸ hlp : log ∈ is[k].logs.map (·.log))
  refine ⟨l, matchingLogs_complete h hr hris (List.getElem_mem hk') hlmem
    (by rw [hll]; exact hs), hll, receiptInfo_blockHash hri l hlmem⟩

/-- Soundness: every log that a filter returns matches it, and is a log of a block that it reads.

The log is in the receipt object of a transaction of that block. -/
theorem getLogs_sound {v : ChainView} {f : Filter} {logs : List LogInfo}
    (h : v.getLogs f = .ok logs) :
    ∃ blocks, v.filterBlocks f.blocks = .ok blocks ∧ ∀ l ∈ logs, f.selects l.log = true ∧
      ∃ r ∈ blocks, ∃ infos, r.receiptInfos v.config = .ok infos ∧
        ∃ info ∈ infos, l ∈ info.logs := by
  obtain ⟨blocks, hb, h⟩ := getLogs_eq_ok_matchingLogs h
  exact ⟨blocks, hb, matchingLogs_sound h⟩

/-- Completeness: every log of a block that a filter reads, which matches the filter, is returned.

That holds whenever the method returns logs. -/
theorem getLogs_complete {v : ChainView} {f : Filter} {logs : List LogInfo}
    (h : v.getLogs f = .ok logs) {blocks : List BlockRecord}
    (hb : v.filterBlocks f.blocks = .ok blocks) {r : BlockRecord} (hr : r ∈ blocks)
    {infos : List ReceiptInfo} (hi : r.receiptInfos v.config = .ok infos) {info : ReceiptInfo}
    (hinfo : info ∈ infos) {l : LogInfo} (hl : l ∈ info.logs) (hs : f.selects l.log = true) :
    l ∈ logs := by
  obtain ⟨blocks', hb', h⟩ := getLogs_eq_ok_matchingLogs h
  obtain rfl : blocks = blocks' := Except.ok.inj (hb.symm.trans hb')
  exact matchingLogs_complete h hr hi hinfo hl hs

/-- Completeness for the logs of a block: each log of its receipts that matches is returned.

It comes as an object of the block that it is a log of.

That holds whenever the method returns logs. -/
theorem getLogs_complete_log {v : ChainView} {f : Filter} {logs : List LogInfo}
    (h : v.getLogs f = .ok logs) {blocks : List BlockRecord}
    (hb : v.filterBlocks f.blocks = .ok blocks) {r : BlockRecord} (hr : r ∈ blocks) {log : Log}
    (hl : log ∈ r.receipts.flatMap (·.2.logs)) (hs : f.selects log = true) :
    ∃ l ∈ logs, l.log = log ∧ l.blockHash = r.hash := by
  obtain ⟨blocks', hb', h⟩ := getLogs_eq_ok_matchingLogs h
  obtain rfl : blocks = blocks' := Except.ok.inj (hb.symm.trans hb')
  exact matchingLogs_complete_log h hr hl hs

/-- In a valid view, the logs of the receipts of a canonical block after the lowest are its logs. -/
theorem Valid.logs_receipts {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal) {i : Nat}
    (hi : i + 1 < v.canonical.length) :
    v.canonical[i + 1].receipts.flatMap (·.2.logs) = v.canonical[i + 1].logs := by
  obtain ⟨-, result, hrun, hrec, hlog, -⟩ := hv.follows i hi
  obtain ⟨hashes, -, happly, -⟩ := Blocks.runBody_eq_ok.mp hrun
  obtain ⟨-, body, txs, -, -, htxs, hout⟩ := applyBody_toBodyOutput happly
  have hr : result.output.receipts = txs.receipts := (congrArg BodyOutput.receipts hout).trans rfl
  have hl : result.output.logs = txs.logs := (congrArg BodyOutput.logs hout).trans rfl
  rw [← hrec, ← hlog, hr, hl]
  exact applyTransactions_logs htxs

/-- In a valid view, the Bloom filter of a canonical block after the lowest is that of its logs. -/
theorem Valid.logsBloom_eq {v : ChainView} {checkSeal : Bool} (hv : v.Valid checkSeal) {i : Nat}
    (hi : i + 1 < v.canonical.length) :
    logsBloom v.canonical[i + 1].logs = v.canonical[i + 1].block.header.bloom := by
  obtain ⟨hst, result, hbody, -, hlog, -⟩ := hv.follows i hi
  obtain ⟨run, -⟩ := stateTransition_steps hst
  -- The transition and the record ran the same body.
  obtain rfl : run.body = result := Except.ok.inj (run.bodyOk.symm.trans hbody)
  rw [← hlog]
  exact (of_outputChecks run.outputChecksOk).2.2

/-- In a valid view, a filter selects no log of a block whose Bloom filter excludes its terms. -/
theorem Valid.not_selects_of_bloom {v : ChainView} {checkSeal : Bool}
    -- The view follows the state transition, with the seal checked or not.
    (hv : v.Valid checkSeal)
    -- The position `i + 1` is a canonical block after the lowest; `f` is a filter.
    {i : Nat} (hi : i + 1 < v.canonical.length) {f : Filter} {bloom : BitVec 2048}
    -- The Bloom filter `bloom` is that of the header of the block.
    (hb : Bloom.toBytes bloom = v.canonical[i + 1].block.header.bloom)
    -- The Bloom filter excludes every entry of a nonempty address list or topic position of `f`.
    (hex : (∃ addresses, f.address = some addresses ∧ addresses ≠ [] ∧
        ∀ a : Address, a ∈ addresses → Bloom.mayContain bloom ⟨a.toArray⟩ = false) ∨
      ∃ (k : Nat) (ts : List Hash32), f.topics[k]? = some (some ts) ∧ ts ≠ [] ∧
        ∀ t : Hash32, t ∈ ts → Bloom.mayContain bloom ⟨t.toArray⟩ = false) :
    -- No log of the block matches the filter.
    ∀ log ∈ v.canonical[i + 1].logs, f.selects log = false := by
  intro log hlog
  have hbloom : bloom = Bloom.ofLogs v.canonical[i + 1].logs :=
    Bloom.toBytes_injective (hb.trans (hv.logsBloom_eq hi).symm)
  subst hbloom
  rcases hex with ⟨addresses, hf, hne, hno⟩ | ⟨k, ts, hk, hne, hno⟩
  · have hnot : log.address ∉ addresses := fun hmem =>
      Bloom.not_mem_entries_of_mayContain_eq_false (hno _ hmem) log hlog (List.mem_cons_self ..)
    have hemp : addresses.isEmpty = false := by simpa using hne
    simp [Filter.selects, hf, hnot, hemp]
  · rcases Nat.lt_or_ge log.topics.length f.topics.length with hlen | hlen
    · exact Filter.selects_eq_false_of_length_lt hlen
    obtain ⟨hk1, hget⟩ := List.getElem?_eq_some_iff.mp hk
    have hk2 : k < log.topics.length := by omega
    have hk' : (some ts, log.topics[k]) ∈ f.topics.zip log.topics := by
      rw [List.mem_iff_getElem]
      exact ⟨k, by simp; omega, by simp [hget]⟩
    have hnot : log.topics[k] ∉ ts := fun hmem =>
      Bloom.not_mem_entries_of_mayContain_eq_false (hno _ hmem) log hlog
        (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.getElem_mem hk2)))
    have hfalse : Filter.takesTopic (some ts) log.topics[k] = false := by
      cases ts with
      | nil => exact absurd rfl hne
      | cons _ _ => simpa [Filter.takesTopic] using hnot
    have hall : (f.topics.zip log.topics).all (fun (taken, t) => Filter.takesTopic taken t)
        = false := by
      rw [Bool.eq_false_iff]
      intro h
      have := List.all_eq_true.mp h _ hk'
      simp only at this
      rw [hfalse] at this
      exact absurd this (by simp)
    simp [Filter.selects, hall]

/-- Matching logs over two joined block runs computes the prefix first and then appends the tail. -/
theorem matchingLogs_append
    -- The view, the filter and the two block runs are any.
    (v : ChainView) (f : Filter) (left right : List BlockRecord) :
    -- Matching logs over `left ++ right` binds the prefix result to the tail result.
    v.matchingLogs f (left ++ right) =
      (v.matchingLogs f left).bind fun l => (v.matchingLogs f right).map (l ++ ·) := by
  rw [matchingLogs, List.filter_append, List.mapM_append]
  unfold matchingLogs
  cases (left.filter f.selectsIn).mapM (·.receiptInfos v.config) with
  | error => rfl
  | ok ls =>
    cases (right.filter f.selectsIn).mapM (·.receiptInfos v.config) with
    | error => rfl
    | ok rs =>
      simp [bind, Except.bind, pure, Except.pure, Except.map, List.flatten_append,
        List.flatMap_append, List.filter_append]

/-- A valid range query over a split canonical chain decomposes into prefix and tail log queries. -/
theorem getLogs_range_append
    -- The view, the filter, the range bounds and the split canonical chain are any.
    {v : ChainView} {f : Filter} {fromBlock toBlock : Option BlockParam} {first last : Nat}
    {common tail : List BlockRecord}
    -- The filter selects a range of blocks.
    (mode : f.blocks = .range fromBlock toBlock)
    -- The first bound resolves to `first`.
    (hfirst : v.boundNumber fromBlock = .ok first)
    -- The last bound resolves to `last`.
    (hlast : v.boundNumber toBlock = .ok last)
    -- The first bound is at least the lowest held block.
    (held : v.lowest.block.header.number ≤ first)
    -- The bounds are in order.
    (ordered : first ≤ last)
    -- The last bound does not exceed the head.
    (atHead : last ≤ v.head.block.header.number)
    -- The canonical chain splits into `common` and `tail`.
    (chain : v.canonical = common ++ tail) :
    -- The query binds the prefix matching logs to the tail matching logs.
    v.getLogs f =
      (v.matchingLogs f (common.filter fun r =>
        first ≤ r.block.header.number && r.block.header.number ≤ last)).bind
        fun before => (v.matchingLogs f (tail.filter fun r =>
          first ≤ r.block.header.number && r.block.header.number ≤ last)).map (before ++ ·) := by
  have blocks :
      v.filterBlocks (.range fromBlock toBlock) =
        .ok (v.canonical.filter fun r =>
          first ≤ r.block.header.number && r.block.header.number ≤ last) :=
    filterBlocks_range_eq_ok_iff.mpr ⟨first, last, hfirst, hlast, held, ordered, atHead, rfl⟩
  rw [getLogs, mode, blocks, chain, List.filter_append]
  simpa only [bind, Except.bind] using matchingLogs_append v f _ _

/-- Two views sharing a canonical prefix give the same answer on any range bounded by that prefix.

This holds for both log lists and receipt errors. -/
theorem getLogs_range_eq_of_common_prefix
    -- Two views with the same chain config, a range filter and the shared prefix.
    {old new : ChainView} {f : Filter} {fromBlock toBlock : Option BlockParam} {first last : Nat}
    {common before after : List BlockRecord}
    -- Both views share the same chain configuration.
    (hcfg : old.config = new.config)
    -- The filter selects a range of blocks.
    (mode : f.blocks = .range fromBlock toBlock)
    -- The first view's canonical chain is `common ++ before`.
    (oldChain : old.canonical = common ++ before)
    -- The second view's canonical chain is `common ++ after`.
    (newChain : new.canonical = common ++ after)
    -- The range bounds resolve to `first` and `last` in the first view.
    (oldFirst : old.boundNumber fromBlock = .ok first)
    -- The last bound resolves to `last` in the first view.
    (oldLast : old.boundNumber toBlock = .ok last)
    -- The first bound resolves to `first` in the second view.
    (newFirst : new.boundNumber fromBlock = .ok first)
    -- The last bound resolves to `last` in the second view.
    (newLast : new.boundNumber toBlock = .ok last)
    -- The first bound is held in the first view.
    (oldHeld : old.lowest.block.header.number ≤ first)
    -- The first bound is held in the second view.
    (newHeld : new.lowest.block.header.number ≤ first)
    -- The bounds are in order.
    (ordered : first ≤ last)
    -- The last bound is at most the head of the first view.
    (oldHead : last ≤ old.head.block.header.number)
    -- The last bound is at most the head of the second view.
    (newHead : last ≤ new.head.block.header.number)
    -- Every block after the shared prefix lies strictly past `last`.
    (beyond : ∀ r ∈ before ++ after, last < r.block.header.number) :
    -- Both views return the exact same log result.
    old.getLogs f = new.getLogs f := by
  have hOld := getLogs_range_append mode oldFirst oldLast oldHeld ordered oldHead oldChain
  have hNew := getLogs_range_append mode newFirst newLast newHeld ordered newHead newChain
  have empty (tail : List BlockRecord) (h : ∀ r ∈ tail, last < r.block.header.number) :
      tail.filter (fun r => first ≤ r.block.header.number && r.block.header.number ≤ last) =
        [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    simp [Nat.not_le.mpr (h r hr)]
  have matchEq (blocks : List BlockRecord) :
      old.matchingLogs f blocks = new.matchingLogs f blocks := by
    simp [matchingLogs, hcfg]
  rw [hOld, hNew, empty before (fun r hr => beyond r (List.mem_append_left _ hr)),
    empty after (fun r hr => beyond r (List.mem_append_right _ hr)), matchEq, matchEq]

/-- Two views holding the same block by hash return the same answer for that hash query.

This holds even if the block moves between the canonical chain and the side chain. -/
theorem getLogs_hash_eq_of_byHash
    -- Two views, a filter, a block hash and the held block record.
    {old new : ChainView} {f : Filter} {hash : Hash32} {record : BlockRecord}
    -- Both views share the same chain configuration.
    (hcfg : old.config = new.config)
    -- The first view holds `record` under `hash`.
    (hOld : old.byHash hash = some record)
    -- The second view holds `record` under `hash`.
    (hNew : new.byHash hash = some record) :
    -- Both views return the exact same log result for that hash.
    old.getLogs { f with blocks := .hash hash } =
      new.getLogs { f with blocks := .hash hash } := by
  simp [getLogs, filterBlocks, matchingLogs, hcfg, hOld, hNew, bind, Except.bind]

end ChainView

end EthLib.Execution.Rpc
