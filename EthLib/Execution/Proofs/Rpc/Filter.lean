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
      obtain ⟨receipt, hr, -, -, -, -, hl⟩ := applyBodyTransaction_receipts hstep
      rw [hr, hl, List.flatMap_append, hinv]
      simp) h
  exact hR rfl

/-- A log with fewer topics than a filter has topic positions does not match it.

This holds whatever each position takes. -/
theorem Filter.selects_eq_false_of_length_lt {f : Filter} {log : Log}
    (h : log.topics.length < f.topics.length) : f.selects log = false := by
  simp [Filter.selects, Nat.not_le.mpr h]

/-- A block holds a log that a filter selects when one of its stored receipts does. -/
theorem Filter.selectsIn_eq_true {f : Filter} {r : BlockRecord} {log : Log}
    (hl : log ∈ r.receipts.flatMap (·.2.logs)) (hs : f.selects log = true) :
    f.selectsIn r = true := by
  obtain ⟨p, hp, hlp⟩ := List.mem_flatMap.mp hl
  simp only [Filter.selectsIn, List.any_eq_true]
  exact ⟨p, hp, log, hlp, hs⟩

/-- If no stored log matches, filtering the log objects gives an empty list. -/
private theorem filter_logs_eq_nil {f : Filter} {r : BlockRecord} {logs : List LogInfo}
    (h : r.receiptLogs = .ok logs) (hs : f.selectsIn r = false) :
    logs.filter (f.selects ·.log) = [] := by
  refine List.filter_eq_nil_iff.mpr fun l hl hsel => ?_
  have hm : l.log ∈ r.receipts.flatMap (·.2.logs) := by
    rw [← (BlockRecord.receiptLogs_eq_ok h).1]
    exact List.mem_map_of_mem hl
  have := Filter.selectsIn_eq_true hm (by simpa using hsel)
  rw [hs] at this
  cases this

/-- Reading the log objects of just the selected blocks keeps every selected log object. -/
private theorem mapM_filter_selectsIn {f : Filter} :
    ∀ {blocks : List BlockRecord} {logs : List (List LogInfo)},
      blocks.mapM BlockRecord.receiptLogs = .ok logs →
      ∃ kept, (blocks.filter f.selectsIn).mapM BlockRecord.receiptLogs = .ok kept ∧
        kept.flatten.filter (f.selects ·.log) = logs.flatten.filter (f.selects ·.log)
  | [], _, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨[], rfl, rfl⟩
  | r :: rest, _, h => by
    obtain ⟨ls, others, hr, hrest, rfl⟩ := mapM_cons_ok.mp h
    obtain ⟨kept, hkept, heq⟩ := mapM_filter_selectsIn (f := f) hrest
    cases hs : f.selectsIn r with
    | true =>
      refine ⟨ls :: kept, ?_, ?_⟩
      · simp only [List.filter_cons, hs, ↓reduceIte]
        exact mapM_cons_ok.mpr ⟨_, kept, hr, hkept, rfl⟩
      · simp only [List.flatten_cons, List.filter_append, heq]
    | false =>
      refine ⟨kept, ?_, ?_⟩
      · simpa only [List.filter_cons, hs, Bool.false_eq_true, ↓reduceIte] using hkept
      · simp only [List.flatten_cons, List.filter_append, filter_logs_eq_nil hr hs,
          List.nil_append, heq]

/-- Blocks with receipt objects have log objects: the logs of those receipt objects. -/
private theorem mapM_receiptLogs_of_receiptInfos {config : ChainConfig} :
    ∀ {blocks : List BlockRecord} {infos : List (List ReceiptInfo)},
      blocks.mapM (·.receiptInfos config) = .ok infos →
      blocks.mapM BlockRecord.receiptLogs = .ok (infos.map (·.flatMap (·.logs)))
  | [], _, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rfl
  | r :: rest, _, h => by
    obtain ⟨is, others, hr, hrest, rfl⟩ := mapM_cons_ok.mp h
    exact mapM_cons_ok.mpr ⟨_, _, BlockRecord.receiptLogs_of_receiptInfos hr,
      mapM_receiptLogs_of_receiptInfos hrest, rfl⟩

namespace Filter

/-- The matching logs of some blocks are the selected ones among their log objects.

Only the blocks with a log that the filter selects build their log objects.

The logs come in the order of the blocks, then of the logs in each block. -/
theorem matchingLogs_eq_ok {f : Filter} {blocks : List BlockRecord} {logs : List LogInfo}
    (h : f.matchingLogs blocks = .ok logs) :
    ∃ infos, (blocks.filter f.selectsIn).mapM BlockRecord.receiptLogs = .ok infos ∧
      logs = infos.flatten.filter (f.selects ·.log) := by
  unfold matchingLogs at h
  obtain ⟨infos, hi, h⟩ := bind_ok_iff.mp h
  exact ⟨infos, hi, by simpa [pure, Except.pure] using h.symm⟩

/-- Soundness of the match: every matching log matches the filter and is a log object of a block.

Its transaction index identifies both its transaction and its stored receipt. -/
theorem matchingLogs_sound {f : Filter} {blocks : List BlockRecord} {logs : List LogInfo}
    -- The match of the filter over the blocks gives the logs `logs`.
    (h : f.matchingLogs blocks = .ok logs) :
    -- The filter selects each log `l` of them.
    ∀ l ∈ logs, f.selects l.log = true ∧
      -- A block `r` gives the log objects `infos`, and `l` is one of them.
      ∃ r ∈ blocks, ∃ infos, r.receiptLogs = .ok infos ∧ l ∈ infos ∧
        -- The block hash of `l` is that of `r`.
        l.blockHash = r.hash ∧
        -- The transaction at the index of `l` in `r` is `tx`.
        ∃ tx receipt, r.block.transactions[l.transactionIndex]? = some tx ∧
          -- The receipt stored at that index is `receipt`.
          r.receipts[l.transactionIndex]?.map Prod.snd = some receipt ∧
          -- The transaction hash of `l` is the hash of `tx`.
          transactionHash tx = .ok l.transactionHash ∧
          -- The log of `l` is among the logs of `receipt`.
          l.log ∈ receipt.logs := by
  obtain ⟨infos, hi, rfl⟩ := matchingLogs_eq_ok h
  intro l hl
  obtain ⟨hl, hs⟩ := List.mem_filter.mp hl
  obtain ⟨is, his, hlinfo⟩ := List.mem_flatten.mp hl
  obtain ⟨r, hr, hri⟩ := mapM_ok_mem hi is his
  exact ⟨by simpa using hs, r, (List.mem_filter.mp hr).1, is, hri, hlinfo,
    (BlockRecord.receiptLogs_eq_ok hri).2.2 l hlinfo⟩

/-- Completeness of the match: every selected log object of one of the blocks is kept.

That includes the frame logs, and holds whenever the match succeeds. -/
theorem matchingLogs_complete_receiptLogs {f : Filter} {blocks : List BlockRecord}
    {logs : List LogInfo} (h : f.matchingLogs blocks = .ok logs) {r : BlockRecord}
    (hr : r ∈ blocks) {infos : List LogInfo} (hi : r.receiptLogs = .ok infos)
    {l : LogInfo} (hl : l ∈ infos) (hs : f.selects l.log = true) : l ∈ logs := by
  obtain ⟨infos', hi', rfl⟩ := matchingLogs_eq_ok h
  have hm : l.log ∈ r.receipts.flatMap (·.2.logs) := by
    rw [← (BlockRecord.receiptLogs_eq_ok hi).1]
    exact List.mem_map_of_mem hl
  have hsel := Filter.selectsIn_eq_true hm hs
  obtain ⟨is, his, hris⟩ := exists_mem_of_mapM_ok hi' (List.mem_filter.mpr ⟨hr, hsel⟩)
  obtain rfl : infos = is := Except.ok.inj (hi.symm.trans hris)
  exact List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨infos, his, hl⟩, by simpa using hs⟩

/-- Completeness of the match: every selected log of a receipt object of one of the blocks is kept.

That holds whenever the match succeeds. -/
theorem matchingLogs_complete {f : Filter} {blocks : List BlockRecord} {logs : List LogInfo}
    (h : f.matchingLogs blocks = .ok logs) {r : BlockRecord} (hr : r ∈ blocks)
    {config : ChainConfig} {infos : List ReceiptInfo} (hi : r.receiptInfos config = .ok infos)
    {info : ReceiptInfo} (hinfo : info ∈ infos) {l : LogInfo} (hl : l ∈ info.logs)
    (hs : f.selects l.log = true) : l ∈ logs :=
  matchingLogs_complete_receiptLogs h hr (BlockRecord.receiptLogs_of_receiptInfos hi)
    (List.mem_flatMap.mpr ⟨info, hinfo, hl⟩) hs

/-- Completeness of the match for the logs of a block: each matching log of its receipts is kept.

It comes as an object of the block that it is a log of.

That holds whenever the match succeeds. -/
theorem matchingLogs_complete_log {f : Filter} {blocks : List BlockRecord}
    {logs : List LogInfo} (h : f.matchingLogs blocks = .ok logs) {r : BlockRecord}
    (hr : r ∈ blocks) {log : Log} (hl : log ∈ r.receipts.flatMap (·.2.logs))
    (hs : f.selects log = true) :
    ∃ l ∈ logs, l.log = log ∧ l.blockHash = r.hash := by
  obtain ⟨infos', hi', -⟩ := matchingLogs_eq_ok h
  have hsel := Filter.selectsIn_eq_true hl hs
  obtain ⟨is, -, hris⟩ := exists_mem_of_mapM_ok hi' (List.mem_filter.mpr ⟨hr, hsel⟩)
  obtain ⟨hlogs, -, hm⟩ := BlockRecord.receiptLogs_eq_ok hris
  rw [← hlogs] at hl
  obtain ⟨l, hlmem, rfl⟩ := List.mem_map.mp hl
  exact ⟨l, matchingLogs_complete_receiptLogs h hr hris hlmem hs, rfl, (hm l hlmem).1⟩

end Filter

namespace ChainView

/-- The logs that the method returns are the matching logs of the blocks that the filter reads. -/
private theorem getLogs_eq_ok_matchingLogs {v : ChainView} {f : Filter} {logs : List LogInfo}
    (h : v.getLogs f = .ok logs) :
    ∃ blocks, v.filterBlocks f.blocks = .ok blocks ∧ f.matchingLogs blocks = .ok logs :=
  bind_ok_iff.mp h

/-- The method filters the stored logs in block order, then in log order within each block.

It reads log objects only for blocks with a matching log. -/
theorem getLogs_eq_ok {v : ChainView} {f : Filter} {logs : List LogInfo}
    (h : v.getLogs f = .ok logs) :
    ∃ blocks infos, v.filterBlocks f.blocks = .ok blocks ∧
      (blocks.filter f.selectsIn).mapM BlockRecord.receiptLogs = .ok infos ∧
      logs = infos.flatten.filter (f.selects ·.log) := by
  unfold getLogs at h
  obtain ⟨blocks, hb, h⟩ := bind_ok_iff.mp h
  unfold Filter.matchingLogs at h
  obtain ⟨infos, hi, h⟩ := bind_ok_iff.mp h
  exact ⟨blocks, infos, hb, hi, by simpa [pure, Except.pure] using h.symm⟩

/-- When every block that the filter reads has log objects, the answer is their selected ones.
-/
theorem getLogs_eq_receiptLogs {v : ChainView} {f : Filter} {blocks : List BlockRecord}
    {logs : List (List LogInfo)} (hb : v.filterBlocks f.blocks = .ok blocks)
    (hi : blocks.mapM BlockRecord.receiptLogs = .ok logs) :
    v.getLogs f = .ok (logs.flatten.filter (f.selects ·.log)) := by
  obtain ⟨kept, hkept, heq⟩ := mapM_filter_selectsIn (f := f) hi
  simp only [getLogs, Filter.matchingLogs, hb, hkept, heq, bind, Except.bind, pure, Except.pure]

/-- When every block has receipt objects, filtering their logs gives the same answer. -/
theorem getLogs_eq {v : ChainView} {f : Filter} {blocks : List BlockRecord}
    {infos : List (List ReceiptInfo)} (hb : v.filterBlocks f.blocks = .ok blocks)
    (hi : blocks.mapM (·.receiptInfos v.config) = .ok infos) :
    v.getLogs f = .ok ((infos.flatten.flatMap (·.logs)).filter (f.selects ·.log)) := by
  rw [getLogs_eq_receiptLogs hb (mapM_receiptLogs_of_receiptInfos hi)]
  simp only [List.flatMap_def, List.map_flatten, List.flatten_flatten, List.map_map]
  rfl

/-- An error after the blocks resolve comes from a block with a selected log.

The node could not build the log objects of that block. -/
theorem getLogs_eq_error {v : ChainView} {f : Filter} {blocks : List BlockRecord}
    {e : Serialization.JsonRpc.RpcError}
    (hb : v.filterBlocks f.blocks = .ok blocks) (h : v.getLogs f = .error e) :
    ∃ r ∈ blocks, f.selectsIn r = true ∧ r.receiptLogs = .error e := by
  simp only [getLogs, Filter.matchingLogs, hb, bind, Except.bind] at h
  cases hm : (blocks.filter f.selectsIn).mapM BlockRecord.receiptLogs with
  | ok infos => simp [hm, pure, Except.pure] at h
  | error e' =>
    rw [hm] at h
    cases h
    obtain ⟨r, hr, hre⟩ := exists_mem_of_mapM_error hm
    obtain ⟨hr, hs⟩ := List.mem_filter.mp hr
    exact ⟨r, hr, hs, hre⟩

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

/-- Each returned log matches the filter and is a log object of a block that the filter reads.

Its transaction index identifies both its transaction and its stored receipt. -/
theorem getLogs_sound {v : ChainView} {f : Filter} {logs : List LogInfo}
    (h : v.getLogs f = .ok logs) :
    ∃ blocks, v.filterBlocks f.blocks = .ok blocks ∧ ∀ l ∈ logs, f.selects l.log = true ∧
      ∃ r ∈ blocks, ∃ infos, r.receiptLogs = .ok infos ∧ l ∈ infos ∧
        l.blockHash = r.hash ∧ ∃ tx receipt,
          r.block.transactions[l.transactionIndex]? = some tx ∧
          r.receipts[l.transactionIndex]?.map Prod.snd = some receipt ∧
          transactionHash tx = .ok l.transactionHash ∧ l.log ∈ receipt.logs := by
  obtain ⟨blocks, hb, h⟩ := getLogs_eq_ok_matchingLogs h
  exact ⟨blocks, hb, Filter.matchingLogs_sound h⟩

/-- Every matching log object of a block that the filter reads is returned, including frame logs.
-/
theorem getLogs_complete_receiptLogs {v : ChainView} {f : Filter} {logs : List LogInfo}
    (h : v.getLogs f = .ok logs) {blocks : List BlockRecord}
    (hb : v.filterBlocks f.blocks = .ok blocks) {r : BlockRecord} (hr : r ∈ blocks)
    {infos : List LogInfo} (hi : r.receiptLogs = .ok infos)
    {l : LogInfo} (hl : l ∈ infos) (hs : f.selects l.log = true) :
    l ∈ logs := by
  obtain ⟨blocks', hb', h⟩ := getLogs_eq_ok_matchingLogs h
  obtain rfl : blocks = blocks' := Except.ok.inj (hb.symm.trans hb')
  exact Filter.matchingLogs_complete_receiptLogs h hr hi hl hs

/-- Each matching log of a receipt object of a block that the filter reads is returned. -/
theorem getLogs_complete {v : ChainView} {f : Filter} {logs : List LogInfo}
    (h : v.getLogs f = .ok logs) {blocks : List BlockRecord}
    (hb : v.filterBlocks f.blocks = .ok blocks) {r : BlockRecord} (hr : r ∈ blocks)
    {infos : List ReceiptInfo} (hi : r.receiptInfos v.config = .ok infos) {info : ReceiptInfo}
    (hinfo : info ∈ infos) {l : LogInfo} (hl : l ∈ info.logs) (hs : f.selects l.log = true) :
    l ∈ logs :=
  getLogs_complete_receiptLogs h hb hr (BlockRecord.receiptLogs_of_receiptInfos hi)
    (List.mem_flatMap.mpr ⟨info, hinfo, hl⟩) hs

/-- Every matching log in the stored receipts is returned with its block hash. -/
theorem getLogs_complete_log {v : ChainView} {f : Filter} {logs : List LogInfo}
    (h : v.getLogs f = .ok logs) {blocks : List BlockRecord}
    (hb : v.filterBlocks f.blocks = .ok blocks) {r : BlockRecord} (hr : r ∈ blocks) {log : Log}
    (hl : log ∈ r.receipts.flatMap (·.2.logs)) (hs : f.selects log = true) :
    ∃ l ∈ logs, l.log = log ∧ l.blockHash = r.hash := by
  obtain ⟨blocks', hb', h⟩ := getLogs_eq_ok_matchingLogs h
  obtain rfl : blocks = blocks' := Except.ok.inj (hb.symm.trans hb')
  exact Filter.matchingLogs_complete_log h hr hl hs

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

/-- Two views that read the same blocks give the same answer.

This holds for both log lists and errors. -/
theorem getLogs_eq_of_filterBlocks_eq {old new : ChainView} {f : Filter}
    -- Both views read the same blocks, or fail with the same error.
    (sameBlocks : old.filterBlocks f.blocks = new.filterBlocks f.blocks) :
    -- Both views return the exact same log result.
    old.getLogs f = new.getLogs f := by
  simp [getLogs, sameBlocks]

/-- Two views sharing a canonical prefix give the same answer on a range bounded by that prefix.

The bounds resolve to the same numbers in both views.

A bound at the head, omitted or `latest`, then holds only when both chains are the shared prefix.

This holds for both log lists and receipt errors. -/
theorem getLogs_range_eq_of_common_prefix
    -- Two views, a range filter, its resolved bounds, the shared prefix and the two tails.
    {old new : ChainView} {f : Filter} {fromBlock toBlock : Option BlockParam} {first last : Nat}
    {common before after : List BlockRecord}
    -- The filter selects a range of blocks.
    (mode : f.blocks = .range fromBlock toBlock)
    -- The first view's canonical chain is `common ++ before`.
    (oldChain : old.canonical = common ++ before)
    -- The second view's canonical chain is `common ++ after`.
    (newChain : new.canonical = common ++ after)
    -- The first bound resolves to `first` in the first view.
    (oldFirst : old.boundNumber fromBlock = .ok first)
    -- The last bound resolves to `last` in the first view.
    (oldLast : old.boundNumber toBlock = .ok last)
    -- The first bound resolves to `first` in the second view.
    (newFirst : new.boundNumber fromBlock = .ok first)
    -- The last bound resolves to `last` in the second view.
    (newLast : new.boundNumber toBlock = .ok last)
    -- The first bound is at or above the lowest block of the first view.
    (held : old.lowest.block.header.number ≤ first)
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
  -- A tail past `last` holds no block of the range.
  have empty (tail : List BlockRecord) (h : ∀ r ∈ tail, last < r.block.header.number) :
      tail.filter (fun r => first ≤ r.block.header.number && r.block.header.number ≤ last) =
        [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    simp [Nat.not_le.mpr (h r hr)]
  -- The prefix is not empty, since the lowest block of the first view is at or below `first`.
  obtain ⟨c, rest, rfl⟩ : ∃ c rest, common = c :: rest := by
    cases common with
    | cons c rest => exact ⟨c, rest, rfl⟩
    | nil =>
      have hmem : old.lowest ∈ before := by
        simp [lowest, oldChain]
      have := beyond _ (List.mem_append_left _ hmem)
      omega
  -- So both views have the same lowest block.
  have lowestOf (v : ChainView) (tail : List BlockRecord) (h : v.canonical = c :: tail) :
      v.lowest = c := by
    unfold lowest
    generalize v.nonempty = nonempty
    revert nonempty
    rw [h]
    intro _
    rfl
  have newHeld : new.lowest.block.header.number ≤ first := by
    rwa [lowestOf new _ newChain, ← lowestOf old _ oldChain]
  apply getLogs_eq_of_filterBlocks_eq
  rw [mode, filterBlocks_range_eq_ok_iff.mpr ⟨first, last, oldFirst, oldLast, held, ordered,
      oldHead, rfl⟩, filterBlocks_range_eq_ok_iff.mpr ⟨first, last, newFirst, newLast, newHeld,
      ordered, newHead, rfl⟩, oldChain, newChain, List.filter_append, List.filter_append,
    empty before (fun r hr => beyond r (List.mem_append_left _ hr)),
    empty after (fun r hr => beyond r (List.mem_append_right _ hr))]

/-- Two views that find the same block for a hash, or none, give the same answer for it.

This holds even if the block moves between the canonical chain and the side chain. -/
theorem getLogs_hash_eq_of_byHash_eq
    -- Two views, a filter and a block hash.
    {old new : ChainView} {f : Filter} {hash : Hash32}
    -- The filter reads the block of `hash`.
    (mode : f.blocks = .hash hash)
    -- Both views find the same block for `hash`, or both find none.
    (sameBlock : old.byHash hash = new.byHash hash) :
    -- Both views return the exact same log result for that hash.
    old.getLogs f = new.getLogs f :=
  getLogs_eq_of_filterBlocks_eq (by simp [mode, filterBlocks, sameBlock])

end ChainView

end EthLib.Execution.Rpc
