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
      -- The value is an object with the members `fs`, those with the value `null` included.
      ∃ fs, members "filter" j = .ok fs ∧
        -- A member `address` reads as the addresses; without it, the filter takes any address.
        (match fs.lookup "address" with
          | some a => filterAddress a = .ok f.address
          | none => f.address = none) ∧
        -- A member `topics` reads as `null` or an array of topic positions; without it, none.
        (match fs.lookup "topics" with
          | some t => filterTopics t = .ok f.topics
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

/-- A bound of a range does not read from `null`. -/
private theorem blockNumberOrTagForRange_null_ne_ok (what : String) (b : BlockParam) :
    blockNumberOrTagForRange what .null ≠ .ok b := by
  simp [blockNumberOrTagForRange, blockNumberOrTag, blockTag, uint, uintDigits, hexDigits, bind,
    Except.bind, reject, throw, throwThe, MonadExceptOf.throw]

/-- A filter with `null` as its block hash, or as a bound, does not read.

Without a block hash the schema allows `null` for neither bound.

With one, a bound of any value is refused, EthLib's reading. -/
theorem filterOfJson_isOk_of_null {j : Lean.Json} {fs : List (String × Lean.Json)}
    {name : String}
    -- The value is an object with the members `fs`.
    (hfs : members "filter" j = .ok fs)
    -- The field is a bound or the block hash.
    (hname : name ∈ ["fromBlock", "toBlock", "blockHash"])
    -- The object gives that field the value `null`.
    (hnull : fs.lookup name = some .null) :
    -- No filter reads from it.
    (filterOfJson j).isOk = false := by
  rcases h : filterOfJson j with _ | f
  · rfl
  exfalso
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hname
  obtain ⟨fs', hfs', -, -, -, hblocks⟩ := filterOfJson_eq_ok_iff.mp h
  obtain rfl : fs' = fs := Except.ok.inj (hfs'.symm.trans hfs)
  split at hblocks
  · rcases hname with rfl | rfl | rfl
    · simp [hblocks.1] at hnull
    · simp [hblocks.2.1] at hnull
    · obtain ⟨hash, hj, -⟩ := hblocks.2.2
      rename_i hh
      rw [hh] at hnull
      cases Option.some.inj hnull ▸ hj
  · obtain ⟨fromBlock, toBlock, hfrom, hto, -⟩ := hblocks
    rcases hname with rfl | rfl | rfl
    · rw [hnull] at hfrom
      obtain ⟨b, hb, -⟩ := map_ok_iff.mp (by simpa [Option.mapM] using hfrom)
      exact blockNumberOrTagForRange_null_ne_ok _ b hb
    · rw [hnull] at hto
      obtain ⟨b, hb, -⟩ := map_ok_iff.mp (by simpa [Option.mapM] using hto)
      exact blockNumberOrTagForRange_null_ne_ok _ b hb
    · rename_i hh
      rw [hh] at hnull
      cases hnull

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
    (by rw [hll]; exact hs), hll, BlockRecord.receiptInfo_blockHash hri l hlmem⟩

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

/-- Two views with the same chain config that read the same blocks give the same answer.

This holds for both log lists and errors. -/
theorem getLogs_eq_of_filterBlocks_eq {old new : ChainView} {f : Filter}
    -- Both views share the same chain configuration.
    (sameConfig : old.config = new.config)
    -- Both views read the same blocks, or fail with the same error.
    (sameBlocks : old.filterBlocks f.blocks = new.filterBlocks f.blocks) :
    -- Both views return the exact same log result.
    old.getLogs f = new.getLogs f := by
  simp [getLogs, matchingLogs, sameConfig, sameBlocks]

/-- Two views sharing a canonical prefix give the same answer on a range bounded by that prefix.

The bounds resolve to the same numbers in both views.

A bound at the head, omitted or `latest`, then holds only when both chains are the shared prefix.

This holds for both log lists and receipt errors. -/
theorem getLogs_range_eq_of_common_prefix
    -- Two views, a range filter, its resolved bounds, the shared prefix and the two tails.
    {old new : ChainView} {f : Filter} {fromBlock toBlock : Option BlockParam} {first last : Nat}
    {common before after : List BlockRecord}
    -- Both views share the same chain configuration.
    (sameConfig : old.config = new.config)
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
  apply getLogs_eq_of_filterBlocks_eq sameConfig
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
    -- Both views share the same chain configuration.
    (sameConfig : old.config = new.config)
    -- The filter reads the block of `hash`.
    (mode : f.blocks = .hash hash)
    -- Both views find the same block for `hash`, or both find none.
    (sameBlock : old.byHash hash = new.byHash hash) :
    -- Both views return the exact same log result for that hash.
    old.getLogs f = new.getLogs f :=
  getLogs_eq_of_filterBlocks_eq sameConfig (by simp [mode, filterBlocks, sameBlock])

end ChainView

private abbrev TopicSlot (α : Type) := Option (List α)

private abbrev TopicBox := List (TopicSlot Hash32)

private def slotAllows {α : Type} [BEq α] (slot : TopicSlot α) (a : α) : Bool :=
  match slot with
  | none => true
  | some xs => xs.isEmpty || xs.contains a

private theorem exists_slotAllows_union {α : Type} [BEq α] [LawfulBEq α]
    (xs : List (TopicSlot α)) (ne : xs ≠ []) :
    ∃ slot, ∀ a, slotAllows slot a ↔ ∃ t ∈ xs, slotAllows t a := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases he : xs = []
    · subst xs
      exact ⟨x, by simp⟩
    obtain ⟨y, hy⟩ := ih he
    suffices ∃ z, ∀ a, slotAllows z a ↔ slotAllows x a ∨ slotAllows y a by
      obtain ⟨z, hz⟩ := this
      exact ⟨z, fun a => by simp [hz, hy]⟩
    cases x with
    | none => exact ⟨none, by simp [slotAllows]⟩
    | some x =>
      cases y with
      | none => exact ⟨none, by simp [slotAllows]⟩
      | some y =>
        by_cases h : x = [] ∨ y = []
        · exact ⟨none, by rcases h with rfl | rfl <;> simp [slotAllows]⟩
        · exact ⟨some (x ++ y), by simp [slotAllows, (not_or.mp h).1, (not_or.mp h).2]⟩

private def topicsFit (box : TopicBox) (xs : List Hash32) : Prop :=
  box.length ≤ xs.length ∧ (box.zip xs).all fun z => Filter.takesTopic z.1 z.2

private theorem topicsFit_cons (h : TopicSlot Hash32) (box : TopicBox) (x : Hash32)
    (xs : List Hash32) :
    topicsFit (h :: box) (x :: xs) ↔ slotAllows h x ∧ topicsFit box xs := by
  have eq : Filter.takesTopic h x = slotAllows h x := by cases h <;> rfl
  simp [topicsFit, eq, and_left_comm]

private theorem topicsFit_splice (box : TopicBox) (xs ys : List Hash32) (n : Nat)
    (hx : topicsFit box xs) (hy : topicsFit box ys) (hn : n ≤ xs.length) :
    topicsFit box (xs.take n ++ ys.drop n) := by
  induction n generalizing xs ys box with
  | zero => simpa
  | succ n ih =>
    cases box with
    | nil => simp [topicsFit]
    | cons a box =>
      cases xs with
      | nil => simp at hn
      | cons x xs =>
        cases ys with
        | nil => simp [topicsFit] at hy
        | cons y ys =>
          obtain ⟨ha, hx⟩ := (topicsFit_cons ..).mp hx
          simpa only [List.take_succ_cons, List.drop_succ_cons, List.cons_append,
            topicsFit_cons] using
            And.intro ha (ih box xs ys hx ((topicsFit_cons ..).mp hy).2 (Nat.le_of_succ_le_succ hn))

private def anyBoxFits (boxes : List TopicBox) (xs : List Hash32) : Prop :=
  ∃ box ∈ boxes, topicsFit box xs

private theorem exists_slotAllows {α : Type} [BEq α] [LawfulBEq α] [Inhabited α]
    (a : TopicSlot α) : ∃ t, slotAllows a t := by
  cases a with
  | none => exact ⟨default, rfl⟩
  | some l =>
    cases l with
    | nil => exact ⟨default, rfl⟩
    | cons x _ => exact ⟨x, by simp [slotAllows]⟩

private theorem exists_topicsFit (box : TopicBox) : ∃ xs, topicsFit box xs := by
  induction box with
  | nil => exact ⟨[], by simp [topicsFit]⟩
  | cons a box ih =>
    obtain ⟨t, h⟩ := exists_slotAllows a
    obtain ⟨xs, hs⟩ := ih
    exact ⟨t :: xs, (topicsFit_cons ..).mpr ⟨h, hs⟩⟩

private theorem anyBoxFits_cons (boxes : List TopicBox) (hn : [] ∉ boxes) (t : Hash32)
    (ts : List Hash32) :
    anyBoxFits boxes (t :: ts) ↔
      ∃ box ∈ boxes, slotAllows (box.headD none) t ∧ topicsFit box.tail ts := by
  apply exists_congr
  intro box
  apply and_congr_right
  intro h
  cases box with
  | nil => contradiction
  | cons a box => exact topicsFit_cons ..

private theorem exists_box_iff_anyBoxFits (n : Nat) (boxes : List TopicBox)
    (bound : ∃ box ∈ boxes, box.length ≤ n)
    (mix : ∀ x y, anyBoxFits boxes x → anyBoxFits boxes y → ∀ i ≤ x.length,
      anyBoxFits boxes (x.take i ++ y.drop i)) :
    ∃ box, ∀ ts, topicsFit box ts ↔ anyBoxFits boxes ts := by
  induction n generalizing boxes with
  | zero =>
    obtain ⟨box, hb, h⟩ := bound
    have : box = [] := by simpa using h
    subst box
    exact ⟨[], fun ts => ⟨fun h => ⟨[], hb, h⟩, fun _ => by simp [topicsFit]⟩⟩
  | succ n ih =>
    by_cases nil : [] ∈ boxes
    · exact ⟨[], fun ts => ⟨fun h => ⟨[], nil, h⟩, fun _ => by simp [topicsFit]⟩⟩
    have tail (xs) : anyBoxFits (boxes.map List.tail) xs ↔ ∃ t, anyBoxFits boxes (t :: xs) := by
      constructor
      · rintro ⟨_, hm, hf⟩
        obtain ⟨box, hb, rfl⟩ := List.mem_map.mp hm
        obtain ⟨t, ht⟩ := exists_slotAllows (box.headD none)
        exact ⟨t, (anyBoxFits_cons boxes nil ..).mpr ⟨box, hb, ht, hf⟩⟩
      · rintro ⟨t, h⟩
        obtain ⟨box, hb, _, hf⟩ := (anyBoxFits_cons boxes nil ..).mp h
        exact ⟨_, List.mem_map_of_mem hb, hf⟩
    obtain ⟨z, hz, sz⟩ := bound
    have bnd : ∃ box ∈ boxes.map List.tail, box.length ≤ n :=
      ⟨_, List.mem_map_of_mem hz, by rw [List.length_tail]; omega⟩
    have rest := ih (boxes.map List.tail) bnd
    have ok : ∀ x y, anyBoxFits (boxes.map List.tail) x → anyBoxFits (boxes.map List.tail) y →
        ∀ i ≤ x.length, anyBoxFits (boxes.map List.tail) (x.take i ++ y.drop i) := by
      intro x y hx hy i hi
      obtain ⟨a, ha⟩ := (tail x).mp hx
      obtain ⟨b, hb⟩ := (tail y).mp hy
      exact (tail _).mpr ⟨a, by simpa using mix _ _ ha hb (i + 1) (by simpa)⟩
    obtain ⟨q, hq⟩ := rest ok
    obtain ⟨a, ha⟩ := exists_slotAllows_union (boxes.map (·.headD none)) (by
      have ne : boxes ≠ [] := by intro e; simp [e] at hz
      simpa)
    refine ⟨a :: q, ?_⟩
    intro ts
    cases ts with
    | nil =>
      refine ⟨by simp [topicsFit], ?_⟩
      rintro ⟨box, hb, hf⟩
      exact (nil ((show box = [] by simpa [topicsFit] using hf) ▸ hb)).elim
    | cons t ts =>
      rw [topicsFit_cons, ha, hq, tail]
      constructor
      · rintro ⟨⟨_, hm, h⟩, u, hu⟩
        obtain ⟨box, hb, rfl⟩ := List.mem_map.mp hm
        obtain ⟨ys, hy⟩ := exists_topicsFit box.tail
        have ht := (anyBoxFits_cons boxes nil t ys).mpr ⟨box, hb, h, hy⟩
        simpa using mix _ _ ht hu 1 (by simp)
      · intro h
        obtain ⟨box, hb, ht, _⟩ := (anyBoxFits_cons boxes nil ..).mp h
        exact ⟨⟨_, List.mem_map_of_mem hb, ht⟩, t, h⟩

private theorem selects_iff_slotAllows (f : Filter) (l : Log) :
    f.selects l ↔ slotAllows f.address l.address ∧ topicsFit f.topics l.topics := by
  unfold Filter.selects
  cases f.address <;> simp [slotAllows, topicsFit, Bool.and_eq_true, and_assoc]

private def anyFilterMatches (fs : List Filter) (a : Address) (ts : List Hash32) : Prop :=
  ∃ f ∈ fs, slotAllows f.address a ∧ topicsFit f.topics ts

private theorem any_selects_iff (fs : List Filter) (l : Log) :
    fs.any (fun f => f.selects l) ↔ anyFilterMatches fs l.address l.topics := by
  simp [List.any_eq_true, selects_iff_slotAllows, anyFilterMatches]

private theorem anyBoxFits_map_topics_iff (fs : List Filter) (ts : List Hash32) :
    anyBoxFits (fs.map Filter.topics) ts ↔ ∃ a, anyFilterMatches fs a ts := by
  constructor
  · rintro ⟨_, hm, h⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
    obtain ⟨a, ha⟩ := exists_slotAllows f.address
    exact ⟨a, f, hf, ha, h⟩
  · rintro ⟨a, f, hf, _, h⟩
    exact ⟨_, List.mem_map_of_mem hf, h⟩

/-- A nonempty union of log filters fits one filter exactly when closed under topic splicing. -/
theorem exists_filter_selects_eq_any_iff
    -- A nonempty list of filters and the block scope of the combined filter.
    (fs : List Filter) (ne : fs ≠ []) (scope : FilterBlocks) :
    -- Any two selected logs can swap topic suffixes at any cut point without leaving the union.
    (∀ x y : Log, fs.any (fun f => f.selects x) = true → fs.any (fun f => f.selects y) = true →
      ∀ i ≤ x.topics.length,
        fs.any (fun f => f.selects { x with topics := x.topics.take i ++ y.topics.drop i }) =
          true) ↔
    -- Equivalently, one filter with block scope `scope` selects the exact same logs.
    ∃ f : Filter, f.blocks = scope ∧ f.selects = fun l => fs.any (fun g => g.selects l) := by
  constructor
  · intro h
    have mix (a b : Address) (x y : List Hash32) (hx : anyFilterMatches fs a x)
        (hy : anyFilterMatches fs b y) (i : Nat) (hi : i ≤ x.length) :
        anyFilterMatches fs a (x.take i ++ y.drop i) :=
      (any_selects_iff fs _).mp
        (h { address := a, topics := x, data := .empty }
          { address := b, topics := y, data := .empty }
          ((any_selects_iff fs _).mpr hx) ((any_selects_iff fs _).mpr hy) i hi)
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil fs ne
    have bnd : ∃ box ∈ fs.map Filter.topics, box.length ≤ g.topics.length :=
      ⟨_, List.mem_map_of_mem hg, Nat.le_refl _⟩
    obtain ⟨ts, ht⟩ := exists_box_iff_anyBoxFits _ _ bnd (by
      intro x y hx hy i hi
      obtain ⟨a, hx⟩ := (anyBoxFits_map_topics_iff fs x).mp hx
      obtain ⟨b, hy⟩ := (anyBoxFits_map_topics_iff fs y).mp hy
      exact (anyBoxFits_map_topics_iff fs _).mpr ⟨a, mix a b x y hx hy i hi⟩)
    obtain ⟨addr, ha⟩ := exists_slotAllows_union (fs.map Filter.address) (by simpa)
    let f : Filter := { blocks := scope, address := addr, topics := ts }
    have eq : f.selects = fun l => fs.any (fun g => g.selects l) := by
      funext l
      apply Bool.eq_iff_iff.mpr
      rw [selects_iff_slotAllows, any_selects_iff]
      change slotAllows addr l.address ∧ topicsFit ts l.topics ↔ _
      rw [ha, ht, anyBoxFits_map_topics_iff]
      constructor
      · rintro ⟨⟨_, hm, hv⟩, b, hb⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
        obtain ⟨x, hx⟩ := exists_topicsFit k.topics
        simpa using mix l.address b x l.topics ⟨k, hk, hv, hx⟩ hb 0 (Nat.zero_le _)
      · rintro ⟨k, hk, hv, hx⟩
        exact ⟨⟨_, List.mem_map_of_mem hk, hv⟩, l.address, k, hk, hv, hx⟩
    exact ⟨f, rfl, eq⟩
  · rintro ⟨f, _, eq⟩ x y hx hy i hi
    have hx' : f.selects x = true := by rw [congrFun eq x]; exact hx
    have hy' : f.selects y = true := by rw [congrFun eq y]; exact hy
    rw [← congrFun eq]
    rw [selects_iff_slotAllows] at hx' hy' ⊢
    exact ⟨hx'.1, topicsFit_splice _ _ _ _ hx'.2 hy'.2 hi⟩

end EthLib.Execution.Rpc
