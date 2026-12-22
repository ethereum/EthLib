module

public import EthLib.Execution.Proofs.Rpc.FilterChanges
import EthLib.Base.Proofs.Except
import EthLib.Serialization.Proofs.JsonRpc

/-!
# Proofs: replaying one block's logs across filter polls

A poll that fails leaves the filter cursor unchanged.

Each poll that succeeds advances the cursor and renders the changes since the previous reply.

For a retained block, the reported logs alternate removed flags once per canonical status switch.
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Serialization.JsonRpc
open Lean (Json)

/-- One poll request against a chain view and transaction-arrival list. -/
structure LogPoll where
  view : ChainView
  arrivals : List Hash32

/-- One successful JSON reply together with the chain view that produced it. -/
structure LogPollReply where
  view : ChainView
  json : Json

/-- The filter table and accumulated successful replies across a poll sequence. -/
structure LogPollState where
  table : FilterTable
  replies : List LogPollReply

/-- Advance a log-filter poll state by dispatching one `eth_getFilterChanges` request. -/
def pollLogFilterStep (id : Nat) (state : LogPollState) (poll : LogPoll) : LogPollState :=
  match state.table.dispatch poll.view poll.arrivals "eth_getFilterChanges" [quantityJson id] with
  | none => state
  | some (ans, nextTable) =>
    match ans with
    | .ok json => { table := nextTable, replies := state.replies ++ [{ view := poll.view, json }] }
    | .error _ => { table := nextTable, replies := state.replies }

/-- Install a log filter and run a sequence of `eth_getFilterChanges` polls. -/
def pollLogFilter (s : FilterTable) (f : Filter) (first : ChainView) (arrivals : List Hash32)
    (polls : List LogPoll) : LogPollState :=
  let installed := s.install (.logs f) first arrivals
  polls.foldl (pollLogFilterStep installed.1) { table := installed.2, replies := [] }

section Helpers

/-- Filtering a list by two predicates commutes. -/
private theorem filter_comm {α : Type} (xs : List α) (p q : α → Bool) :
    (xs.filter p).filter q = (xs.filter q).filter p := by
  simp only [List.filter_filter, Bool.and_comm]

/-- Each log in a block's receipt objects carries that block's hash. -/
private theorem receiptInfos_blockHash {r : BlockRecord} {config : ChainConfig}
    {infos : List ReceiptInfo} (h : r.receiptInfos config = .ok infos)
    {info : ReceiptInfo} (hi : info ∈ infos) {l : LogInfo} (hl : l ∈ info.logs) :
    l.blockHash = r.hash := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
  obtain ⟨_, _, _, _, hri⟩ := (BlockRecord.receiptInfos_eq_ok h).2.2 k hk
  exact ChainView.receiptInfo_blockHash hri l hl

/-- Restricting to one block hash before or after collecting receipt objects agrees. -/
private theorem projectReceipts (config : ChainConfig) (key : Hash32) {xs : List BlockRecord}
    {rows : List (List ReceiptInfo)} (h : xs.mapM (·.receiptInfos config) = .ok rows) :
    ∃ kept, (xs.filter (·.hash == key)).mapM (·.receiptInfos config) = .ok kept ∧
      kept.flatten.flatMap (·.logs) =
        (rows.flatten.flatMap (·.logs)).filter (·.blockHash == key) := by
  induction xs generalizing rows with
  | nil =>
    cases h
    exact ⟨[], rfl, rfl⟩
  | cons r xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨first, hfirst, h⟩ := bind_ok_iff.mp h
    obtain ⟨rest, hrest, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨kept, hk, eq⟩ := ih hrest
    have same (l : LogInfo) (hl : l ∈ first.flatMap (·.logs)) : l.blockHash = r.hash := by
      obtain ⟨info, hi, hli⟩ := List.mem_flatMap.mp hl
      exact receiptInfos_blockHash hfirst hi hli
    by_cases take : r.hash = key
    · have keep :
          (first.flatMap (·.logs)).filter (·.blockHash == key) = first.flatMap (·.logs) := by
        apply List.filter_eq_self.mpr
        intro l hl
        exact beq_iff_eq.mpr ((same l hl).trans take)
      refine ⟨first :: kept, ?_, ?_⟩
      · rw [List.filter_cons, ite_eq_left (beq_iff_eq.mpr take), List.mapM_cons, hfirst, hk]
        rfl
      · rw [List.flatten_cons, List.flatten_cons, List.flatMap_append, List.flatMap_append,
          List.filter_append, keep, eq]
    · have drop : (first.flatMap (·.logs)).filter (·.blockHash == key) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro l hl
        simp [same l hl, take]
      refine ⟨kept, ?_, ?_⟩
      · simpa [List.filter_cons, take] using hk
      · rw [List.flatten_cons, List.flatMap_append, List.filter_append, drop, List.nil_append, eq]

/-- Matching logs filtered to one block hash match logs read from that block alone. -/
private theorem projectMatchingLogs (v : ChainView) (key : Hash32) {f : Filter}
    {xs : List BlockRecord} {ls : List LogInfo} (h : v.matchingLogs f xs = .ok ls) :
    v.matchingLogs f (xs.filter (·.hash == key)) = .ok (ls.filter (·.blockHash == key)) := by
  obtain ⟨rows, hrows, rfl⟩ := ChainView.matchingLogs_eq_ok h
  obtain ⟨kept, hk, eq⟩ := projectReceipts v.config key hrows
  unfold ChainView.matchingLogs
  rw [filter_comm _ _ f.selectsIn, hk]
  change Except.ok ((kept.flatten.flatMap (·.logs)).filter (fun l => f.selects l.log)) = _
  rw [eq, filter_comm]

/-- Whether a block record's hash is canonical in a view. -/
private def canonicalPresent (r : BlockRecord) (v : ChainView) : Bool :=
  (v.canonicalByHash r.hash).isSome

/-- A view holds either no canonical record with the block's hash or that exact record. -/
private def UniqueBlockHash (r : BlockRecord) (v : ChainView) : Prop :=
  v.canonical.filter (·.hash == r.hash) = [] ∨
    v.canonical.filter (·.hash == r.hash) = [r]

private theorem filter_canonical_eq_ite {r : BlockRecord} {v : ChainView}
    (h : UniqueBlockHash r v) :
    v.canonical.filter (·.hash == r.hash) = if canonicalPresent r v then [r] else [] := by
  have absent : canonicalPresent r v = false ↔ v.canonical.filter (·.hash == r.hash) = [] := by
    simp [canonicalPresent, ChainView.canonicalByHash, List.find?_eq_none, List.filter_eq_nil_iff]
  cases c : canonicalPresent r v with
  | false => exact absent.mp c
  | true => exact h.resolve_left (fun he => Bool.noConfusion (c.symm.trans (absent.mpr he)))

/-- Restricting the blocks that left between two views to one hash yields at most that record. -/
private theorem leftBlocks_filter_hash (f : Filter) (u a b : ChainView) (r : BlockRecord)
    (ha : UniqueBlockHash r a) :
    ((a.leftBlocks b).filter (f.reads u)).filter (·.hash == r.hash) =
      if canonicalPresent r a && !canonicalPresent r b &&
          decide (b.lowest.block.header.number ≤ r.block.header.number) && f.reads u r then
        [r] else [] := by
  unfold ChainView.leftBlocks
  rw [filter_comm _ (f.reads u), filter_comm a.canonical, filter_canonical_eq_ite ha]
  have absent : (b.canonicalByHash r.hash).isNone = !canonicalPresent r b := by
    unfold canonicalPresent
    cases b.canonicalByHash r.hash <;> rfl
  cases ca : canonicalPresent r a <;> cases cb : canonicalPresent r b <;>
    by_cases le : b.lowest.block.header.number ≤ r.block.header.number <;>
    simp [List.filter_cons, absent, cb, le]

private def blockMatchingLogs (v : ChainView) (f : Filter) (r : BlockRecord) : List LogInfo :=
  (v.matchingLogs f [r]).toOption.getD []

private theorem blockMatchingLogs_congr {a b : ChainView} (hcfg : a.config = b.config)
    (f : Filter) (r : BlockRecord) :
    blockMatchingLogs a f r = blockMatchingLogs b f r := by
  unfold blockMatchingLogs ChainView.matchingLogs
  rw [hcfg]

private theorem selectDirection {f : Filter} {u a b : ChainView} {r : BlockRecord}
    {logs : List LogInfo} (ha : UniqueBlockHash r a)
    (h : a.matchingLogs f ((a.leftBlocks b).filter (f.reads u)) = .ok logs) :
    logs.filter (·.blockHash == r.hash) =
      if canonicalPresent r a && !canonicalPresent r b &&
          decide (b.lowest.block.header.number ≤ r.block.header.number) && f.reads u r then
        blockMatchingLogs a f r else [] := by
  have pr := projectMatchingLogs a r.hash h
  rw [leftBlocks_filter_hash f u a b r ha] at pr
  split at pr <;> rename_i flag
  · rw [ite_eq_left flag]
    unfold blockMatchingLogs
    rw [pr]
    rfl
  · rw [ite_eq_right flag]
    exact (Except.ok.inj pr.symm)

private theorem pollBound_lower_same (a b : ChainView) (n : Nat)
    (ha : a.lowest.block.header.number ≤ n) (hb : b.lowest.block.header.number ≤ n)
    (p : Option BlockParam) :
    (Filter.pollBound a p).all (· ≤ n) = (Filter.pollBound b p).all (· ≤ n) := by
  cases p with
  | none => rfl
  | some p =>
    cases p with
    | number _ => rfl
    | hash _ _ => rfl
    | tag t =>
      rw [Filter.pollBound_tag, Filter.pollBound_tag]
      by_cases h : t = .earliest <;> simp [h, ha, hb]

private theorem pollBound_upper_same (a b : ChainView) (n : Nat) (p : Option BlockParam)
    (stable : p = some (.tag .earliest) →
      (n ≤ a.lowest.block.header.number ↔ n ≤ b.lowest.block.header.number)) :
    (Filter.pollBound a p).all (n ≤ ·) = (Filter.pollBound b p).all (n ≤ ·) := by
  cases p with
  | none => rfl
  | some p =>
    cases p with
    | number _ => rfl
    | hash _ _ => rfl
    | tag t =>
      rw [Filter.pollBound_tag, Filter.pollBound_tag]
      by_cases h : t = .earliest
      · subst t
        simp [stable rfl]
      · simp [h]

private theorem reads_same (f : Filter) (a b : ChainView) (r : BlockRecord)
    (ha : a.lowest.block.header.number ≤ r.block.header.number)
    (hb : b.lowest.block.header.number ≤ r.block.header.number)
    (stable : ∀ lo, f.blocks = .range lo (some (.tag .earliest)) →
      (r.block.header.number ≤ a.lowest.block.header.number ↔
        r.block.header.number ≤ b.lowest.block.header.number)) :
    f.reads a r = f.reads b r := by
  unfold Filter.reads
  cases h : f.blocks with
  | hash _ => rfl
  | range lo hi =>
    have right := pollBound_upper_same a b r.block.header.number hi fun eq => stable lo (eq ▸ h)
    simp only [pollBound_lower_same a b _ ha hb lo, right]

private def selectedBlockLogs (v : ChainView) (f : Filter) (r : BlockRecord) : List LogInfo :=
  if f.reads v r then blockMatchingLogs v f r else []

private def tagLogs (logs : List LogInfo) (removed : Bool) : List LogChange :=
  logs.map fun l => { log := l, removed }

private theorem changes_filter_hash {f : Filter} {a b : ChainView} {r : BlockRecord}
    {cs : List LogChange}
    -- Both views hold at most this record under its hash.
    (ha : UniqueBlockHash r a)
    -- The second view also holds at most this record under its hash.
    (hb : UniqueBlockHash r b)
    -- The block lies above the pruning boundary of the first view.
    (la : a.lowest.block.header.number ≤ r.block.header.number)
    -- The block lies above the pruning boundary of the second view.
    (lb : b.lowest.block.header.number ≤ r.block.header.number)
    -- Filter readability agrees across both views.
    (read : f.reads b r = f.reads a r)
    -- Chain configuration agrees across both views.
    (cfgEq : b.config = a.config)
    -- Computing changes between the two views succeeds.
    (h : f.changes a b = .ok cs) :
    -- Reported logs for the block appear iff its canonical status switched.
    cs.filter (·.log.blockHash == r.hash) =
      if canonicalPresent r a != canonicalPresent r b then
        tagLogs (selectedBlockLogs a f r) (canonicalPresent r a)
      else [] := by
  obtain ⟨removed, added, hr, hd, rfl⟩ := Filter.changes_eq_ok h
  have rem := selectDirection ha hr
  have add := selectDirection hb hd
  rw [List.filter_append, List.filter_map, List.filter_map]
  change (removed.filter (·.blockHash == r.hash)).map _ ++
    (added.filter (·.blockHash == r.hash)).map _ = _
  rw [rem, add, read, blockMatchingLogs_congr cfgEq f r]
  cases canonicalPresent r a <;> cases canonicalPresent r b <;> cases hr : f.reads a r <;>
    simp [la, lb, tagLogs, selectedBlockLogs, hr]

private def parityFlip (p : Bool) (n : Nat) : Bool := p != (n % 2 == 1)

private theorem parityFlip_succ (p : Bool) (n : Nat) :
    parityFlip p (n + 1) = parityFlip (!p) n := by
  by_cases h : n % 2 = 0
  · have next : (n + 1) % 2 = 1 := by omega
    cases p <;> simp [parityFlip, next, h]
  · have odd : n % 2 = 1 := by omega
    have next : (n + 1) % 2 = 0 := by omega
    cases p <;> simp [parityFlip, odd, next]

private def alternatingLogs (ls : List LogInfo) (p : Bool) (n : Nat) : List LogChange :=
  (List.range n).flatMap fun i => tagLogs ls (parityFlip p i)

private theorem alternatingLogs_succ (ls : List LogInfo) (p : Bool) (n : Nat) :
    alternatingLogs ls p (n + 1) = tagLogs ls p ++ alternatingLogs ls (!p) n := by
  unfold alternatingLogs
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  have start : parityFlip p 0 = p := by cases p <;> rfl
  simp only [parityFlip_succ, start]

private def viewHops (first : ChainView) (views : List ChainView) :
    List (ChainView × ChainView) :=
  (first :: views).zip views

private def switchCount (r : BlockRecord) (first : ChainView) (views : List ChainView) : Nat :=
  (viewHops first views).countP fun e => canonicalPresent r e.1 != canonicalPresent r e.2

private theorem replayHistory (f : Filter) (r : BlockRecord) (first : ChainView)
    (views : List ChainView) (rows : List (List LogChange))
    -- The change lists match consecutive views starting from the initial view.
    (trace : (viewHops first views).mapM (fun e => f.changes e.1 e.2) = .ok rows)
    -- The block stays uniquely named, unpruned, equally readable, and under the same config.
    (stable : ∀ v ∈ first :: views, UniqueBlockHash r v ∧
      v.lowest.block.header.number ≤ r.block.header.number ∧
      f.reads v r = f.reads first r ∧ v.config = first.config) :
    -- Final presence flips by switch parity.
    canonicalPresent r (views.getLastD first) =
      parityFlip (canonicalPresent r first) (switchCount r first views) ∧
    -- Flattened logs for this block alternate removed flags once per switch.
    rows.flatten.filter (·.log.blockHash == r.hash) =
      alternatingLogs (selectedBlockLogs first f r)
        (canonicalPresent r first) (switchCount r first views) := by
  induction views generalizing first rows with
  | nil =>
    cases trace
    cases h : canonicalPresent r first <;>
      simp [switchCount, viewHops, parityFlip, h, alternatingLogs]
  | cons next rest ih =>
    obtain ⟨fixA, loA, _, _⟩ := stable first (by simp)
    obtain ⟨fixB, loB, read, cfgEq⟩ := stable next (by simp)
    have split : viewHops first (next :: rest) = (first, next) :: viewHops next rest := rfl
    rw [split, List.mapM_cons] at trace
    obtain ⟨cs, hc, trace⟩ := bind_ok_iff.mp trace
    obtain ⟨tail, ht, trace⟩ := bind_ok_iff.mp trace
    cases trace
    obtain ⟨endSeen, restLogs⟩ := ih next tail ht fun v hv => by
      obtain ⟨fixV, loV, eq, cV⟩ := stable v (List.mem_cons_of_mem _ hv)
      exact ⟨fixV, loV, eq.trans read.symm, cV.trans cfgEq.symm⟩
    have same : selectedBlockLogs next f r = selectedBlockLogs first f r := by
      unfold selectedBlockLogs
      rw [read, blockMatchingLogs_congr cfgEq f r]
    have count : switchCount r first (next :: rest) =
        switchCount r next rest +
          if canonicalPresent r first != canonicalPresent r next then 1 else 0 := by
      unfold switchCount
      rw [split, List.countP_cons]
    rw [List.getLastD_cons, endSeen, count, List.flatten_cons, List.filter_append,
      changes_filter_hash fixA fixB loA loB read cfgEq hc, restLogs, same]
    cases canonicalPresent r first <;> cases canonicalPresent r next <;>
      simp [parityFlip_succ, alternatingLogs_succ]

private theorem lookup_updateCursor (items : List (Nat × InstalledFilter)) (id : Nat)
    (v : ChainView) (n : Nat) :
    (items.map fun (k, g) =>
      if k = id then (k, { g with viewAtLastPoll := v, arrivalCountAtLastPoll := n })
      else (k, g)).lookup id =
    (items.lookup id).map fun g => { g with viewAtLastPoll := v, arrivalCountAtLastPoll := n } := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨k, g⟩ := item
    by_cases h : k = id
    · subst k
      simp [List.lookup]
    · have skip : (id == k) = false := by simpa using Ne.symm h
      simp [List.lookup, h, skip, ih]

private def renderChanges (cs : List LogChange) : Json :=
  listJson (fun c => logInfoJson c.removed c.log) cs

private theorem dispatch_getFilterChanges (s : FilterTable) (id : Nat) (v : ChainView)
    (arrivals : List Hash32) :
    s.dispatch v arrivals "eth_getFilterChanges" [quantityJson id] =
      some (match s.poll id v arrivals with
        | .ok (j, t) => (.ok j, t)
        | .error err => (.error err, s)) := by
  have decoded : FilterTable.readId [quantityJson id] = .ok id := by
    simp only [FilterTable.readId, ChainView.oneParam, pure, Except.pure, bind, Except.bind,
      ChainView.readParam, uint_quantityJson]
    rfl
  delta FilterTable.dispatch
  rw [decoded]
  dsimp only [bind, Except.bind]
  cases s.poll id v arrivals with
  | error _ => rfl
  | ok pair => cases pair; rfl

private theorem singlePoll {s : FilterTable} {id n : Nat} {a : ChainView} {f : Filter}
    -- The log filter is currently installed at view `a`.
    (hf : s.find id = some { kind := .logs f, viewAtLastPoll := a, arrivalCountAtLastPoll := n })
    -- The next view and transaction arrivals to poll against.
    (v : ChainView) (arrivals : List Hash32) :
    -- Either computing changes fails and the table is unchanged.
    (∃ err, f.changes a v = .error err ∧
      s.dispatch v arrivals "eth_getFilterChanges" [quantityJson id] = some (.error err, s)) ∨
    -- Or computing changes succeeds, renders the JSON, and moves the cursor to `v`.
    (∃ cs t, f.changes a v = .ok cs ∧
      s.dispatch v arrivals "eth_getFilterChanges" [quantityJson id] =
        some (.ok (renderChanges cs), t) ∧
      t.find id = some {
        kind := .logs f
        viewAtLastPoll := v
        arrivalCountAtLastPoll := arrivals.length
      }) := by
  rw [dispatch_getFilterChanges]
  cases change : f.changes a v with
  | error err =>
    left
    refine ⟨err, rfl, ?_⟩
    simp only [FilterTable.poll, hf, InstalledFilter.report, change, Functor.map, Except.map,
      bind, Except.bind]
  | ok cs =>
    right
    let t : FilterTable := { s with installed := s.installed.map fun (k, g) =>
      if k = id then
        (k, { g with viewAtLastPoll := v, arrivalCountAtLastPoll := arrivals.length })
      else (k, g) }
    refine ⟨cs, t, rfl, ?_, ?_⟩
    · simp only [FilterTable.poll, hf, InstalledFilter.report, change, Functor.map, Except.map,
        bind, Except.bind, pure, Except.pure]
      rfl
    · unfold FilterTable.find at hf
      simp [t, FilterTable.find, lookup_updateCursor, hf]

private theorem replayFold {s : FilterTable} {id n : Nat} {a : ChainView} {f : Filter}
    -- The log filter is installed at the starting view `a`.
    (hf : s.find id = some { kind := .logs f, viewAtLastPoll := a, arrivalCountAtLastPoll := n })
    -- The polls to dispatch and the replies already collected.
    (polls : List LogPoll) (pre : List LogPollReply) :
    -- The resulting table and reply list after folding all polls.
    let out := polls.foldl (pollLogFilterStep id) { table := s, replies := pre }
    -- There are newly collected replies and matching per-hop change lists.
    ∃ replies : List LogPollReply, ∃ rows : List (List LogChange),
      -- New replies append after the prefix.
      out.replies = pre ++ replies ∧
      -- The filter cursor rests at the last successful view.
      (∃ count, out.table.find id = some {
        kind := .logs f
        viewAtLastPoll := (replies.map LogPollReply.view).getLastD a
        arrivalCountAtLastPoll := count
      }) ∧
      -- Consecutive successful views yield the change lists.
      (viewHops a (replies.map LogPollReply.view)).mapM (fun e => f.changes e.1 e.2) = .ok rows ∧
      -- Rendered JSON payloads match those change lists in order.
      replies.map LogPollReply.json = rows.map renderChanges := by
  induction polls generalizing s n a pre with
  | nil =>
    refine ⟨[], [], ?_, ⟨n, hf⟩, rfl, rfl⟩
    exact (List.append_nil _).symm
  | cons p ps ih =>
    rcases singlePoll hf p.view p.arrivals with ⟨err, _, bad⟩ | ⟨cs, t, got, good, found⟩
    · have step : pollLogFilterStep id { table := s, replies := pre } p =
          { table := s, replies := pre } := by
        unfold pollLogFilterStep
        rw [bad]
      rw [List.foldl_cons, step]
      exact ih hf pre
    · have step : pollLogFilterStep id { table := s, replies := pre } p =
          { table := t, replies := pre ++ [{ view := p.view, json := renderChanges cs }] } := by
        unfold pollLogFilterStep
        rw [good]
      rw [List.foldl_cons, step]
      obtain ⟨replies, rows, eq, ⟨count, last⟩, trace, outputs⟩ :=
        ih found (pre ++ [{ view := p.view, json := renderChanges cs }])
      refine ⟨{ view := p.view, json := renderChanges cs } :: replies, cs :: rows,
        ?_, ⟨count, ?_⟩, ?_, ?_⟩
      · rw [eq, List.append_assoc]
        rfl
      · rw [List.map_cons, List.getLastD_cons]
        exact last
      · change ((a, p.view) :: viewHops p.view (replies.map LogPollReply.view)).mapM _ = _
        rw [List.mapM_cons]
        simp only [got, trace, bind, Except.bind]
        rfl
      · rw [List.map_cons, List.map_cons, outputs]

end Helpers

/-- Polling a log filter advances its cursor only on success and renders the change lists. -/
theorem pollLogFilter_replies (s : FilterTable) (f : Filter) (first : ChainView)
    -- The initial arrival list at installation and the sequence of polls to dispatch.
    (arrivals : List Hash32) (polls : List LogPoll) :
    -- The installed filter, the folded poll outcome, and its sequence of successful views.
    let installed := s.install (.logs f) first arrivals
    let out := pollLogFilter s f first arrivals polls
    let views := out.replies.map LogPollReply.view
    -- There is a list of per-reply change lists matching the successful views.
    ∃ rows : List (List LogChange),
      -- The filter stays installed at the last successful view.
      (∃ count, out.table.find installed.1 = some {
        kind := .logs f
        viewAtLastPoll := views.getLastD first
        arrivalCountAtLastPoll := count
      }) ∧
      -- Each consecutive pair of successful views computes its changes cleanly.
      ((first :: views).zip views).mapM (fun e => f.changes e.1 e.2) = .ok rows ∧
      -- The JSON replies are those change lists rendered in order.
      out.replies.map LogPollReply.json =
        rows.map (fun cs => listJson (fun c => logInfoJson c.removed c.log) cs) := by
  dsimp only [pollLogFilter]
  obtain ⟨replies, rows, eq, last, trace, json⟩ :=
    replayFold (s.find_install (.logs f) first arrivals) polls []
  have eqReplies :
      (polls.foldl (pollLogFilterStep (s.install (.logs f) first arrivals).1)
        { table := (s.install (.logs f) first arrivals).2, replies := [] }).replies = replies := by
    simpa using eq
  refine ⟨rows, ?_, ?_, ?_⟩
  · rw [eqReplies]
    exact last
  · rw [eqReplies]
    exact trace
  · rw [eqReplies]
    exact json

/-- Polls report a retained block's logs once per switch with alternating removed flags. -/
theorem pollLogFilter_block_logs (f : Filter) (first : ChainView) (views : List ChainView)
    -- The change lists computed along the successful views, and the tracked block record.
    (rows : List (List LogChange)) (r : BlockRecord)
    -- The change lists match the consecutive successful views.
    (trace : ((first :: views).zip views).mapM (fun e => f.changes e.1 e.2) = .ok rows)
    -- Every observed view shares the chain configuration of the initial view.
    (sameConfig : ∀ v ∈ first :: views, v.config = first.config)
    -- In every observed view the hash names at most this record, above the pruning boundary.
    (retained : ∀ v ∈ first :: views,
      (v.canonical.filter (·.hash == r.hash) = [] ∨
        v.canonical.filter (·.hash == r.hash) = [r]) ∧
      v.lowest.block.header.number ≤ r.block.header.number)
    -- An earliest upper bound stays on the same side of the block height throughout.
    (earliestStable : ∀ lo, f.blocks = .range lo (some (.tag .earliest)) →
      ∀ v ∈ first :: views,
        (r.block.header.number ≤ v.lowest.block.header.number ↔
          r.block.header.number ≤ first.lowest.block.header.number)) :
    -- Canonical presence, switch count, and selected logs of the block.
    let present := fun v : ChainView => (v.canonicalByHash r.hash).isSome
    let changes := ((first :: views).zip views).countP (fun e => present e.1 != present e.2)
    let selected := if f.reads first r then (first.matchingLogs f [r]).toOption.getD [] else []
    -- Final canonical presence flips from the initial presence by the parity of switches.
    present (views.getLastD first) = (present first != (changes % 2 == 1)) ∧
    -- All reported changes for this block are its selected logs alternating removed flags.
    rows.flatten.filter (·.log.blockHash == r.hash) =
      (List.range changes).flatMap fun i =>
        selected.map fun l => { log := l, removed := present first != (i % 2 == 1) } := by
  apply replayHistory f r first views rows trace
  intro v hv
  obtain ⟨fix, bound⟩ := retained v hv
  exact ⟨fix, bound, reads_same f v first r bound (retained first (by simp)).2
    (fun lo h => earliestStable lo h v hv), sameConfig v hv⟩

end EthLib.Execution.Rpc
