module

public import EthLib.Execution.Proofs.Rpc.FilterChanges

/-!
# Proofs: the logs of one block across successive polls

Successive polls of a log filter report the changes from each view to the next.

Each time a block enters or leaves the canonical chain, they report its selected logs once.

The `removed` flags alternate, and the parity of the switches gives whether it ends canonical.
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Base

section Helpers

/-- Filtering a list by two predicates commutes. -/
private theorem filter_comm {α : Type} (xs : List α) (p q : α → Bool) :
    (xs.filter p).filter q = (xs.filter q).filter p := by
  simp only [List.filter_filter, Bool.and_comm]

/-- Restricting to one block hash before or after collecting receipt objects agrees. -/
private theorem mapM_receiptInfos_filter_hash (config : ChainConfig) (key : Hash32)
    {xs : List BlockRecord} {rows : List (List ReceiptInfo)}
    (h : xs.mapM (·.receiptInfos config) = .ok rows) :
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
      exact BlockRecord.receiptInfos_blockHash hfirst info hi l hli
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

/-- The matching logs of one block hash are the matching logs of the blocks with that hash. -/
private theorem matchingLogs_filter_hash (v : ChainView) (key : Hash32) {f : Filter}
    {xs : List BlockRecord} {ls : List LogInfo} (h : v.matchingLogs f xs = .ok ls) :
    v.matchingLogs f (xs.filter (·.hash == key)) = .ok (ls.filter (·.blockHash == key)) := by
  obtain ⟨rows, hrows, rfl⟩ := ChainView.matchingLogs_eq_ok h
  obtain ⟨kept, hk, eq⟩ := mapM_receiptInfos_filter_hash v.config key hrows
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

/-- Under a unique hash, the canonical blocks with the hash of a block are that block or none. -/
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

/-- The logs of one block that a filter selects, or none if its receipt objects fail. -/
private def blockMatchingLogs (v : ChainView) (f : Filter) (r : BlockRecord) : List LogInfo :=
  (v.matchingLogs f [r]).toOption.getD []

/-- The selected logs of a block depend on the view only through its chain configuration. -/
private theorem blockMatchingLogs_congr {a b : ChainView} (hcfg : a.config = b.config)
    (f : Filter) (r : BlockRecord) :
    blockMatchingLogs a f r = blockMatchingLogs b f r := by
  unfold blockMatchingLogs ChainView.matchingLogs
  rw [hcfg]

/-- The logs of the blocks that left, at one block hash, are that block's logs or none. -/
private theorem matchingLogs_leftBlocks_filter_hash {f : Filter} {u a b : ChainView}
    {r : BlockRecord} {logs : List LogInfo} (ha : UniqueBlockHash r a)
    (h : a.matchingLogs f ((a.leftBlocks b).filter (f.reads u)) = .ok logs) :
    logs.filter (·.blockHash == r.hash) =
      if canonicalPresent r a && !canonicalPresent r b &&
          decide (b.lowest.block.header.number ≤ r.block.header.number) && f.reads u r then
        blockMatchingLogs a f r else [] := by
  have pr := matchingLogs_filter_hash a r.hash h
  rw [leftBlocks_filter_hash f u a b r ha] at pr
  split at pr <;> rename_i flag
  · rw [ite_eq_left flag]
    unfold blockMatchingLogs
    rw [pr]
    rfl
  · rw [ite_eq_right flag]
    exact (Except.ok.inj pr.symm)

/-- A block at or above the lowest block of two views meets a lower bound in both or neither. -/
private theorem pollBound_all_ge_eq (a b : ChainView) (n : Nat)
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

/-- A block meets an upper bound in two views alike when `earliest` keeps it on one side. -/
private theorem pollBound_all_le_eq (a b : ChainView) (n : Nat) (p : Option BlockParam)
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

/-- A filter covers a block in two views alike when its bounds keep the block on one side. -/
private theorem reads_eq_of_lowest (f : Filter) (a b : ChainView) (r : BlockRecord)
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
    have right := pollBound_all_le_eq a b r.block.header.number hi fun eq => stable lo (eq ▸ h)
    simp only [pollBound_all_ge_eq a b _ ha hb lo, right]

/-- The logs of a block that a filter reports at a view, if it covers the block there. -/
private def selectedBlockLogs (v : ChainView) (f : Filter) (r : BlockRecord) : List LogInfo :=
  if f.reads v r then blockMatchingLogs v f r else []

/-- Some logs, each with the same `removed` flag. -/
private def tagLogs (logs : List LogInfo) (removed : Bool) : List LogChange :=
  logs.map fun l => { log := l, removed }

/-- The changes of one poll at one block hash. -/
private theorem changes_filter_hash {f : Filter} {a b : ChainView} {r : BlockRecord}
    {cs : List LogChange}
    -- The first view holds at most this record under its hash.
    (ha : UniqueBlockHash r a)
    -- The second view also holds at most this record under its hash.
    (hb : UniqueBlockHash r b)
    -- The block is at or above the lowest block of the first view.
    (la : a.lowest.block.header.number ≤ r.block.header.number)
    -- The block is at or above the lowest block of the second view.
    (lb : b.lowest.block.header.number ≤ r.block.header.number)
    -- The filter covers the block in both views alike.
    (read : f.reads b r = f.reads a r)
    -- Chain configuration agrees across both views.
    (cfgEq : b.config = a.config)
    -- Computing changes between the two views succeeds.
    (h : f.changes a b = .ok cs) :
    -- The block's logs appear only if it switched, flagged removed if it was canonical first.
    cs.filter (·.log.blockHash == r.hash) =
      if canonicalPresent r a != canonicalPresent r b then
        tagLogs (selectedBlockLogs a f r) (canonicalPresent r a)
      else [] := by
  obtain ⟨removed, added, hr, hd, rfl⟩ := Filter.changes_eq_ok h
  have rem := matchingLogs_leftBlocks_filter_hash ha hr
  have add := matchingLogs_leftBlocks_filter_hash hb hd
  rw [List.filter_append, List.filter_map, List.filter_map]
  change (removed.filter (·.blockHash == r.hash)).map _ ++
    (added.filter (·.blockHash == r.hash)).map _ = _
  rw [rem, add, read, blockMatchingLogs_congr cfgEq f r]
  cases canonicalPresent r a <;> cases canonicalPresent r b <;> cases hr : f.reads a r <;>
    simp [la, lb, tagLogs, selectedBlockLogs, hr]

/-- A flag, flipped when a count is odd. -/
private def parityFlip (p : Bool) (n : Nat) : Bool := p != (n % 2 == 1)

/-- One more count flips the flag once more. -/
private theorem parityFlip_succ (p : Bool) (n : Nat) :
    parityFlip p (n + 1) = parityFlip (!p) n := by
  by_cases h : n % 2 = 0
  · have next : (n + 1) % 2 = 1 := by omega
    cases p <;> simp [parityFlip, next, h]
  · have odd : n % 2 = 1 := by omega
    have next : (n + 1) % 2 = 0 := by omega
    cases p <;> simp [parityFlip, odd, next]

/-- Some logs repeated `n` times, with flags that alternate from a first one. -/
private def alternatingLogs (ls : List LogInfo) (p : Bool) (n : Nat) : List LogChange :=
  (List.range n).flatMap fun i => tagLogs ls (parityFlip p i)

/-- One more repetition puts one copy with the first flag in front. -/
private theorem alternatingLogs_succ (ls : List LogInfo) (p : Bool) (n : Nat) :
    alternatingLogs ls p (n + 1) = tagLogs ls p ++ alternatingLogs ls (!p) n := by
  unfold alternatingLogs
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  have start : parityFlip p 0 = p := by cases p <;> rfl
  simp only [parityFlip_succ, start]

/-- The pairs of each view and the next, from a first view on. -/
private def viewHops (first : ChainView) (views : List ChainView) :
    List (ChainView × ChainView) :=
  (first :: views).zip views

/-- The number of times a block enters or leaves the canonical chain along some views. -/
private def switchCount (r : BlockRecord) (first : ChainView) (views : List ChainView) : Nat :=
  (viewHops first views).countP fun e => canonicalPresent r e.1 != canonicalPresent r e.2

/-- The replay of one block, with the helpers of this section. -/
private theorem trace_filter_blockHash (f : Filter) (r : BlockRecord) (first : ChainView)
    (views : List ChainView) (rows : List (List LogChange))
    -- The change lists match consecutive views starting from the initial view.
    (trace : (viewHops first views).mapM (fun e => f.changes e.1 e.2) = .ok rows)
    -- In every view: a unique hash, at or above the lowest block, covered alike, one configuration.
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

end Helpers

/-- Along successive views, the changes report a block's logs once per switch, flags alternating. -/
theorem Filter.changes_trace_filter_blockHash (f : Filter) (first : ChainView)
    -- The views after the first.
    (views : List ChainView)
    -- The change lists between each view and the next, and a block.
    (rows : List (List LogChange)) (r : BlockRecord)
    -- Each list is the changes from one view to the next, from the first view on.
    (trace : ((first :: views).zip views).mapM (fun e => f.changes e.1 e.2) = .ok rows)
    -- Every view has the chain configuration of the first.
    (sameConfig : ∀ v ∈ first :: views, v.config = first.config)
    -- In every view the hash names at most this block, at or above the lowest block.
    (retained : ∀ v ∈ first :: views,
      (v.canonical.filter (·.hash == r.hash) = [] ∨
        v.canonical.filter (·.hash == r.hash) = [r]) ∧
      v.lowest.block.header.number ≤ r.block.header.number)
    -- If the range ends at `earliest`, the block is the lowest block in every view or in none.
    (earliestStable : ∀ lo, f.blocks = .range lo (some (.tag .earliest)) →
      ∀ v ∈ first :: views,
        (r.block.header.number ≤ v.lowest.block.header.number ↔
          r.block.header.number ≤ first.lowest.block.header.number)) :
    -- Whether the block is canonical, its switches, its selected logs (read when a switch exists).
    let present := fun v : ChainView => (v.canonicalByHash r.hash).isSome
    let switches := ((first :: views).zip views).countP (fun e => present e.1 != present e.2)
    let selected := if f.reads first r then (first.matchingLogs f [r]).toOption.getD [] else []
    -- The block ends canonical as it started, flipped when the switches are odd.
    present (views.getLastD first) = (present first != (switches % 2 == 1)) ∧
    -- The changes of this block are its selected logs once per switch, flags alternating.
    rows.flatten.filter (·.log.blockHash == r.hash) =
      (List.range switches).flatMap fun i =>
        selected.map fun l => { log := l, removed := present first != (i % 2 == 1) } := by
  apply trace_filter_blockHash f r first views rows trace
  intro v hv
  obtain ⟨fix, bound⟩ := retained v hv
  exact ⟨fix, bound, reads_eq_of_lowest f v first r bound (retained first (by simp)).2
    (fun lo h => earliestStable lo h v hv), sameConfig v hv⟩

end EthLib.Execution.Rpc
