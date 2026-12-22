module

public import EthLib.Execution.Rpc.FilterChanges
public import EthLib.Execution.Proofs.Rpc.Filter
public import EthLib.Execution.Proofs.Rpc.Methods
import EthLib.Base.Proofs.Except

/-!
# Proofs: the changes that a polled filter reports

A poll reports as removed exactly the selected logs of the blocks that left the canonical chain.

It reports as added exactly the selected logs of the blocks that entered it.

With no change of the chain there is nothing to report, and with no reorg nothing is removed.

A second poll with no change reports nothing, and a poll of an uninstalled filter fails.

Every answer keeps the identifiers fresh and never gives one twice.

A filter method that fails changes no filter.
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Serialization.JsonRpc

namespace ChainView

/-- A block left between two views exactly when it was canonical in the old one and is gone.

Gone: at or above the lowest block of the new view, with no canonical block there of its hash. -/
theorem mem_leftBlocks {old new : ChainView} {r : BlockRecord} :
    r ∈ old.leftBlocks new ↔ r ∈ old.canonical ∧
      new.lowest.block.header.number ≤ r.block.header.number ∧
        ∀ r' ∈ new.canonical, r'.hash ≠ r.hash := by
  simp only [leftBlocks, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Option.isNone_iff_eq_none, canonicalByHash, List.find?_eq_none, beq_iff_eq]

/-- No block left between two views exactly when each old canonical block is still canonical.

That is asked only of the blocks at or above the lowest block of the new view. -/
theorem leftBlocks_eq_nil_iff {old new : ChainView} :
    old.leftBlocks new = [] ↔ ∀ r ∈ old.canonical,
      new.lowest.block.header.number ≤ r.block.header.number →
        ∃ r' ∈ new.canonical, r'.hash = r.hash := by
  simp only [leftBlocks, List.filter_eq_nil_iff, Bool.and_eq_true, decide_eq_true_eq,
    Option.isNone_iff_eq_none, canonicalByHash, List.find?_eq_none, beq_iff_eq, not_and,
    Classical.not_forall, Classical.not_not, exists_prop]

/-- No block leaves a view for the same view. -/
theorem leftBlocks_self (v : ChainView) : v.leftBlocks v = [] :=
  leftBlocks_eq_nil_iff.mpr fun r hr _ => ⟨r, hr, rfl⟩

/-- No block enters a view from the same view. -/
theorem enteredBlocks_self (v : ChainView) : v.enteredBlocks v = [] :=
  leftBlocks_self v

end ChainView

namespace Filter

/-- A tag fixes a bound of a polled range only when it is `earliest`, at the lowest block. -/
theorem pollBound_tag (v : ChainView) (t : BlockTag) :
    pollBound v (some (.tag t)) =
      if t = .earliest then some v.lowest.block.header.number else none := by
  cases t <;> rfl

/-- A range filter reads a block exactly when the block lies within each bound that it fixes. -/
theorem reads_range_iff {f : Filter} {fromBlock toBlock : Option BlockParam}
    (hf : f.blocks = .range fromBlock toBlock) (v : ChainView) (r : BlockRecord) :
    f.reads v r = true ↔
      (∀ n ∈ pollBound v fromBlock, n ≤ r.block.header.number) ∧
        ∀ n ∈ pollBound v toBlock, r.block.header.number ≤ n := by
  simp [reads, hf, Option.all_eq_true]

/-- The changes are the removed logs of the blocks that left, then the added logs of the entered.

Both read only the blocks that the filter reads, and keep the logs that it selects. -/
theorem changes_eq_ok {f : Filter} {old new : ChainView} {cs : List LogChange}
    (h : f.changes old new = .ok cs) :
    ∃ removed added, old.matchingLogs f ((old.leftBlocks new).filter (f.reads new)) = .ok removed ∧
      new.matchingLogs f ((old.enteredBlocks new).filter (f.reads new)) = .ok added ∧
      cs = removed.map ({ log := ·, removed := true }) ++
        added.map ({ log := ·, removed := false }) := by
  unfold changes at h
  obtain ⟨removed, hr, h⟩ := bind_ok_iff.mp h
  obtain ⟨added, ha, h⟩ := bind_ok_iff.mp h
  exact ⟨removed, added, hr, ha, (Except.ok.inj h).symm⟩

/-- A poll between a view and itself reports no log. -/
theorem changes_self (f : Filter) (v : ChainView) : f.changes v v = .ok [] := by
  simp only [changes, ChainView.leftBlocks_self, ChainView.enteredBlocks_self, List.filter_nil,
    ChainView.matchingLogs, List.mapM_nil, bind, Except.bind, pure, Except.pure, List.map_nil,
    List.append_nil, List.flatten_nil, List.flatMap_nil]

/-- Soundness of the removed logs: each is a selected log of a block that left.

The filter reads that block, and the log is in the receipt object of one of its transactions. -/
theorem changes_removed_sound {f : Filter} {old new : ChainView} {cs : List LogChange}
    (h : f.changes old new = .ok cs) {c : LogChange} (hc : c ∈ cs) (hrm : c.removed = true) :
    f.selects c.log.log = true ∧ ∃ r ∈ old.leftBlocks new, f.reads new r = true ∧
      ∃ infos, r.receiptInfos old.config = .ok infos ∧ ∃ info ∈ infos, c.log ∈ info.logs := by
  obtain ⟨removed, added, hr, -, rfl⟩ := changes_eq_ok h
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hs, r, hrb, hrest⟩ := ChainView.matchingLogs_sound hr l hl
    obtain ⟨hrb, hf⟩ := List.mem_filter.mp hrb
    exact ⟨hs, r, hrb, hf, hrest⟩
  · obtain ⟨l, -, rfl⟩ := List.mem_map.mp hc
    cases hrm

/-- Soundness of the added logs: each is a selected log of a block that entered.

The filter reads that block, and the log is in the receipt object of one of its transactions. -/
theorem changes_added_sound {f : Filter} {old new : ChainView} {cs : List LogChange}
    (h : f.changes old new = .ok cs) {c : LogChange} (hc : c ∈ cs) (hrm : c.removed = false) :
    f.selects c.log.log = true ∧ ∃ r ∈ old.enteredBlocks new, f.reads new r = true ∧
      ∃ infos, r.receiptInfos new.config = .ok infos ∧ ∃ info ∈ infos, c.log ∈ info.logs := by
  obtain ⟨removed, added, -, ha, rfl⟩ := changes_eq_ok h
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨l, -, rfl⟩ := List.mem_map.mp hc
    cases hrm
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hs, r, hrb, hrest⟩ := ChainView.matchingLogs_sound ha l hl
    obtain ⟨hrb, hf⟩ := List.mem_filter.mp hrb
    exact ⟨hs, r, hrb, hf, hrest⟩

/-- Completeness of the removed logs: each selected log of a block that left is reported removed.

The filter reads that block, and the poll answers. -/
theorem changes_removed_complete {f : Filter} {old new : ChainView} {cs : List LogChange}
    (h : f.changes old new = .ok cs) {r : BlockRecord} (hr : r ∈ old.leftBlocks new)
    (hf : f.reads new r = true) {infos : List ReceiptInfo}
    (hi : r.receiptInfos old.config = .ok infos) {info : ReceiptInfo} (hinfo : info ∈ infos)
    {l : LogInfo} (hl : l ∈ info.logs) (hs : f.selects l.log = true) :
        { log := l, removed := true } ∈ cs := by
  obtain ⟨removed, added, hrm, -, rfl⟩ := changes_eq_ok h
  exact List.mem_append_left _ (List.mem_map_of_mem
    (ChainView.matchingLogs_complete hrm (List.mem_filter.mpr ⟨hr, hf⟩) hi hinfo hl hs))

/-- Completeness of the added logs: each selected log of a block that entered is reported added.

The filter reads that block, and the poll answers. -/
theorem changes_added_complete {f : Filter} {old new : ChainView} {cs : List LogChange}
    (h : f.changes old new = .ok cs) {r : BlockRecord} (hr : r ∈ old.enteredBlocks new)
    (hf : f.reads new r = true) {infos : List ReceiptInfo}
    (hi : r.receiptInfos new.config = .ok infos) {info : ReceiptInfo} (hinfo : info ∈ infos)
    {l : LogInfo} (hl : l ∈ info.logs) (hs : f.selects l.log = true) :
        { log := l, removed := false } ∈ cs := by
  obtain ⟨removed, added, -, ha, rfl⟩ := changes_eq_ok h
  exact List.mem_append_right _ (List.mem_map_of_mem
    (ChainView.matchingLogs_complete ha (List.mem_filter.mpr ⟨hr, hf⟩) hi hinfo hl hs))

/-- With no reorg, a poll reports no removed log.

No reorg: each old canonical block at or above the new lowest block is still canonical. -/
theorem changes_not_removed {f : Filter} {old new : ChainView} {cs : List LogChange}
    (h : f.changes old new = .ok cs)
    (hno : ∀ r ∈ old.canonical, new.lowest.block.header.number ≤ r.block.header.number →
      ∃ r' ∈ new.canonical, r'.hash = r.hash) :
    ∀ c ∈ cs, c.removed = false := by
  obtain ⟨removed, added, hr, -, rfl⟩ := changes_eq_ok h
  rw [ChainView.leftBlocks_eq_nil_iff.mpr hno] at hr
  obtain rfl : removed = [] := (Except.ok.inj hr).symm
  intro c hc
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp (by simpa using hc)
  rfl

end Filter

/-- A filter polled at the view and arrivals of its last poll reports nothing. -/
theorem InstalledFilter.report_atLastPoll (kind : FilterKind) (v : ChainView)
    (arrivals : List Hash32) :
    (InstalledFilter.mk kind v arrivals.length).report v arrivals = .ok (Lean.Json.arr #[]) := by
  cases kind <;>
    simp [InstalledFilter.report, Filter.changes_self, ChainView.enteredBlocks_self, listJson,
      Functor.map, Except.map, pure, Except.pure]

namespace FilterTable

/-- Every installed identifier is below the next one, as each install keeps it. -/
def Fresh (s : FilterTable) : Prop :=
  ∀ p ∈ s.installed, p.1 < s.nextId

/-- An install keeps the identifiers fresh. -/
theorem install_fresh {s : FilterTable} (hs : s.Fresh) (kind : FilterKind) (v : ChainView)
    (arrivals : List Hash32) : (s.install kind v arrivals).2.Fresh := by
  intro p hp
  simp only [install, List.mem_cons] at hp ⊢
  rcases hp with rfl | hp
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (hs p hp)

/-- In a fresh table, the identifier that an install returns named no filter before. -/
theorem find_install_eq_none {s : FilterTable} (hs : s.Fresh) (kind : FilterKind)
    (v : ChainView) (arrivals : List Hash32) : s.find (s.install kind v arrivals).1 = none := by
  simp only [find, install, List.lookup_eq_none_iff]
  intro p hp
  simpa using Nat.ne_of_gt (hs p hp)

/-- The filter that an install returns is found under its identifier. -/
theorem find_install (s : FilterTable) (kind : FilterKind) (v : ChainView)
    (arrivals : List Hash32) :
    (s.install kind v arrivals).2.find (s.install kind v arrivals).1 =
      some { kind, viewAtLastPoll := v, arrivalCountAtLastPoll := arrivals.length } := by
  simp [find, install]

/-- After an uninstall, the identifier names no filter. -/
theorem find_uninstall (s : FilterTable) (id : Nat) : (s.uninstall id).2.find id = none :=
  List.lookup_filter_bne_self s.installed id

/-- An uninstall leaves the filters of the other identifiers as they were. -/
theorem find_uninstall_of_ne (s : FilterTable) {id id' : Nat} (hne : id' ≠ id) :
    (s.uninstall id).2.find id' = s.find id' :=
  List.lookup_filter_bne_of_ne s.installed hne

/-- A poll of an uninstalled identifier fails with the error of no filter. -/
theorem poll_uninstall (s : FilterTable) (id : Nat) (v : ChainView) (arrivals : List Hash32) :
    (s.uninstall id).2.poll id v arrivals = .error unknownFilter := by
  simp only [poll, find_uninstall]
  rfl

/-- After a poll, the filter of the identifier holds the view and arrivals of that poll. -/
private theorem lookup_map_atLastPoll (l : List (Nat × InstalledFilter)) (id : Nat) (v : ChainView)
    (arrivals : List Hash32) :
    -- The entry of `id` in the table, with the filter of `id` moved to this poll,
    (l.map fun (i, g) =>
        if i = id then
          (i, { g with viewAtLastPoll := v, arrivalCountAtLastPoll := arrivals.length })
        else (i, g)).lookup id =
      -- is the filter of `id` before, moved to this poll.
      (l.lookup id).map fun g =>
        { g with viewAtLastPoll := v, arrivalCountAtLastPoll := arrivals.length } := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, g⟩ := p
    by_cases hi : i = id
    · subst hi
      simp [List.lookup]
    · have : (id == i) = false := by simpa using Ne.symm hi
      simp [List.lookup, hi, this, ih]

/-- A poll of an installed filter answers with what that filter reports. -/
theorem poll_fst {s : FilterTable} {id : Nat} {g : InstalledFilter} (hf : s.find id = some g)
    (v : ChainView) (arrivals : List Hash32) :
    Prod.fst <$> s.poll id v arrivals = g.report v arrivals := by
  unfold poll
  rw [hf]
  dsimp only
  cases g.report v arrivals <;> rfl

/-- After a poll that succeeds, the filter of the identifier holds the view and arrivals of it. -/
theorem find_poll {s s' : FilterTable} {id : Nat} {v : ChainView} {arrivals : List Hash32}
    {result : Lean.Json} (h : s.poll id v arrivals = .ok (result, s')) :
    s'.find id = (s.find id).map fun g =>
      { g with viewAtLastPoll := v, arrivalCountAtLastPoll := arrivals.length } := by
  unfold poll at h
  cases hf : s.find id with
  | none =>
    simp only [hf] at h
    cases h
  | some g =>
    simp only [hf] at h
    obtain ⟨r, -, h⟩ := bind_ok_iff.mp h
    cases h
    simp only [find, lookup_map_atLastPoll]
    simp only [find] at hf
    simp [hf]

/-- A second poll at the view and arrivals of the first reports nothing. -/
theorem poll_poll {s s' : FilterTable} {id : Nat} {v : ChainView} {arrivals : List Hash32}
    {result : Lean.Json} (h : s.poll id v arrivals = .ok (result, s')) :
    Prod.fst <$> s'.poll id v arrivals = .ok (Lean.Json.arr #[]) := by
  have hfind := find_poll h
  cases hf : s.find id with
  | none =>
    unfold poll at h
    simp only [hf] at h
    cases h
  | some g =>
    rw [hf] at hfind
    rw [poll_fst hfind]
    exact InstalledFilter.report_atLastPoll g.kind v arrivals

/-- The empty table is fresh. -/
theorem fresh_empty : ({} : FilterTable).Fresh := by
  simp [Fresh]

/-- An uninstall keeps the identifiers fresh. -/
theorem uninstall_fresh {s : FilterTable} (hs : s.Fresh) (id : Nat) : (s.uninstall id).2.Fresh :=
  fun p hp => hs p (List.mem_filter.mp hp).1

/-- A poll keeps the identifiers fresh. -/
theorem poll_fresh {s s' : FilterTable} (hs : s.Fresh) {id : Nat} {v : ChainView}
    {arrivals : List Hash32} {result : Lean.Json}
    (h : s.poll id v arrivals = .ok (result, s')) : s'.Fresh := by
  unfold poll at h
  cases hf : s.find id with
  | none =>
    simp only [hf] at h
    cases h
  | some g =>
    simp only [hf] at h
    obtain ⟨r, -, h⟩ := bind_ok_iff.mp h
    cases h
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have := hs q hq
    obtain ⟨i, g⟩ := q
    by_cases hi : i = id <;> simpa [hi] using this

/-- A filter method keeps the identifiers fresh, so every later install returns a fresh one. -/
theorem dispatch_fresh {s s' : FilterTable} (hs : s.Fresh) {v : ChainView}
    {arrivals : List Hash32} {method : String} {params : List Lean.Json}
    {r : Except RpcError Lean.Json} (h : s.dispatch v arrivals method params = some (r, s')) :
    s'.Fresh := by
  unfold dispatch at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  -- The three installs: a fresh identifier on success, the same filters on an error.
  case h_1 | h_2 | h_3 =>
    split at h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · exact install_fresh hs _ v arrivals
    · exact hs
  -- The uninstall.
  case h_4 =>
    split at h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · exact uninstall_fresh hs _
    · exact hs
  -- The poll.
  case h_5 =>
    split at h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · rename_i hc
      obtain ⟨id, -, hc⟩ := bind_ok_iff.mp hc
      exact poll_fresh hs hc
    · exact hs
  -- The logs of a filter read the filters only.
  case h_6 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact hs

/-- A filter method that fails leaves the filters as they were. -/
theorem dispatch_eq_of_error {s s' : FilterTable} {v : ChainView} {arrivals : List Hash32}
    {method : String} {params : List Lean.Json} {e : RpcError}
    (h : s.dispatch v arrivals method params = some (.error e, s')) : s' = s := by
  unfold dispatch at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  case h_1 | h_2 | h_3 | h_4 | h_5 =>
    split at h <;> obtain ⟨he, rfl⟩ := Prod.mk.inj h
    · cases he
    · rfl
  case h_6 =>
    exact (Prod.mk.inj h).2.symm

/-- A poll keeps the next identifier. -/
theorem poll_nextId {s s' : FilterTable} {id : Nat} {v : ChainView} {arrivals : List Hash32}
    {result : Lean.Json} (h : s.poll id v arrivals = .ok (result, s')) : s'.nextId = s.nextId := by
  unfold poll at h
  cases hf : s.find id with
  | none =>
    simp only [hf] at h
    cases h
  | some g =>
    simp only [hf] at h
    obtain ⟨r, -, h⟩ := bind_ok_iff.mp h
    cases h
    rfl

/-- A filter method never lowers the next identifier, so an identifier is never given twice. -/
theorem dispatch_nextId_le {s s' : FilterTable} {v : ChainView} {arrivals : List Hash32}
    {method : String} {params : List Lean.Json} {r : Except RpcError Lean.Json}
    (h : s.dispatch v arrivals method params = some (r, s')) : s.nextId ≤ s'.nextId := by
  unfold dispatch at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  -- An install raises it by one, and its error keeps it.
  case h_1 | h_2 | h_3 =>
    split at h <;> obtain ⟨-, rfl⟩ := Prod.mk.inj h
    · exact Nat.le_succ _
    · exact Nat.le_refl _
  -- An uninstall keeps it.
  case h_4 =>
    split at h <;> obtain ⟨-, rfl⟩ := Prod.mk.inj h <;> exact Nat.le_refl _
  -- A poll keeps it.
  case h_5 =>
    split at h <;> obtain ⟨-, rfl⟩ := Prod.mk.inj h
    · rename_i hc
      obtain ⟨id, -, hc⟩ := bind_ok_iff.mp hc
      exact Nat.le_of_eq (poll_nextId hc).symm
    · exact Nat.le_refl _
  -- The logs of a filter read the filters only.
  case h_6 =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact Nat.le_refl _

/-- A method that installs a filter and succeeds returns the next identifier, and raises it. -/
theorem dispatch_install_ok {s s' : FilterTable} {v : ChainView} {arrivals : List Hash32}
    {method : String} {params : List Lean.Json} {j : Lean.Json}
    (hm : method = "eth_newFilter" ∨ method = "eth_newBlockFilter" ∨
      method = "eth_newPendingTransactionFilter")
    (h : s.dispatch v arrivals method params = some (.ok j, s')) :
    j = quantityJson s.nextId ∧ s'.nextId = s.nextId + 1 := by
  rcases hm with rfl | rfl | rfl <;>
  · simp only [dispatch, Option.some.injEq] at h
    split at h <;> obtain ⟨hj, rfl⟩ := Prod.mk.inj h
    · cases hj; exact ⟨rfl, rfl⟩
    · cases hj

/-- Every answer of a node that keeps filters never lowers the next identifier. -/
theorem answer_nextId_le (s : FilterTable) (v : ChainView) (arrivals : List Hash32)
    (r : Request) : s.nextId ≤ (s.answer v arrivals r).2.nextId := by
  unfold answer
  cases hd : s.dispatch v arrivals r.method r.params with
  | none => exact Nat.le_refl _
  | some p => exact dispatch_nextId_le hd

/-- Every answer of a node that keeps filters keeps their identifiers fresh. -/
theorem answer_fresh {s : FilterTable} (hs : s.Fresh) (v : ChainView) (arrivals : List Hash32)
    (r : Request) : (s.answer v arrivals r).2.Fresh := by
  unfold answer
  cases hd : s.dispatch v arrivals r.method r.params with
  | none => exact hs
  | some p => exact dispatch_fresh hs hd

/-- A node that keeps filters keeps their identifiers fresh over a request or a batch. -/
theorem serve_fresh {s : FilterTable} (hs : s.Fresh) (v : ChainView) (arrivals : List Hash32)
    (request : Except String Lean.Json) : (s.serve v arrivals request).2.Fresh :=
  ChainView.serveWith_preserves (P := Fresh) (fun r _ hs => answer_fresh hs v arrivals r) request hs

/-- A node that keeps filters never lowers the next identifier over a request or a batch.

So an identifier that it gives is never given again. -/
theorem serve_nextId_le (s : FilterTable) (v : ChainView) (arrivals : List Hash32)
    (request : Except String Lean.Json) : s.nextId ≤ (s.serve v arrivals request).2.nextId :=
  ChainView.serveWith_preserves (P := fun t : FilterTable => s.nextId ≤ t.nextId)
    (fun r t ht => Nat.le_trans ht (answer_nextId_le t v arrivals r)) request (Nat.le_refl _)

end FilterTable

end EthLib.Execution.Rpc
