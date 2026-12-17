module

public import EthLib.Execution.Rpc.FilterChanges
public import EthLib.Execution.Proofs.Rpc.Filter
import EthLib.Base.Proofs.Except

/-!
# Proofs: the changes that a polled filter reports

A poll reports as removed exactly the selected logs of the blocks that left the canonical chain.

It reports as added exactly the selected logs of the blocks that entered it.

With no change of the chain there is nothing to report, and with no reorg nothing is removed.

A poll reports each change once, and an uninstalled filter can no longer be polled.
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Serialization.JsonRpc

namespace ChainView

/-- No block left between two views exactly when each old canonical block is still canonical.

That is asked only of the blocks at or above the lowest block of the later view. -/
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

/-- The match of no block has no log. -/
theorem matchingLogs_nil (v : ChainView) (f : Filter) : v.matchingLogs f [] = .ok [] :=
  rfl

end ChainView

namespace Filter

/-- The changes are the removed matching logs of the blocks that left, then the added ones.

The added ones are those of the blocks that entered. -/
theorem changes_eq_ok {f : Filter} {old new : ChainView} {cs : List LogChange}
    (h : f.changes old new = .ok cs) :
    ∃ removed added, old.matchingLogs f ((old.leftBlocks new).filter f.reads) = .ok removed ∧
      new.matchingLogs f ((old.enteredBlocks new).filter f.reads) = .ok added ∧
      cs = removed.map (⟨·, true⟩) ++ added.map (⟨·, false⟩) := by
  unfold changes at h
  obtain ⟨removed, hr, h⟩ := bind_ok_iff.mp h
  obtain ⟨added, ha, h⟩ := bind_ok_iff.mp h
  exact ⟨removed, added, hr, ha, (Except.ok.inj h).symm⟩

/-- A poll between a view and itself reports no log. -/
theorem changes_self (f : Filter) (v : ChainView) : f.changes v v = .ok [] := by
  simp only [changes, ChainView.leftBlocks_self, ChainView.enteredBlocks_self, List.filter_nil,
    ChainView.matchingLogs_nil, bind, Except.bind, pure, Except.pure, List.map_nil,
    List.append_nil]

/-- Soundness of the removed logs: each is a selected log of a block that left.

The filter reads that block, and the log is in the receipt object of one of its transactions. -/
theorem changes_removed_sound {f : Filter} {old new : ChainView} {cs : List LogChange}
    (h : f.changes old new = .ok cs) {c : LogChange} (hc : c ∈ cs) (hrm : c.removed = true) :
    f.selects c.log.log = true ∧ ∃ r ∈ old.leftBlocks new, f.reads r = true ∧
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
    f.selects c.log.log = true ∧ ∃ r ∈ old.enteredBlocks new, f.reads r = true ∧
      ∃ infos, r.receiptInfos new.config = .ok infos ∧ ∃ info ∈ infos, c.log ∈ info.logs := by
  obtain ⟨removed, added, -, ha, rfl⟩ := changes_eq_ok h
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨l, -, rfl⟩ := List.mem_map.mp hc
    cases hrm
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hs, r, hrb, hrest⟩ := ChainView.matchingLogs_sound ha l hl
    obtain ⟨hrb, hf⟩ := List.mem_filter.mp hrb
    exact ⟨hs, r, hrb, hf, hrest⟩

/-- Completeness of the removed logs: every selected log of a block that left is reported removed.

That holds whenever the poll answers. -/
theorem changes_removed_complete {f : Filter} {old new : ChainView} {cs : List LogChange}
    (h : f.changes old new = .ok cs) {r : BlockRecord} (hr : r ∈ old.leftBlocks new)
    (hf : f.reads r = true) {infos : List ReceiptInfo}
    (hi : r.receiptInfos old.config = .ok infos) {info : ReceiptInfo} (hinfo : info ∈ infos)
    {l : LogInfo} (hl : l ∈ info.logs) (hs : f.selects l.log = true) : ⟨l, true⟩ ∈ cs := by
  obtain ⟨removed, added, hrm, -, rfl⟩ := changes_eq_ok h
  exact List.mem_append_left _ (List.mem_map_of_mem
    (ChainView.matchingLogs_complete hrm (List.mem_filter.mpr ⟨hr, hf⟩) hi hinfo hl hs))

/-- Completeness of the added logs: every selected log of a block that entered is reported added.

That holds whenever the poll answers. -/
theorem changes_added_complete {f : Filter} {old new : ChainView} {cs : List LogChange}
    (h : f.changes old new = .ok cs) {r : BlockRecord} (hr : r ∈ old.enteredBlocks new)
    (hf : f.reads r = true) {infos : List ReceiptInfo}
    (hi : r.receiptInfos new.config = .ok infos) {info : ReceiptInfo} (hinfo : info ∈ infos)
    {l : LogInfo} (hl : l ∈ info.logs) (hs : f.selects l.log = true) : ⟨l, false⟩ ∈ cs := by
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

/-- A filter polled at the view and pool of its last poll reports nothing. -/
theorem InstalledFilter.report_seen (kind : FilterKind) (v : ChainView) (pool : List Hash32) :
    (InstalledFilter.mk kind v pool).report v pool = .ok (Lean.Json.arr #[]) := by
  cases kind <;>
    simp [InstalledFilter.report, Filter.changes_self, ChainView.enteredBlocks_self, listJson,
      Functor.map, Except.map, pure, Except.pure]

namespace Filters

/-- Every installed identifier is below the next one, as each install keeps it. -/
def Fresh (s : Filters) : Prop :=
  ∀ p ∈ s.installed, p.1 < s.next

/-- An install keeps the identifiers fresh, and the identifier that it returns names no filter. -/
theorem install_fresh {s : Filters} (hs : s.Fresh) (kind : FilterKind) (v : ChainView)
    (pool : List Hash32) :
    (s.install kind v pool).2.Fresh ∧ s.find (s.install kind v pool).1 = none := by
  refine ⟨fun p hp => ?_, ?_⟩
  · simp only [install, List.mem_cons] at hp ⊢
    rcases hp with rfl | hp
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hs p hp)
  · simp only [find, install, List.lookup_eq_none_iff]
    intro p hp
    simpa using Nat.ne_of_gt (hs p hp)

/-- The filter that an install returns is found under its identifier. -/
theorem find_install (s : Filters) (kind : FilterKind) (v : ChainView) (pool : List Hash32) :
    (s.install kind v pool).2.find (s.install kind v pool).1 = some ⟨kind, v, pool⟩ := by
  simp [find, install]

/-- After an uninstall, the identifier names no filter. -/
theorem find_uninstall (s : Filters) (id : Nat) : (s.uninstall id).2.find id = none := by
  simp only [find, uninstall]
  rw [List.lookup_eq_none_iff]
  intro p hp
  have := (List.mem_filter.mp hp).2
  simp only [bne_iff_ne, ne_eq] at this ⊢
  exact fun h => this h.symm

/-- An uninstall leaves the filters of the other identifiers as they were. -/
theorem find_uninstall_of_ne (s : Filters) {id id' : Nat} (hne : id' ≠ id) :
    (s.uninstall id).2.find id' = s.find id' := by
  simp only [find, uninstall]
  induction s.installed with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, g⟩ := p
    by_cases hi : i = id
    · subst hi
      have : (id' == i) = false := by simpa using hne
      simp [List.lookup, this, ih]
    · have hb : (i != id) = true := by simpa using hi
      simp only [List.filter_cons, hb, ↓reduceIte, List.lookup]
      split <;> simp_all

/-- A poll of an uninstalled identifier fails with the error of no filter. -/
theorem changes_uninstall (s : Filters) (id : Nat) (v : ChainView) (pool : List Hash32) :
    (s.uninstall id).2.changes id v pool = .error unknownFilter := by
  simp only [changes, find_uninstall]
  rfl

/-- After a poll, the filter of the identifier holds the view and pool of that poll. -/
private theorem lookup_map_seen (l : List (Nat × InstalledFilter)) (id : Nat) (v : ChainView)
    (pool : List Hash32) :
    (l.map fun (i, g) =>
        if i = id then (i, { g with seen := v, seenPool := pool }) else (i, g)).lookup id =
      (l.lookup id).map fun g => { g with seen := v, seenPool := pool } := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, g⟩ := p
    by_cases hi : i = id
    · subst hi
      simp [List.lookup]
    · have : (id == i) = false := by simpa using Ne.symm hi
      simp [List.lookup, hi, this, ih]

/-- A second poll at the same view and pool reports nothing: each change is reported once. -/
theorem changes_changes {s s' : Filters} {id : Nat} {v : ChainView} {pool : List Hash32}
    {result : Lean.Json} (h : s.changes id v pool = .ok (result, s')) :
    Prod.fst <$> s'.changes id v pool = .ok (Lean.Json.arr #[]) := by
  unfold changes at h
  cases hf : s.find id with
  | none =>
    simp only [hf] at h
    cases h
  | some g =>
    simp only [hf] at h
    obtain ⟨r, -, h⟩ := bind_ok_iff.mp h
    cases h
    have hfind : find { s with installed := s.installed.map fun (i, g) =>
        if i = id then (i, { g with seen := v, seenPool := pool }) else (i, g) } id =
        some { g with seen := v, seenPool := pool } := by
      simp only [find, lookup_map_seen]
      simp only [find] at hf
      simp [hf]
    have hr := InstalledFilter.report_seen g.kind v pool
    unfold changes
    rw [hfind]
    simp only [hr, bind, Except.bind, pure, Except.pure]
    rfl

end Filters

end EthLib.Execution.Rpc
