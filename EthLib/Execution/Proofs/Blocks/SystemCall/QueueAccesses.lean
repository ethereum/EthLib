module

public import EthLib.Execution.Proofs.State.Tracker

/-!
# Storage accesses of a queue contract

An SSTORE counts even if it writes the old value, by [EIP-7928, Storage][storage].

[storage]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7928.md#storage
-/

@[expose] public section

namespace EthLib.Execution.Blocks.RequestQueue

open EthLib.Base
open EthLib.Execution.State (TransactionState)

/-- A step adds just the given keys at one address and touches no other account. -/
structure AddsKeys (a : Address) (slots : List U256) (s t : TransactionState) : Prop where
  /-- Account reads stay at the target or come from the earlier state. -/
  accounts : ∀ x, x ∈ t.accountReads → x = a ∨ x ∈ s.accountReads
  /-- No account changes. -/
  writes : t.accountWrites = s.accountWrites
  /-- A new storage read belongs to the target. -/
  reads : ∀ x, x ∈ t.storageReads → x = a ∨ x ∈ s.storageReads
  /-- A slot counts once across reads and writes. -/
  keys : ∀ x k, (k ∈ t.storageReads.getD x ∅ ∨ k ∈ t.storageWrites.getD x ∅) ↔
    (k ∈ s.storageReads.getD x ∅ ∨ k ∈ s.storageWrites.getD x ∅) ∨
      x = a ∧ k ∈ slots.map U256.toBeBytes

namespace AddsKeys

variable {a : Address} {ks ls : List U256} {s t u : TransactionState}

/-- Reordering or dropping duplicate keys leaves the accesses unchanged. -/
theorem congr (h : AddsKeys a ks s t) (same : ∀ k, k ∈ ks ↔ k ∈ ls) :
    AddsKeys a ls s t := by
  refine ⟨h.accounts, h.writes, h.reads, fun x k => ?_⟩
  simp only [h.keys, List.mem_map, same]

/-- An unchanged state adds no keys. -/
theorem refl (a : Address) (s : TransactionState) : AddsKeys a [] s s := by
  exact ⟨fun _ h => .inr h, rfl, fun _ h => .inr h, by simp⟩

/-- Successive steps add the union of their keys. -/
theorem trans (h : AddsKeys a ks s t) (g : AddsKeys a ls t u) : AddsKeys a (ks ++ ls) s u := by
  refine ⟨?_, g.writes.trans h.writes, fun x hx => (g.reads x hx).elim Or.inl (h.reads x), ?_⟩
  · exact fun x hx => (g.accounts x hx).elim Or.inl (h.accounts x)
  · intro x k
    rw [g.keys, h.keys, List.map_append, List.mem_append]
    exact or_assoc.trans (or_congr_right and_or_left.symm)

/-- The read of a slot adds its key. -/
theorem read (a : Address) (k : U256) (s : TransactionState) :
    AddsKeys a [k] s (s.recordStorageRead a (U256.toBeBytes k)) := by
  refine ⟨fun _ h => .inr h, rfl, ?_, ?_⟩
  · intro x
    simp only [TransactionState.recordStorageRead, Std.ExtTreeMap.mem_insert,
      Std.compare_eq_iff_eq]
    exact Or.imp Eq.symm id
  · intro x y
    rw [TransactionState.mem_storageReads_recordStorageRead]
    simp only [List.map_cons, List.map_nil, List.mem_singleton, TransactionState.recordStorageRead]
    exact or_assoc.trans or_comm

/-- The implicit read and the write of one SSTORE add the same key. -/
theorem setStorage {k v : U256}
    (h : (s.recordStorageRead a (U256.toBeBytes k)).setStorage a (U256.toBeBytes k) v = .ok t) :
    AddsKeys a [k] s t := by
  obtain ⟨_, rfl⟩ := (TransactionState.setStorage_eq_ok_iff ..).mp h
  refine ⟨?_, rfl, (read a k s).reads, ?_⟩
  · intro x
    simp only [TransactionState.recordAccountRead, TransactionState.recordStorageRead,
      Std.ExtTreeSet.mem_insert, Std.compare_eq_iff_eq]
    exact Or.imp Eq.symm id
  · intro x y
    simp only [TransactionState.recordAccountRead,
      TransactionState.mem_storageReads_recordStorageRead,
      List.map_cons, List.map_nil, List.mem_singleton]
    by_cases he : x = a
    · subst x
      simp only [TransactionState.recordStorageRead, Std.ExtTreeMap.getD_insert_self,
        Std.ExtTreeMap.mem_insert, Std.compare_eq_iff_eq]
      grind
    · simp [TransactionState.recordStorageRead, Std.ExtTreeMap.getD_insert, Ne.symm he, he]

end AddsKeys

end EthLib.Execution.Blocks.RequestQueue
