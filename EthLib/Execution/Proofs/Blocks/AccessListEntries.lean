module

public import EthLib.Execution.Proofs.Blocks.AccessListCoverage
public import EthLib.Execution.Proofs.Blocks.AccessListFollow

/-!
# Proofs: the reads and changes of one storage key in a built block access list

A key that the builder saw read or written, with no [changes][storage], appears once as a read.

Otherwise only its changes appear, in [strict order][order] of position.

[storage]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#storage
[order]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#ordering-uniqueness-and-determinism
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base

/-- The entry for an account records exactly the given changes of a key, or a single read. -/
def BlockAccessList.RecordsSlot (bal : BlockAccessList) (address : Address) (key : Bytes32)
    (changes : BlockAccessIndex → Option U256) : Prop :=
  ∃ entry ∈ bal, entry.address = address ∧
    -- The checks reject duplicates and slots listed as changed without a change.
    checkAddresses bal = .ok () ∧ checkAccount entry = .ok () ∧
    -- The key is a read exactly when no position has a change.
    (U256.fromBeBytes key ∈ entry.storageReads ↔ ∀ j, changes j = none) ∧
    -- Each change has the value recorded at its position.
    ∀ j v, (∃ s ∈ entry.storageChanges, s.slot = U256.fromBeBytes key ∧
      { blockAccessIndex := j, value := v } ∈ s.changes) ↔ changes j = some v

/-- The built list gives each named key exactly the changes that the builder recorded. -/
theorem AccessListBuilder.recordsSlot_build {b : AccessListBuilder} {address : Address}
    {key : Bytes32} (h : b.NamesKey address key) :
    b.build.RecordsSlot address key (fun j => (b.slotChanges address key)[j]?) := by
  obtain ⟨r, found, named⟩ := h
  refine ⟨r.toChanges address, toChanges_mem_build found, rfl, checkAddresses_build b,
    checkAccount_toChanges address r, ?_, ?_⟩
  · simp only [AccountRecord.toChanges, List.mem_mergeSort, List.mem_map, List.mem_filter,
      Std.ExtTreeSet.mem_toList, U256.fromBeBytes_injective.eq_iff, slotChanges, found,
      Option.bind_some, ← Std.ExtTreeMap.getD_eq_getD_getElem?]
    constructor
    · rintro ⟨_, ⟨_, empty⟩, rfl⟩ j
      simp [Std.ExtTreeMap.isEmpty_iff.mp empty]
    · intro unchanged
      -- A named key with an empty map of changes must be in the read set.
      have empty : r.storageChanges.getD key ∅ = ∅ :=
        Std.ExtTreeMap.ext_getElem? fun j => by simp [unchanged]
      exact ⟨key, ⟨named.resolve_left (by simp [empty]), by simp [empty]⟩, rfl⟩
  · intro j v
    simp only [AccountRecord.toChanges, List.mem_mergeSort, List.mem_map, List.mem_filter,
      Prod.exists, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, slotChanges, found,
      Option.bind_some]
    constructor
    · rintro ⟨_, ⟨k, values, ⟨hk, _⟩, rfl⟩, same, mem⟩
      -- A slot number identifies the original key of 32 bytes.
      obtain rfl := U256.fromBeBytes_injective same
      obtain ⟨⟨i, w⟩, hi, eq⟩ := List.mem_map.mp mem
      cases eq
      simpa [hk] using Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hi
    · intro hj
      cases hk : r.storageChanges[key]? with
      | none => simp [hk] at hj
      | some values =>
        simp only [hk, Option.getD_some] at hj
        -- A map with a change passes the filter that drops empty maps.
        have ne : values ≠ ∅ := fun eq => by simp [eq] at hj
        refine ⟨_, ⟨key, values, ⟨hk, by simp [ne]⟩, rfl⟩, rfl, ?_⟩
        exact List.mem_map.mpr ⟨(j, v), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hj, rfl⟩

end EthLib.Execution.Blocks
