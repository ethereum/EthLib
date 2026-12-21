module

public import EthLib.Execution.Blocks.BlockAccessList
public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Serialization.Proofs.Rlp.Codec
import EthLib.Base.Proofs.CodeInjective
import EthLib.Base.Proofs.ListChain

/-!
# Proofs: block access lists

The RLP codec of a block access list is lawful.

So a list decodes from exactly one byte string, its encoding, and its hash commits to its value.

A list that passes the checks names each account once.

In each account, no storage key appears twice among the written and the read keys.

So the size rule counts the accounts and the distinct keys of each account.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Serialization.Rlp

/-! ## The codecs -/

instance : LawfulCodec StorageChange where
  ofItem_toItem c := by
    show StorageChange.ofItem (StorageChange.toItem c) = _
    simp_record_roundtrip StorageChange.ofItem StorageChange.toItem
  toItem_of_ofItem {item c} hDecode := by
    change StorageChange.ofItem item = .ok c at hDecode
    unfold StorageChange.ofItem at hDecode
    decode_fields_toItem hDecode 2

instance : LawfulCodec BalanceChange where
  ofItem_toItem c := by
    show BalanceChange.ofItem (BalanceChange.toItem c) = _
    simp_record_roundtrip BalanceChange.ofItem BalanceChange.toItem
  toItem_of_ofItem {item c} hDecode := by
    change BalanceChange.ofItem item = .ok c at hDecode
    unfold BalanceChange.ofItem at hDecode
    decode_fields_toItem hDecode 2

instance : LawfulCodec NonceChange where
  ofItem_toItem c := by
    show NonceChange.ofItem (NonceChange.toItem c) = _
    simp_record_roundtrip NonceChange.ofItem NonceChange.toItem
  toItem_of_ofItem {item c} hDecode := by
    change NonceChange.ofItem item = .ok c at hDecode
    unfold NonceChange.ofItem at hDecode
    decode_fields_toItem hDecode 2

instance : LawfulCodec CodeChange where
  ofItem_toItem c := by
    show CodeChange.ofItem (CodeChange.toItem c) = _
    simp_record_roundtrip CodeChange.ofItem CodeChange.toItem
  toItem_of_ofItem {item c} hDecode := by
    change CodeChange.ofItem item = .ok c at hDecode
    unfold CodeChange.ofItem at hDecode
    decode_fields_toItem hDecode 2

instance : LawfulCodec SlotChanges where
  ofItem_toItem c := by
    show SlotChanges.ofItem (SlotChanges.toItem c) = _
    simp_record_roundtrip SlotChanges.ofItem SlotChanges.toItem
  toItem_of_ofItem {item c} hDecode := by
    change SlotChanges.ofItem item = .ok c at hDecode
    unfold SlotChanges.ofItem at hDecode
    decode_fields_toItem hDecode 2

instance : LawfulCodec AccountChanges where
  ofItem_toItem c := by
    show AccountChanges.ofItem (AccountChanges.toItem c) = _
    simp_record_roundtrip AccountChanges.ofItem AccountChanges.toItem
  toItem_of_ofItem {item c} hDecode := by
    change AccountChanges.ofItem item = .ok c at hDecode
    unfold AccountChanges.ofItem at hDecode
    decode_fields_toItem hDecode 6

namespace BlockAccessList

/-- Two errors with one code come from one constructor. -/
theorem Error.code_injective (e₁ e₂ : Error) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective Error.code

/-! ## The checks -/

/-- The address test passes exactly when the numbers of the addresses ascend. -/
theorem checkAddresses_eq_ok_iff (bal : BlockAccessList) :
    checkAddresses bal = .ok () ↔ isChain (· < ·) (bal.map (·.address.toNat)) = true := by
  rw [isChain_map, ← findChainBreak?_eq_none_iff]
  unfold checkAddresses
  split <;> simp_all [pure, Except.pure]

/-- The address test fails exactly at the first pair out of order, naming its second account. -/
theorem checkAddresses_eq_error_iff (bal : BlockAccessList) (e : Error) :
    checkAddresses bal = .error e ↔ ∃ i a b,
      -- The search finds the first pair of accounts out of order.
      findChainBreak? (fun a b => a.address.toNat < b.address.toNat) bal = some (i, a, b) ∧
      -- The error names the second account of that pair.
      e = .accountsNotAscending b.address := by
  unfold checkAddresses
  constructor
  · intro h
    split at h
    · rename_i found
      cases h
      exact ⟨_, _, _, found, rfl⟩
    · cases h
  · rintro ⟨i, a, b, found, rfl⟩
    simp [found]

/-- Before Hegotá, each full 2000 gas allows one item. -/
theorem itemLimit_of_lt_hegota {fork : Fork} (h : fork < .hegota) (gasLimit : Nat) :
    itemLimit fork gasLimit = gasLimit / 2000 := by
  have hpre : ¬.hegota ≤ fork := Nat.not_le_of_lt h
  simp [itemLimit, hpre, ITEM_COST]

/-- From Hegotá, each block may have 12000 more items. -/
theorem itemLimit_of_hegota_le {fork : Fork} (h : .hegota ≤ fork) (gasLimit : Nat) :
    itemLimit fork gasLimit = gasLimit / 2000 + 12000 := by
  simp [itemLimit, h, ITEM_COST, BAL_SYSTEM_ITEMS]

/-- A list passes exactly when its accounts and their order pass and it fits the item limit. -/
theorem check_eq_ok_iff (fork : Fork) (bal : BlockAccessList) (gasLimit : Nat) :
    check fork bal gasLimit = .ok () ↔ (∀ a ∈ bal, checkAccount a = .ok ()) ∧
      isChain (· < ·) (bal.map (·.address.toNat)) = true ∧
      itemCount bal ≤ itemLimit fork gasLimit := by
  simp only [check, bind_unit_ok_iff, forM_ok_iff, checkAddresses_eq_ok_iff, ensure_ok_iff]

/-- A list that passes the checks names each account once. -/
theorem nodup_addresses_of_check {fork : Fork} {bal : BlockAccessList} {gasLimit : Nat}
    (h : check fork bal gasLimit = .ok ()) : (bal.map (·.address)).Nodup := by
  have hKeys := nodup_of_isChain_decide ((check_eq_ok_iff fork bal gasLimit).mp h).2.1
    (fun _ _ _ => Nat.lt_trans) Nat.lt_irrefl
  rw [show bal.map (·.address.toNat) = (bal.map (·.address)).map Address.toNat by
    simp [Function.comp_def]] at hKeys
  exact List.Pairwise.of_map Address.toNat (fun _ _ hne heq => hne (congrArg _ heq)) hKeys

/-- In an account that passes its checks, no key is written twice, read twice, or both. -/
theorem nodup_keys_of_checkAccount {a : AccountChanges} (h : checkAccount a = .ok ()) :
    (a.storageChanges.map (·.slot.toNat) ++ a.storageReads.map (·.toNat)).Nodup := by
  simp only [checkAccount, bind_unit_ok_iff, ensure_ok_iff, forM_ok_iff] at h
  obtain ⟨hSlots, -, hReads, hDisjoint, -⟩ := h
  refine List.nodup_append.mpr ⟨nodup_of_isChain_decide hSlots (fun _ _ _ => Nat.lt_trans)
    Nat.lt_irrefl, nodup_of_isChain_decide hReads (fun _ _ _ => Nat.lt_trans) Nat.lt_irrefl, ?_⟩
  intro x hx y hy hxy
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
  have := hDisjoint r hr
  simp at this
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  exact this s hs hxy

end BlockAccessList

end EthLib.Execution.Blocks
