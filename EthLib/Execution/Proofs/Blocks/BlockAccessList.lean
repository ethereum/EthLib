module

public import EthLib.Execution.Blocks.BlockAccessList
public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Cryptography.Hash.Collision
public import EthLib.Serialization.Proofs.Rlp.FieldTuple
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
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Serialization.Rlp

/-! ## The codecs -/

instance : LawfulCodec StorageChange := LawfulCodec.ofFieldTuple _ _ (fun _ => rfl) (fun _ => rfl)

instance : LawfulCodec BalanceChange := LawfulCodec.ofFieldTuple _ _ (fun _ => rfl) (fun _ => rfl)

instance : LawfulCodec NonceChange := LawfulCodec.ofFieldTuple _ _ (fun _ => rfl) (fun _ => rfl)

instance : LawfulCodec CodeChange := LawfulCodec.ofFieldTuple _ _ (fun _ => rfl) (fun _ => rfl)

instance : LawfulCodec SlotChanges := LawfulCodec.ofFieldTuple _ _ (fun _ => rfl) (fun _ => rfl)

instance : LawfulCodec AccountChanges := LawfulCodec.ofFieldTuple _ _ (fun _ => rfl) (fun _ => rfl)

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

/-- Before Heze, a list holds at most the items that the gas limit pays for. -/
theorem itemLimit_of_lt_heze {fork : Fork} (h : fork < .heze) (gasLimit : Nat) :
    itemLimit fork gasLimit = gasLimit / ITEM_COST := by
  rw [itemLimit, balSystemItems, ite_eq_right (show ¬Fork.heze ≤ fork from Nat.not_le_of_lt h),
    Nat.add_zero]

/-- From Heze, a list may hold 12,000 more items than the gas limit pays for, as EIP-8483 allows. -/
theorem itemLimit_of_heze {fork : Fork} (h : .heze ≤ fork) (gasLimit : Nat) :
    itemLimit fork gasLimit = gasLimit / ITEM_COST + BAL_SYSTEM_ITEMS := by
  rw [itemLimit, balSystemItems, ite_eq_left h]

/-- The checks of a list pass exactly when each of its three parts passes. -/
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

/-- In an account that passes its checks, no slot is written twice. -/
theorem nodup_slots_of_checkAccount {a : AccountChanges} (h : checkAccount a = .ok ()) :
    (a.storageChanges.map (·.slot)).Nodup := by
  have hKeys := (List.nodup_append.mp (nodup_keys_of_checkAccount h)).1
  rw [show a.storageChanges.map (·.slot.toNat) = (a.storageChanges.map (·.slot)).map BitVec.toNat by
    simp [Function.comp_def]] at hKeys
  exact List.Pairwise.of_map BitVec.toNat (fun _ _ hne heq => hne (congrArg _ heq)) hKeys

/-! ## The hash -/

/-- Two lists with the same hash are equal, or their encodings are a Keccak-256 collision. -/
theorem hash_binding {bal1 bal2 : BlockAccessList} {digest : Hash32}
    -- The first list has the hash `digest`.
    (hash1 : hash bal1 = .ok digest)
    -- The second list has the same hash.
    (hash2 : hash bal2 = .ok digest) :
    -- Case 1: the two lists are equal.
    bal1 = bal2 ∨
      -- Case 2: the first list encodes to `bytes1`, and the second to `bytes2`.
      ∃ bytes1 bytes2, Codec.encode bal1 = .ok bytes1 ∧ Codec.encode bal2 = .ok bytes2 ∧
        -- The two encodings differ, and Keccak-256 gives them the same hash.
        IsCollision keccak256 (bytes1, bytes2) := by
  obtain ⟨bytes1, encoded1, hashed1⟩ := bind_ok_iff.mp hash1
  obtain ⟨bytes2, encoded2, hashed2⟩ := bind_ok_iff.mp hash2
  by_cases same : bytes1 = bytes2
  -- One byte string encodes only one list.
  · subst same
    exact .inl (Codec.encode_injective encoded1 encoded2)
  -- Two byte strings with the same hash are a collision.
  · exact .inr ⟨bytes1, bytes2, encoded1, encoded2, same,
      (Except.ok.inj hashed1).trans (Except.ok.inj hashed2).symm⟩

end BlockAccessList

end EthLib.Execution.Blocks
