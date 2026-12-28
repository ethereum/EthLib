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

/-- The checks of a list pass exactly when each of its three parts passes. -/
theorem check_eq_ok_iff (bal : BlockAccessList) (gasLimit : Nat) :
    check bal gasLimit = .ok () ↔ (∀ a ∈ bal, checkAccount a = .ok ()) ∧
      isChain (· < ·) (bal.map (·.address.toNat)) = true ∧
      itemCount bal ≤ gasLimit / ITEM_COST := by
  simp only [check, bind_unit_ok_iff, forM_ok_iff, checkAddresses_eq_ok_iff, ensure_ok_iff]

/-- A list that passes the checks names each account once. -/
theorem nodup_addresses_of_check {bal : BlockAccessList} {gasLimit : Nat}
    (h : check bal gasLimit = .ok ()) : (bal.map (·.address)).Nodup := by
  have hKeys := nodup_of_isChain_decide ((check_eq_ok_iff bal gasLimit).mp h).2.1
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

/-- Strictly ascending 32-bit block access indices give a list of length at most `2 ^ 32`. -/
private theorem length_le_of_isChain_indices {α : Type} (idx : α → BlockAccessIndex) (l : List α)
    (h : isChain (· < ·) (l.map (fun x => (idx x).toNat)) = true) :
    l.length ≤ 2 ^ 32 := by
  have hnodup : (l.map (fun x => (idx x).toNat)).Nodup :=
    nodup_of_isChain_decide h (fun _ _ _ => Nat.lt_trans) Nat.lt_irrefl
  have hsub : l.map (fun x => (idx x).toNat) ⊆ List.range (2 ^ 32) := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
    exact List.mem_range.mpr (UInt32.toNat_lt _)
  have hlen := hnodup.length_le_of_subset hsub
  rwa [List.length_map, List.length_range] at hlen

/-- `List.range n` is strictly ascending. -/
private theorem pairwise_lt_range : ∀ n : Nat, (List.range n).Pairwise (· < ·)
  | 0 => .nil
  | n + 1 => by
    rw [List.range_succ_eq_map]
    refine List.Pairwise.cons ?_
      ((pairwise_lt_range n).map Nat.succ fun _ _ h => Nat.succ_lt_succ h)
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact Nat.zero_lt_succ i

/-- Mapping `List.range (2 ^ 32)` with consecutive 32-bit indices passes the ascending check. -/
private theorem isChain_range_indices {α : Type} (mk : Nat → α) (idx : α → BlockAccessIndex)
    (hidx : ∀ i < 2 ^ 32, (idx (mk i)).toNat = i) :
    isChain (· < ·) (((List.range (2 ^ 32)).map mk).map (fun x => (idx x).toNat)) = true := by
  rw [List.map_map]
  have hmap : (List.range (2 ^ 32)).map (fun i => (idx (mk i)).toNat) = List.range (2 ^ 32) :=
    Eq.trans (List.map_congr_left (fun i hi => hidx i (List.mem_range.mp hi))) (List.map_id _)
  show isChain (· < ·) ((List.range (2 ^ 32)).map (fun i => (idx (mk i)).toNat)) = true
  rw [hmap]
  exact isChain_decide_of_pairwise (pairwise_lt_range _)

/-- Summing lengths bounded by `n` gives at most `l.length * n`. -/
private theorem sum_slotChanges_le : ∀ (l : List SlotChanges) (n : Nat),
    (∀ s ∈ l, s.changes.length ≤ n) →
    (l.map (fun s => s.changes.length)).sum ≤ l.length * n
  | [], _, _ => Nat.zero_le _
  | s :: rest, n, h => by
    have hs := h s List.mem_cons_self
    have hrest := sum_slotChanges_le rest n (fun t ht => h t (List.mem_cons_of_mem s ht))
    show s.changes.length + (rest.map (fun s => s.changes.length)).sum ≤ (rest.length + 1) * n
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (rest.length * n) n]
    exact Nat.add_le_add hs hrest

/-- Every change list of an account that passes its checks holds at most `2 ^ 32` entries. -/
theorem change_lengths_le_of_checkAccount {a : AccountChanges}
    -- The account passes all EIP-7928 ordering and non-emptiness checks.
    (h : checkAccount a = .ok ()) :
    -- Balance changes hold at most `2 ^ 32` entries.
    a.balanceChanges.length ≤ 2 ^ 32 ∧
      -- Nonce changes hold at most `2 ^ 32` entries.
      a.nonceChanges.length ≤ 2 ^ 32 ∧
      -- Code changes hold at most `2 ^ 32` entries.
      a.codeChanges.length ≤ 2 ^ 32 ∧
      -- Every written storage slot holds at most `2 ^ 32` changes.
      ∀ s ∈ a.storageChanges, s.changes.length ≤ 2 ^ 32 := by
  simp only [checkAccount, bind_unit_ok_iff, ensure_ok_iff, forM_ok_iff] at h
  obtain ⟨-, hStorage, -, -, hBal, hNonce, hCode⟩ := h
  refine ⟨length_le_of_isChain_indices _ _ hBal,
    length_le_of_isChain_indices _ _ hNonce,
    length_le_of_isChain_indices _ _ hCode, fun s hs => ?_⟩
  exact length_le_of_isChain_indices _ _ (hStorage s hs).2

/-- An account in a passing list holds at most `(3 + written slots) * 2 ^ 32` change entries. -/
theorem total_changes_le_of_check {bal : BlockAccessList} {gasLimit : Nat} {a : AccountChanges}
    -- The account belongs to the block access list.
    (mem : a ∈ bal)
    -- The list passes the EIP-7928 checks at `gasLimit`.
    (h : check bal gasLimit = .ok ()) :
    -- Total balance, nonce, code and storage changes are bounded by `2 ^ 32` per list.
    a.balanceChanges.length + a.nonceChanges.length + a.codeChanges.length +
        (a.storageChanges.map (fun s => s.changes.length)).sum ≤
      (3 + a.storageChanges.length) * 2 ^ 32 := by
  obtain ⟨hBal, hNonce, hCode, hStorage⟩ :=
    change_lengths_le_of_checkAccount (((check_eq_ok_iff bal gasLimit).mp h).1 a mem)
  have hSum := sum_slotChanges_le a.storageChanges (2 ^ 32) hStorage
  have hMul : (3 + a.storageChanges.length) * 2 ^ 32 =
      3 * 2 ^ 32 + a.storageChanges.length * 2 ^ 32 := by
    rw [Nat.add_mul]
  omega

/-- One item passes at gas limit 2000 with `2 ^ 32` balance, nonce and code changes each. -/
theorem exists_full_account_changes (addr : Address) :
    -- There is a single-account block access list at `addr`.
    ∃ bal : BlockAccessList,
      -- It counts as one item under EIP-7928.
      itemCount bal = 1 ∧
      -- Each of its balance, nonce and code change lists has length `2 ^ 32`.
      (∀ a ∈ bal, a.balanceChanges.length = 2 ^ 32 ∧
        a.nonceChanges.length = 2 ^ 32 ∧ a.codeChanges.length = 2 ^ 32) ∧
      -- It passes at gas limit `2000`.
      check bal 2000 = .ok () ∧
      -- It fails at gas limit `1999`.
      check bal 1999 ≠ .ok () := by
  let bal : BlockAccessList := [{
    address := addr
    storageChanges := []
    storageReads := []
    balanceChanges := (List.range (2 ^ 32)).map fun i =>
      { blockAccessIndex := UInt32.ofNat i, balance := 0 }
    nonceChanges := (List.range (2 ^ 32)).map fun i =>
      { blockAccessIndex := UInt32.ofNat i, nonce := 0 }
    codeChanges := (List.range (2 ^ 32)).map fun i =>
      { blockAccessIndex := UInt32.ofNat i, code := ByteArray.empty }
  }]
  refine ⟨bal, ?_, ?_, ?_, ?_⟩
  · simp [bal, itemCount]
  · intro a ha
    simp only [bal, List.mem_singleton] at ha
    subst ha
    simp
  · apply (check_eq_ok_iff bal 2000).mpr
    refine ⟨?_, rfl, ?_⟩
    · intro a ha
      simp only [bal, List.mem_singleton] at ha
      subst ha
      simp only [checkAccount, bind_unit_ok_iff, ensure_ok_iff, forM_ok_iff]
      refine ⟨rfl, fun _ hs => by simp at hs, rfl, fun _ hr => by simp at hr, ?_, ?_, ?_⟩
      · exact isChain_range_indices _ _ (fun i hi => by
          rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hi)
      · exact isChain_range_indices _ _ (fun i hi => by
          rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hi)
      · exact isChain_range_indices _ _ (fun i hi => by
          rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hi)
    · show 1 + 0 + 0 ≤ 2000 / ITEM_COST
      decide
  · intro hbad
    have hle : 1 + 0 + 0 ≤ 1999 / ITEM_COST := ((check_eq_ok_iff bal 1999).mp hbad).2.2
    simp [ITEM_COST] at hle

/-- Two items pass at gas limit 4000 with `2 ^ 32` storage changes on one slot. -/
theorem exists_full_storage_changes (addr : Address) :
    -- There is a single-account, single-slot block access list at `addr`.
    ∃ bal : BlockAccessList,
      -- It counts as two items under EIP-7928.
      itemCount bal = 2 ∧
      -- Its written slot carries `2 ^ 32` storage changes.
      (∀ a ∈ bal, ∀ s ∈ a.storageChanges, s.changes.length = 2 ^ 32) ∧
      -- It passes at gas limit `4000`.
      check bal 4000 = .ok () ∧
      -- It fails at gas limit `3999`.
      check bal 3999 ≠ .ok () := by
  let bal : BlockAccessList := [{
    address := addr
    storageChanges := [{
      slot := 0
      changes := (List.range (2 ^ 32)).map fun i =>
        { blockAccessIndex := UInt32.ofNat i, value := 0 }
    }]
    storageReads := []
    balanceChanges := []
    nonceChanges := []
    codeChanges := []
  }]
  refine ⟨bal, ?_, ?_, ?_, ?_⟩
  · simp [bal, itemCount]
  · intro a ha s hs
    simp only [bal, List.mem_singleton] at ha
    subst ha
    simp only [List.mem_singleton] at hs
    subst hs
    simp
  · apply (check_eq_ok_iff bal 4000).mpr
    refine ⟨?_, rfl, ?_⟩
    · intro a ha
      simp only [bal, List.mem_singleton] at ha
      subst ha
      simp only [checkAccount, bind_unit_ok_iff, ensure_ok_iff, forM_ok_iff]
      refine ⟨rfl, ?_, rfl, fun _ hr => by simp at hr, rfl, rfl, rfl⟩
      intro s hs
      simp only [List.mem_singleton] at hs
      subst hs
      refine ⟨?_, ?_⟩
      · rw [Bool.not_eq_true', List.isEmpty_map, Bool.eq_false_iff]
        intro hempty
        rw [List.isEmpty_iff_length_eq_zero, List.length_range] at hempty
        exact absurd hempty (Nat.ne_of_gt (Nat.pow_pos Nat.zero_lt_two))
      · dsimp only
        exact isChain_range_indices
          (fun i => ({ blockAccessIndex := UInt32.ofNat i, value := 0 } : StorageChange))
          StorageChange.blockAccessIndex
          (fun i hi => by rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hi)
    · show 1 + 1 + 0 ≤ 4000 / ITEM_COST
      decide
  · intro hbad
    have hle : 1 + 1 + 0 ≤ 3999 / ITEM_COST := ((check_eq_ok_iff bal 3999).mp hbad).2.2
    simp [ITEM_COST] at hle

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
