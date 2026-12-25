module

public import EthLib.Execution.Rpc.Json
public import EthLib.Serialization.Proofs.JsonRpc
import EthLib.Base.Proofs.Toolchain.JsonBasic

/-!
# Proofs: the JSON form of a withdrawal and of a versioned hash

A withdrawal reads exactly from an object with exactly its four fields, each of its type.

The writer of withdrawals writes what the reader reads back, alone or in a list.

A versioned hash reads exactly from the hex string of its bytes, which its writer writes.

With uppercase allowed, as in the Engine API, it reads from any text that lowercases to its hex.
-/

public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Serialization.JsonRpc

/-- A withdrawal decodes exactly when its object holds exactly its four fields. -/
theorem withdrawal_eq_ok_iff {j : Lean.Json} {upper : Bool} {w : Blocks.Withdrawal} :
    -- The reader gives the withdrawal `w` exactly when the facts below hold.
    withdrawal j upper = .ok w ↔
      -- The value is an object with the members `fs`.
      ∃ fs, fields "withdrawal" j = .ok fs ∧
        -- The members are exactly the index, the validator index, the address and the amount.
        hasExactly fs ["index", "validatorIndex", "address", "amount"] = true ∧
        -- The member `index` holds the value `index`.
        ∃ index validator recipient amount, fs.lookup "index" = some index ∧
          -- The member `validatorIndex` holds the value `validator`.
          fs.lookup "validatorIndex" = some validator ∧
          -- The member `address` holds the value `recipient`.
          fs.lookup "address" = some recipient ∧
          -- The member `amount` holds the value `amount`.
          fs.lookup "amount" = some amount ∧
          -- The index decodes as a 64-bit number, which is the index of `w`.
          uint64 "index" index upper = .ok w.index ∧
          -- The validator index decodes as a 64-bit number, which is that of `w`.
          uint64 "validatorIndex" validator upper = .ok w.validatorIndex ∧
          -- The address decodes as 20 bytes, which are the address of `w`.
          address "address" recipient = .ok w.address ∧
          -- The amount decodes as a 64-bit number, which is the amount of `w`.
          uint64 "amount" amount upper = .ok w.amount := by
  unfold withdrawal
  simp only [bind_ok_iff]
  constructor
  · rintro ⟨fs, hfs, h⟩
    by_cases hc : hasExactly fs ["index", "validatorIndex", "address", "amount"] = true
    · rw [ite_eq_left hc] at h
      simp only [bind_ok_iff, field_eq_ok_iff] at h
      obtain ⟨i, hl1, i', hf1, v, hl2, v', hf2, a, hl3, a', hf3, m, hl4, m', hf4, hw⟩ := h
      cases hw
      exact ⟨fs, hfs, hc, i, v, a, m, hl1, hl2, hl3, hl4, hf1, hf2, hf3, hf4⟩
    -- An object with other fields is rejected, never read as a withdrawal.
    · rw [ite_eq_right hc, bind_ok_iff] at h
      obtain ⟨_, hInvalid, -⟩ := h
      cases hInvalid
  · rintro ⟨fs, hfs, hc, i, v, a, m, hl1, hl2, hl3, hl4, hf1, hf2, hf3, hf4⟩
    refine ⟨fs, hfs, ?_⟩
    rw [ite_eq_left hc]
    simp only [bind_ok_iff, field_eq_ok_iff]
    exact ⟨i, hl1, _, hf1, v, hl2, _, hf2, a, hl3, _, hf3, m, hl4, _, hf4, rfl⟩

/-- The decoder of withdrawals reads back the object that the encoder writes for a withdrawal. -/
theorem withdrawal_withdrawalJson {upper : Bool} (w : Blocks.Withdrawal) :
    withdrawal (withdrawalJson w) upper = .ok w := by
  let pairs : List (String × Lean.Json) := [
    ("index", quantityJson w.index.toNat), ("validatorIndex", quantityJson w.validatorIndex.toNat),
    ("address", dataJson w.address.toList), ("amount", quantityJson w.amount.toNat)]
  have hd : pairs.Pairwise fun a b => a.1 ≠ b.1 := by simp [pairs]
  -- No field is `null`, so the reader keeps all four fields.
  obtain ⟨fs, hfs, hp⟩ := fields_mkObj "withdrawal" hd (by simp [pairs, quantityJson, dataJson])
  exact withdrawal_eq_ok_iff.mpr ⟨fs, hfs, hasExactly_of_perm hp, _, _, _, _,
    (lookup_of_perm hp hd _).trans rfl, (lookup_of_perm hp hd _).trans rfl,
    (lookup_of_perm hp hd _).trans rfl, (lookup_of_perm hp hd _).trans rfl,
    uint64_toDigits _ _, uint64_toDigits _ _, fixedBytes_hexString _ 20 _ true, uint64_toDigits _ _⟩

/-- The decoder of lists of withdrawals reads back the encoding of any list of withdrawals. -/
theorem array_withdrawal_listJson {upper : Bool} (what : String) (ws : List Blocks.Withdrawal) :
    array what (withdrawal · upper) (listJson withdrawalJson ws) = .ok ws :=
  array_listJson_of what withdrawal_withdrawalJson ws

/-- The decoder of versioned hashes reads back the encoding of any versioned hash. -/
theorem versionedHash_versionedHashJson {upper : Bool} (what : String)
    (h : Cryptography.Kzg.VersionedHash) :
    versionedHash what (versionedHashJson h) upper = .ok h := by
  rw [versionedHash, versionedHashJson, fixedBytes_dataJson]
  rfl

/-- A versioned hash decodes exactly from `0x` and the 64 lowercase hex digits of its bytes. -/
theorem versionedHash_eq_ok_iff {what : String} {j : Lean.Json}
    {h : Cryptography.Kzg.VersionedHash} :
    versionedHash what j = .ok h ↔ j = .str (hexString h.bytes.toList) := by
  obtain ⟨b⟩ := h
  rw [versionedHash, ← fixedBytes_false_eq_ok_iff (what := what)]
  cases fixedBytes what 32 j false <;>
    simp [Functor.map, Except.map, Cryptography.Kzg.VersionedHash.mk.injEq]

/-- A list of versioned hashes decodes exactly from the array of the strings of its items. -/
theorem array_versionedHash_eq_ok_iff {what w : String} {j : Lean.Json}
    {l : List Cryptography.Kzg.VersionedHash} :
    array what (versionedHash w) j = .ok l ↔
      j = .arr (l.map fun h => .str (hexString h.bytes.toList)).toArray :=
  array_eq_ok_iff_of fun _ _ => versionedHash_eq_ok_iff

/-- A versioned hash decodes with uppercase digits exactly from a text that lowercases to its hex.

That text is `0x` and 64 hex digits in either case, whose lowercase forms encode its bytes. -/
theorem versionedHash_true_eq_ok_iff {what : String} {j : Lean.Json}
    {h : Cryptography.Kzg.VersionedHash} :
    versionedHash what j true = .ok h ↔ CaseFoldsTo j (.str (hexString h.bytes.toList)) := by
  obtain ⟨b⟩ := h
  rw [versionedHash, ← fixedBytes_true_eq_ok_iff (what := what)]
  cases fixedBytes what 32 j true <;>
    simp [Functor.map, Except.map, Cryptography.Kzg.VersionedHash.mk.injEq]

/-- A list of versioned hashes decodes with uppercase digits exactly from such an array.

The array has one item per hash, in order, that lowercases to the hex of the hash. -/
theorem array_versionedHash_true_eq_ok_iff {what w : String} {j : Lean.Json}
    {l : List Cryptography.Kzg.VersionedHash} :
    array what (versionedHash w · true) j = .ok l ↔ ∃ items : List Lean.Json,
      j = .arr items.toArray ∧ items.length = l.length ∧
        ∀ p ∈ items.zip l, CaseFoldsTo p.1 (.str (hexString p.2.bytes.toList)) :=
  array_eq_ok_iff_of_rel fun _ _ => versionedHash_true_eq_ok_iff

/-- The decoder of lists of versioned hashes reads back the encoding of any list of them. -/
theorem array_versionedHash_listJson {upper : Bool} (what w : String)
    (hs : List Cryptography.Kzg.VersionedHash) :
    array what (versionedHash w · upper) (listJson versionedHashJson hs) = .ok hs :=
  array_listJson_of what (versionedHash_versionedHashJson w) hs

end EthLib.Execution.Rpc
