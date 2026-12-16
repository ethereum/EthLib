module

public import EthLib.Execution.Network.SnapRange
public import EthLib.Execution.Proofs.Trie.Range
import EthLib.Base.Except

/-!
# Proofs: the checks of snap range answers

Two errors of a range answer with one code come from one constructor.

A failed range check keeps its own code, which no other constructor takes.

No error of a range answer has the code of a snap message error, so one Python class carries both.

Each range check gives the empty reply exactly for an answer with nothing in it.

The zero hash, where the ranges of several storage tries start, comes at or before every hash.
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Execution.Trie
open EthLib.Serialization.Rlp (Item)

/-- Two errors with one code come from one constructor. -/
theorem SnapRangeError.code_injective (e₁ e₂ : SnapRangeError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  cases e₁ <;> cases e₂ <;> simp only [SnapRangeError.code] at h <;> try rfl
  all_goals
    first
    | (have := RangeError.le_code ‹_›; rw [h] at this; exact absurd this (by decide))
    | (have := RangeError.le_code ‹_›; rw [← h] at this; exact absurd this (by decide))
    | exact absurd h (by decide)

/-- An error of a range answer never has the code of a snap message error. -/
theorem SnapRangeError.code_ne_snap (e : SnapRangeError) (r : SnapError) : e.code ≠ r.code := by
  cases e with
  | range e =>
    have := RangeError.le_code e
    cases r <;> simp only [SnapRangeError.code, SnapError.code] <;> intro h <;> rw [h] at this <;>
      exact absurd this (by decide)
  | _ => cases r <;> simp only [SnapRangeError.code, SnapError.code] <;> decide

/-- A failed range check keeps the code of its own error. -/
theorem SnapRangeError.code_range (e : RangeError) : (SnapRangeError.range e).code = e.code :=
  rfl

/-- The account check gives the empty reply exactly when it gets no account and no proof. -/
theorem verifyAccountRange_eq_ok_noState_iff {root start : Hash32}
    {accounts : List (RangeEntry Item)} {proof : List ByteArray} :
    verifyAccountRange root start accounts proof = .ok .noState ↔
      accounts = [] ∧ proof = [] := by
  have hempty : (accounts.isEmpty && proof.isEmpty) = true ↔ accounts = [] ∧ proof = [] := by
    simp
  rw [← hempty]
  unfold verifyAccountRange
  by_cases h : (accounts.isEmpty && proof.isEmpty) = true
  · simp only [h, ↓reduceIte, iff_true]
    rfl
  · simp only [h, Bool.false_eq_true, ↓reduceIte, iff_false]
    intro hverify
    obtain ⟨_, -, hrest⟩ := bind_ok_iff.mp hverify
    obtain ⟨more, -, hanswer⟩ := bind_ok_iff.mp hrest
    -- A checked range reports more keys or the end of the trie.
    cases more <;> cases hanswer

/-- The storage check gives the empty reply exactly when it gets no range and no proof. -/
theorem verifyStorageRanges_eq_ok_noState_iff {roots : List Hash32} {start : Hash32}
    {slots : List (List (RangeEntry ByteArray))} {proof : List ByteArray} :
    verifyStorageRanges roots start slots proof = .ok .noState ↔
      slots = [] ∧ proof = [] := by
  have hempty : (slots.isEmpty && proof.isEmpty) = true ↔ slots = [] ∧ proof = [] := by
    simp
  rw [← hempty]
  unfold verifyStorageRanges
  by_cases h : (slots.isEmpty && proof.isEmpty) = true
  · simp only [h, ↓reduceIte, iff_true]
    rfl
  · simp only [h, Bool.false_eq_true, ↓reduceIte, iff_false]
    intro hverify
    generalize hslots : (if slots.isEmpty then [[]] else slots) = ranges at hverify
    -- A proof alone supplies one empty range, so the ranges are never empty.
    have hranges : ranges ≠ [] := by
      rw [← hslots]
      cases slots <;> simp
    by_cases hmany : roots.length < ranges.length
    · simp [hmany, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, bind,
        Except.bind] at hverify
    simp only [hmany, ↓reduceIte] at hverify
    -- The count check passed, so the zip pairs at least one range with a root.
    have hzip : roots.zip ranges ≠ [] := by
      apply List.length_pos_iff.mp
      rw [List.length_zip, Nat.min_eq_right (Nat.le_of_not_gt hmany)]
      exact List.length_pos_iff.mpr hranges
    obtain ⟨⟨⟩, -, hfinal⟩ := bind_ok_iff.mp hverify
    cases hlast : (roots.zip ranges).getLast? with
    | none => exact hzip (List.getLast?_eq_none_iff.mp hlast)
    | some last =>
      obtain ⟨root, range⟩ := last
      rw [hlast] at hfinal
      obtain ⟨more, -, hanswer⟩ := bind_ok_iff.mp hfinal
      -- A checked range reports more keys or the end of the trie.
      cases more <;> cases hanswer

/-- A list of zero nibbles is at most any list that is no shorter. -/
private theorem zeros_le : (zeros path : List Nibble) → (∀ nibble ∈ zeros, nibble = 0) →
    zeros.length ≤ path.length → zeros ≤ path
  | [], _, _, _ => List.nil_le _
  | _ :: _, [], _, hlength => by simp at hlength
  | zero :: zeros, nibble :: path, hzeros, hlength => by
    rw [List.forall_mem_cons] at hzeros
    obtain ⟨rfl, hzeros⟩ := hzeros
    rw [List.cons_le_cons_iff]
    by_cases hnibble : nibble = 0
    · exact .inr ⟨hnibble.symm, zeros_le zeros path hzeros (by simpa using hlength)⟩
    · exact .inl (Fin.pos_iff_ne_zero.mpr hnibble)

/-- The zero hash, where the ranges of several storage tries start, is at or before every hash. -/
theorem zeroHash_path_le (key : Hash32) :
    bytesToNibbleList ⟨(Vector.replicate 32 0 : Hash32).toArray⟩ ≤
      bytesToNibbleList ⟨key.toArray⟩ := by
  apply zeros_le
  · simp [bytesToNibbleList, highNibble, lowNibble]
  · simp [length_bytesToNibbleList, ByteArray.size]

end EthLib.Execution.Network
