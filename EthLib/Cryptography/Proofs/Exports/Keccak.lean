module

public import EthLib.Cryptography.Exports.Keccak
public import EthLib.Cryptography.Proofs.Hash.Keccak.BitsSponge
import all EthLib.Cryptography.Exports.Keccak
import Mathlib.Tactic.IntervalCases
import EthLib.Base.Proofs.List

/-!
# Proofs: `Cryptography.Exports.Keccak`

The permutation export reads a 200-byte state into lanes, applies Keccak-f[1600] and writes back.

This file proves that it returns the bit-level Keccak-f[1600] of FIPS 202 §3.3 and Algorithm 7.

Bit `64(5y + x) + z` of the state string is `A[x, y, z]`, by FIPS 202 §3.1.2.

The output is written back in the same order, by FIPS 202 §3.1.3.

Each byte holds its bits from the least significant, by FIPS 202 Appendix B.1.
-/

public section

namespace EthLib.Cryptography.Hash.Exports

open EthLib.Cryptography.Models.KeccakBits (ofLanes ofLanes_ofLanes ofString messageBits
  messageBits_get messageBits_length permutation permutation_ofLanes squeezeBytes outputByte_ofLanes
  index)

/-- Joining groups of 8 bytes gives 8 bytes per group. -/
private theorem length_flatMap_eight {α : Type} (g : α → List UInt8) (hg : ∀ a, (g a).length = 8)
    (l : List α) : (l.flatMap g).length = 8 * l.length :=
  EthLib.Base.length_flatMap_eq_mul fun a _ => hg a

/-- Byte `i` of joined groups of 8 bytes is byte `i % 8` of group `i / 8`. -/
private theorem getElem_flatMap_eight {α : Type} (g : α → List UInt8) (hg : ∀ a, (g a).length = 8)
    (l : List α) (i : Nat) (h : i < 8 * l.length) :
    (l.flatMap g)[i]'(by rw [length_flatMap_eight g hg]; exact h) =
      (g (l[i / 8]'(by omega)))[i % 8]'(by rw [hg]; omega) := by
  have byte : i % 8 < 8 := Nat.mod_lt i (by decide)
  have read := EthLib.Base.getElem?_flatMap_mul_add byte (xs := l) (fun a _ => hg a) (i / 8)
  rw [Nat.div_add_mod, List.getElem?_eq_getElem (by rw [length_flatMap_eight g hg]; exact h),
    List.getElem?_eq_getElem (by omega), Option.bind_some,
    List.getElem?_eq_getElem (by rw [hg]; exact byte), Option.some.injEq] at read
  exact read

/-- The lanes read from a 200-byte string are its bits at the coordinates of FIPS 202 §3.1.2. -/
private theorem ofLanes_laneAt {state : ByteArray} (h : state.size = 200) :
    ofLanes (Keccak.State.ofLanes fun x y => Keccak.Internal.laneAt state (8 * (x.val + 5 * y.val)))
      = ofString (messageBits state) := by
  funext x y z
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  have hi : index x y z < 8 * state.size := by
    simp only [index, h]
    omega
  have hb : index x y z / 8 < state.size := by omega
  simp only [ofLanes_ofLanes, ofString, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [messageBits_length]; exact hi), Option.getD_some,
    messageBits_get _ _ hi, Keccak.Internal.laneAt_testBit _ _ _ hz]
  -- Bit `z` of lane `x + 5y` is bit `z % 8` of byte `8(x + 5y) + z / 8`.
  have byte : 8 * (x.val + 5 * y.val) + z.val / 8 = index x y z / 8 := by
    simp only [index]
    omega
  have bit : z.val % 8 = index x y z % 8 := by
    simp only [index]
    omega
  rw [byte, bit, EthLib.Base.byteAtOrZero, dite_eq_left hb]
  rfl

/-- The bytes of the 25 lanes, in order, are the 200 output bytes of the bit state. -/
private theorem bytesOfLanes_eq (B : Keccak.State) :
    ([B.a0, B.a1, B.a2, B.a3, B.a4, B.a5, B.a6, B.a7, B.a8, B.a9, B.a10, B.a11, B.a12, B.a13,
      B.a14, B.a15, B.a16, B.a17, B.a18, B.a19, B.a20, B.a21, B.a22, B.a23,
      B.a24].flatMap Keccak.Internal.bytesOfLane).toArray =
      (squeezeBytes 200 (ofLanes B)).toArray := by
  apply Array.ext
  · rw [List.size_toArray, length_flatMap_eight _ (fun _ => rfl), Vector.size_toArray]
    rfl
  · intro i h₁ h₂
    have hi : i < 200 := by simpa using h₂
    simp only [List.getElem_toArray, Vector.getElem_toArray, squeezeBytes, Vector.getElem_ofFn]
    have hlen : i < 8 * 25 := by omega
    have group := getElem_flatMap_eight Keccak.Internal.bytesOfLane (fun _ => rfl)
      [B.a0, B.a1, B.a2, B.a3, B.a4, B.a5, B.a6, B.a7, B.a8, B.a9, B.a10, B.a11, B.a12, B.a13,
        B.a14, B.a15, B.a16, B.a17, B.a18, B.a19, B.a20, B.a21, B.a22, B.a23, B.a24] i hlen
    rw [group, outputByte_ofLanes B hi]
    -- Group `i / 8` is lane `((i / 8) % 5, i / 40)`.
    have lane : [B.a0, B.a1, B.a2, B.a3, B.a4, B.a5, B.a6, B.a7, B.a8, B.a9, B.a10, B.a11, B.a12,
        B.a13, B.a14, B.a15, B.a16, B.a17, B.a18, B.a19, B.a20, B.a21, B.a22, B.a23,
        B.a24][i / 8]'(by simp only [List.length_cons, List.length_nil]; omega) =
        B.lane ⟨(i / 8) % 5, by omega⟩ ⟨i / 40, by omega⟩ := by
      -- Entry `k` of the list of fields is the lane with the index `k`.
      have entry : ∀ k (hk : k < 25), [B.a0, B.a1, B.a2, B.a3, B.a4, B.a5, B.a6, B.a7, B.a8,
          B.a9, B.a10, B.a11, B.a12, B.a13, B.a14, B.a15, B.a16, B.a17, B.a18, B.a19, B.a20,
          B.a21, B.a22, B.a23, B.a24][k]'(by simp only [List.length_cons, List.length_nil]; omega) =
          B.getD k := by
        intro k hk
        interval_cases k <;> rfl
      rw [entry _ (by omega)]
      -- Lane `((i / 8) % 5, i / 40)` has the index `i / 8`.
      show B.getD (i / 8) = B.getD ((i / 8) % 5 + 5 * (i / 40))
      rw [show (i / 8) % 5 + 5 * (i / 40) = i / 8 by omega]
    simp only [lane]

/-- For every 200-byte state, the export returns Keccak-f[1600] of the bit model.

Output byte `i` is byte `i` of the permuted state string, by FIPS 202 §3.1.3 and Appendix B.1. -/
theorem keccakF1600_eq {state : ByteArray} (h : state.size = 200) :
    keccakF1600 state =
      .ok ⟨(squeezeBytes 200 (permutation (ofString (messageBits state)))).toArray⟩ := by
  rw [← ofLanes_laneAt h, ← permutation_ofLanes, ← bytesOfLanes_eq]
  -- The size check passes, and the export reads, permutes and writes the same lanes.
  have size : ¬ (state.size ≠ 8 * Keccak.LANES) := by
    simp only [h, Keccak.LANES, ne_eq, not_not]
  unfold keccakF1600
  simp only [keccakStateBytes, size, ↓reduceIte]
  rfl

end EthLib.Cryptography.Hash.Exports
