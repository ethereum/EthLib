module

public import EthLib.Cryptography.Hash.Keccak.Shake
public import VCVio.Algorithms.Keccak
import EthLib.Cryptography.Proofs.Hash.Keccak.Lanes
import EthLib.Cryptography.Proofs.Hash.Keccak.Rounds
import EthLib.Cryptography.Proofs.Hash.Keccak.Shake
import EthLib.Cryptography.Proofs.Hash.Keccak.ShakeSponge
import Mathlib.Tactic.IntervalCases

/-!
# Proofs: SHAKE256 of VCVio is SHAKE256 of EthLib

VCVio keeps the Keccak state as an array of 25 lanes.

`lanes` lists the lanes of a state in that order, lane `(x, y)` at index `x + 5 * y`.

The two Keccak-f[1600] permutations agree on every state read through `lanes`.

So the two SHAKE256 functions agree on every message and every output length.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak.VcvioShake

open EthLib.Cryptography.Hash.Keccak
open EthLib.Base

/-! ## The lanes of a state -/

/-- The 25 lanes of a state as an array, lane `(x, y)` at index `x + 5 * y`. -/
def lanes (s : State) : Array UInt64 :=
  #[s.a0, s.a1, s.a2, s.a3, s.a4,
    s.a5, s.a6, s.a7, s.a8, s.a9,
    s.a10, s.a11, s.a12, s.a13, s.a14,
    s.a15, s.a16, s.a17, s.a18, s.a19,
    s.a20, s.a21, s.a22, s.a23, s.a24]

/-- A state has 25 lanes. -/
@[simp] theorem size_lanes (s : State) : (lanes s).size = 25 := rfl

/-- Entry `i` of the lanes of a state is lane `i` of the state. -/
theorem getElem!_lanes (s : State) (i : Nat) (hi : i < 25) : (lanes s)[i]! = s.getD i := by
  interval_cases i <;> rfl

private theorem lanes_zero : lanes State.zero = Array.replicate 25 0 := rfl

/-! ## The permutation -/

private theorem rotl64_eq_rotl (x : UInt64) (n : Nat) (hn : n ≤ 64) :
    VCVio.Algorithms.Keccak.rotl64 x n = rotl x (UInt64.ofNat n) := by
  unfold VCVio.Algorithms.Keccak.rotl64 rotl
  congr 2
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [Nat.toUInt64]
  omega

/-- Writing each `h (v i)` at `p i` over `a.map h` is writing each `v i` over `a`, then `h`. -/
private theorem foldl_set!_map {α β : Type} (p : Nat → Nat) (h : α → β) (v : Nat → α)
    (l : List Nat) (a : Array α) :
    l.foldl (fun b i => b.set! (p i) (h (v i))) (a.map h) =
      (l.foldl (fun b i => b.set! (p i) (v i)) a).map h := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, List.foldl_cons, Array.set!_eq_setIfInBounds,
      Array.set!_eq_setIfInBounds, ← Array.map_setIfInBounds]
    exact ih _

/-- Writing `g i` at `p i` over zeros is writing the index `i` over empty entries, then `g`.

An empty entry reads as 0. -/
private theorem foldl_set!_replicate (p : Nat → Nat) (g : Nat → UInt64) (l : List Nat) (n : Nat) :
    l.foldl (fun b i => b.set! (p i) (g i)) (Array.replicate n 0) =
      (l.foldl (fun b i => b.set! (p i) (some i)) (Array.replicate n none)).map
        (fun o => o.elim 0 g) := by
  have h := foldl_set!_map p (fun o : Option Nat => o.elim 0 g) some l (Array.replicate n none)
  rw [Array.map_replicate] at h
  simpa only [Option.elim_some, Option.elim_none] using h

private def roundWith (s : State) (c : UInt64) : State :=
  let b := chi (pi (rho (theta s)))
  { b with a0 := b.a0 ^^^ c }

private theorem round_array (s : State) (c : UInt64) :
    VCVio.Algorithms.Keccak.round (lanes s) c = lanes (roundWith s c) := by
  unfold VCVio.Algorithms.Keccak.round
  lift_lets
  intro C D s1 B s2
  -- Theta.
  have h1 : s1 = lanes (theta s) := by
    simp only [s1, D, C, List.map_toArray]
    rfl
  -- Rho and pi: each lane is rotated, then written where pi moves it.
  have h2 : B = lanes (pi (rho (theta s))) := by
    simp only [B, h1]
    rw [foldl_set!_replicate]
    -- Writing each index where pi moves it is a closed computation.
    refine (congrArg (Array.map _) (?_ : _ =
      #[some 0, some 6, some 12, some 18, some 24, some 3, some 9, some 10, some 16, some 22,
        some 1, some 7, some 13, some 19, some 20, some 4, some 5, some 11, some 17, some 23,
        some 2, some 8, some 14, some 15, some 21])).trans ?_
    · decide +kernel
    simp (disch := decide) only [List.map_toArray, List.map_cons, List.map_nil,
      Option.elim_some, rotl64_eq_rotl]
    rfl
  -- Chi.
  have h3 : s2 = lanes (chi (pi (rho (theta s)))) := by
    simp only [s2, h2, List.map_toArray]
    rfl
  -- Iota.
  rw [h3]
  rfl

private theorem round_constant (i : Nat) (hi : i < 24) :
    VCVio.Algorithms.Keccak.roundConstants[i]! = RC[i]'hi := by
  interval_cases i <;> decide +kernel +revert

private theorem round_index (s : State) (i : Nat) (hi : i < 24) :
    VCVio.Algorithms.Keccak.round (lanes s) VCVio.Algorithms.Keccak.roundConstants[i]! =
      lanes (round ⟨i, hi⟩ s) := by
  rw [round_array, round_constant i hi]
  rfl

/-- VCVio's Keccak-f[1600] on the lanes of a state gives the lanes of `keccakF` of the state. -/
theorem f1600_lanes (s : State) :
    VCVio.Algorithms.Keccak.f1600 (lanes s) = lanes (keccakF s) := by
  rw [VCVio.Algorithms.Keccak.f1600, keccakF_eq_rounds, rounds, List.drop_zero,
    List.take_of_length_le (Nat.le_of_eq List.length_finRange),
    show List.range 24 = (List.finRange ROUNDS).map Fin.val by decide +kernel, List.foldl_map]
  -- Each VCVio round on the lanes is the EthLib round of the same index.
  induction List.finRange ROUNDS generalizing s with
  | nil => rfl
  | cons ir rest ih =>
    rw [List.foldl_cons, List.foldl_cons, round_index s ir.val ir.isLt, ih]

/-! ## Absorbing -/

/-- Byte `j` of a lane, least significant first. -/
private def piece (w : UInt64) (j : Nat) : UInt8 :=
  (w >>> UInt64.ofNat (8 * j)).toUInt8

private theorem piece_xor (a b : UInt64) (j : Nat) :
    piece (a ^^^ b) j = piece a j ^^^ piece b j := by
  unfold piece
  rw [UInt64.shiftRight_xor, UInt64.toUInt8_xor]

private theorem word_ext (a b : UInt64) (h : ∀ j : Nat, j < 8 → piece a j = piece b j) :
    a = b := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hq : i / 8 < 8 := by omega
  have hr : i % 8 < 8 := by omega
  have he : 8 * (i / 8) % 64 + i % 8 = i := by omega
  have hb := congrArg (fun u : UInt8 => u.toBitVec.getLsbD (i % 8)) (h (i / 8) hq)
  simpa [piece, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, hr, he] using hb

private theorem piece_laneAt (a : ByteArray) (off j : Nat) (hj : j < 8) :
    piece (Internal.laneAt a off) j = byteAtOrZero a (off + j) :=
  (getD_bytesOfLane (Internal.laneAt a off) j hj).symm.trans (getD_bytesOfLane_laneAt a off j hj)

private theorem widen_byte (b : UInt8) : b.toNat.toUInt64 = b.toUInt64 := by
  apply UInt64.toNat.inj
  simp

private theorem size_foldl (step : Array UInt64 → Nat → Array UInt64)
    (size_step : ∀ t i, (step t i).size = t.size) (l : List Nat) (s : Array UInt64) :
    (l.foldl step s).size = s.size := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, ih, size_step]

/-- A loop whose step `i` XORs `src i` into byte `i` of 25 lanes, byte `i % 8` of lane `i / 8`.

After the steps before `k`, each byte before `k`, and no other, has its `src` byte XORed in. -/
private theorem piece_foldl (step : Array UInt64 → Nat → Array UInt64) (src : Nat → UInt8)
    -- Each step keeps the number of lanes.
    (size_step : ∀ t i, (step t i).size = t.size)
    -- Step `i` XORs `src i` into byte `i` and keeps the other bytes.
    (piece_step : ∀ t i l j, t.size = 25 → l < 25 → j < 8 →
      piece (step t i)[l]! j = piece t[l]! j ^^^ (if 8 * l + j = i then src i else 0))
    -- The loop starts from 25 lanes; byte `j` of lane `l` is byte `8 * l + j`.
    (s : Array UInt64) (hs : s.size = 25) (k l j : Nat) (hl : l < 25) (hj : j < 8) :
    -- Byte `j` of lane `l` after the steps before `k`.
    piece ((List.range' 0 k).foldl step s)[l]! j =
      piece s[l]! j ^^^ (if 8 * l + j < k then src (8 * l + j) else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
      piece_step _ _ _ _ (by rw [size_foldl step size_step, hs]) hl hj, ih, Nat.zero_add,
      UInt8.xor_assoc]
    by_cases hlt : 8 * l + j < k
    · rw [ite_eq_left hlt, ite_eq_right (by omega), ite_eq_left (by omega), UInt8.xor_zero]
    · by_cases heq : 8 * l + j = k
      · rw [ite_eq_right hlt, ite_eq_left heq, ite_eq_left (by omega), UInt8.zero_xor, heq]
      · rw [ite_eq_right hlt, ite_eq_right heq, ite_eq_right (by omega), UInt8.xor_zero]

private theorem block_lane (s : State) (a : ByteArray) (off i : Nat) (hi : i < 25) :
    (lanes (Internal.absorbBlock 136 s (Internal.laneAt a) off))[i]! =
      (lanes s)[i]! ^^^ (if i < 17 then Internal.laneAt a (off + 8 * i) else 0) := by
  interval_cases i <;> rfl

/-- A loop over the 136 bytes of a block, as in `piece_foldl`, absorbs the block. -/
private theorem foldl_absorbBlock (step : Array UInt64 → Nat → Array UInt64) (a : ByteArray)
    -- The block starts at byte `off` of `a`, and each step keeps the number of lanes.
    (off : Nat) (size_step : ∀ t i, (step t i).size = t.size)
    -- Step `i` XORs byte `off + i` of `a` into byte `i` and keeps the other bytes.
    (piece_step : ∀ t i l j, t.size = 25 → l < 25 → j < 8 →
      piece (step t i)[l]! j = piece t[l]! j ^^^ (if 8 * l + j = i then a[off + i]! else 0))
    -- The block lies within `a`.
    (s : State) (hfit : off + 136 ≤ a.size) :
    -- The loop on the lanes of a state gives the lanes of the state with the block absorbed.
    (List.range' 0 136).foldl step (lanes s) =
      lanes (Internal.absorbBlock 136 s (Internal.laneAt a) off) := by
  apply Array.ext
  · rw [size_foldl step size_step, size_lanes, size_lanes]
  · intro i hi _
    have hi25 : i < 25 := by
      rw [size_foldl step size_step, size_lanes] at hi
      exact hi
    rw [← getElem!_pos _ i hi, ← getElem!_pos _ i (by rw [size_lanes]; exact hi25),
      block_lane _ _ _ _ hi25]
    apply word_ext
    intro j hj8
    rw [piece_foldl step _ size_step piece_step _ (size_lanes s) _ _ _ hi25 hj8, piece_xor]
    by_cases h : i < 17
    · rw [ite_eq_left h, ite_eq_left (by omega), piece_laneAt _ _ _ hj8, Nat.add_assoc,
        byteAtOrZero_of_lt (by omega), getElem!_pos a (off + (8 * i + j)) (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
      have hz : piece 0 j = 0 := by
        interval_cases j <;> rfl
      rw [hz]

/-- A loop over blocks whose step `b` absorbs block `b` of `a`, then permutes, absorbs them. -/
private theorem foldl_absorbBlocks (step : Array UInt64 → Nat → Array UInt64) (a : ByteArray)
    -- Step `b` on the lanes of a state absorbs block `b` of `a`, then permutes.
    (lanes_step : ∀ (s : State) (b : Nat), (b + 1) * 136 ≤ a.size →
      step (lanes s) b = lanes (keccakF (Internal.absorbBlock 136 s (Internal.laneAt a) (b * 136))))
    -- The blocks `start` to `start + count - 1` lie within `a`.
    (count start : Nat) (s : State) (hfit : (start + count) * 136 ≤ a.size) :
    -- The steps from block `start` on give the lanes of EthLib's absorbing loop.
    (List.range' start count).foldl step (lanes s) =
      lanes (Id.run (Internal.absorbBlocks
        (fun t => pure (keccakF t)) RATE_256 (Internal.laneAt a) count (start * 136) s)) := by
  induction count generalizing start s with
  | zero => rfl
  | succ count ih =>
    rw [List.range'_succ, List.foldl_cons, lanes_step _ _ (by omega),
      ih (start + 1) _ (by omega), Internal.absorbBlocks]
    simp only [RATE_256, Nat.add_mul, Nat.one_mul]
    rfl

private theorem absorb_eq (msg : ByteArray) :
    VCVio.Algorithms.Keccak.absorb msg 136 0x1f =
      lanes (Id.run (Internal.spongeAbsorb (fun s => pure (keccakF s)) RATE_256 0x1F msg.size
        (Internal.laneAt msg))) := by
  unfold VCVio.Algorithms.Keccak.absorb
  lift_lets
  intro padTotal padBytes padded
  -- VCVio pads the message as EthLib does.
  have hpad : padded = padShake RATE_256 msg := by
    unfold padShake paddingShake
    show msg ++ _ = _
    apply congrArg (msg ++ ·)
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [List.toList_toArray, Array.toList_ofFn]
    simp only [padBytes, padTotal, paddingByteShake]
    delta RATE_256
    have hpos : 0 < 136 - msg.size % 136 := by
      have := Nat.mod_lt msg.size (by decide +kernel : 0 < 136)
      omega
    generalize 136 - msg.size % 136 = k at hpos ⊢
    rcases k with _ | _ | k
    · omega
    · rfl
    · rw [ite_eq_right (by omega), List.ofFn_succ, List.ofFn_succ_last]
      simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
      congr 1
      · simp
      · congr 1
        · apply List.ext_getElem
          · simp
          · intro i hi _
            have hi' : i < k := by simpa using hi
            have hne : i ≠ k := by omega
            simp [hne]
        · simp
  clear_value padTotal padBytes padded
  subst hpad
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    List.forIn_pure_yield_eq_foldl, pure_bind]
  -- The padded message is whole blocks of 136 bytes.
  have hsize : (padShake RATE_256 msg).size = 136 * blockCount RATE_256 msg.size :=
    size_padShake (by decide) msg
  rw [shakeSpongeAbsorb_eq, hsize, Nat.mul_div_cancel_left _ (by decide +kernel), ← lanes_zero]
  refine foldl_absorbBlocks _ _ ?_ _ 0 State.zero (by rw [hsize, Nat.zero_add, Nat.mul_comm])
  -- Each block: VCVio XORs its bytes into the lanes, one at a time, then permutes.
  intro s b hb
  refine (congrArg VCVio.Algorithms.Keccak.f1600
    (foldl_absorbBlock _ _ _ ?_ ?_ s (by rw [Nat.add_mul, Nat.one_mul] at hb; exact hb))).trans
    (f1600_lanes _)
  · intro t i
    rw [Array.size_set!]
  · intro t i l j ht hl hj
    by_cases he : i / 8 = l
    · subst he
      rw [Array.getElem!_set!_self _ _ _ (by omega), piece_xor, widen_byte, Nat.toUInt64_eq,
        Nat.mul_comm (i % 8) 8, piece, piece,
        shift_byte_extract _ _ _ (Nat.mod_lt _ (by decide)) hj]
      by_cases hj' : i % 8 = j
      · rw [ite_eq_left hj', ite_eq_left (by omega)]
      · rw [ite_eq_right hj', ite_eq_right (by omega)]
    · rw [Array.getElem!_set!_ne _ _ _ _ he, ite_eq_right (by omega), UInt8.xor_zero]

/-! ## Squeezing -/

private theorem mask_byte (x : UInt64) : (x &&& 0xff).toUInt8 = x.toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : (0xff : UInt64).toBitVec.getLsbD i = true := by
    interval_cases i <;> decide +kernel
  simp only [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth,
    UInt64.toBitVec_and, BitVec.getLsbD_and, hm, Bool.and_true]

/-- Squeezing past the last byte of the block squeezes the rest of the block, then permutes. -/
private theorem squeezeBytes_blockEnd (s : State) (n p r : Nat) (out : ByteArray)
    (h : p + n = 136) (hn : 0 < n) :
    Internal.squeezeBytes keccakF 136 (n + r) s p out =
      Internal.squeezeBytes keccakF 136 r (keccakF s) 0
        (Internal.squeezeBytes keccakF 136 n s p out) := by
  induction n generalizing p out with
  | zero => omega
  | succ n ih =>
    rw [Nat.succ_add, Internal.squeezeBytes, Internal.squeezeBytes]
    by_cases hlt : p + 1 < 136
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      exact ih _ _ (by omega) (by omega)
    · have h0 : n = 0 := by omega
      subst n
      cases r <;> simp [hlt, Internal.squeezeBytes]

private theorem append_squeeze (s : State) (n : Nat) (out : ByteArray) (hn : n ≤ 136) :
    out ++ VCVio.Algorithms.Keccak.squeeze (lanes s) n =
      Internal.squeezeBytes keccakF 136 n s 0 out := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [ByteArray.toList_data_append, toList_squeezeBytes_of_le keccakF 136 _ _ _ _ (by omega)]
  unfold VCVio.Algorithms.Keccak.squeeze
  simp only [Array.toList_ofFn, Nat.zero_add]
  apply congrArg (out.data.toList ++ ·)
  apply congrArg List.ofFn
  funext i
  -- Byte `i` of the block is byte `i % 8` of lane `i / 8`.
  rw [mask_byte, getElem!_lanes _ _ (by omega), Nat.mul_comm (i.val % 8) 8]
  rfl

private theorem full_blocks (s : State) (k : Nat) :
    ∃ t : State,
      (VCVio.Algorithms.Keccak.squeezeFullBlocks (lanes s) 136 k).1 = lanes t ∧
      ∀ r : Nat,
        Internal.squeezeBytes keccakF 136 (136 * k + r) s 0 ByteArray.empty =
          Internal.squeezeBytes keccakF 136 r t 0
            (VCVio.Algorithms.Keccak.squeezeFullBlocks (lanes s) 136 k).2 := by
  induction k with
  | zero =>
    exact ⟨s, rfl, fun r => by
      simp only [Nat.mul_zero, Nat.zero_add, VCVio.Algorithms.Keccak.squeezeFullBlocks]⟩
  | succ k ih =>
    obtain ⟨t, ht, hr⟩ := ih
    refine ⟨keccakF t, ?_, ?_⟩
    · rw [VCVio.Algorithms.Keccak.squeezeFullBlocks]
      dsimp only
      rw [ht, f1600_lanes]
    · intro r
      rw [show 136 * (k + 1) + r = 136 * k + (136 + r) by omega, hr,
        squeezeBytes_blockEnd _ 136 0 r _ rfl (by decide)]
      rw [VCVio.Algorithms.Keccak.squeezeFullBlocks]
      dsimp only
      rw [ht, append_squeeze _ _ _ (by omega)]

private theorem squeeze_eq (s : State) (n : Nat) :
    VCVio.Algorithms.Keccak.squeezeXof (lanes s) 136 n =
      Internal.squeezeBytes keccakF RATE_256 n s 0 (ByteArray.emptyWithCapacity n) := by
  obtain ⟨t, ht, hr⟩ := full_blocks s (n / 136)
  unfold VCVio.Algorithms.Keccak.squeezeXof
  rw [ite_eq_right (by decide +kernel)]
  dsimp only
  rw [ht, append_squeeze _ _ _ (by omega)]
  have h := hr (n % 136)
  rw [Nat.div_add_mod] at h
  exact h.symm

/-! ## SHAKE256 -/

/-- VCVio's SHAKE256 is EthLib's SHAKE256, for every message and every output length. -/
theorem shake256_eq (msg : ByteArray) (n : Nat) :
    VCVio.Algorithms.Keccak.shake256 msg n = EthLib.Cryptography.Hash.Keccak.shake256 msg n := by
  rw [VCVio.Algorithms.Keccak.shake256, absorb_eq]
  exact squeeze_eq _ _

end EthLib.Cryptography.Hash.Keccak.VcvioShake
