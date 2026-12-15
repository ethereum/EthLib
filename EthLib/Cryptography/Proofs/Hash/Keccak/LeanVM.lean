module

public import EthLib.Cryptography.Hash.Keccak.Rounds
public import EthLib.Cryptography.Hash.Keccak.Steps
public import EthLib.Cryptography.Proofs.Hash.Keccak.State
public import Statement.Keccak
import EthLib.Base.Proofs.Bytes
import EthLib.Cryptography.Proofs.Hash.Keccak.Basic
import EthLib.Cryptography.Proofs.Hash.Keccak.Permutation
import EthLib.Cryptography.Proofs.Hash.Keccak.Rounds
import EthLib.Cryptography.Proofs.Hash.Keccak.Steps
import Mathlib.Data.Fin.Basic
import Statement.Fast.Keccak

/-!
# Proofs: the Keccak of leanVM's statement package

leanVM's Keccak-f[1600] and Keccak-256, over which leanXMSS and leanSPHINCS verify, are EthLib's.

leanVM defines both in [`formal/Statement/Keccak.lean`][keccak].

[keccak]: https://github.com/leanEthereum/leanVM/blob/ae8153db6b1d4e1baa47e4921bbf64352d99e7f0/formal/Statement/Keccak.lean
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

open LeanVM.Semantics (KeccakState keccakF1600)

/-! ## The two states -/

/-- leanVM's state as an EthLib state: both put lane `(x, y)` at index `x + 5y`. -/
def State.ofLeanVM (a : KeccakState) : State :=
  State.ofFn fun i => LeanVM.Semantics.Keccak.lane a i

/-- An EthLib state as leanVM's state: lane `i` of one is lane `i` of the other. -/
def State.toLeanVM (A : State) : KeccakState :=
  Vector.ofFn A.get

/-- Lane `i` of leanVM's state, as an EthLib state, is lane `i` of that state. -/
@[simp] theorem State.get_ofLeanVM (a : KeccakState) (i : Fin 25) :
    (State.ofLeanVM a).get i = a[i] := by
  rw [State.ofLeanVM, State.get_ofFn, LeanVM.Semantics.Keccak.lane, Array.getD_eq_getD_getElem?,
    Vector.getElem?_toArray, Vector.getElem?_eq_getElem i.isLt, Option.getD_some]
  rfl

/-- An EthLib state, taken to leanVM's state and back, is the same state. -/
@[simp] theorem State.ofLeanVM_toLeanVM (A : State) : State.ofLeanVM A.toLeanVM = A :=
  State.ext_get fun i => by
    rw [State.get_ofLeanVM, State.toLeanVM, Fin.getElem_fin, Vector.getElem_ofFn]

/-- leanVM's state, taken to an EthLib state and back, is the same state. -/
@[simp] theorem State.toLeanVM_ofLeanVM (a : KeccakState) : (State.ofLeanVM a).toLeanVM = a :=
  Vector.ext fun i hi => by
    rw [State.toLeanVM, Vector.getElem_ofFn, State.get_ofLeanVM]
    rfl

/-- EthLib's states and leanVM's states, matched lane by lane. -/
def State.equivLeanVM : State ≃ KeccakState where
  toFun := State.toLeanVM
  invFun := State.ofLeanVM
  left_inv := State.ofLeanVM_toLeanVM
  right_inv := State.toLeanVM_ofLeanVM

/-! ## The permutation -/

/-- leanVM's round with the constant `rc` is EthLib's θ, ρ, π, χ, then ι with `rc`. -/
theorem State.ofLeanVM_round (a : KeccakState) (rc : UInt64) :
    State.ofLeanVM (LeanVM.Semantics.Keccak.round a rc) =
      iotaWith rc (chi (lambda (State.ofLeanVM a))) := by
  -- leanVM proves its round equal to a form with each lane written out, as EthLib's steps are.
  --
  -- leanVM keeps that lemma in a module for compiled speed, so a bump of its pin must keep it.
  rw [LeanVM.Fast.Keccak.round_eq_roundLanes]
  unfold LeanVM.Fast.Keccak.roundLanes lambda rho
  -- EthLib's ρ rotates lane `(0, 0)` by 0, and leanVM leaves it as it is.
  rw [rotl_zero]
  rfl

/-- leanVM's Keccak-f[1600] is EthLib's Keccak-f[1600], on the same lanes. -/
theorem State.ofLeanVM_keccakF1600 (a : KeccakState) :
    State.ofLeanVM (keccakF1600 a) = keccakF (State.ofLeanVM a) := by
  -- leanVM's 24 round constants are those of FIPS 202, §3.2.5, in order.
  have constants : LeanVM.Parameters.keccakRC = (List.finRange ROUNDS).map (RC[·]) := by
    decide
  have fold : ∀ (l : List (Fin ROUNDS)) (a : KeccakState),
      State.ofLeanVM (l.foldl (fun a ir => LeanVM.Semantics.Keccak.round a RC[ir]) a) =
        l.foldl (fun A ir => round ir A) (State.ofLeanVM a) := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons ir l ih =>
      intro a
      rw [List.foldl_cons, List.foldl_cons, ih, State.ofLeanVM_round, round_eq_iotaWith]
  rw [keccakF_eq_rounds, rounds, keccakF1600, constants, List.foldl_map, fold, List.drop_zero,
    List.take_of_length_le (by rw [List.length_finRange]; exact Nat.le_refl _)]

/-- leanVM's Keccak-f[1600] is EthLib's, read and written back on leanVM's lanes. -/
theorem keccakF1600_eq_toLeanVM (a : KeccakState) :
    keccakF1600 a = (keccakF (State.ofLeanVM a)).toLeanVM := by
  rw [← State.ofLeanVM_keccakF1600, State.toLeanVM_ofLeanVM]

/-- leanVM's Keccak-f[1600] is a permutation of its states. -/
theorem keccakF1600_bijective : Function.Bijective keccakF1600 := by
  -- It is EthLib's permutation, conjugated by the bijection between the two kinds of state.
  have h : keccakF1600 = State.equivLeanVM ∘ keccakF ∘ State.equivLeanVM.symm :=
    funext keccakF1600_eq_toLeanVM
  rw [h]
  exact State.equivLeanVM.bijective.comp (keccakF_bijective.comp State.equivLeanVM.symm.bijective)

/-! ## Keccak-256 -/

open EthLib.Base LeanVM.Protocol.KeccakHash

/-- The eight bytes that leanVM reads into one lane, joined from the least significant up. -/
private theorem foldl_range_eight (g : Nat → UInt8) :
    (List.range 8).foldl (fun acc k => acc ||| (g k).toUInt64 <<< (8 * k).toUInt64) 0 =
      (g 0).toUInt64 ||| (g 1).toUInt64 <<< 8 ||| (g 2).toUInt64 <<< 16 |||
      (g 3).toUInt64 <<< 24 ||| (g 4).toUInt64 <<< 32 ||| (g 5).toUInt64 <<< 40 |||
      (g 6).toUInt64 <<< 48 ||| (g 7).toUInt64 <<< 56 := by
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  have first : ∀ x : UInt64, ((0 : UInt64) ||| x <<< (8 * 0 : Nat).toUInt64) = x := fun x => by
    rw [show (8 * 0 : Nat).toUInt64 = 0 from rfl, UInt64.shiftLeft_zero, UInt64.zero_or]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [first]
  rfl

/-- Lane `i` of a block, as leanVM reads it, is EthLib's lane `i` of the same bytes. -/
private theorem littleEndianLane_eq_laneAt (B : List UInt8) (i : Nat) (P : ByteArray) (s : Nat)
    (h : ∀ k < 8, B.getD (8 * i + k) 0 = byteAtOrZero P (s + 8 * i + k)) :
    littleEndianLane B i = Internal.laneAt P (s + 8 * i) := by
  unfold littleEndianLane Internal.laneAt
  rw [foldl_range_eight]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]
  rfl

/-- Lane `k` of leanVM's state built from `g` is `g k`. -/
private theorem lane_ofFn (g : Fin 25 → UInt64) (k : Nat) (h : k < 25) :
    LeanVM.Semantics.Keccak.lane (Vector.ofFn g) k = g ⟨k, h⟩ := by
  unfold LeanVM.Semantics.Keccak.lane
  simp [Array.getD_eq_getD_getElem?, h]

/-- The state that leanVM permutes when it absorbs a block: the block XORed into the rate. -/
private def absorbInput (V : KeccakState) (B : List UInt8) : KeccakState :=
  Vector.ofFn fun i =>
    if i.val < 17 then
      LeanVM.Semantics.Keccak.lane V i ^^^ littleEndianLane B i
    else LeanVM.Semantics.Keccak.lane V i

/-- leanVM's absorbing of a block is EthLib's absorbing of the same 136 bytes. -/
private theorem ofLeanVM_absorbInput (V : KeccakState) (B : List UInt8) (P : ByteArray) (s : Nat)
    (h : ∀ j < 136, B.getD j 0 = byteAtOrZero P (s + j)) :
    State.ofLeanVM (absorbInput V B) =
      Internal.absorbBlock 136 (State.ofLeanVM V) (Internal.laneAt P) s := by
  have lanes : ∀ i < 17, littleEndianLane B i = Internal.laneAt P (s + 8 * i) := fun i hi =>
    littleEndianLane_eq_laneAt B i P s (fun k hk => by rw [h _ (by omega), Nat.add_assoc])
  unfold State.ofLeanVM State.ofFn absorbInput Internal.absorbBlock Internal.blockLane
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, lane_ofFn, Nat.reduceLT, ↓reduceIte,
    lanes, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff, UInt64.xor_zero]

/-- Byte `j` of leanVM's last block: a byte of the message, then the padding `0x01 ... 0x80`. -/
private theorem getD_padBlock (D : List UInt8) (hD : D.length < 136) (j : Nat) (hj : j < 136) :
    (padBlock D).getD j 0 = if j < D.length then D.getD j 0 else
      (if j = D.length then 1 else 0) ||| (if j = 135 then 0x80 else 0) := by
  unfold padBlock rate padFirst padLast
  simp only [List.getD_eq_getElem?_getD, List.getElem?_modify, List.getElem?_append,
    List.getElem?_replicate]
  by_cases a : j < D.length
  · have b : ¬ (135 = j) := by omega
    have c : ¬ (D.length = j) := by omega
    simp [a, b, c]
  · rw [ite_eq_right a, ite_eq_left (by omega), ite_eq_right a]
    -- Past the message, byte `j` is `0x01` if it comes first, `0x80` if it comes last, or both.
    by_cases b : j = D.length <;> by_cases c : j = 135
    · simp only [eq_true b, eq_true b.symm, eq_true c, eq_true c.symm, Nat.reduceSub, ↓reduceIte,
        Option.map_eq_map, Option.map_some, Option.getD_some]
      decide
    · simp only [eq_true b, eq_true b.symm, eq_false c, eq_false (Ne.symm c), Nat.reduceSub,
        ↓reduceIte, Option.map_eq_map, Option.map_some, Option.getD_some]
      decide
    · simp only [eq_false b, eq_false (Ne.symm b), eq_true c, eq_true c.symm, Nat.reduceSub,
        ↓reduceIte, Option.map_eq_map, Option.map_some, Option.getD_some]
      decide
    · simp only [eq_false b, eq_false (Ne.symm b), eq_false c, eq_false (Ne.symm c), Nat.reduceSub,
        ↓reduceIte, Option.map_eq_map, Option.map_some, Option.getD_some]
      decide

/-- Byte `q` of a byte array, or zero past its end, is byte `q` of its list, or zero. -/
private theorem byteAtOrZero_eq_getD_toList (msg : ByteArray) (q : Nat) :
    byteAtOrZero msg q = msg.data.toList.getD q 0 := by
  rw [byteAtOrZero_eq_getD, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
    Array.getElem?_toList]

/-- Byte `s + j` of the padded message, past the message, in the block that starts at `s`. -/
private theorem byteAtOrZero_pad_tail (msg : ByteArray) (s j : Nat) (hs : s % 136 = 0)
    (hle : s ≤ msg.size) (hj : j < 136) (hsj : msg.size ≤ s + j) :
    byteAtOrZero (pad 136 msg) (s + j) =
      (if j = msg.size - s then 1 else 0) ||| (if j = 135 then 0x80 else 0) := by
  rw [byteAtOrZero_pad_of_le _ hsj, ite_eq_left (by omega)]
  unfold paddingByte
  have h1 : (s + j - msg.size = 0) = (j = msg.size - s) := propext (by omega)
  have h2 : (s + j - msg.size + 1 = 136 - msg.size % 136) = (j = 135) := propext (by omega)
  simp only [h1, h2]

/-- From offset `s`, a multiple of 136, leanVM's absorbing is EthLib's, of the padded message.

leanVM absorbs `n` whole blocks and then its last block, and EthLib the same `n + 1` blocks. -/
private theorem ofLeanVM_absorbWith (msg : ByteArray) : ∀ n s V,
    (msg.data.toList.drop s).length / 136 = n → s % 136 = 0 → s ≤ msg.size →
    State.ofLeanVM (Id.run (absorbWith (m := Id) (fun x => pure (keccakF1600 x)) n V
      (msg.data.toList.drop s))) =
      Id.run (Internal.absorbBlocks (m := Id) (fun S => pure (keccakF S)) 136
        (Internal.laneAt (pad 136 msg)) (n + 1) s (State.ofLeanVM V))
  | 0, s, V, hn, hs, hle => by
    -- The last block: the rest of the message, then the padding.
    rw [absorbWith.eq_1]
    show State.ofLeanVM (keccakF1600 (absorbInput V (padBlock _))) =
      keccakF (Internal.absorbBlock 136 (State.ofLeanVM V) _ s)
    have hD : (msg.data.toList.drop s).length < 136 := by omega
    rw [State.ofLeanVM_keccakF1600, ofLeanVM_absorbInput]
    intro j hj
    rw [getD_padBlock _ hD j hj]
    simp only [List.length_drop, Array.length_toList] at hD ⊢
    by_cases a : j < msg.data.size - s
    · rw [ite_eq_left a, byteAtOrZero_pad_of_lt _ (by simp only [ByteArray.size]; omega),
        byteAtOrZero_eq_getD_toList, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_drop]
    · rw [ite_eq_right a, byteAtOrZero_pad_tail msg s j hs hle hj
        (by simp only [ByteArray.size]; omega)]
      rfl
  | n + 1, s, V, hn, hs, hle => by
    -- A whole block of 136 bytes of the message, then the blocks after it.
    rw [absorbWith.eq_2]
    show State.ofLeanVM (Id.run (absorbWith _ n
        (keccakF1600 (absorbInput V ((msg.data.toList.drop s).take rate)))
        ((msg.data.toList.drop s).drop rate))) =
      Id.run (Internal.absorbBlocks _ 136 _ (n + 1) (s + 136)
        (keccakF (Internal.absorbBlock 136 (State.ofLeanVM V) _ s)))
    have hl : s + 136 ≤ msg.data.toList.length := by
      simp only [List.length_drop] at hn; omega
    rw [show (msg.data.toList.drop s).drop rate = msg.data.toList.drop (s + 136) by
        rw [List.drop_drop]; rfl,
      ofLeanVM_absorbWith msg n (s + 136) _
        (by simp only [List.length_drop] at hn ⊢; omega) (by omega)
        (by simp only [ByteArray.size, ← Array.length_toList]; omega),
      State.ofLeanVM_keccakF1600, ofLeanVM_absorbInput]
    intro j hj
    rw [byteAtOrZero_pad_of_lt _ (by simp only [ByteArray.size, ← Array.length_toList]; omega),
      byteAtOrZero_eq_getD_toList, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take, List.getElem?_drop]
    simp only [show j < rate from hj, ↓reduceIte]

/-- The 32 bytes of EthLib's Keccak-256 of `data` are the bytes of leanVM's digest of them. -/
theorem toList_keccak256_eq_digestBytes (data : ByteArray) :
    (keccak256 data).toList =
      digestBytes (LeanVM.Protocol.KeccakHash.keccak256 data.data.toList) := by
  have absorbed := ofLeanVM_absorbWith data (data.data.toList.length / 136) 0
    (Vector.replicate 25 0) (by rw [List.drop_zero]) rfl (Nat.zero_le _)
  rw [List.drop_zero] at absorbed
  have unfolded : keccak256 data = Internal.squeeze256
      (Id.run (Internal.spongeAbsorb (fun S => pure (keccakF S)) RATE_256 0x01 data.size
        (Internal.laneAt data))) := rfl
  rw [unfolded, spongeAbsorb_eq]
  -- Both squeeze the first four lanes of the state, least significant byte first.
  show (Lanes4.bytes (Internal.squeezeLanes256 (Id.run (Internal.absorbBlocks _ 136
    (Internal.laneAt (pad 136 data)) (data.data.toList.length / 136 + 1) 0
    (State.ofLeanVM (Vector.replicate 25 0)))))).toList = _
  rw [← absorbed]
  rfl

end EthLib.Cryptography.Hash.Keccak
