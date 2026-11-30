module

public import EthLib.Cryptography.Proofs.Hash.Keccak.Basic
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.IntervalCases

/-!
# Proofs: the Keccak-f[1600] state by index

A state is in bijection with its 25 lanes, and two states with the same 1600 bits are equal.

Lane `(x, y)` is lane `x + 5y`, and bit `z` of it is bit `64(x + 5y) + z` of the state string.

The indices are those of FIPS 202 §3.1.2.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

/-! ## Lanes by index -/

/-- Lane `i` of the state built from `f` is `f i`. -/
@[simp] theorem State.get_ofFn (f : Fin 25 → UInt64) (i : Fin 25) :
    (State.ofFn f).get i = f i := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> rfl

/-- The state built from the lanes of a state is that state. -/
@[simp] theorem State.ofFn_get (A : State) : State.ofFn A.get = A :=
  rfl

/-- Two states with the same lanes are equal. -/
@[ext] theorem State.ext_get {A B : State} (h : ∀ i, A.get i = B.get i) : A = B := by
  rw [← State.ofFn_get A, ← State.ofFn_get B]
  exact congrArg State.ofFn (funext h)

/-- A state as its 25 lanes, where lane `i` is the field with the number `i`. -/
def State.equivFn : State ≃ (Fin 25 → UInt64) where
  toFun := State.get
  invFun := State.ofFn
  left_inv := State.ofFn_get
  right_inv f := funext (State.get_ofFn f)

/-- The index of lane `(x, y)` is `x + 5y`. -/
@[simp] theorem laneIndex_val (x y : Fin 5) : (laneIndex x y).val = x.val + 5 * y.val :=
  rfl

/-- Lane `i` of the state built from `f` is `f (i mod 5) (i / 5)`. -/
@[simp] theorem State.get_ofLanes (f : Fin 5 → Fin 5 → UInt64) (i : Fin 25) :
    (State.ofLanes f).get i = f ⟨i.val % 5, by omega⟩ ⟨i.val / 5, by omega⟩ :=
  State.get_ofFn _ i

/-- Lane `(x, y)` is lane `x + 5y`. -/
theorem State.lane_eq_get (A : State) (x y : Fin 5) : A.lane x y = A.get (laneIndex x y) :=
  rfl

/-- Lane `i` is lane `(i mod 5, i / 5)`. -/
theorem State.get_eq_lane (A : State) (i : Fin 25) :
    A.get i = A.lane ⟨i.val % 5, by omega⟩ ⟨i.val / 5, by omega⟩ := by
  rw [State.lane_eq_get]
  congr 1
  apply Fin.ext
  simp only [laneIndex_val]
  omega

/-- Every lane of the zero state is zero. -/
@[simp] theorem State.get_zero (i : Fin 25) : State.zero.get i = 0 := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> rfl

/-- XORing a word into lane `i` changes only that lane, and no lane when `i` is 25 or more. -/
theorem State.get_xorLane (A : State) (i : Nat) (v : UInt64) (j : Fin 25) :
    (A.xorLane i v).get j = if j.val = i then A.get j ^^^ v else A.get j := by
  obtain ⟨j, hj⟩ := j
  rcases Nat.lt_or_ge i 25 with hi | hi
  -- Case `i < 25`: check each pair of lanes.
  · interval_cases i <;> interval_cases j <;> rfl
  -- Case `i ≥ 25`: no lane changes.
  · rw [A.xorLane_of_le hi]
    split_ifs with h
    · simp only at h
      omega
    · rfl

/-! ## Lanes by a natural number -/

/-- Below 25, the lane read by a natural number is the lane with that index. -/
@[simp] theorem State.getD_val (A : State) (i : Fin 25) : A.getD i.val = A.get i :=
  rfl

/-- From 25 on, the lane read by a natural number is zero. -/
theorem State.getD_of_le (A : State) {i : Nat} (h : 25 ≤ i) : A.getD i = 0 := by
  match i, h with
  | n + 25, _ => rfl

/-! ## Bits by index -/

/-- Bit `64i + z` of the state string is bit `z` of lane `i`. -/
theorem State.bit_get (A : State) (i : Fin 25) (z : Fin 64) :
    A.bit ⟨64 * i.val + z.val, by omega⟩ = (A.get i).toBitVec.getLsbD z.val := by
  have hi : (64 * i.val + z.val) / 64 = i.val := by omega
  have hz : (64 * i.val + z.val) % 64 = z.val := by omega
  simp only [State.bit, hi, hz]

/-- Bit `64(x + 5y) + z` of the state string is `A[x, y, z]`, bit `z` of lane `(x, y)`. -/
theorem State.bit_lane (A : State) (x y : Fin 5) (z : Fin 64) :
    A.bit ⟨64 * (x.val + 5 * y.val) + z.val, by omega⟩ = (A.lane x y).toBitVec.getLsbD z.val :=
  A.bit_get (laneIndex x y) z

/-- Two states with the same bits are equal. -/
theorem State.ext_bit {A B : State} (h : ∀ j, A.bit j = B.bit j) : A = B := by
  refine State.ext_get fun i => UInt64.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq fun z hz => ?_)
  have := h ⟨64 * i.val + z, by omega⟩
  rwa [A.bit_get i ⟨z, hz⟩, B.bit_get i ⟨z, hz⟩] at this

/-- Two states are equal exactly when their bits are. -/
theorem State.ext_bit_iff {A B : State} : A = B ↔ ∀ j, A.bit j = B.bit j :=
  ⟨fun h _ => h ▸ rfl, State.ext_bit⟩

end EthLib.Cryptography.Hash.Keccak
