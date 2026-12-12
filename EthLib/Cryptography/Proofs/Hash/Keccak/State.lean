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

/-- XORing two words into one lane XORs their sum into it. -/
theorem State.xorLane_xorLane (A : State) (i : Nat) (v w : UInt64) :
    (A.xorLane i v).xorLane i w = A.xorLane i (v ^^^ w) := by
  ext j
  simp only [State.get_xorLane]
  split <;> simp [UInt64.xor_assoc]

/-- XORs into two lanes commute. -/
theorem State.xorLane_comm (A : State) (i j : Nat) (v w : UInt64) :
    (A.xorLane i v).xorLane j w = (A.xorLane j w).xorLane i v := by
  ext k
  simp only [State.get_xorLane]
  split <;> split <;> ac_rfl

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

/-! ## The XOR of states -/

/-- Lane `i` of the XOR of two states is the XOR of their lanes `i`. -/
@[simp] theorem State.get_xor (A B : State) (i : Fin 25) : (A ^^^ B).get i = A.get i ^^^ B.get i :=
  State.get_ofFn _ i

/-- Bit `j` of the XOR of two states is the XOR of their bits `j`. -/
@[simp] theorem State.bit_xor (A B : State) (j : Fin 1600) :
    (A ^^^ B).bit j = (A.bit j ^^ B.bit j) := by
  simp only [State.bit, State.get_xor, UInt64.toBitVec_xor, BitVec.getLsbD_xor]

/-- Bit `A[x, y, z]` sits at its index in the state string. -/
theorem State.bit_bitIndex (A : State) (x y : Fin 5) (z : Fin 64) :
    A.bit (bitIndex x y z) = (A.lane x y).toBitVec.getLsbD z.val :=
  A.bit_lane x y z

/-- Two bit indices are equal only for the same coordinates. -/
theorem bitIndex_injective :
    Function.Injective fun p : Fin 5 × Fin 5 × Fin 64 => bitIndex p.1 p.2.1 p.2.2 := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  have h' := congrArg Fin.val h
  simp only [bitIndex, laneIndex_val] at h'
  simp only [Prod.mk.injEq]
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> omega

/-- The parity of a column of the XOR of states is the XOR of their parities. -/
theorem State.column_xor (A B : State) (x : Fin 5) :
    (A ^^^ B).column x = A.column x ^^^ B.column x := by
  simp only [State.column, State.lane_eq_get, State.get_xor]
  ac_rfl

/-- The XOR of a state with itself is the zero state. -/
@[simp] theorem State.xor_self (A : State) : A ^^^ A = State.zero := by
  ext i
  simp

/-- The zero state is a left identity of the XOR of states. -/
@[simp] theorem State.zero_xor (A : State) : State.zero ^^^ A = A := by
  ext i
  simp

/-- The zero state is a right identity of the XOR of states. -/
@[simp] theorem State.xor_zero (A : State) : A ^^^ State.zero = A := by
  ext i
  simp

/-- The XOR of states is commutative. -/
theorem State.xor_comm (A B : State) : A ^^^ B = B ^^^ A := by
  ext i
  simp [UInt64.xor_comm]

/-- The XOR of states is associative. -/
theorem State.xor_assoc (A B C : State) : A ^^^ B ^^^ C = A ^^^ (B ^^^ C) := by
  ext i
  simp [UInt64.xor_assoc]

instance : Std.Commutative (α := State) (· ^^^ ·) := ⟨State.xor_comm⟩

instance : Std.Associative (α := State) (· ^^^ ·) := ⟨State.xor_assoc⟩

end EthLib.Cryptography.Hash.Keccak
