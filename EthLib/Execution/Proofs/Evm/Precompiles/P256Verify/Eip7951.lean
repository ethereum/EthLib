module

public import EthLib.Execution.Proofs.Evm.Precompiles.P256Verify
public import EthLib.Cryptography.Proofs.Models.Eip7951
public import EthLib.Cryptography.Proofs.Secp256r1.Ecdsa
public import EthLib.Execution.Evm.Precompiles.Table
import EthLib.Base.Proofs.ByteOrder

/-!
# Proofs: P256VERIFY against the text of EIP-7951

The call agrees with a model of EIP-7951 that imports nothing from the code.

The curve, the base point and both moduli of the code are those of the model.

With 6900 gas or more, the call returns the model's output on every input, and below it, both fail.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Precompiles.P256Verify

open EthLib.Cryptography.Secp256r1
open EthLib.Cryptography.Models

/-- The base field modulus of the code is `p` of EIP-7951. -/
theorem modulus_eq_spec : Fp.modulus = Eip7951.p := rfl

/-- The order of the group of the code is `n` of EIP-7951. -/
theorem order_eq_spec : Fn.modulus = Eip7951.n := rfl

/-- The gas price of the code is the gas cost of EIP-7951. -/
theorem gasCost_eq_spec : GAS_P256VERIFY = Eip7951.gasCost := rfl

/-- The precompile price table gives the address of EIP-7951 its gas cost for every input.

It assumes that the fork has a precompile at that address. -/
theorem price_eq_spec {fork : EthLib.Base.Fork} (data : ByteArray)
    -- The fork has a precompile at the address of EIP-7951.
    (active : isPrecompile fork Eip7951.address = true) :
    price fork Eip7951.address data = some Eip7951.gasCost := by
  simp [price, active]
  rfl

/-- A call to the address of EIP-7951 runs the precompile that the theorems below compare.

It assumes that the fork has a precompile at that address. -/
theorem run_eq_spec {fork : EthLib.Base.Fork} (data : ByteArray) (gas : ℕ)
    -- The fork has a precompile at the address of EIP-7951.
    (active : isPrecompile fork Eip7951.address = true) :
    run fork Eip7951.address data gas = some ((p256Verify data gas).mapError .p256Verify) := by
  simp [run, active]
  rfl

/-- The curve of the code is the curve of EIP-7951, with its `a` and `b`. -/
theorem curve_eq_spec : EthLib.Cryptography.Secp256r1.curve = Eip7951.curve := rfl

open EthLib.Cryptography.Secp256r1.Point in
/-- A pair on the curve is the same group element in the code and in the model. -/
private theorem point_eq_toPoint {x y : Fp} (h : (Point.affine x y).isOnCurve = true) :
    Eip7951.point (x : ZMod Eip7951.p) y = toPoint (.affine x y) := by
  rw [toPoint_affine h]
  unfold Eip7951.point
  split
  · rfl
  · rename_i singular
    exact absurd (nonsingular_of ((isOnCurve_affine x y).mp h)) singular

private theorem generator_eq : Point.generator = Point.affine
    0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
      0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5 := by
  decide +kernel

/-- The base point of the code is `G` of EIP-7951. -/
theorem generator_eq_spec : Point.toPoint Point.generator =
    Eip7951.point (Eip7951.Gx : ZMod Fp.modulus) (Eip7951.Gy : ZMod Fp.modulus) := by
  symm
  have gx : ((Eip7951.Gx : ℕ) : ZMod Fp.modulus) =
      (0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296 : Fp) := rfl
  have gy : ((Eip7951.Gy : ℕ) : ZMod Fp.modulus) =
      (0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5 : Fp) := rfl
  rw [gx, gy]
  rw [generator_eq]
  exact point_eq_toPoint (by rw [← generator_eq]; exact Point.isOnCurve_generator)

/-- The scalar `h * s1` of EIP-7951, with `s1 = s^(-1) mod n`, is `h / s` mod `n`. -/
private theorem scalar_eq (h s : ℕ) (X : EthLib.Cryptography.Secp256r1.curve.Point) :
    (h * ((s : ZMod Fn.modulus)⁻¹).val) • X = ((h : ZMod Fn.modulus) / s) • X := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod Fn.modulus), Nat.cast_mul, ZMod.natCast_zmod_val,
    div_eq_mul_inv]

open EthLib.Cryptography.Secp256r1.Point in
/-- The last steps of EIP-7951 accept `R'` exactly when it is a point with `x ≡ r` mod `n`. -/
private theorem finish_eq (R : EthLib.Cryptography.Secp256r1.curve.Point) {r : ℕ}
    (hr : r < Fn.modulus) :
    Eip7951.finish R r = if ∃ x y : Fp, (affine x y).isOnCurve = true ∧
        toPoint (affine x y) = R ∧ x.val % Fn.modulus = r then Eip7951.valid else [] := by
  cases R with
  | zero =>
    simp only [Eip7951.finish]
    split
    · rename_i found
      obtain ⟨x, y, on, hp, -⟩ := found
      rw [toPoint_affine on] at hp
      cases hp
    · rfl
  | some x y h =>
    have on : (affine x y).isOnCurve = true :=
      (isOnCurve_affine x y).mpr ((EthLib.Cryptography.ShortWeierstrass.equation_iff _ _).mp h.1)
    simp only [Eip7951.finish, ← order_eq_spec, Nat.mod_eq_of_lt hr]
    congr 1
    refine propext ⟨fun hc => ⟨x, y, on, toPoint_affine on, hc⟩, ?_⟩
    rintro ⟨x', y', on', hp, hc⟩
    rw [toPoint_affine on'] at hp
    cases hp
    exact hc

open EthLib.Cryptography.Secp256r1.Point in
private theorem core (e r s qx qy : ℕ) :
    -- The primality of `p` makes the integers modulo `p` a field, as the model needs.
    haveI : Fact (Nat.Prime Eip7951.p) := ⟨Fp.modulus_prime⟩
    -- The steps of the model: an `r` or `s` outside `(0, n)` gives the empty output.
    (if ¬(0 < r ∧ r < Fn.modulus ∧ 0 < s ∧ s < Fn.modulus) then []
      -- A coordinate of the key that is not less than `p` gives the empty output.
      else if ¬(qx < Fp.modulus ∧ qy < Fp.modulus) then []
      -- A key off the curve `y^2 = x^3 + a x + b` gives the empty output.
      else if ¬(qy : ZMod Fp.modulus) ^ 2 =
          (qx : ZMod Fp.modulus) ^ 3 + (Eip7951.a : ZMod Fp.modulus) * qx + Eip7951.b then []
      -- The key `(0, 0)` gives the empty output.
      else if qx = 0 ∧ qy = 0 then []
      -- Otherwise the last steps run on `R' = (e s^(-1)) G + (r s^(-1)) Q` and `r`.
      else Eip7951.finish ((e * ((s : ZMod Fn.modulus)⁻¹).val) •
            Eip7951.point (Eip7951.Gx : ZMod Fp.modulus) (Eip7951.Gy : ZMod Fp.modulus) +
          (r * ((s : ZMod Fn.modulus)⁻¹).val) •
            Eip7951.point (qx : ZMod Fp.modulus) (qy : ZMod Fp.modulus)) r) =
    -- It equals the valid word when the check of the code passes, and the empty output otherwise.
    if (if hx : qx < Fp.modulus then
          -- The check needs `qx` less than `p`, then `qy` less than `p`.
          if hy : qy < Fp.modulus then
            -- It then needs a key other than `(0, 0)` under which the signature verifies.
            !decide (qx = 0 ∧ qy = 0) && verify (Point.affine ⟨qx, hx⟩ ⟨qy, hy⟩) e r s
          -- Otherwise the check fails.
          else false
        -- Otherwise the check fails.
        else false) = true then Eip7951.valid else [] := by
  by_cases hrs : 0 < r ∧ r < Fn.modulus ∧ 0 < s ∧ s < Fn.modulus
  swap
  · -- A signature component out of range fails both.
    have bad : ∀ q, verify q e r s = false := fun q => by
      by_cases hr : 0 < r ∧ r < Fn.modulus
      · exact verify_of_s_out q e r (fun hs => hrs ⟨hr.1, hr.2, hs.1, hs.2⟩)
      · exact verify_of_r_out q e hr s
    simp only [hrs, not_false_eq_true, ite_true]
    split_ifs <;> simp_all
  by_cases hxy : qx < Fp.modulus ∧ qy < Fp.modulus
  swap
  · simp only [hrs, hxy, not_false_eq_true, ite_true]
    split_ifs <;> simp_all
  obtain ⟨hx, hy⟩ := hxy
  simp only [hrs, hx, hy, and_self, not_true_eq_false, ite_false, dite_true]
  -- The key as a point of `Fp`, whose coordinates are those the model reads.
  have cx : ((qx : ℕ) : ZMod Fp.modulus) = Fp.toZMod ⟨qx, hx⟩ :=
    ZMod.val_injective _ (by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]; rfl)
  have cy : ((qy : ℕ) : ZMod Fp.modulus) = Fp.toZMod ⟨qy, hy⟩ :=
    ZMod.val_injective _ (by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy]; rfl)
  have ca : ((Eip7951.a : ℕ) : ZMod Fp.modulus) = Fp.toZMod a := by decide
  have cb : ((Eip7951.b : ℕ) : ZMod Fp.modulus) = Fp.toZMod b := by decide
  have onCurve : (affine ⟨qx, hx⟩ ⟨qy, hy⟩).isOnCurve = true ↔
      ((qy : ℕ) : ZMod Fp.modulus) ^ 2 =
      ((qx : ℕ) : ZMod Fp.modulus) ^ 3 + (Eip7951.a : ZMod Fp.modulus) * qx + Eip7951.b := by
    rw [isOnCurve_affine, cx, cy, ca, cb]
    simp only [pow_succ, pow_zero, one_mul]
  by_cases eqn : ((qy : ℕ) : ZMod Fp.modulus) ^ 2 =
      ((qx : ℕ) : ZMod Fp.modulus) ^ 3 + (Eip7951.a : ZMod Fp.modulus) * qx + Eip7951.b
  swap
  · -- A key off the curve fails both.
    have bad : verify (affine ⟨qx, hx⟩ ⟨qy, hy⟩) e r s = false :=
      Bool.eq_false_iff.mpr fun hv => eqn (onCurve.mp (verify_eq_true_iff.mp hv).2.2.2.1)
    simp [eqn, bad]
  -- `(0, 0)` is off the curve, so the key is not it.
  have notZero : ¬(qx = 0 ∧ qy = 0) := by
    rintro ⟨rfl, rfl⟩
    revert eqn
    decide
  simp only [eqn, not_true_eq_false, ite_false, notZero, decide_false, Bool.not_false,
    Bool.true_and]
  -- The model's point `R'` is the point of SEC 1, with the scalars `h / s` and `r / s` mod `n`.
  have hQ : Eip7951.point ((qx : ℕ) : ZMod Fp.modulus) ((qy : ℕ) : ZMod Fp.modulus) =
      toPoint (affine ⟨qx, hx⟩ ⟨qy, hy⟩) := by
    rw [cx, cy]
    exact point_eq_toPoint (onCurve.mpr eqn)
  have : Fact (Nat.Prime Eip7951.p) := ⟨Fp.modulus_prime⟩
  have hR : (e * ((s : ZMod Fn.modulus)⁻¹).val) •
        Eip7951.point (Eip7951.Gx : ZMod Fp.modulus) (Eip7951.Gy : ZMod Fp.modulus) +
      (r * ((s : ZMod Fn.modulus)⁻¹).val) •
        Eip7951.point (qx : ZMod Fp.modulus) (qy : ZMod Fp.modulus) =
      ((e : ZMod Fn.modulus) / s) • toPoint generator +
        ((r : ZMod Fn.modulus) / s) • toPoint (affine ⟨qx, hx⟩ ⟨qy, hy⟩) := by
    rw [← generator_eq_spec, hQ]
    exact congrArg₂ (· + ·) (scalar_eq e s _) (scalar_eq r s _)
  refine (congrArg (fun X => Eip7951.finish X r) hR).trans ?_
  rw [finish_eq _ hrs.2.1]
  congr 1
  refine propext ⟨fun h => verify_eq_true_iff.mpr
    ⟨⟨hrs.1, hrs.2.1⟩, ⟨hrs.2.2.1, hrs.2.2.2⟩, by simp, onCurve.mpr eqn, h⟩,
    fun hv => (verify_eq_true_iff.mp hv).2.2.2.2⟩

/-- The model returns the word `1` exactly when the signature check of the code passes.

It returns the empty output otherwise.

It assumes that the input has 160 bytes.

The model takes the primality of `p` from the proof of it in the code. -/
theorem verify_eq_isValid (bytes : List UInt8) (h160 : bytes.length = 160) :
    Eip7951.verify Fp.modulus_prime bytes =
      if isValid bytes then Eip7951.valid else [] := by
  unfold Eip7951.verify
  simp only [Eip7951.beNum, ← EthLib.Base.ByteOrder.ofBE_eq_foldl, h160]
  have last : (bytes.drop 128).take 32 = bytes.drop 128 :=
    List.take_of_length_le (by simp [h160])
  rw [last]
  unfold isValid
  simp only []
  generalize EthLib.Base.ByteOrder.ofBE (bytes.take 32) = e
  generalize EthLib.Base.ByteOrder.ofBE ((bytes.drop 32).take 32) = r
  generalize EthLib.Base.ByteOrder.ofBE ((bytes.drop 64).take 32) = s
  generalize EthLib.Base.ByteOrder.ofBE ((bytes.drop 96).take 32) = qx
  generalize EthLib.Base.ByteOrder.ofBE (bytes.drop 128) = qy
  simp only [ne_eq, not_true_eq_false, ite_false, ← modulus_eq_spec, ← order_eq_spec]
  exact core e r s qx qy

/-- The output of the call, at the 160 bytes or not, is the output of the model. -/
private theorem output_eq_spec (data : ByteArray) :
    (if data.size ≠ INPUT_BYTES then ByteArray.empty
      else if isValid data.data.toList then VALID else ByteArray.empty).data.toList =
      Eip7951.verify Fp.modulus_prime data.data.toList := by
  by_cases size : data.size = INPUT_BYTES
  · rw [verify_eq_isValid _ (by simpa [INPUT_BYTES] using size)]
    simp only [size, ne_eq, not_true_eq_false, ite_false]
    split_ifs <;> rfl
  · have long : data.data.toList.length ≠ 160 := by simpa [INPUT_BYTES] using size
    unfold Eip7951.verify
    simp only [long, ne_eq, not_false_eq_true, ite_true, size]
    rfl

/-- The call succeeds exactly when the model does, with the model's output.

It holds on every input, of any length.

The model takes the primality of `p` from the proof of it in the code. -/
theorem p256Verify_eq_ok_iff_spec (data : ByteArray) (gas : ℕ) (out : ByteArray) :
    p256Verify data gas = .ok out ↔
      Eip7951.call Fp.modulus_prime data.data.toList gas = some out.data.toList := by
  unfold p256Verify Eip7951.call
  have same : (gas < GAS_P256VERIFY) = (gas < Eip7951.gasCost) := rfl
  by_cases low : gas < GAS_P256VERIFY
  · simp [low, ← same]
  · simp only [low, ← same, ite_false, Option.some.injEq]
    rw [← output_eq_spec]
    have ok : (if data.size ≠ INPUT_BYTES then Except.ok ByteArray.empty
        else if isValid data.data.toList then Except.ok VALID else Except.ok ByteArray.empty :
          Except P256VerifyError ByteArray) =
        .ok (if data.size ≠ INPUT_BYTES then ByteArray.empty
          else if isValid data.data.toList then VALID else ByteArray.empty) := by
      split_ifs <;> rfl
    rw [ok, Except.ok.injEq]
    constructor
    · rintro rfl
      rfl
    · intro h
      exact congrArg ByteArray.mk (Array.toList_inj.mp h)

/-- The call fails exactly when the model does, with the error for too little gas.

It holds on every input, of any length.

The model takes the primality of `p` from the proof of it in the code. -/
theorem p256Verify_eq_error_iff_spec (data : ByteArray) (gas : ℕ) (e : P256VerifyError) :
    p256Verify data gas = .error e ↔
      Eip7951.call Fp.modulus_prime data.data.toList gas = none ∧
        e = .outOfGas GAS_P256VERIFY gas := by
  unfold p256Verify Eip7951.call
  have same : (gas < GAS_P256VERIFY) = (gas < Eip7951.gasCost) := rfl
  by_cases low : gas < GAS_P256VERIFY
  · simp [low, ← same, eq_comm]
  · simp only [low, ← same, ite_false, reduceCtorEq, false_and, iff_false]
    split_ifs <;> simp

end EthLib.Execution.Evm.Precompiles.P256Verify
