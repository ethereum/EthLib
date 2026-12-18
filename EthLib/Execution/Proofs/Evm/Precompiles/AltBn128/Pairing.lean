module

public import EthLib.Execution.Proofs.Evm.Precompiles.AltBn128.Basic
public import EthLib.Cryptography.Proofs.AltBn128.Order
public import EthLib.Cryptography.Proofs.AltBn128.G2Torsion

/-!
# Proofs: the pairs of ECPAIRING

EIP-197 asks each pair of ECPAIRING to hold a point of `G_1` and a point of `G_2`.

Each pair that decodes holds a multiple of `P1` and a multiple of `P2`.

Source: [EIP-197][eip197], section Specification.

[eip197]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-197.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm.Precompiles.AltBn128

open EthLib.Cryptography.AltBn128
open EthLib.Execution.Evm (bufferRead)

/-- A pair decodes exactly when both points decode and `q` kills the point of the twist. -/
theorem decodePair_eq_ok_iff (data : ByteArray) (index : Nat) (p : Point) (q : Point2) :
    -- The pair at `index` decodes to `p` and `q` exactly when the three checks below pass.
    decodePair data index = .ok (p, q) ↔
      -- The first point decodes, enough for `G_1` by EIP-197: the curve over `Fp` has prime order.
      bytesToG1 (bufferRead data (192 * index) 64) = .ok p ∧
        -- The second point decodes from the next 128 bytes, where EIP-197 encodes `O` as zeros.
        bytesToG2 (bufferRead data (192 * index + 64) 128) = .ok q ∧
        -- The group order kills `q`, so `q` is a multiple of `P2` and lies in `G_2`, `O` included.
        Fr.modulus • Point2.toPoint q = 0 := by
  unfold decodePair
  cases hp : bytesToG1 (bufferRead data (192 * index) 64) with
  | error e => simp [bind, Except.bind]
  | ok p' =>
    cases hq : bytesToG2 (bufferRead data (192 * index + 64) 128) with
    | error e => simp [bind, Except.bind]
    | ok q' =>
      -- The code computes `q Q` by its scalar product.
      --
      -- The result is `O` exactly when `q` kills the group element of `Q`.
      have hq' := Point2.mulNat_order_eq_infinity_iff (bytesToG2_isOnCurve hq)
      by_cases hsub : Point2.mulNat Fr.modulus q' = .infinity
      · simp only [bind, Except.bind, pure, Except.pure, hsub, ne_eq, not_true_eq_false,
          ↓reduceIte, Except.ok.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨rfl, rfl, hq'.mp hsub⟩
        · rintro ⟨rfl, rfl, -⟩
          exact ⟨rfl, rfl⟩
      · simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, hsub, ne_eq,
          not_false_eq_true, ↓reduceIte, reduceCtorEq, Except.ok.injEq, false_iff, not_and]
        rintro - rfl
        exact fun h => hsub (hq'.mpr h)

/-- Each pair that decodes holds `a P1` and `b P2`, for some `a < q` and `b < q`. -/
theorem exists_mulNat_generator_of_decodePair {data : ByteArray} {index : Nat} {p : Point}
    {Q : Point2} (h : decodePair data index = .ok (p, Q)) :
    (∃ a < Fr.modulus, p = Point.mulNat a Point.generator) ∧
      ∃ b < Fr.modulus, Q = Point2.mulNat b Point2.generator := by
  obtain ⟨hp, hq, hord⟩ := (decodePair_eq_ok_iff data index p Q).mp h
  have hon := bytesToG2_isOnCurve hq
  exact ⟨Point.exists_eq_mulNat_generator (bytesToG1_isOnCurve hp),
    (Point2.mulNat_order_eq_infinity_iff_exists hon).mp
      ((Point2.mulNat_order_eq_infinity_iff hon).mpr hord)⟩

end EthLib.Execution.Evm.Precompiles.AltBn128
