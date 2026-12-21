module

public import EthLib.Execution.Evm.Precompiles.Bls12381.Encoding
public import EthLib.Execution.Evm.Precompiles.Bls12381.Gas
public import EthLib.Cryptography.Bls.MapToCurve

/-!
# `Evm.Precompiles.Bls12381.G1`

The BLS12-381 G1 precompiles of EIP-2537: G1ADD, G1MSM and the map to G1.

They sit at `0x0b`, `0x0c` and `0x10`.

Every fork from Pectra accepts the same inputs at the same prices.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Precompiles.Bls12381

open EthLib.Base (ByteOrder.ofBE)
open EthLib.Cryptography.Bls (G1)

/-- The price of G1ADD, by the G1 addition of the gas schedule of [EIP-2537][eip-2537].

[eip-2537]: https://eips.ethereum.org/EIPS/eip-2537#g1-addition -/
def GAS_G1ADD : Nat := 375

/-- The sum of two G1 points, given as two encoded points.

The points need not be in the subgroup, only on the curve. -/
def bls12G1Add (data : ByteArray) (gas : Nat) : Except Bls12381Error ByteArray := do
  -- Error case: input has invalid length.
  --
  -- The length is checked before the gas is charged; either error burns all the gas.
  if data.size ≠ 256 then
    throw (.invalidInputLength data.size)
  let bytes := data.data.toList
  -- G1 addition: `375` gas.
  if gas < GAS_G1ADD then
    throw (.outOfGas GAS_G1ADD gas)
  -- Two G1 points, `128` bytes each.
  --
  -- Both paddings are checked before either point is decoded.
  let first ← unpadG1 (bytes.take 128)
  let second ← unpadG1 (bytes.drop 128)
  -- There is no subgroup check for the G1 addition precompile.
  let sum := G1.add (← bytesToG1 first false) (← bytesToG1 second false)
  -- Output: a single G1 point, `128` bytes.
  return ⟨(padG1 (g1ToBytes sum)).toArray⟩

/-- `LEN_PER_PAIR` of G1 in [EIP-2537][eip-2537]: an encoded G1 point, then a 32-byte scalar.

[eip-2537]: https://eips.ethereum.org/EIPS/eip-2537#gas-schedule-clarifications-for-g1g2-msm -/
def LENGTH_PER_PAIR_G1 : Nat := 160

/-- The price of one product, by the G1 multiplication of the gas schedule of [EIP-2537][eip-2537].

[eip-2537]: https://eips.ethereum.org/EIPS/eip-2537#g1-multiplication -/
def GAS_G1MUL : Nat := 12000

/-- The discount for `k` pairs, entry `k - 1`, in thousandths.

Source: the table of G1 discounts of [EIP-2537][eip-2537].

[eip-2537]: https://eips.ethereum.org/EIPS/eip-2537#g1-discounts -/
def G1_K_DISCOUNT : Vector Nat 128 := #v[
  1000, 949, 848, 797, 764, 750, 738, 728, 719, 712, 705, 698, 692, 687, 682, 677,
  673, 669, 665, 661, 658, 654, 651, 648, 645, 642, 640, 637, 635, 632, 630, 627,
  625, 623, 621, 619, 617, 615, 613, 611, 609, 608, 606, 604, 603, 601, 599, 598,
  596, 595, 593, 592, 591, 589, 588, 586, 585, 584, 582, 581, 580, 579, 577, 576,
  575, 574, 573, 572, 570, 569, 568, 567, 566, 565, 564, 563, 562, 561, 560, 559,
  558, 557, 556, 555, 554, 553, 552, 551, 550, 549, 548, 547, 547, 546, 545, 544,
  543, 542, 541, 540, 540, 539, 538, 537, 536, 536, 535, 534, 533, 532, 532, 531,
  530, 529, 528, 528, 527, 526, 525, 525, 524, 523, 522, 522, 521, 520, 520, 519]

/-- The discount above 128 pairs: `max_discount` of the G1 discounts in [EIP-2537][eip-2537].

[eip-2537]: https://eips.ethereum.org/EIPS/eip-2537#g1-discounts -/
def G1_MAX_DISCOUNT : Nat := 519

/-- The discount for `k` pairs. -/
def discountG1 (k : Nat) : Nat :=
  msmDiscount G1_K_DISCOUNT G1_MAX_DISCOUNT k

/-- The price of G1MSM on `k` pairs: `k * 12000 * discount / 1000`, rounded down. -/
def bls12G1MsmGas (k : Nat) : Nat :=
  msmGas GAS_G1MUL G1_K_DISCOUNT G1_MAX_DISCOUNT k

/-- The sum of `[m]P` over the pairs, each point checked to be in the subgroup.

The scalar `m` is the full 32-byte integer, not reduced. -/
def g1Msm (pairs : List (List UInt8 × List UInt8)) : Except Bls12381Error G1 :=
  pairs.foldlM (init := G1.zero) fun sum (raw, scalar) => do
    -- Error case: an input is on the curve but not in the correct subgroup.
    let point ← bytesToG1 raw true
    -- The scalar is not required to be less than or equal to the subgroup order `q`.
    return G1.add sum (G1.mulNat point (ByteOrder.ofBE scalar))

/-- The multi-scalar multiplication of the pairs in the call data. -/
def bls12G1Msm (data : ByteArray) (gas : Nat) : Except Bls12381Error ByteArray := do
  -- G1 MSM expects `160*k` bytes, `k` being a positive integer; an empty input is an error.
  --
  -- The length is checked before the gas is charged; either error burns all the gas.
  if data.size = 0 ∨ data.size % LENGTH_PER_PAIR_G1 ≠ 0 then
    throw (.invalidInputLength data.size)
  -- `k`, the input length over the length of a pair, exact here.
  let k := data.size / LENGTH_PER_PAIR_G1
  if gas < bls12G1MsmGas k then
    throw (.outOfGas (bls12G1MsmGas k) gas)
  -- Every padding is checked before any point is decoded.
  let pairs ← (chunks LENGTH_PER_PAIR_G1 k data.data.toList).mapM fun pair => do
    return (← unpadG1 (pair.take 128), pair.drop 128)
  -- Output: a single G1 point, `128` bytes.
  return ⟨(padG1 (g1ToBytes (← g1Msm pairs))).toArray⟩

/-- The price of MAP_FP_TO_G1, by the Fp-to-G1 mapping of the gas schedule of [EIP-2537][eip-2537].

[eip-2537]: https://eips.ethereum.org/EIPS/eip-2537#fp-to-g1-mapping-operation -/
def GAS_G1MAP : Nat := 5500

/-- The point of G1 that RFC 9380 maps a field element to. -/
def bls12MapFpToG1 (data : ByteArray) (gas : Nat) : Except Bls12381Error ByteArray := do
  -- Error case: input has invalid length.
  --
  -- The length is checked before the gas is charged; either error burns all the gas.
  if data.size ≠ 64 then
    throw (.invalidInputLength data.size)
  -- Fp-to-G1 mapping: `5500` gas.
  if gas < GAS_G1MAP then
    throw (.outOfGas GAS_G1MAP gas)
  -- `64` bytes, an element of Fp; error case: input is not correctly encoded.
  let u ← bytesToFieldElement (← unpadFp data.data.toList)
  -- The full algorithm of the field-to-curve document: SSWU, isogeny, then cofactor clearing.
  let point ← (Cryptography.Bls.MapToCurve.mapToG1 u).mapError fun _ => .notASquare
  -- Output: an encoded G1 point, `128` bytes.
  return ⟨(padG1 (g1ToBytes point)).toArray⟩

end EthLib.Execution.Evm.Precompiles.Bls12381
