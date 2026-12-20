module

public import EthLib.Execution.Evm.Precompiles.Bls12381.Encoding
public import EthLib.Execution.Evm.Precompiles.Bls12381.Gas
public import EthLib.Cryptography.Bls.MapToCurve

/-!
# `Evm.Precompiles.Bls12381.G2`

The BLS12-381 G2 precompiles of EIP-2537: G2ADD, G2MSM and the map to G2.

They sit at `0x0d`, `0x0e` and `0x11`.

Every fork from Pectra accepts the same inputs at the same prices.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Precompiles.Bls12381

open EthLib.Base (ByteOrder.ofBE)
open EthLib.Cryptography.Bls (G2 G2.add G2.zero)

/-- The price of G2ADD, by the G2 addition of the gas schedule of [EIP-2537][eip-2537].

[eip-2537]: https://eips.ethereum.org/EIPS/eip-2537#g2-addition -/
def GAS_G2ADD : Nat := 600

/-- The sum of two G2 points, given as two encoded points.

The points need not be in the subgroup, only on the curve. -/
def bls12G2Add (data : ByteArray) (gas : Nat) : Except Bls12381Error ByteArray := do
  -- Error case: input has invalid length.
  --
  -- The length is checked before the gas is charged; either error burns all the gas.
  if data.size ≠ 512 then
    throw (.invalidInputLength data.size)
  let bytes := data.data.toList
  -- G2 addition: `600` gas.
  if gas < GAS_G2ADD then
    throw (.outOfGas GAS_G2ADD gas)
  -- Two G2 points, `256` bytes each.
  --
  -- Both paddings are checked before either point is decoded.
  let first ← unpadG2 (bytes.take 256)
  let second ← unpadG2 (bytes.drop 256)
  -- There is no subgroup check for the G2 addition precompile.
  let sum := G2.add (← bytesToG2 first false) (← bytesToG2 second false)
  -- Output: a single G2 point, `256` bytes.
  return ⟨(padG2 (g2ToBytes sum)).toArray⟩

/-- `LEN_PER_PAIR` of G2 in [EIP-2537][eip-2537]: an encoded G2 point, then a 32-byte scalar.

[eip-2537]: https://eips.ethereum.org/EIPS/eip-2537#gas-schedule-clarifications-for-g1g2-msm -/
def LENGTH_PER_PAIR_G2 : Nat := 288

/-- The price of one product, by the G2 multiplication of the gas schedule of [EIP-2537][eip-2537].

[eip-2537]: https://eips.ethereum.org/EIPS/eip-2537#g2-multiplication -/
def GAS_G2MUL : Nat := 22500

/-- The discount for `k` pairs, entry `k - 1`, in thousandths.

Source: the table of G2 discounts of [EIP-2537][eip-2537].

[eip-2537]: https://eips.ethereum.org/EIPS/eip-2537#g2-discounts -/
def G2_K_DISCOUNT : Vector Nat 128 := #v[
  1000, 1000, 923, 884, 855, 832, 812, 796, 782, 770, 759, 749, 740, 732, 724, 717,
  711, 704, 699, 693, 688, 683, 679, 674, 670, 666, 663, 659, 655, 652, 649, 646,
  643, 640, 637, 634, 632, 629, 627, 624, 622, 620, 618, 615, 613, 611, 609, 607,
  606, 604, 602, 600, 598, 597, 595, 593, 592, 590, 589, 587, 586, 584, 583, 582,
  580, 579, 578, 576, 575, 574, 573, 571, 570, 569, 568, 567, 566, 565, 563, 562,
  561, 560, 559, 558, 557, 556, 555, 554, 553, 552, 552, 551, 550, 549, 548, 547,
  546, 545, 545, 544, 543, 542, 541, 541, 540, 539, 538, 537, 537, 536, 535, 535,
  534, 533, 532, 532, 531, 530, 530, 529, 528, 528, 527, 526, 526, 525, 524, 524]

/-- The discount above 128 pairs: `max_discount` of the G2 discounts in [EIP-2537][eip-2537].

[eip-2537]: https://eips.ethereum.org/EIPS/eip-2537#g2-discounts -/
def G2_MAX_DISCOUNT : Nat := 524

/-- The discount for `k` pairs. -/
def discountG2 (k : Nat) : Nat :=
  msmDiscount G2_K_DISCOUNT G2_MAX_DISCOUNT k

/-- The price of G2MSM on `k` pairs: `k * 22500 * discount / 1000`, rounded down. -/
def bls12G2MsmGas (k : Nat) : Nat :=
  msmGas GAS_G2MUL G2_K_DISCOUNT G2_MAX_DISCOUNT k

/-- The sum of `[m]P` over the pairs, each point checked to be in the subgroup.

The scalar `m` is the full 32-byte integer, not reduced. -/
def g2Msm (pairs : List (List UInt8 × List UInt8)) : Except Bls12381Error G2 :=
  pairs.foldlM (init := G2.zero) fun sum (raw, scalar) => do
    -- Error case: an input is on the curve but not in the correct subgroup.
    let point ← bytesToG2 raw true
    -- The scalar is not required to be less than or equal to the subgroup order `q`.
    return G2.add sum (point.mulNat (ByteOrder.ofBE scalar))

/-- The multi-scalar multiplication of the pairs in the call data. -/
def bls12G2Msm (data : ByteArray) (gas : Nat) : Except Bls12381Error ByteArray := do
  -- G2 MSM expects `288*k` bytes, `k` being a positive integer; an empty input is an error.
  --
  -- The length is checked before the gas is charged; either error burns all the gas.
  if data.size = 0 ∨ data.size % LENGTH_PER_PAIR_G2 ≠ 0 then
    throw (.invalidInputLength data.size)
  -- `k`, the input length over the length of a pair, exact here.
  let k := data.size / LENGTH_PER_PAIR_G2
  if gas < bls12G2MsmGas k then
    throw (.outOfGas (bls12G2MsmGas k) gas)
  -- Every padding is checked before any point is decoded.
  let pairs ← (chunks LENGTH_PER_PAIR_G2 k data.data.toList).mapM fun pair => do
    return (← unpadG2 (pair.take 256), pair.drop 256)
  -- Output: a single G2 point, `256` bytes.
  return ⟨(padG2 (g2ToBytes (← g2Msm pairs))).toArray⟩

/-- The price of MAP_FP2_TO_G2, by the Fp2-to-G2 mapping of [EIP-2537][eip-2537].

[eip-2537]: https://eips.ethereum.org/EIPS/eip-2537#fp2-to-g2-mapping-operation -/
def GAS_G2MAP : Nat := 23800

/-- The point of G2 that RFC 9380 maps an element of `Fp2` to, `c0` given first. -/
def bls12MapFp2ToG2 (data : ByteArray) (gas : Nat) : Except Bls12381Error ByteArray := do
  -- Error case: input has invalid length.
  --
  -- The length is checked before the gas is charged; either error burns all the gas.
  if data.size ≠ 128 then
    throw (.invalidInputLength data.size)
  -- Fp2-to-G2 mapping: `23800` gas.
  if gas < GAS_G2MAP then
    throw (.outOfGas GAS_G2MAP gas)
  -- `128` bytes, an element of Fp2; error case: input is not correctly encoded.
  --
  -- Both paddings are checked before either field element is read.
  let c0 ← unpadFp (data.data.toList.take 64)
  let c1 ← unpadFp (data.data.toList.drop 64)
  let u ← bytesToFq2 (c0 ++ c1)
  -- The full algorithm of the field-to-curve document: SSWU, isogeny, then cofactor clearing.
  let point ← (Cryptography.Bls.MapToCurve.mapToG2 u).mapError fun _ => .notASquare
  -- Output: an encoded G2 point, `256` bytes.
  return ⟨(padG2 (g2ToBytes point)).toArray⟩

end EthLib.Execution.Evm.Precompiles.Bls12381
