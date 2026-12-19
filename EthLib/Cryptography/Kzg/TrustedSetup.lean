module

public import EthLib.Base.Hex
public import EthLib.Cryptography.Bls
public import EthLib.Cryptography.Kzg.BitReversal
public import EthLib.Cryptography.Kzg.Constants
public import EthLib.Cryptography.Kzg.Errors
public import EthLib.Cryptography.Kzg.TrustedSetupData

/-!
# `TrustedSetup`

The KZG trusted setup: Lagrange-basis G1 points, monomial-basis G1 points and G2 points.

Every operation that reads the setup takes it as an argument.

The setup also caches the Miller lines of four points of `G2` that the pairing checks use.

Each list of lines defaults to the lines of its point, and a field proves that it equals them.

A setup decodes from compressed points, or from the embedded hex strings of the ceremony.
-/

@[expose] public section

namespace EthLib.Cryptography.Kzg

open EthLib.Cryptography.Kzg.Constants
open EthLib.Base (exactBytes?)

/-- The KZG trusted setup, as decoded points. -/
structure TrustedSetup where
  /-- The Lagrange-basis G1 points, in bit-reversed order. -/
  g1LagrangeBrp : Vector Bls.G1 FIELD_ELEMENTS_PER_BLOB
  /-- The monomial-basis G1 points. -/
  g1Monomial : Vector Bls.G1 FIELD_ELEMENTS_PER_BLOB
  /-- The monomial-basis G2 points. -/
  g2Monomial : Vector Bls.G2 KZG_SETUP_G2_LENGTH
  /-- The Miller lines of `[s]_2`, entry 1 of the monomial G2 points, computed once. -/
  sLines : Option (Bls.MillerLines Bls.Fp) :=
    Bls.pairingLines (g2Monomial[1]'(by decide))
  /-- The lines are those of `[s]_2`. -/
  sLines_eq : sLines = Bls.pairingLines (g2Monomial[1]'(by decide)) := by rfl
  /-- The Miller lines of `-[s]_2`, for the batch check of openings, computed once. -/
  negSLines : Option (Bls.MillerLines Bls.Fp) :=
    Bls.pairingLines (Bls.G2.neg (g2Monomial[1]'(by decide)))
  /-- The lines are those of `-[s]_2`. -/
  negSLines_eq : negSLines = Bls.pairingLines (Bls.G2.neg (g2Monomial[1]'(by decide))) := by rfl
  /-- The Miller lines of `[s^64]_2`, entry 64 of the monomial G2 points, for the check of cells. -/
  sPow64Lines : Option (Bls.MillerLines Bls.Fp) :=
    Bls.pairingLines (g2Monomial[FIELD_ELEMENTS_PER_CELL]'(by decide))
  /-- The lines are those of `[s^64]_2`. -/
  sPow64Lines_eq :
    sPow64Lines = Bls.pairingLines (g2Monomial[FIELD_ELEMENTS_PER_CELL]'(by decide)) := by rfl
  /-- The Miller lines of `-[1]_2`, the negation of entry 0 of the monomial G2 points, for cells.

  The check of one proof takes `-[1]_2` from the fixed generator.

  In the ceremony setup, entry 0 is that generator. -/
  negOneLines : Option (Bls.MillerLines Bls.Fp) :=
    Bls.pairingLines (Bls.G2.neg (g2Monomial[0]'(by decide)))
  /-- The lines are those of `-[1]_2`. -/
  negOneLines_eq : negOneLines = Bls.pairingLines (Bls.G2.neg (g2Monomial[0]'(by decide))) := by rfl

namespace TrustedSetup

/-- Decode one compressed point of `G1` of the setup.

A string of another length than 48 bytes, or one that does not decompress, is rejected. -/
def decodeG1 (b : ByteArray) : Except KzgError Bls.G1 :=
  match exactBytes? 48 b with
  | some b => (Bls.G1.uncompress b).mapError fun _ => .invalidTrustedSetup
  | none => .error .invalidTrustedSetup

/-- Decode one compressed point of `G2` of the setup.

A string of another length than 96 bytes, or one that does not decompress, is rejected. -/
def decodeG2 (b : ByteArray) : Except KzgError Bls.G2 :=
  match exactBytes? 96 b with
  | some b => (Bls.G2.uncompress b).mapError fun _ => .invalidTrustedSetup
  | none => .error .invalidTrustedSetup

/-- Decode a trusted setup from compressed points.

The three lists have the lengths 4096, 4096 and 65.

A list of another length, or a point that does not decompress, is rejected.

Decompression checks that a point is on its curve, not that it is in the subgroup. -/
def ofBytes (g1LagrangeBytes g1MonomialBytes g2MonomialBytes : Array ByteArray) :
    Except KzgError TrustedSetup := do
  let g1Lagrange ← g1LagrangeBytes.mapM decodeG1
  let g1Monomial ← g1MonomialBytes.mapM decodeG1
  let g2Monomial ← g2MonomialBytes.mapM decodeG2
  if h₁ : g1Lagrange.size = FIELD_ELEMENTS_PER_BLOB then
    if h₂ : g1Monomial.size = FIELD_ELEMENTS_PER_BLOB then
      if h₃ : g2Monomial.size = KZG_SETUP_G2_LENGTH then
        -- The operations read the Lagrange points in bit-reversed order, so they are permuted here.
        return {
          g1LagrangeBrp := ⟨BitReversal.bitReversalPermutation g1Lagrange (by rw [h₁]; decide),
            (Array.size_ofFn ..).trans h₁⟩
          g1Monomial := ⟨g1Monomial, h₂⟩
          g2Monomial := ⟨g2Monomial, h₃⟩ }
  throw .invalidTrustedSetup

/-- Decode a list of hexadecimal strings, or reject the list if one string is malformed. -/
def hexListToBytes (hex : Array String) : Except KzgError (Array ByteArray) :=
  hex.mapM fun s => match Base.hexBytes? s.toList with
    | some b => .ok b
    | none   => .error .invalidTrustedSetup

/-- Decode the `G2` point at position `i` of the embedded setup, and no other point.

A caller that needs one point reads it without decoding the 8192 points of `G1`.

A position past the 65 points gives the same error as a string that does not decode. -/
def g2MonomialOfHex (i : Nat) : Except KzgError Bls.G2 :=
  match TrustedSetupData.g2MonomialHex[i]? with
  | some hex =>
    match Base.hexBytes? hex.toList with
    | some b => decodeG2 b
    | none => .error .invalidTrustedSetup
  | none => .error .invalidTrustedSetup

/-- Decode the embedded setup of the mainnet ceremony.

Compiled Lean evaluates each constant when its module is initialized.

The attribute below inlines this slow decode at each compiled use, so no module initializer runs it.

Every export reads the setup through one cached copy, so it decodes the setup once per process. -/
@[macro_inline]
def ofHex : Except KzgError TrustedSetup := do
  ofBytes (← hexListToBytes TrustedSetupData.g1LagrangeHex)
    (← hexListToBytes TrustedSetupData.g1MonomialHex)
    (← hexListToBytes TrustedSetupData.g2MonomialHex)

end TrustedSetup

end EthLib.Cryptography.Kzg
