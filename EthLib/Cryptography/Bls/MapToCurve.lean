module

public import EthLib.Cryptography.Bls.G1
public import EthLib.Cryptography.Bls.HashToCurve

/-!
# `Bls.MapToCurve`

The maps of a field element to a point of G1 or G2, which EIP-2537 exposes as precompiles.

Each map has two steps, from [RFC 9380](https://www.rfc-editor.org/rfc/rfc9380):

- The simplified SWU map of §6.6.2 sends `u` to a curve `E'` isogenous to the target curve.
- The isogeny of §6.6.3 sends that point to the target curve.

Clearing the cofactor of §7 then multiplies the point into the subgroup of prime order.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.MapToCurve

open EthLib.Cryptography.Bls

variable {F : Type} [BaseField F]

/-! ## G1 -/

/-- `Z = 11`, a non-square of `Fp`, from RFC 9380 §8.8.1. -/
def Z : F := BaseField.ofNat 11

/-- `A'` of the curve `E' : y^2 = x^3 + A' * x + B'`, from RFC 9380 §8.8.1. -/
def Aprime : F := BaseField.ofNat
  0x144698a3b8e9433d693a02c96d4982b0ea985383ee66a8d8e8981aefd881ac98936f8da0e0f97f5cf428082d584c1d

/-- `B'` of `E'`, from RFC 9380 §8.8.1. -/
def Bprime : F := BaseField.ofNat
  0x12e2908d11688030018b12e8753eee3b2016c1f0f24f4070a0b9c14fcef35ef55a23215a316ceaa5d1cc48e98e172be0

/-- The simplified SWU map of RFC 9380 §6.6.2: a point of `E'` for `u`.

`Z` is not a square, so one of `g(x1)` and `g(x2)` is a square.

The error is the case where neither is, which the RFC excludes. -/
def simpleSwuG1 (u : F) : Except BlsError (F × F) := do
  let zu2 := Z * (u * u)
  -- The denominator `Z^2 * u^4 + Z * u^2` of step 1.
  let denominator := zu2 * zu2 + zu2
  -- Steps 1 to 3 are folded into one test of the denominator, which is 0 exactly when `tv1` is.
  --
  -- Step 1: `tv1 = inv0(Z^2 * u^4 + Z * u^2)`.
  --
  -- Step 3: if `tv1 = 0`, then `x1 = B' / (Z * A')`.
  --
  -- Step 2: otherwise `x1 = (-B' / A') * (1 + tv1)`.
  let x1 := if BaseField.isZero denominator then Bprime * BaseField.inverse (Z * Aprime)
    else (-Bprime * BaseField.inverse Aprime) * (BaseField.one + BaseField.inverse denominator)
  -- Step 4: `gx1 = x1^3 + A' * x1 + B'`.
  let gx1 := x1 * x1 * x1 + Aprime * x1 + Bprime
  -- Step 5: `x2 = Z * u^2 * x1`.
  let x2 := zu2 * x1
  -- Steps 7 and 8: `x = x1` if `gx1` is a square, and `x = x2` otherwise.
  let x := if (BaseField.sqrt gx1).isSome then x1 else x2
  -- Steps 6 to 8: `y = sqrt(gx1)` or `y = sqrt(gx2)`, with `gx2 = x2^3 + A' * x2 + B'`.
  --
  -- The square root of the chosen `g(x)` is taken again, rather than kept from the test.
  let some y := BaseField.sqrt (x * x * x + Aprime * x + Bprime) | throw .notASquare
  -- Steps 9 and 10: if `sgn0(u) ≠ sgn0(y)`, then `y = -y`; the output is `(x, y)`.
  return (x, if BaseField.sgn0 u = BaseField.sgn0 y then y else -y)

-- The coefficients `k_(1,j)` of `x_num`, RFC 9380 Appendix E.2.
def k1_0 : F := BaseField.ofNat
  0x11a05f2b1e833340b809101dd99815856b303e88a2d7005ff2627b56cdb4e2c85610c2d5f2e62d6eaeac1662734649b7
def k1_1 : F := BaseField.ofNat
  0x17294ed3e943ab2f0588bab22147a81c7c17e75b2f6a8417f565e33c70d1e86b4838f2a6f318c356e834eef1b3cb83bb
def k1_2 : F := BaseField.ofNat
  0xd54005db97678ec1d1048c5d10a9a1bce032473295983e56878e501ec68e25c958c3e3d2a09729fe0179f9dac9edcb0
def k1_3 : F := BaseField.ofNat
  0x1778e7166fcc6db74e0609d307e55412d7f5e4656a8dbf25f1b33289f1b330835336e25ce3107193c5b388641d9b6861
def k1_4 : F := BaseField.ofNat
  0xe99726a3199f4436642b4b3e4118e5499db995a1257fb3f086eeb65982fac18985a286f301e77c451154ce9ac8895d9
def k1_5 : F := BaseField.ofNat
  0x1630c3250d7313ff01d1201bf7a74ab5db3cb17dd952799b9ed3ab9097e68f90a0870d2dcae73d19cd13c1c66f652983
def k1_6 : F := BaseField.ofNat
  0xd6ed6553fe44d296a3726c38ae652bfb11586264f0f8ce19008e218f9c86b2a8da25128c1052ecaddd7f225a139ed84
def k1_7 : F := BaseField.ofNat
  0x17b81e7701abdbe2e8743884d1117e53356de5ab275b4db1a682c62ef0f2753339b7c8f8c8f475af9ccb5618e3f0c88e
def k1_8 : F := BaseField.ofNat
  0x80d3cf1f9a78fc47b90b33563be990dc43b756ce79f5574a2c596c928c5d1de4fa295f296b74e956d71986a8497e317
def k1_9 : F := BaseField.ofNat
  0x169b1f8e1bcfa7c42e0c37515d138f22dd2ecb803a0c5c99676314baf4bb1b7fa3190b2edc0327797f241067be390c9e
def k1_10 : F := BaseField.ofNat
  0x10321da079ce07e272d8ec09d2565b0dfa7dccdde6787f96d50af36003b14866f69b771f8c285decca67df3f1605fb7b
def k1_11 : F := BaseField.ofNat
  0x6e08c248e260e70bd1e962381edee3d31d79d7e22c837bc23c0bf1bc24c6b68c24b1b80b64d391fa9c8ba2e8ba2d229

/-- The coefficients of `x_num`, `k_(1,0)` first, RFC 9380 Appendix E.2. -/
def K1 : List F :=
  [k1_0, k1_1, k1_2, k1_3, k1_4, k1_5, k1_6, k1_7, k1_8, k1_9, k1_10, k1_11]

-- The coefficients `k_(2,j)` of `x_den`, RFC 9380 Appendix E.2.
def k2_0 : F := BaseField.ofNat
  0x8ca8d548cff19ae18b2e62f4bd3fa6f01d5ef4ba35b48ba9c9588617fc8ac62b558d681be343df8993cf9fa40d21b1c
def k2_1 : F := BaseField.ofNat
  0x12561a5deb559c4348b4711298e536367041e8ca0cf0800c0126c2588c48bf5713daa8846cb026e9e5c8276ec82b3bff
def k2_2 : F := BaseField.ofNat
  0xb2962fe57a3225e8137e629bff2991f6f89416f5a718cd1fca64e00b11aceacd6a3d0967c94fedcfcc239ba5cb83e19
def k2_3 : F := BaseField.ofNat
  0x3425581a58ae2fec83aafef7c40eb545b08243f16b1655154cca8abc28d6fd04976d5243eecf5c4130de8938dc62cd8
def k2_4 : F := BaseField.ofNat
  0x13a8e162022914a80a6f1d5f43e7a07dffdfc759a12062bb8d6b44e833b306da9bd29ba81f35781d539d395b3532a21e
def k2_5 : F := BaseField.ofNat
  0xe7355f8e4e667b955390f7f0506c6e9395735e9ce9cad4d0a43bcef24b8982f7400d24bc4228f11c02df9a29f6304a5
def k2_6 : F := BaseField.ofNat
  0x772caacf16936190f3e0c63e0596721570f5799af53a1894e2e073062aede9cea73b3538f0de06cec2574496ee84a3a
def k2_7 : F := BaseField.ofNat
  0x14a7ac2a9d64a8b230b3f5b074cf01996e7f63c21bca68a81996e1cdf9822c580fa5b9489d11e2d311f7d99bbdcc5a5e
def k2_8 : F := BaseField.ofNat
  0xa10ecf6ada54f825e920b3dafc7a3cce07f8d1d7161366b74100da67f39883503826692abba43704776ec3a79a1d641
def k2_9 : F := BaseField.ofNat
  0x95fc13ab9e92ad4476d6e3eb3a56680f682b4ee96f7d03776df533978f31c1593174e4b4b7865002d6384d168ecdd0a

/-- The coefficients of `x_den`, `k_(2,0)` first, RFC 9380 Appendix E.2. -/
def K2 : List F :=
  [k2_0, k2_1, k2_2, k2_3, k2_4, k2_5, k2_6, k2_7, k2_8, k2_9]

-- The coefficients `k_(3,j)` of `y_num`, RFC 9380 Appendix E.2.
def k3_0 : F := BaseField.ofNat
  0x90d97c81ba24ee0259d1f094980dcfa11ad138e48a869522b52af6c956543d3cd0c7aee9b3ba3c2be9845719707bb33
def k3_1 : F := BaseField.ofNat
  0x134996a104ee5811d51036d776fb46831223e96c254f383d0f906343eb67ad34d6c56711962fa8bfe097e75a2e41c696
def k3_2 : F := BaseField.ofNat
  0xcc786baa966e66f4a384c86a3b49942552e2d658a31ce2c344be4b91400da7d26d521628b00523b8dfe240c72de1f6
def k3_3 : F := BaseField.ofNat
  0x1f86376e8981c217898751ad8746757d42aa7b90eeb791c09e4a3ec03251cf9de405aba9ec61deca6355c77b0e5f4cb
def k3_4 : F := BaseField.ofNat
  0x8cc03fdefe0ff135caf4fe2a21529c4195536fbe3ce50b879833fd221351adc2ee7f8dc099040a841b6daecf2e8fedb
def k3_5 : F := BaseField.ofNat
  0x16603fca40634b6a2211e11db8f0a6a074a7d0d4afadb7bd76505c3d3ad5544e203f6326c95a807299b23ab13633a5f0
def k3_6 : F := BaseField.ofNat
  0x4ab0b9bcfac1bbcb2c977d027796b3ce75bb8ca2be184cb5231413c4d634f3747a87ac2460f415ec961f8855fe9d6f2
def k3_7 : F := BaseField.ofNat
  0x987c8d5333ab86fde9926bd2ca6c674170a05bfe3bdd81ffd038da6c26c842642f64550fedfe935a15e4ca31870fb29
def k3_8 : F := BaseField.ofNat
  0x9fc4018bd96684be88c9e221e4da1bb8f3abd16679dc26c1e8b6e6a1f20cabe69d65201c78607a360370e577bdba587
def k3_9 : F := BaseField.ofNat
  0xe1bba7a1186bdb5223abde7ada14a23c42a0ca7915af6fe06985e7ed1e4d43b9b3f7055dd4eba6f2bafaaebca731c30
def k3_10 : F := BaseField.ofNat
  0x19713e47937cd1be0dfd0b8f1d43fb93cd2fcbcb6caf493fd1183e416389e61031bf3a5cce3fbafce813711ad011c132
def k3_11 : F := BaseField.ofNat
  0x18b46a908f36f6deb918c143fed2edcc523559b8aaf0c2462e6bfe7f911f643249d9cdf41b44d606ce07c8a4d0074d8e
def k3_12 : F := BaseField.ofNat
  0xb182cac101b9399d155096004f53f447aa7b12a3426b08ec02710e807b4633f06c851c1919211f20d4c04f00b971ef8
def k3_13 : F := BaseField.ofNat
  0x245a394ad1eca9b72fc00ae7be315dc757b3b080d4c158013e6632d3c40659cc6cf90ad1c232a6442d9d3f5db980133
def k3_14 : F := BaseField.ofNat
  0x5c129645e44cf1102a159f748c4a3fc5e673d81d7e86568d9ab0f5d396a7ce46ba1049b6579afb7866b1e715475224b
def k3_15 : F := BaseField.ofNat
  0x15e6be4e990f03ce4ea50b3b42df2eb5cb181d8f84965a3957add4fa95af01b2b665027efec01c7704b456be69c8b604

/-- The coefficients of `y_num`, `k_(3,0)` first, RFC 9380 Appendix E.2. -/
def K3 : List F :=
  [k3_0, k3_1, k3_2, k3_3, k3_4, k3_5, k3_6, k3_7, k3_8, k3_9, k3_10, k3_11, k3_12, k3_13, k3_14,
   k3_15]

-- The coefficients `k_(4,j)` of `y_den`, RFC 9380 Appendix E.2.
def k4_0 : F := BaseField.ofNat
  0x16112c4c3a9c98b252181140fad0eae9601a6de578980be6eec3232b5be72e7a07f3688ef60c206d01479253b03663c1
def k4_1 : F := BaseField.ofNat
  0x1962d75c2381201e1a0cbd6c43c348b885c84ff731c4d59ca4a10356f453e01f78a4260763529e3532f6102c2e49a03d
def k4_2 : F := BaseField.ofNat
  0x58df3306640da276faaae7d6e8eb15778c4855551ae7f310c35a5dd279cd2eca6757cd636f96f891e2538b53dbf67f2
def k4_3 : F := BaseField.ofNat
  0x16b7d288798e5395f20d23bf89edb4d1d115c5dbddbcd30e123da489e726af41727364f2c28297ada8d26d98445f5416
def k4_4 : F := BaseField.ofNat
  0xbe0e079545f43e4b00cc912f8228ddcc6d19c9f0f69bbb0542eda0fc9dec916a20b15dc0fd2ededda39142311a5001d
def k4_5 : F := BaseField.ofNat
  0x8d9e5297186db2d9fb266eaac783182b70152c65550d881c5ecd87b6f0f5a6449f38db9dfa9cce202c6477faaf9b7ac
def k4_6 : F := BaseField.ofNat
  0x166007c08a99db2fc3ba8734ace9824b5eecfdfa8d0cf8ef5dd365bc400a0051d5fa9c01a58b1fb93d1a1399126a775c
def k4_7 : F := BaseField.ofNat
  0x16a3ef08be3ea7ea03bcddfabba6ff6ee5a4375efa1f4fd7feb34fd206357132b920f5b00801dee460ee415a15812ed9
def k4_8 : F := BaseField.ofNat
  0x1866c8ed336c61231a1be54fd1d74cc4f9fb0ce4c6af5920abc5750c4bf39b4852cfe2f7bb9248836b233d9d55535d4a
def k4_9 : F := BaseField.ofNat
  0x167a55cda70a6e1cea820597d94a84903216f763e13d87bb5308592e7ea7d4fbc7385ea3d529b35e346ef48bb8913f55
def k4_10 : F := BaseField.ofNat
  0x4d2f259eea405bd48f010a01ad2911d9c6dd039bb61a6290e591b36e636a5c871a5c29f4f83060400f8b49cba8f6aa8
def k4_11 : F := BaseField.ofNat
  0xaccbb67481d033ff5852c1e48c50c477f94ff8aefce42d28c0f9a88cea7913516f968986f7ebbea9684b529e2561092
def k4_12 : F := BaseField.ofNat
  0xad6b9514c767fe3c3613144b45f1496543346d98adf02267d5ceef9a00d9b8693000763e3b90ac11e99b138573345cc
def k4_13 : F := BaseField.ofNat
  0x2660400eb2e4f3b628bdd0d53cd76f2bf565b94e72927c1cb748df27942480e420517bd8714cc80d1fadc1326ed06f7
def k4_14 : F := BaseField.ofNat
  0xe0fa1d816ddc03e6b24255e0d7819c171c40f65e273b853324efcd6356caa205ca2f570f13497804415473a1d634b8f

/-- The coefficients of `y_den`, `k_(4,0)` first, RFC 9380 Appendix E.2. -/
def K4 : List F :=
  [k4_0, k4_1, k4_2, k4_3, k4_4, k4_5, k4_6, k4_7, k4_8, k4_9, k4_10, k4_11, k4_12, k4_13, k4_14]

/-- The polynomial with the coefficients `coefficients`, lowest first, at `x`. -/
def evaluate (coefficients : List F) (x : F) : F :=
  -- Horner's rule: `k_0 + x * (k_1 + x * (...))`.
  coefficients.foldr (fun coefficient acc => coefficient + x * acc) BaseField.zero

/-- The 11-isogeny of RFC 9380 Appendix E.2, from `E'` to `E : y^2 = x^3 + 4`.

- `x = x_num / x_den`, where `x_den` is monic of degree 10.
- `y = y' * y_num / y_den`, where `y_den` is monic of degree 15. -/
def isoMapG1 (xp yp : F) : G1 F :=
  -- `x_num = k_(1,11) * x'^11 + ... + k_(1,1) * x' + k_(1,0)`.
  let xNum := evaluate K1 xp
  -- `x_den = x'^10 + k_(2,9) * x'^9 + ... + k_(2,1) * x' + k_(2,0)`.
  let xDen := evaluate K2 xp + BaseField.powNat xp 10
  -- `y_num = k_(3,15) * x'^15 + ... + k_(3,1) * x' + k_(3,0)`.
  let yNum := evaluate K3 xp
  -- `y_den = x'^15 + k_(4,14) * x'^14 + ... + k_(4,1) * x' + k_(4,0)`.
  let yDen := evaluate K4 xp + BaseField.powNat xp 15
  -- §6.6.3: a zero denominator MUST return the identity point on `E`.
  if BaseField.isZero xDen || BaseField.isZero yDen then G1.zero
  -- `x = x_num / x_den` and `y = y' * y_num / y_den`.
  else { x := xNum * BaseField.inverse xDen
         y := yp * yNum * BaseField.inverse yDen
         z := BaseField.one }

/-- `h_eff` for G1, from RFC 9380 §8.8.1. -/
def H_EFF_G1 : Nat := 0xd201000000010001

/-- The cofactor clearing for G1: the multiple by `h_eff`. -/
def clearCofactorG1 (point : G1 F) : G1 F :=
  -- §7: the cofactor clearing sends `P` to `h_eff * P`.
  G1.mulNat point H_EFF_G1

/-- The map to the curve, then the cofactor clearing, for G1: a point of the subgroup for `u`. -/
def mapToG1 (u : F) : Except BlsError (G1 F) := do
  -- §6.6.3 step 1: `(x', y')` is the image of `u` by the simplified SWU map, a point of `E'`.
  let (xp, yp) ← simpleSwuG1 u
  -- Step 2: `(x, y)` is the image of `(x', y')` by the isogeny, a point of `E`.
  --
  -- Step 3 returns `(x, y)`; the field-to-curve document of EIP-2537 then clears the cofactor.
  return clearCofactorG1 (isoMapG1 xp yp)

/-! ## G2 -/

/-- The map to the curve, then the cofactor clearing, for G2: a point of the subgroup for `u`.

It reuses the SSWU map, the 3-isogeny and the cofactor clearing of the hash to G2.

So a zero denominator of that isogeny also gives the identity point.

It never fails: the result type keeps the interface of the map to G1. -/
def mapToG2 (u : Fp2 F) : Except BlsError (G2 F) :=
  -- §6.6.3 step 1: the image of `u` by the simplified SWU map, a point of `E'`.
  --
  -- Step 2: its image by the isogeny, a point of `E`.
  --
  -- Step 3 returns that point; the field-to-curve document of EIP-2537 then clears the cofactor.
  return HashToCurve.clearCofactor (HashToCurve.isoMapG2 (HashToCurve.simpleSwu u))

end EthLib.Cryptography.Bls.MapToCurve
