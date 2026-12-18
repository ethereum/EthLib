module

public import EthLib.Cryptography.Bls.Signatures

/-!
# BLS batch verification

Several signature sets checked by one pairing product, weighted by the caller's scalars.

It is the small exponents test of [Bellare, Garay and Rabin][bgr], applied to BLS in [CHP][chp].

Each set gets the checks of the verification of [draft-04][draft-04], §2.7, under the message tag.

[bgr]: https://doi.org/10.1007/BFb0054130
[chp]: https://eprint.iacr.org/2007/172
[draft-04]: https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-bls-signature-04
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.Signatures

open EthLib.Base EthLib.Cryptography.Bls

/-- A signature set: a public key, a message and a signature on it. -/
structure SignatureSet where
  /-- The public key. -/
  pubkey : BLSPubkey
  /-- The message. -/
  message : ByteArray
  /-- The signature of the message. -/
  signature : BLSSignature

/-- The weighted signature `r * R` and the pair `(-(r * xP), Q)` of one set and its scalar `r`.

It fails when the signature or the key fails its check in the verification of §2.7. -/
def weightedSet (entry : SignatureSet × Fr) : Except BlsError (G2 × (G1 × G2)) := do
  let (⟨pk, msg, sig⟩, r) := entry
  -- §2.7 steps 1 and 2: `R` is the point that the signature encodes, or INVALID.
  let R ← G2.uncompress sig
  -- §2.7 step 3: INVALID unless `R` is in `G2`.
  --
  -- The test is sound only on the prime-order subgroups, where the pairing law holds.
  unless signatureSubgroupCheck R do throw .notInSubgroup
  -- §2.7 steps 4 and 5: `PK` passes key validation and encodes `xP`, or INVALID.
  let xP ← G1.keyValidatePoint pk.bytes
  -- §2.7 step 6: `Q` is the hash of the message to `G2` under the message tag.
  let Q ← HashToCurve.hashToG2 msg DST
  -- The weighted terms of the set: `r * R` on the signature side, `e(-(r * xP), Q)` as a factor.
  return (G2.mul R r, (G1.neg (G1.mul xP r), Q))

/-- Verify a batch of signature sets with one scalar `r_i` of `Fr` per set.

It checks `e(P, sum_i r_i * R_i) = prod_i e(r_i * xP_i, Q_i)`, with the checks of §2.7 on each set.

Each set has one public key: for a set signed by several keys, the caller aggregates them first.

The scalars are the caller's randomness: the check is sound only when they are unpredictable. -/
def batchVerify (sets : Array SignatureSet) (scalars : Array Fr) : Bool :=
  -- An empty batch is INVALID, and each set takes exactly one scalar.
  --
  -- A zero scalar would remove its set from the check, so it is INVALID too.
  if sets.isEmpty || sets.size != scalars.size || scalars.contains 0 then false else
  -- The weighted terms of each set, or INVALID if a set fails a check of §2.7.
  match (sets.zip scalars).mapM weightedSet with
  | .error _ => false
  | .ok terms =>
    -- `sum_i r_i * R_i`, from the point at infinity.
    let sigma := terms.foldl (fun acc t => G2.add acc t.1) G2.zero
    -- VALID iff `e(P, sum_i r_i * R_i) * prod_i e(-(r_i * xP_i), Q_i) = 1`.
    --
    -- It is the check above, by bilinearity, with the points of `G1` first.
    pairingCheck (#[(G1.generator, sigma)] ++ terms.map (·.2))

end EthLib.Cryptography.Bls.Signatures
