module

public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.IdealStatement

/-!
# Fresh leanXMSS proof: the signer reordering (L4b)

The capped signer scans first, tests the top key, and only then builds the signature.
-/

@[expose] public section

open OracleComp OracleSpec
namespace XmssSecurity.Fresh.Signer
open Concrete

/-- Scan the actual sequence of encoding hashes without consulting stored secret chain values. -/
def selectTrial (p : PublicParameter) (i : LeafIndex) (m : Message) (base : Randomness) :
    Nat → Nat → OracleComp OracleWorld (Option (Randomness × Encoding))
  | 0, _ => pure none
  | fuel + 1, t => do
    let r := base + BitVec.ofNat randomnessBits t
    let d ← liftM (encodingHash p i m r : OracleComp HashSpec Digest)
    match TargetSum.decodeDigest d with
    | some x => return some (r, x)
    | none => selectTrial p i m base fuel (t+1)

/-- The signature of leaf `i` at a selected randomness and encoding. -/
def build (sk : SecretKey) (i : LeafIndex) (pair : Randomness × Encoding) :=
  precomputedSignWithEncoding sk i pair.1 pair.2

/-- The bounded retry signer is the trial scan, then the signature at the selected trial. -/
theorem attempts_eq (sk : SecretKey) (i : LeafIndex) (m : Message) (base : Randomness)
    (fuel t : Nat) :
    precomputedSignBoundedAttempts sk i m base fuel t =
      (selectTrial sk.parameter i m base fuel t >>= fun sel => pure (sel.map (build sk i))) := by
  induction fuel generalizing t with
  | zero => simp [precomputedSignBoundedAttempts, selectTrial]
  | succ fuel ih =>
    simp only [precomputedSignBoundedAttempts, selectTrial, precomputedSignAttempt,
      monadLift_bind, bind_assoc]
    congr 1
    funext d
    cases e : TargetSum.decodeDigest d with
    | none => simp [ih]
    | some x => simp [build]

/-- The capped signer draws a base, scans for a trial, and signs only if leaf `i`'s top key signed.
-/
theorem signer_eq (sk : SecretKey) (i : LeafIndex) (m : Message) :
    precomputedCappedSign sk i m = (do
      let base ← liftM signingRandomness
      let sel ← selectTrial sk.parameter i m base signingAttemptLimit 0
      return if topSignedAt sk i then sel.map (build sk i) else none) := by
  simp only [precomputedCappedSign, attempts_eq, bind_assoc, pure_bind]

end XmssSecurity.Fresh.Signer
