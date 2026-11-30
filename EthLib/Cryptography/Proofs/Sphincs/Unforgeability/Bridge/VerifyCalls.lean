module

public import EthLib.Cryptography.Proofs.Sphincs.Unforgeability.Bridge.Signature
public import EthLib.Cryptography.Proofs.Sphincs.Unforgeability.Bridge.Statement
public import EthLib.Cryptography.Proofs.Sphincs.Unforgeability.VerifyQueries
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Main

/-!
# Proofs: the model's verifier makes at most 491 hash calls

EthLib's verifier with the model's oracle is the model's verifier, call for call.

So the model's verifier keeps EthLib's bound of 491 hash calls, on every path.

With it, the model of EthLib's configuration has 127 bits at the adversary's count.
-/

@[expose] public section

namespace EthLib.Cryptography.Sphincs.Unforgeability.Bridge

open OracleSpec OracleComp

/-- The model's verifier makes at most 491 hash calls, on every path. -/
theorem verify_isQueryBoundP (pk : SphincsSecurity.PublicKey) (msg : SphincsSecurity.Message)
    (sig : SphincsSecurity.Signature) :
    (SphincsSecurity.Concrete.verify pk msg sig : OracleComp HashSig.HashSpec Bool).IsQueryBoundP
      (fun _ => True) 491 := by
  rw [isQueryBoundP_true_iff, ← verifyWith_queryH]
  exact verifyCalls_eq ▸ verifyWith_isTotalQueryBound _ isTotalQueryBound_H _ _ _

/-- The model of EthLib's configuration has 127 bits at the adversary's count.

The slack 264684 is key generation's 264193 hash calls and verification's 491.

So the bound is never below about `2^-109`. -/
theorem secure127Adv : SphincsSecurity.Secure127Adv params 264684 :=
  SphincsSecurity.h26_layered_adversary 491 verify_isQueryBoundP

end EthLib.Cryptography.Sphincs.Unforgeability.Bridge
