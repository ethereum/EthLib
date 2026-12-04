module

public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.VerifierReserve
public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.Bridge.Security

/-!
# Proofs: the bound `q / 2^127` on the real game of leanXMSS

The real game of the security proof is won with probability at most `q / 2^127`.

The model's term is `VerifierReserve.afterKeygenSecurity`, from the own-query bound.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Xmss.Unforgeability renaming Adversary → EthAdversary

namespace XmssSecurity.Bridge

/-- The real game wins with probability at most `q / 2^127`, for a budget of `q >= 1` calls. -/
theorem realGame_security (q : Nat) (hq : 1 ≤ q)
    (adversary : EthAdversary)
    (hbound : HashQueryBound (realGame adversary) ∅ q) :
    Pr{let x ← (simulateQ romImpl (realGame adversary)).run' ∅}[x = true] ≤
      q / ((2 ^ 127 : Nat) : ℝ≥0∞) :=
  realGame_le_q_of_afterKeygenSecurity VerifierReserve.afterKeygenSecurity q hq adversary hbound

end XmssSecurity.Bridge
