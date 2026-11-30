module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Certificates.Closing
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.SmallBudget.HonestClosing
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LargeBudget.HonestClosing

/-!
# 127 bits at the adversary's count

The checks close both routes against the honest signer, at the budget `K + q + V`.

Here `K` is the key generation cost, `q` bounds the adversary's hash calls and `V` the verifier's.

The chain of covers has light covers only: the heavy route has no bound against the honest signer.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.ForsPotential

variable [Params]

open HiddenDebt AdvCount

/-- The scheme has 127 bits of classical security at the adversary's count, from two checks.

The forgery chance is at most `(q + K + V) / 2^127`. -/
theorem adv_bitsF (hb0 : 0 < keptHeight topLayer) (H b k a K N : ℕ) (hH : totalHeight = H)
    (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a)
    (hK : Prefix.keygenHashCost = K) (hN : signatureLimit = N)
    (qh : ℕ) (ρ : ℚ) (t : H0.PoisT) (o : H0.Opt) (on : H0.OptN) (hpt : H0.checkPT t = true)
    (hrt : H0.checkRate H b N qh t = true) (ho : H0.checkOpt H b k a t o = true)
    (hon : H0.checkOptN H k a t on = true)
    (hsmall : checkSmallF H b a N qh ρ o.cthr o.B ((2 ^ b * on.En : ℚ) / 2) = true)
    -- The chain of covers has light covers only.
    (covers : List H0.CoverW) (hcov : checkCoversH H b k a K N (qh + 1) covers [] = true)
    (V : ℕ)
    -- The verifier is assumed to make at most `V` hash calls.
    (hV : ∀ pk message signature,
      (Concrete.verify pk message signature : OracleComp HashSpec Bool).IsQueryBoundP
        (fun _ => True) V)
    (adversary : Adversary) (q : ℕ)
    -- The adversary makes at most `q` hash calls.
    (hq : ∀ pk, (adversary.main pk).IsQueryBoundP IsAdversaryHash q) :
    forgeAdvantage adversary ≤ ((q + (K + V) : ℕ) : ℝ≥0∞) / ((2 ^ 127 : ℕ) : ℝ≥0∞) := by
  have hkg : keygenCost = K := hK
  subst hkg
  -- the routes see the budget less the key generation cost
  have e : keygenCost + q + V - keygenCost = q + V := by omega
  rw [show q + (keygenCost + V) = keygenCost + q + V by omega]
  refine le_of_routes H b k a keygenCost N hH hb hk ha hK hN qh ρ o on hsmall covers [] hcov
    (keygenCost + q + V) (by have := one_le_keygenCost; omega) _ (prEvent_le_one _)
    (fun hQ hs ρ' κ hnum hκ0 hκ1 hκq hcthr => ?_) (fun hQ _ hfairq hH0 => ?_)
    fun _ _ cover hcover => absurd hcover List.not_mem_nil
  · rw [e] at hs hnum hκq ⊢
    refine le_trans (adv_smallF hb0 adversary q V hq hV (by omega) ρ' hnum κ hκ0 hκ1 hκq
      H b k a N hH hb hk ha hN t o on hpt qh hrt hs ho hon hcthr) ?_
    -- Seed elimination pays `2 (K + q + V) / 2^256`, within the route's `3 (K + q + V) / 2^256`.
    exact add_le_add le_rfl (mul_le_mul' (by norm_num) le_rfl)
  · rw [e] at hfairq hH0
    exact adv_largeW hb0 adversary q V hq hV (by omega) hfairq hH0

end SphincsSecurity.Security.ForsPotential
