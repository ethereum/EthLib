module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LargeBudget.Route
public import
    EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LargeBudget.WeightedHonestSign
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.PreparedRun.HonestStopped
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Reduction.AdversarySeed

/-!
# The large budgets at the adversary's count

The honest signer satisfies the laws of the large-budget route.

So the seed-free bound with the weighted baseline holds for the game with honest reads.

Seed elimination at the adversary's count turns it into a bound on the advantage.

The budget then counts only key generation, the adversary and the verifier.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView ForsSigner HiddenReveal
open HiddenBridge Completeness SeedModel Graph Assembly Reduce Internalize AdvCount

/-- The honest signer satisfies the laws of the large-budget route. -/
theorem largeRouteSigner_honestSignCostSource : LargeRouteSigner honestSignCostSource where
  toRouteSigner := routeSigner_honestSignCostSource
  win := win_implies_bad_honestSignCostSource
  oneCoin tg initial model parameter data w b0 Fail Qtot Lmax hparse hkind hfail hw L m hm next h :=
    goodW_honestSign parameter data w b0 Fail Qtot Lmax tg initial model hparse hkind hfail hw m
      L hm next h

/-- If `K + q + V < 2^127`, the advantage is at most `(K + q + V) / 2^127` under two conditions.

Here `K` is the key generation cost, `q` bounds the adversary's hash calls and `V` the verifier's.

The conditions are a fair scan coin and the large-budget inequality with the weighted baseline. -/
theorem adv_largeW (hb : 0 < keptHeight topLayer) (adversary : Adversary) (q V : ℕ)
    -- The adversary makes at most `q` hash calls.
    (hq : ∀ pk, (adversary.main pk).IsQueryBoundP IsAdversaryHash q)
    -- The verifier makes at most `V` hash calls.
    (hV : ∀ pk message signature,
      (Concrete.verify pk message signature : OracleComp HashSpec Bool).IsQueryBoundP
        (fun _ => True) V)
    (hqV : keygenCost + q + V < 2 ^ 127)
    (hfairq : q + V + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf (q + V) + (2 * H0.scanM - 1) ≤ 2 ^ 128)
    (hH0 : (1 - budget 0 (q + V)) + ((q + V : ℕ) : ℝ≥0∞) *
        startExcessO (H0.wbarOf (q + V)) (baselineW (q + V)) (q + V) +
        ((q + V + keygenCost + signatureLimit : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 200 ≤
      ((q + V + keygenCost : ℕ) : ℝ≥0∞) / 2 ^ 127) :
    forgeAdvantage adversary ≤ ((keygenCost + q + V : ℕ) : ℝ≥0∞) / 2 ^ 127 := by
  -- the large-budget bound sees the budget less the key generation cost
  have e : keygenCost + q + V - keygenCost = q + V := by omega
  have hQ : keygenCost + q + V = q + V + keygenCost := by omega
  have htotal := two_mul_add_two_le_spaceReal (n := q + V) (by omega)
  refine le_trans (AdvCount.forgeAdvantage_le_seedFree adversary q V hq hV
    (((1 - budget 0 (q + V)) + ((q + V : ℕ) : ℝ≥0∞) *
        startExcessO (H0.wbarOf (q + V)) (baselineW (q + V)) (q + V) +
      lam (H0.LmaxOf (q + V)) 0 (q + V)) + ((q + V : ℕ) + signatureLimit) * expectedFail)
    fun steps => ?_) ?_
  · have h := large_seedFree_boundWWith honestSignCostSource largeRouteSigner_honestSignCostSource
      hb (Memo.memoAdv adversary) (Memo.memoAdv_noRepeat adversary) (keygenCost + q + V) steps
      (by omega) (fun _ _ _ _ _ hprep => targetingAll hb _ _ _ _ _ hprep)
      (fun _ _ _ _ _ hprep => prepared_clean _ _ _ _ _ hprep) (H0.wbarOf (q + V))
      (H0.LmaxOf (q + V)) (by rw [e]; exact H0.fair_of (q + V) hfairq) (by rw [e]; exact htotal)
    rw [e] at h
    exact h
  · -- seed elimination at the adversary's count pays `2 (K + q + V) / 2^256`, below the slack
    refine le_trans (add_le_add le_rfl (mul_le_mul' (by norm_num : (2 : ℝ≥0∞) ≤ 3) le_rfl)) ?_
    rw [hQ]
    exact large_close (q + V) _ _ (H0.lam_start_le (q + V)) hH0

end SphincsSecurity.Security.ForsPotential
