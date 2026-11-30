module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.SmallBudget.Closing
public import
    EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.SmallBudget.Contact.HonestSign
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.CoverPotential.HonestSign
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.PreparedRun.PreparedSearch
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.RefinedForgery.HonestWin
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Reduction.AdversarySeed

/-!
# The small budgets at the adversary's count

The honest signer satisfies the laws of the small-budget route.

So the closed-form seed-free bound holds for the game with honest reads.

Seed elimination at the adversary's count turns it into a bound on the advantage.

The budget then counts only key generation, the adversary and the verifier.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView ForsSigner HiddenReveal
open HiddenBridge PotentialA Completeness SeedModel Graph Assembly Reduce Internalize AdvCount

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable
  highsSampleable remainingSampleable

/-- The honest signer satisfies the laws of the small-budget route. -/
theorem smallRouteSigner_honestSignCostSource : SmallRouteSigner honestSignCostSource where
  short := onlyShort_richProgramWith_honestSignCostSource
  win := win_implies_badA_honestSignCostSource
  reads parameterOutput fixed highs remaining steps prepared hprepared :=
    honestOkFrom_honestSignCostSource _ _ _ _ _
      (signerReadsGood_preparation ForsSigner.IsMsgInput (fun _ h => h) parameterOutput fixed
        highs remaining steps prepared hprepared)
  oneCoin tg initial model parameter data w b0 Fail Qtot Lmax hparse hkind hfail hw L m hm next h :=
    goodO_honestSign tg initial model parameter data w b0 Fail Qtot m Lmax hparse hkind hfail hw L
      hm next h
  contact K data wbar κ Fail Qtot Lmax model hMp hMi hMo hparse hmsg hfail hw :=
    psiF_honestSign K data wbar κ Fail Qtot model hMp hMi hMo hparse hmsg hfail hw Lmax
  inv _ _ _ _ hMp hMi hparse := signInvF_honestSign hMp hMi hparse

/-- On a small budget, the advantage has a closed-form bound at the adversary's count.

With `K` the key generation cost, it is the small-budget bound at `K + q + V`.

The failing share in it is at most `2^-201`.

Seed elimination adds `2 (K + q + V) / 2^256`. -/
theorem adv_smallF (hb : 0 < keptHeight topLayer) (adversary : Adversary) (q V : ℕ)
    -- The adversary makes at most `q` hash calls.
    (hq : ∀ pk, (adversary.main pk).IsQueryBoundP IsAdversaryHash q)
    -- The verifier makes at most `V` hash calls.
    (hV : ∀ pk message signature,
      (Concrete.verify pk message signature : OracleComp HashSpec Bool).IsQueryBoundP
        (fun _ => True) V)
    (hqV : keygenCost + q + V < 2 ^ 256)
    (ρ : ℝ) (hN : Numeric ρ (((q + V : ℕ) : ℝ) / 2 ^ 128))
    (κ : ℚ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hκ : 2 - ρ + ((q + V : ℕ) : ℝ) / 2 ^ 128 +
      (signatureLimit : ℝ) * (((2 : ℝ) ^ subtreeHeight * 2 ^ forsHeight)⁻¹) ≤ (κ : ℝ))
    (H b k a N : ℕ) (hHH : totalHeight = H) (hbb : subtreeHeight = b) (hkk : forsTrees = k)
    (haa : forsHeight = a) (hNN : signatureLimit = N)
    (t : H0.PoisT) (o : H0.Opt) (on : H0.OptN) (hpt : H0.checkPT t = true) (qtop : ℕ)
    (hrt : H0.checkRate H b N qtop t = true) (hqtop : q + V ≤ qtop)
    (ho : H0.checkOpt H b k a t o = true) (hon : H0.checkOptN H k a t on = true)
    (hcthr : (o.cthr : ℝ) ≤ ρ / 2 ^ 128) :
    forgeAdvantage adversary ≤
      smallMainFF ρ (keygenCost + q + V) o.B (κ * ((2 ^ b * on.En : ℚ) / 2)) +
          smallFailF (keygenCost + q + V) * (2 : ℝ≥0∞)⁻¹ ^ 201 +
        2 * lam (H0.LmaxOf (q + V)) 0 (q + V) +
          2 * (((keygenCost + q + V : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  -- the small-budget bound sees the budget less the key generation cost
  have e : keygenCost + q + V - keygenCost = q + V := by omega
  rw [← e] at hN hκ hqtop ⊢
  exact le_trans (AdvCount.forgeAdvantage_le_seedFree adversary q V hq hV _ fun steps =>
    small_seedFree_boundFWith honestSignCostSource smallRouteSigner_honestSignCostSource hb
      (Memo.memoAdv adversary) (Memo.memoAdv_noRepeat adversary) _ steps hqV ρ hN κ hκ0 hκ1 hκ
      H b k a N hHH hbb hkk haa hNN t o on hpt qtop hrt hqtop ho hon hcthr)
    (add_le_add (add_mul_expectedFail_le _ _ _) le_rfl)

end SphincsSecurity.Security.ForsPotential
