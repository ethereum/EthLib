module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LargeBudget.HeavyPotential
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LargeBudget.Route

/-!
# Proofs: the large-budget route with one heavy message

This route uses the weighted baseline and the potential with one heavy message.

The coin pays only the rate of a message with at most half of the budget in cached digests.

So the coin must be fair only up to `(q - K) / 2` cached digests.

Here `K` is the key-generation cost.

The potential starts at the excess forecast with one spare slot.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner
    HiddenReveal SphincsSecurity.Base.Domination

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable


/-! ### The start of the run -/

section StartH

/-- The one-coin excess forecast of a new pair at the start of the run.

It includes the spare slot of the potential with one heavy message. -/
noncomputable def startExcessH (wbar b0 : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  creations Finset.univ landing (fun I => virtualOnce Finset.univ wbar (excess b0)
                                            (signatureLimit + 1) I 0) k []

theorem hValueH_start (parameter : PublicParameter) (data : PublicData) (Qtot : ℕ) (wbar b0 : ℝ≥0∞)
    (s : State)
    (k : ℕ) : hValueH parameter data Qtot wbar b0 s [] [] 0 signatureLimit k =
        startExcessH wbar b0 k := rfl

/-- At the start no digest block is cached: the whole budget is left. -/
theorem start_total (parameter : PublicParameter) (data : PublicData)
    (initial : HiddenOutside.Cache HashInput HashOutput)
    (hclean : ∀ p call, initial (pblk parameter data p call) = none)
    (known : Knowledge Coordinate) (budget : ℕ) :
    TotalInv parameter data budget (DebtState.start initial known) budget := by
  have h0 : totalCount parameter data (DebtState.start initial known) = 0 := by
    unfold totalCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ h
    exact h (hclean p firstCall)
  unfold TotalInv
  rw [h0, zero_add]

/-- A bound on the potential at the start of the run.

It adds the excess forecasts of the future pairs and the failing indices.

It also adds the cap term of the landed pairs. -/
theorem potH_start_le (parameter : PublicParameter) (data : PublicData) (Qtot : ℕ) (wbar b0 : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight))) (tg : Targeting HashInput HashOutput Coordinate)
    (initial : HiddenOutside.Cache HashInput HashOutput) (Lmax : ℕ) (s : State) (k : ℕ) :
    potH parameter data Qtot wbar b0 Fail tg initial Lmax s [] [] [] 0 k ≤
      (k * (startExcessH wbar b0 k + failMass Fail) + signatureLimit * failMass Fail) +
          lam Lmax 0 k := by
  unfold potH
  refine add_le_add ?_ (le_of_eq rfl)
  split_ifs
  · exact bot_le
  · unfold coreH
    simp only [List.map_nil, List.sum_nil, zero_add, List.length_nil, Nat.sub_zero]
    rw [hValueH_start]

end StartH

/-! ### The rest of the game, weighted, one heavy message -/

section RestH

variable (parameter : PublicParameter) (data : PublicData) (wbar : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
  {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)
      (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- The rest of the game, with the weighted baseline and one heavy message.

The adversary never repeats a message, and the budget satisfies `2 total + 2 ≤ 2^128`.

The coin must be fair up to `total / 2` cached digests.

A decided hit or a FORS cover then has a chance bounded by a sum of two terms.

One term is the weighted saturation budget.

The other is the start bound of the potential with one heavy message at the baseline. -/
theorem rest_boundH (hcompat : Compatible tg model)
    (htrunc : UniformTruncation (R := HashOutput) tg)
    (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    (hclean : ∀ p call, initial (pblk parameter data p call) = none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared initial s1 →
      ∀ out ∈ support (interp tg initial model (finishRest parameter data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (total : ℕ) (htotal : 2 * (total : ℝ) + 2 ≤ spaceReal) (Lmax : ℕ)
    (hfair : FairS wbar (total / 2) Lmax)
    (M : OracleComp (OracleWorld + SigningSpec) Forgery) (hnr : NoRepeat M [])
        (known : Knowledge Coordinate) :
    Pr{let r ← (interp tg initial model (advProg parameter data M []) total
        (DebtState.start initial known) >>= fun result =>
          (fun table => (table, result)) <$>
              completion result.2.known)}[Hit tg initial r.1 r.2.2 ∨ CoverOf parameter data r.2] ≤
      (1 - budget 0 total) + (total * (hValueH parameter data total wbar (baselineW total)
        (DebtState.start initial known) [] [] 0 signatureLimit total + failMass Fail) +
            signatureLimit * failMass Fail) +
        lam Lmax 0 total := by
  set start := DebtState.start initial known (D := HashInput) (R := HashOutput)
      (ι := Coordinate) with hstart
  set b0 := baselineW total with hb0def
  -- the weighted FORS potential with one heavy message
  have hgood := goodHW_advProg parameter data total wbar b0 Fail Lmax tg initial model hparse hkind
      hdigest hfail hfair
    le_rfl M [] hnr total start [] [] 0 [] (start_prepared initial known)
    (start_pinv parameter data initial hclean known)
        (start_minv parameter data initial hclean known)
    (fun _ _ _ _ h => by cases h) (start_total parameter data initial hclean known total)
  rw [weight_start tg initial known, one_mul] at hgood
  -- the counted signer makes no honest read
  refine le_trans (rest_le_of_potential parameter data tg initial model hcompat htrunc total htotal
    _ (fun _ => False) (fun _ h => h.elim) (honestOkFrom_of_isEmpty _ _ _) known _ hgood)
    ?_
  rw [add_assoc]
  refine add_le_add le_rfl (le_trans
    (potH_start_le parameter data total wbar b0 Fail tg initial Lmax start total) (le_of_eq ?_))
  rw [hValueH_start]

end RestH

section ChainH

open HiddenBridge Completeness SeedModel Graph Assembly Reduce Internalize

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable
    highsSampleable
  remainingSampleable

/-- For one prepared sample, a stop or a win has a chance bounded by the large-route terms.

The terms use the weighted baseline and the potential with one heavy message. -/
theorem sample_boundH (hb : 0 < keptHeight topLayer) (adversary : Adversary)
    (hnr : adversary.NoRepeat) (q : ℕ)
    (hq : q < 2 ^ 256)
    (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (steps : Message → Randomness)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation parameterOutput fixed highs remaining))
    (tg : Targeting HashInput HashOutput Coordinate)
    (hhit : ∀ table, tableExtending (knownOf (truncateHash parameterOutput) fixed) table = table →
      ∀ s : State, Prepared prepared.2 s → Agrees s.known table →
        (CorrectGuess table s ∨
          CacheMatch.Bad (digestFreeTargets parameterOutput fixed highs remaining table prepared.1)
            s.cache) →
        Hit tg prepared.2 table s)
    (hcompat : Compatible tg (sampleModel parameterOutput highs))
    (htrunc : UniformTruncation (R := HashOutput) tg)
    (hmsg : ∀ x, IsMsgInput x → tg.kind x = .none ∧ tg.digest x)
    (hclean : ∀ x, IsMsgInput x → prepared.2 x = none)
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared prepared.2 s1 →
      ∀ out ∈ support (interp tg prepared.2 (sampleModel parameterOutput highs)
        (finishRest (truncateHash parameterOutput)
            (sampleData parameterOutput fixed highs remaining steps) m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (wbar : ℝ≥0∞) (htotal : 2 * ((q - keygenCost : ℕ) : ℝ) + 2 ≤ spaceReal) (Lmax : ℕ)
    (hfair : FairS wbar ((q - keygenCost) / 2) Lmax) :
    Pr{let x ← (HiddenOutside.stoppedExperiment (sampleModel parameterOutput highs)
        (erase (trace (richProgram (internalize adversary) q (truncateHash parameterOutput)
          (sampleData parameterOutput fixed highs remaining steps))))
        (knownOf (truncateHash parameterOutput) fixed)
            prepared.2)}[(HiddenReveal.StopOr RichWin) x] ≤
      (1 - budget 0 (q - keygenCost)) + ((q - keygenCost : ℕ) *
          (hValueH (truncateHash parameterOutput)
        (sampleData parameterOutput fixed highs remaining steps) (q - keygenCost) wbar
            (baselineW (q - keygenCost))
        (DebtState.start prepared.2 (knownOf (truncateHash parameterOutput) fixed)) []
            [] 0 signatureLimit
        (q - keygenCost) + failMass Fail) + signatureLimit * failMass Fail) + lam Lmax 0
            (q - keygenCost) := by
  set param := truncateHash parameterOutput with hparam
  set data := sampleData parameterOutput fixed highs remaining steps with hdata
  set model := sampleModel parameterOutput highs with hmodel
  have hparse : ∀ p call, model.parse (pblk param data p call) = none := fun p call =>
    hcompat.digestParse _ (hmsg _ (msgInput_digestInput param data.root p.1 p.2 call)).2
  exact sample_le_of_restWith signCostSource adversary q (win_implies_bad hb adversary q hq)
    parameterOutput fixed highs remaining steps prepared hprepared tg hhit _ fun _ =>
      rest_boundH param data wbar Fail tg prepared.2 model hcompat htrunc hparse
        (fun p call => (hmsg _ (msgInput_digestInput param data.root p.1 p.2 call)).1)
        (fun p call => (hmsg _ (msgInput_digestInput param data.root p.1 p.2 call)).2)
        (fun p call => hclean _ (msgInput_digestInput param data.root p.1 p.2 call)) hfail
        (q - keygenCost) htotal Lmax hfair ((internalize adversary).main ⟨data.root, param⟩)
        (noRepeat_internalize_adversary adversary hnr _) (knownOf param fixed)

/-- The seed-free win at large budgets, with the weighted baseline and one heavy message.

Here `K` is the key-generation cost, and `N` is the signature limit.

The chance of a win is at most the sum of these terms:

- the weighted saturation budget;
- `q - K` times the excess forecast with one spare slot, at the weighted baseline;
- the cap term of the landed pairs;
- `q - K + N` times the failing share of the prepared searches. -/
theorem large_seedFree_boundH (hb : 0 < keptHeight topLayer) (adversary : Adversary)
    (hnr : adversary.NoRepeat) (q : ℕ)
    (steps : Message → Randomness) (hq : q < 2 ^ 256)
    (htarget : ∀ parameterOutput fixed highs remaining prepared,
      prepared ∈ support (preparation parameterOutput fixed highs remaining) →
      ∃ tg : Targeting HashInput HashOutput Coordinate,
        Compatible tg (sampleModel parameterOutput highs) ∧ UniformTruncation (R := HashOutput) tg ∧
        (∀ x, IsMsgInput x → tg.kind x = .none ∧ tg.digest x) ∧
        ∀ table, tableExtending (knownOf (truncateHash parameterOutput) fixed) table = table →
          ∀ s : State, Prepared prepared.2 s → Agrees s.known table →
            (CorrectGuess table s ∨
              CacheMatch.Bad
                (digestFreeTargets parameterOutput fixed highs remaining table prepared.1)
                s.cache) →
            Hit tg prepared.2 table s)
    (hclean : ∀ parameterOutput fixed highs remaining prepared,
      prepared ∈ support (preparation parameterOutput fixed highs remaining) → ∀ x, IsMsgInput x →
          prepared.2 x = none)
    (wbar : ℝ≥0∞) (Lmax : ℕ) (hfair : FairS wbar ((q - keygenCost) / 2) Lmax)
    (htotal : 2 * ((q - keygenCost : ℕ) : ℝ) + 2 ≤ spaceReal) :
    Pr{let x ← seedFreeExperiment (internalize adversary) q steps}[Win x] ≤
      ((1 - budget 0 (q - keygenCost)) + (q - keygenCost : ℕ) * startExcessH wbar
          (baselineW (q - keygenCost))
        (q - keygenCost) + lam Lmax 0 (q - keygenCost)) +
      ((q - keygenCost : ℕ) + signatureLimit) * expectedFail := by
  refine HiddenBridge.seedFree_le_of_sampleWith signCostSource adversary q steps
    (onlyShort_richProgram adversary q) _ _
    fun parameterOutput fixed highs remaining prepared hprepared => ?_
  obtain ⟨tg, hcompat, htrunc, hmsg, hhit⟩ :=
      htarget parameterOutput fixed highs remaining prepared hprepared
  refine le_trans (sample_boundH hb adversary hnr q hq parameterOutput fixed highs remaining steps
      prepared hprepared tg hhit hcompat htrunc hmsg (hclean _ _ _ _ _ hprepared)
      (failSet prepared.1)
    (fun m ρ digest budget s1 hprep out hout hnone => finishRest_fail parameterOutput fixed highs
      remaining steps prepared hprepared tg m ρ digest budget s1 hprep out hout hnone) wbar htotal
    Lmax hfair) (le_of_eq ?_)
  rw [hValueH_start]
  push_cast
  ring

/-- The deterministic signer at large budgets, with the weighted baseline and one heavy message.

The adversary makes at most `q < 2^127` hash queries, and `q` covers the key generation.

The coin is fair up to `(q - K) / 2` cached digests and `Lmax` landed pairs.

The cap term is at most `2^-201`, and `K` is the key-generation cost.

If the large-budget inequality holds at `q - K`, the advantage is at most `q / 2^127`. -/
theorem det_largeH (hb : 0 < keptHeight topLayer) (adversary : Adversary) (q : ℕ)
    (hbound : HasHashQueryBound adversary q) (hq : q < 2 ^ 127) (hK : keygenCost ≤ q)
    (wbar : ℝ≥0∞) (Lmax : ℕ) (hfair : FairS wbar ((q - keygenCost) / 2) Lmax)
    (hlam : lam Lmax 0 (q - keygenCost) ≤ (2 : ℝ≥0∞)⁻¹ ^ 201)
    (hH0 : (1 - budget 0 (q - keygenCost)) + ((q - keygenCost : ℕ) : ℝ≥0∞) *
        startExcessH wbar (baselineW (q - keygenCost)) (q - keygenCost) +
        ((q - keygenCost + keygenCost + signatureLimit : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 200 ≤
      ((q - keygenCost + keygenCost : ℕ) : ℝ≥0∞) / 2 ^ 127) :
    forgeAdvantage adversary ≤ q / 2 ^ 127 := by
  set q' := q - keygenCost with hq'
  have hsum : q' + keygenCost = q := by omega
  have htotal := two_mul_add_two_le_spaceReal (n := q') (by omega)
  have hmain := fun steps => large_seedFree_boundH hb (Memo.memoAdv adversary)
                               (Memo.memoAdv_noRepeat adversary) q
    steps (by omega) (fun _ _ _ _ _ hprep => targetingAll hb _ _ _ _ _ hprep)
    (fun _ _ _ _ _ hprep => prepared_clean _ _ _ _ _ hprep) wbar Lmax hfair htotal
  refine le_trans (Det.forgeAdvantage_le_seedFree adversary q hbound _ hmain) ?_
  have e : (q : ℝ≥0∞) = ((q' + keygenCost : ℕ) : ℝ≥0∞) := by rw [hsum]
  rw [e]
  exact large_close q' _ _ hlam hH0

end ChainH

end SphincsSecurity.Security.ForsPotential
