module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LargeBudget.Signer
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.PreparedRun.HonestProgram
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.PreparedRun.StartValue
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Reduction.SeedElimination
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.CoverPotential.FairCoin
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Forgery.Targeting

/-!
# Proofs: the large-budget route with the weighted baseline

The saturation pays each digest query the baseline times the current survival weight.

The one-coin FORS potential carries the same weight.

So the baseline is the plain budget decrement `(2 (N - q) + 1) / N^2`, with `N = 2^128`.

A hit or a FORS cover then has a chance of at most `E[(1 - w_end) + w_end 1[cover]]`.

Both the saturation and the potential pay that bound, against any signer with the route's laws.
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


/-! ### The weighted baseline as a rational threshold -/

/-- Rational form of the weighted baseline at budget `qb`: `(2 (2^128 - qb) + 1) / 2^256`. -/
def betaWQ (qb : ℕ) : ℚ := (2 * ((2 : ℚ) ^ 128 - qb) + 1) / 2 ^ 256

theorem baselineW_eq_betaWQ (q : ℕ) : HiddenDebt.baselineW q = ENNReal.ofReal (betaWQ q : ℝ) := by
  unfold HiddenDebt.baselineW HiddenDebt.spaceReal betaWQ
  congr 1
  push_cast
  ring

/-- The weighted baseline at budget `q` is at least the rational threshold at any `qb ≥ q`. -/
theorem baselineW_ge (q qb : ℕ) (hq : q ≤ qb) :
    ENNReal.ofReal (betaWQ qb : ℝ) ≤ HiddenDebt.baselineW q := by
  rw [baselineW_eq_betaWQ]
  apply ENNReal.ofReal_le_ofReal
  unfold betaWQ
  push_cast
  have h : (q : ℝ) ≤ qb := by exact_mod_cast hq
  have h2 : (0 : ℝ) < 2 ^ 256 := by positivity
  rw [div_le_div_iff_of_pos_right h2]
  linarith

/-! ### The rest of the game, weighted -/

section RestW

variable (parameter : PublicParameter) (data : PublicData) (wbar : ℝ≥0∞)
    (Fail : Finset (Fin (2 ^ subtreeHeight)))
  {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)
      (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- One interpreted outcome bounds the chance of a hit or a FORS cover.

The bound is the missing survival weight plus the weighted final value. -/
theorem hit_or_cover_le (out : Run HashInput Coordinate HiddenBridge.Outcome × State) :
    Pr{let r ← (fun table => (table, out)) <$> completion out.2.known}[Hit tg initial r.1 r.2.2 ∨
        CoverOf parameter data r.2] ≤
      (1 - weight tg initial out.2) + weight tg initial out.2 * finalValue parameter data tg initial
          [] out := by
  rw [prEvent_map]
  by_cases hc : CoverOf parameter data out ∧ ¬Realized tg initial out.2
  · obtain ⟨⟨outcome, hres, hfc⟩, hreal⟩ := hc
    have h1 : finalValue parameter data tg initial [] out = 1 := by
      unfold finalValue
      rw [hres]
      simp only [Option.elim, List.nil_append]
      rw [ite_eq_left ⟨hfc, hreal⟩]
    rw [h1, mul_one, tsub_add_cancel_of_le (weight_le_one tg initial out.2)]
    exact (prEvent_le_one _)
  · refine le_trans ?_ le_self_add
    have hsub : Pr{let x ← completion out.2.known}[((fun r : (Coordinate → Digest) ×
        Run HashInput Coordinate HiddenBridge.Outcome × State =>
          Hit tg initial r.1 r.2.2 ∨ CoverOf parameter data r.2) ∘ (fun table => (table, out))) x] ≤
              Pr{let table ← completion out.2.known}[Hit tg initial table out.2] := by
      refine prEvent_mono_of_support _ _ _ fun table _ hp => ?_
      rcases hp with hh | hcov
      · exact hh
      · exact Or.inl (not_not.1 fun hr => hc ⟨hcov, hr⟩)
    refine le_trans hsub ?_
    have hsplit := OracleComp.prEvent_not_eq_one_sub (completion out.2.known)
      (fun table => Hit tg initial table out.2)
    have hle := weight_le_noHit tg initial out.2
    calc Pr{let table ← completion out.2.known}[Hit tg initial table out.2]
        = 1 - Pr{let table ← completion out.2.known}[¬Hit tg initial table out.2] := by
          rw [hsplit, ENNReal.sub_sub_cancel ENNReal.one_ne_top (prEvent_le_one _)]
      _ ≤ _ := tsub_le_tsub_left hle _

/-- A potential that pays the weighted run of a program bounds a hit or a FORS cover in that run.

The budget satisfies `2 total + 2 ≤ 2^128`.

Each honest read of the program is unparsed, and cached or of an untargeted class.

The mean of the survival weight times the final value is at most `P` plus the weighted payments.

Then a decided hit or a FORS cover has a chance at most the saturation budget plus `P`. -/
theorem rest_le_of_potential (hcompat : Compatible tg model)
    (htrunc : UniformTruncation (R := HashOutput) tg)
    (total : ℕ) (htotal : 2 * (total : ℝ) + 2 ≤ spaceReal) {H : Type} [HonestReads H HashInput]
    (prog : OracleComp (CostSpec H) HiddenBridge.Outcome)
    (Free : HashInput → Prop) (hfree : ∀ bytes, Free bytes → tg.kind bytes = .none)
    (hreads : HonestOkFrom Free initial model prog) (known : Knowledge Coordinate) (P : ℝ≥0∞)
    (hgood : ∑' out, Pr{let x ← (interp tg initial model prog total
        (DebtState.start initial known))}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial [] out) ≤
      P + baselineW total * wflag tg initial model prog total (DebtState.start initial known)) :
    Pr{let r ← (interp tg initial model prog total (DebtState.start initial known) >>=
        fun result => (fun table => (table, result)) <$> completion result.2.known)}[
      Hit tg initial r.1 r.2.2 ∨ CoverOf parameter data r.2] ≤ (1 - budget 0 total) + P := by
  set start := DebtState.start initial known (D := HashInput) (R := HashOutput)
      (ι := Coordinate) with hstart
  set b0 := baselineW total with hb0def
  have htotal1 : (total : ℝ) + 1 < spaceReal := by
    have : (0 : ℝ) ≤ total := Nat.cast_nonneg _
    linarith
  have htotal2 : (total : ℝ) ≤ spaceReal := by
    have : (0 : ℝ) ≤ total := Nat.cast_nonneg _
    linarith
  -- the weighted saturation
  --
  -- An honest read is unparsed, and cached or of an untargeted class, so it pays nothing.
  have hsat : budget 0 total + b0 * wflag tg initial model prog total start ≤
      ∑' out, Pr{let x ← interp tg initial model prog total start}[x = out] *
        weight tg initial out.2 :=
    saturationW_start tg initial model hcompat htrunc total htotal1 b0
      (baselineW_payment total htotal2) Free hfree prog hreads known
  set W := wflag tg initial model prog total start with hW
  set E := ∑' out, Pr{let x ← interp tg initial model prog total start}[x = out] *
    weight tg initial out.2 with hEdef
  have hE : E ≤ 1 :=
    le_trans (tsum_le_tsum fun out => mul_le_of_le_one_right' (weight_le_one tg initial out.2))
      (OracleComp.tsum_prEvent_le_one _)
  have hcompl : ∑' out, Pr{let x ← interp tg initial model prog total start}[x = out] *
      (1 - weight tg initial out.2) = 1 - E := by
    have hsum : ∑' out, Pr{let x ← interp tg initial model prog total start}[x = out] *
        (1 - weight tg initial out.2) + E = 1 := by
      rw [hEdef, ← tsum_add]
      calc _ = ∑' out, Pr{let x ← interp tg initial model prog total start}[x = out] :=
            tsum_congr fun out => by
              rw [← mul_add, tsub_add_cancel_of_le (weight_le_one tg initial out.2), mul_one]
        _ = 1 := OracleComp.tsum_prEvent_eq_one _
    exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top hE) hsum
  have hle : budget 0 total + b0 * W ≤ 1 := le_trans hsat hE
  have hW1 : b0 * W ≤ 1 - budget 0 total := ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top hle
  rw [OracleComp.prEvent_bind_eq_tsum]
  calc _ ≤ ∑' out, Pr{let x ← interp tg initial model prog total start}[x = out] *
        ((1 - weight tg initial out.2) + weight tg initial out.2 *
            finalValue parameter data tg initial [] out) :=
        tsum_le_tsum fun out => mul_le_mul_right (hit_or_cover_le parameter data tg initial out) _
    _ = (1 - E) + ∑' out, Pr{let x ← interp tg initial model prog total start}[x = out] *
          (weight tg initial out.2 * finalValue parameter data tg initial [] out) := by
        rw [← hcompl, ← tsum_add]
        exact tsum_congr fun out => mul_add _ _ _
    _ ≤ (1 - (budget 0 total + b0 * W)) + (P + b0 * W) :=
        add_le_add (tsub_le_tsub_left hsat _) hgood
    _ = (1 - budget 0 total) + P := by
        rw [tsub_add_eq_tsub_tsub, add_comm P (b0 * W), ← add_assoc, tsub_add_cancel_of_le hW1]

/-- The rest of the game against a signer, with the weighted baseline.

The adversary never repeats a message, and the budget satisfies `2 total + 2 ≤ 2^128`.

A fresh signing call pays the weighted one-coin potential.

Each honest read of the signer is unparsed, and cached or of an untargeted class.

A decided hit or a FORS cover then has a chance bounded by a sum of two terms.

One term is the weighted saturation budget.

The other is the start bound of the one-coin FORS potential at the baseline. -/
theorem rest_boundWWith (hcompat : Compatible tg model)
    (htrunc : UniformTruncation (R := HashOutput) tg)
    (hparse : ∀ p call, model.parse (pblk parameter data p call) = none)
    (hkind : ∀ p call, tg.kind (pblk parameter data p call) = .none)
    (hdigest : ∀ p call, tg.digest (pblk parameter data p call))
    (hclean : ∀ p call, initial (pblk parameter data p call) = none)
    (total : ℕ) (htotal : 2 * (total : ℝ) + 2 ≤ spaceReal) (Lmax : ℕ)
    (hfair : FairS wbar (total + digestAttemptLimit) Lmax)
    {H : Type} [HonestReads H HashInput]
    (sign : Message → OracleComp (CostSpec H) (Option Signature))
    (hsign : SignPaysW parameter data wbar (baselineW total) Fail total Lmax tg initial model sign)
    (Free : HashInput → Prop) (hfree : ∀ bytes, Free bytes → tg.kind bytes = .none)
    (hreads : ∀ m, HonestOkFrom Free initial model (sign m))
    (M : OracleComp (OracleWorld + SigningSpec) Forgery) (hnr : NoRepeat M [])
        (known : Knowledge Coordinate) :
    Pr{let r ← (interp tg initial model (advProgWith parameter data sign M []) total
        (DebtState.start initial known) >>= fun result =>
          (fun table => (table, result)) <$>
              completion result.2.known)}[Hit tg initial r.1 r.2.2 ∨ CoverOf parameter data r.2] ≤
      (1 - budget 0 total) + (total * (hValueO parameter data wbar (baselineW total)
        (DebtState.start initial known) [] [] 0 signatureLimit total + failMass Fail) +
            signatureLimit * failMass Fail) +
        lam Lmax 0 total := by
  set start := DebtState.start initial known (D := HashInput) (R := HashOutput)
      (ι := Coordinate) with hstart
  set b0 := baselineW total with hb0def
  -- the weighted FORS potential
  have hgood := goodW_advProgWith parameter data wbar b0 Fail total Lmax tg initial model sign
      hsign hparse hdigest hkind hfair
    (Nat.le_add_right _ _) M [] hnr total start [] [] 0 [] (start_prepared initial known)
    (start_pinv parameter data initial hclean known)
        (start_minv parameter data initial hclean known)
    (fun _ _ _ _ h => by cases h) (start_count parameter data initial hclean known total).countInvL
  rw [weight_start tg initial known, one_mul] at hgood
  refine le_trans (rest_le_of_potential parameter data tg initial model hcompat htrunc total htotal
    _ Free hfree (honestOkFrom_advProgWith parameter data Free initial model sign hreads M [])
    known _ hgood) ?_
  rw [add_assoc]
  refine add_le_add le_rfl (le_trans
    (potO_start_le parameter data wbar b0 Fail tg initial Lmax start total) (le_of_eq ?_))
  rw [hValueO_start]

end RestW

section ChainW

open HiddenBridge Completeness SeedModel Graph Assembly Reduce Internalize

/-- The targeting facts at every prepared sample of a parameter set. -/
def TargetingAll : Prop :=
  ∀ parameterOutput fixed highs remaining prepared,
    prepared ∈ support (preparation parameterOutput fixed highs remaining) →
    TargetingFor parameterOutput fixed highs remaining prepared

/-- Every prepared sample has a targeting when the kept height of the top layer is positive.

Every key of the model meets this condition, because key generation builds the whole top layer. -/
theorem targetingAll (hb : 0 < keptHeight topLayer) : TargetingAll := by
  intro parameterOutput fixed highs remaining prepared hprepared
  obtain ⟨tg, htrunc, hcompat, hmsg, hhit⟩ :=
    exists_targeting hb parameterOutput fixed highs remaining prepared hprepared
  exact ⟨tg, hcompat, uniformTruncation_of_trunc tg htrunc, hmsg, hhit⟩

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable
    highsSampleable
  remainingSampleable

/-- For one prepared sample, a stop or a win against a signer is at most any bound on the rest.

That bound is on a hit or a FORS cover in the rest of the game, once key generation is paid.

The signer's wins are assumed to yield a hit or a FORS cover. -/
theorem sample_le_of_restWith {H : Type} [HonestReads H HashInput]
    (sign : PublicParameter → PublicData → Message → OracleComp (CostSpec H) (Option Signature))
    (adversary : Adversary) (q : ℕ) (hwin : WinImpliesBad sign adversary q)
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
    (X : ℝ≥0∞)
    (hrest : keygenCost ≤ q →
      Pr{let r ← (interp tg prepared.2 (sampleModel parameterOutput highs)
          (advProgWith (truncateHash parameterOutput)
            (sampleData parameterOutput fixed highs remaining steps)
            (sign (truncateHash parameterOutput)
              (sampleData parameterOutput fixed highs remaining steps))
            ((internalize adversary).main
              ⟨(sampleData parameterOutput fixed highs remaining steps).root,
                truncateHash parameterOutput⟩) [])
          (q - keygenCost)
          (DebtState.start prepared.2 (knownOf (truncateHash parameterOutput) fixed))
          >>= fun result => (fun table => (table, result)) <$> completion result.2.known)}[
        Hit tg prepared.2 r.1 r.2.2 ∨
          CoverOf (truncateHash parameterOutput)
            (sampleData parameterOutput fixed highs remaining steps) r.2] ≤ X) :
    Pr{let x ← (HiddenOutside.stoppedExperiment (sampleModel parameterOutput highs)
        (erase (trace (richProgramWith sign (internalize adversary) q
          (truncateHash parameterOutput)
          (sampleData parameterOutput fixed highs remaining steps))))
        (knownOf (truncateHash parameterOutput) fixed)
            prepared.2)}[(HiddenReveal.StopOr RichWin) x] ≤ X := by
  set param := truncateHash parameterOutput with hparam
  set data := sampleData parameterOutput fixed highs remaining steps with hdata
  set known := knownOf param fixed with hknown
  set model := sampleModel parameterOutput highs with hmodel
  set start : State := DebtState.start prepared.2 known with hstart
  refine le_trans (stopped_le_interpWith sign adversary q hwin parameterOutput fixed highs remaining
      steps prepared hprepared tg) ?_
  -- a correct guess or a bad cache is a decided hit
  refine le_trans (prEvent_mono_of_support _ _
      (fun r => Hit tg prepared.2 r.1 r.2.2 ∨ CoverOf param data r.2)
    fun x hx hp => ?_) ?_
  · rw [mem_support_bind_iff] at hx
    obtain ⟨out, hout, hx⟩ := hx
    rw [support_map] at hx
    obtain ⟨table, htab, rfl⟩ := hx
    have hext := interp_extends tg prepared.2 model _ q start out hout
    have hag : Agrees out.2.known table := by
      unfold completion at htab
      rw [support_map] at htab
      obtain ⟨t, _, rfl⟩ := htab
      exact fun c v hc => completion_known _ c v hc t
    have hag0 : Agrees known table := fun c v hc => hag c v (hext.2.1 c v hc)
    rcases hp with hg | hbad | ⟨outcome, hres, hfc⟩
    · exact Or.inl (hhit table ((agrees_iff_extending known table).1 hag0) out.2
        (fun i o hi => hext.1 i o hi) hag (Or.inl hg))
    · exact Or.inl (hhit table ((agrees_iff_extending known table).1 hag0) out.2
        (fun i o hi => hext.1 i o hi) hag (Or.inr hbad))
    · exact Or.inr ⟨outcome, hres, hfc⟩
  -- the keygen tick
  unfold costGameXWith
  by_cases hK : keygenCost ≤ q
  · rw [interp_tick_bind tg prepared.2 model _ _ q start hK, bind_map_left]
    refine le_trans (le_of_eq ?_) (hrest hK)
    rw [costRestXWith_eq, OracleComp.prEvent_bind_eq_tsum, OracleComp.prEvent_bind_eq_tsum]
    refine tsum_congr fun out => ?_
    rw [prEvent_map, prEvent_map]
    rfl
  · rw [interp_tick_bind_abort tg prepared.2 model _ _ q start hK, pure_bind]
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun x hx hp => ?_) bot_le
    rw [support_map] at hx
    obtain ⟨table, _, rfl⟩ := hx
    rcases hp with hh | ⟨outcome, hres, _⟩
    · exact not_hit_start tg prepared.2 known table hh
    · cases hres

/-- For one prepared sample, a stop or a win against a signer is at most the large-route terms.

The terms use the weighted baseline.

The signer satisfies the laws of the large-budget route. -/
theorem sample_boundWWith {H : Type} [HonestReads H HashInput]
    (sign : PublicParameter → PublicData → Message → OracleComp (CostSpec H) (Option Signature))
    (hsign : LargeRouteSigner sign) (hb : 0 < keptHeight topLayer) (adversary : Adversary)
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
    (hfair : FairS wbar (q - keygenCost + digestAttemptLimit) Lmax) :
    Pr{let x ← (HiddenOutside.stoppedExperiment (sampleModel parameterOutput highs)
        (erase (trace (richProgramWith sign (internalize adversary) q
          (truncateHash parameterOutput)
          (sampleData parameterOutput fixed highs remaining steps))))
        (knownOf (truncateHash parameterOutput) fixed)
            prepared.2)}[(HiddenReveal.StopOr RichWin) x] ≤
      (1 - budget 0 (q - keygenCost)) + ((q - keygenCost : ℕ) *
          (hValueO (truncateHash parameterOutput)
        (sampleData parameterOutput fixed highs remaining steps) wbar (baselineW (q - keygenCost))
        (DebtState.start prepared.2 (knownOf (truncateHash parameterOutput) fixed)) []
            [] 0 signatureLimit
        (q - keygenCost) + failMass Fail) + signatureLimit * failMass Fail) + lam Lmax 0
            (q - keygenCost) := by
  set param := truncateHash parameterOutput with hparam
  set data := sampleData parameterOutput fixed highs remaining steps with hdata
  set model := sampleModel parameterOutput highs with hmodel
  have hparse : ∀ p call, model.parse (pblk param data p call) = none := fun p call =>
    hcompat.digestParse _ (hmsg _ (msgInput_digestInput param data.root p.1 p.2 call)).2
  have hkind : ∀ p call, tg.kind (pblk param data p call) = .none := fun p call =>
    (hmsg _ (msgInput_digestInput param data.root p.1 p.2 call)).1
  exact sample_le_of_restWith sign adversary q (hsign.win hb adversary q hq) parameterOutput fixed
    highs remaining steps prepared hprepared tg hhit _ fun _ =>
      rest_boundWWith param data wbar Fail tg prepared.2 model hcompat htrunc hparse hkind
        (fun p call => (hmsg _ (msgInput_digestInput param data.root p.1 p.2 call)).2)
        (fun p call => hclean _ (msgInput_digestInput param data.root p.1 p.2 call))
        (q - keygenCost) htotal Lmax hfair (sign param data)
        (hsign.oneCoin tg prepared.2 model param data wbar (baselineW (q - keygenCost)) Fail
          (q - keygenCost) Lmax hparse hkind hfail hfair.le_one)
        IsMsgInput (fun x hx => (hmsg x hx).1)
        (hsign.reads parameterOutput fixed highs remaining steps prepared hprepared)
        ((internalize adversary).main ⟨data.root, param⟩)
        (noRepeat_internalize_adversary adversary hnr _) (knownOf param fixed)

/-- The seed-free win against a signer at large budgets, with the weighted baseline.

The signer satisfies the laws of the large-budget route.

Here `K` is the key-generation cost, and `N` is the signature limit.

The chance of a win is at most the sum of these terms:

- the weighted saturation budget;
- `q - K` times the one-coin excess forecast at the weighted baseline;
- the cap term of the landed pairs;
- `q - K + N` times the failing share of the prepared searches. -/
theorem large_seedFree_boundWWith {H : Type} [HonestReads H HashInput]
    (sign : PublicParameter → PublicData → Message → OracleComp (CostSpec H) (Option Signature))
    (hsign : LargeRouteSigner sign) (hb : 0 < keptHeight topLayer) (adversary : Adversary)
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
    (wbar : ℝ≥0∞) (Lmax : ℕ) (hfair : FairS wbar (q - keygenCost + digestAttemptLimit) Lmax)
    (htotal : 2 * ((q - keygenCost : ℕ) : ℝ) + 2 ≤ spaceReal) :
    Pr{let x ← seedFreeExperimentWith sign (internalize adversary) q steps}[Win x] ≤
      ((1 - budget 0 (q - keygenCost)) + (q - keygenCost : ℕ) * startExcessO wbar
          (baselineW (q - keygenCost))
        (q - keygenCost) + lam Lmax 0 (q - keygenCost)) +
      ((q - keygenCost : ℕ) + signatureLimit) * expectedFail := by
  refine HiddenBridge.seedFree_le_of_sampleWith sign adversary q steps (hsign.short adversary q) _ _
    fun parameterOutput fixed highs remaining prepared hprepared => ?_
  obtain ⟨tg, hcompat, htrunc, hmsg, hhit⟩ :=
      htarget parameterOutput fixed highs remaining prepared hprepared
  refine le_trans (sample_boundWWith sign hsign hb adversary hnr q hq parameterOutput fixed highs
      remaining steps prepared hprepared tg hhit
    hcompat htrunc hmsg (hclean _ _ _ _ _ hprepared) (failSet prepared.1)
    (fun m ρ digest budget s1 hprep out hout hnone => finishRest_fail parameterOutput fixed highs
      remaining steps prepared hprepared tg m ρ digest budget s1 hprep out hout hnone) wbar htotal
    Lmax hfair) (le_of_eq ?_)
  rw [hValueO_start]
  push_cast
  ring

/-- The large-budget terms at `q'` are at most `(q' + K) / 2^127`.

Here `K` is the key-generation cost, and `N` is the signature limit.

This holds once the main term plus `(q' + K + N) 2^-200` is at most `(q' + K) / 2^127`.

That slack pays `q' + N` failing shares, `3 (q' + K) / 2^256` and a cap term of at most `2^-201`.
-/
theorem large_close (q' : ℕ) (main cap : ℝ≥0∞) (hcap : cap ≤ (2 : ℝ≥0∞)⁻¹ ^ 201)
    (hmain : main + ((q' + keygenCost + signatureLimit : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 200 ≤
      ((q' + keygenCost : ℕ) : ℝ≥0∞) / 2 ^ 127) :
    (main + cap) + ((q' : ℝ≥0∞) + signatureLimit) * expectedFail +
        3 * (((q' + keygenCost : ℕ) : ℝ≥0∞) / 2 ^ 256) ≤
      ((q' + keygenCost : ℕ) : ℝ≥0∞) / 2 ^ 127 := by
  have hK1 : 1 ≤ keygenCost := one_le_keygenCost
  have hslack : ((q' : ℝ≥0∞) + signatureLimit) * expectedFail +
      3 * (((q' + keygenCost : ℕ) : ℝ≥0∞) / 2 ^ 256) + cap ≤
      ((q' + keygenCost + signatureLimit : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 200 := by
    have h256 : 3 * (((q' + keygenCost : ℕ) : ℝ≥0∞) / 2 ^ 256) ≤
        (((q' + keygenCost : ℕ) : ℝ≥0∞)) * (2 : ℝ≥0∞)⁻¹ ^ 201 := by
      rw [div_two_pow, mul_left_comm]
      refine mul_le_mul' le_rfl ?_
      rw [show (256 : ℕ) = 55 + 201 by norm_num, pow_add, ← mul_assoc]
      calc 3 * (2 : ℝ≥0∞)⁻¹ ^ 55 * (2 : ℝ≥0∞)⁻¹ ^ 201 ≤ 1 * (2 : ℝ≥0∞)⁻¹ ^ 201 := by
            refine mul_le_mul' ?_ le_rfl
            rw [show (55 : ℕ) = 2 + 53 by norm_num, pow_add, ← mul_assoc]
            calc 3 * (2 : ℝ≥0∞)⁻¹ ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 53 ≤ 1 * 1 := by
                  refine mul_le_mul' ?_ (pow_le_one₀ (by norm_num) (by norm_num))
                  rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.div_le_iff (by norm_num)
                      (by norm_num), one_mul]
                  norm_num
              _ = 1 := one_mul 1
        _ = _ := one_mul _
    have hnat : ((q' : ℝ≥0∞) + signatureLimit) + ((q' + keygenCost : ℕ) : ℝ≥0∞) + 1 ≤
        2 * ((q' + keygenCost + signatureLimit : ℕ) : ℝ≥0∞) := by
      have h : (q' + signatureLimit) + (q' + keygenCost) + 1 ≤ 2 *
          (q' + keygenCost + signatureLimit) := by omega
      have h' : (((q' + signatureLimit) + (q' + keygenCost) + 1 : ℕ) : ℝ≥0∞) ≤
          ((2 * (q' + keygenCost + signatureLimit) : ℕ) : ℝ≥0∞) := by exact_mod_cast h
      push_cast at h' ⊢
      exact h'
    calc _ ≤ ((q' : ℝ≥0∞) + signatureLimit) * (2 : ℝ≥0∞)⁻¹ ^ 201 +
          (((q' + keygenCost : ℕ) : ℝ≥0∞)) * (2 : ℝ≥0∞)⁻¹ ^ 201 + 1 * (2 : ℝ≥0∞)⁻¹ ^ 201 :=
          add_le_add (add_le_add (mul_le_mul' le_rfl expectedFail_le) h256)
            (by rw [one_mul]; exact hcap)
      _ = (((q' : ℝ≥0∞) + signatureLimit) + ((q' + keygenCost : ℕ) : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^
          201 := by
          ring
      _ ≤ (2 * ((q' + keygenCost + signatureLimit : ℕ) : ℝ≥0∞)) * (2 : ℝ≥0∞)⁻¹ ^ 201 :=
          mul_le_mul' hnat le_rfl
      _ = _ := by rw [mul_comm (2 : ℝ≥0∞), mul_assoc, two_mul_inv_pow_succ]
  calc _ = main + (((q' : ℝ≥0∞) + signatureLimit) * expectedFail +
          3 * (((q' + keygenCost : ℕ) : ℝ≥0∞) / 2 ^ 256) + cap) := by
        ring
    _ ≤ main + ((q' + keygenCost + signatureLimit : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 200 :=
        add_le_add le_rfl hslack
    _ ≤ _ := hmain

/-- The deterministic signer at large budgets, with the weighted baseline.

The adversary makes at most `q < 2^127` hash queries, and `q` covers the key generation.

It assumes that the scan coin is fair at `q - K`, with `K` the key-generation cost.

If the large-budget inequality holds at `q - K`, the advantage is at most `q / 2^127`. -/
theorem det_largeW (hb : 0 < keptHeight topLayer) (adversary : Adversary) (q : ℕ)
    (hbound : HasHashQueryBound adversary q) (hq : q < 2 ^ 127) (hK : keygenCost ≤ q)
    (hfairq : q - keygenCost + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf (q - keygenCost) +
        (2 * H0.scanM - 1) ≤ 2 ^ 128)
    (hH0 : (1 - budget 0 (q - keygenCost)) + ((q - keygenCost : ℕ) : ℝ≥0∞) *
        startExcessO (H0.wbarOf (q - keygenCost)) (baselineW (q - keygenCost)) (q - keygenCost) +
        ((q - keygenCost + keygenCost + signatureLimit : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 200 ≤
      ((q - keygenCost + keygenCost : ℕ) : ℝ≥0∞) / 2 ^ 127) :
    forgeAdvantage adversary ≤ q / 2 ^ 127 := by
  set q' := q - keygenCost with hq'
  have hsum : q' + keygenCost = q := by omega
  have htotal := two_mul_add_two_le_spaceReal (n := q') (by omega)
  have hmain := fun steps => large_seedFree_boundWWith signCostSource
    largeRouteSigner_signCostSource hb (Memo.memoAdv adversary) (Memo.memoAdv_noRepeat adversary)
    q steps (by omega) (fun _ _ _ _ _ hprep => targetingAll hb _ _ _ _ _ hprep)
    (fun _ _ _ _ _ hprep => prepared_clean _ _ _ _ _ hprep) (H0.wbarOf q') (H0.LmaxOf q')
        (H0.fair_of q' hfairq) htotal
  refine le_trans (Det.forgeAdvantage_le_seedFree adversary q hbound _ hmain) ?_
  have e : (q : ℝ≥0∞) = ((q' + keygenCost : ℕ) : ℝ≥0∞) := by rw [hsum]
  rw [e]
  exact large_close q' _ _ (H0.lam_start_le q') hH0

end ChainW

end SphincsSecurity.Security.ForsPotential
