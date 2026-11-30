module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.CoverPotential.Game
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.GraphView.HonestForm
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LazyRun.StoppedSim
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Reduction.AdversarySeed
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.RefinedForgery.Win

/-!
# Proofs: the win implication against the honest signer

A finished stopped run of the honest rich program is one of the counted rich program.

The counted run, at some budget, has the same outcome, reveals and final cache.

The interpreted honest coupling projects the trace away, but the seed marks are counted on it.

The signer reads no seed-naming input, so the win implication and short queries transfer.
-/

@[expose] public section

open OracleComp OracleSpec

namespace SphincsSecurity.Security.HiddenBridge

variable [Params]

open Concrete HiddenGraph HiddenCost GraphView Internalize

attribute [local instance] Classical.propDecidable

/-! ### The coupling of the honest and the counted programs -/

/-- The stopped-world form of a capped program: erased and traced, with its reveals. -/
noncomputable def stoppedForm {H : Type} [HonestReads H HashInput] {α : Type}
    (computation : OracleComp (CostSpec H) α) (budget : ℕ) :
    OracleComp (HiddenRows.SourceSpec HashInput HashOutput Coordinate)
      ((Option α × List Coordinate) × List (Entry HashInput)) :=
  erase (trace (withReveals (cap computation budget)))

/-- The stopped-world form of a return finishes at once, with no reveals and no entries. -/
theorem stoppedForm_pure {H : Type} [HonestReads H HashInput] {α : Type} (value : α)
    (budget : ℕ) :
    stoppedForm (pure value : OracleComp (CostSpec H) α) budget = pure ((some value, []), []) := by
  simp [stoppedForm, cap, withReveals_pure, trace_pure, erase]

/-- The stopped-world form of a query that fits the budget asks it, then runs the rest.

The rest runs on the budget left, with the reveals and entries of the query in front. -/
theorem stoppedForm_query_bind {H : Type} [HonestReads H HashInput] {α : Type}
    (input : (CostSpec H).Domain) (next : (CostSpec H).Range input → OracleComp (CostSpec H) α)
    (budget : ℕ) :
    stoppedForm (liftM ((CostSpec H).query input) >>= next) budget =
      if sourceCost input ≤ budget then
        eraseQuery input >>= fun value =>
          (fun result => ((result.1.1, revealed input ++ result.1.2), recorded input ++ result.2))
            <$> stoppedForm (next value) (budget - sourceCost input)
      else pure ((none, []), []) := by
  unfold stoppedForm
  rw [cap_query_bind_gen]
  split_ifs
  · exact erase_trace_withReveals_query_bind input _
  · simp [withReveals_pure, trace_pure, erase]

/-- The capped run returned a value before its budget ran out. -/
def RunFinished {α : Type} (result : (Option α × List Coordinate) × List (Entry HashInput)) :
    Prop :=
  result.1.1.isSome

/-- Same result and reveals, and at most `budget` seed marks on the right. -/
def RelatedUpTo {α : Type} (budget : ℕ)
    (left right : (Option α × List Coordinate) × List (Entry HashInput)) : Prop :=
  left.1 = right.1 ∧ seedMarks right.2 ≤ budget

/-- The honest program on the left against the counted program on the right.

Both make the same source queries and ticks.

An honest read of an input of no seed-naming length meets a counted read of it.

The right program may tick more. -/
inductive HonestCorr {α : Type} : OracleComp HonestCostSpec α → OracleComp CostSpec α → Prop
  /-- Both return the same value. -/
  | pure (a : α) : HonestCorr (pure a) (pure a)
  /-- Both make the same source query. -/
  | source (input : (HiddenRows.SourceSpec HashInput HashOutput Coordinate).Domain)
      (left : (HiddenRows.SourceSpec HashInput HashOutput Coordinate).Range input →
        OracleComp HonestCostSpec α)
      (right : (HiddenRows.SourceSpec HashInput HashOutput Coordinate).Range input →
        OracleComp CostSpec α)
      (h : ∀ value, HonestCorr (left value) (right value)) :
      HonestCorr (liftM (HonestCostSpec.query (.inl input)) >>= left)
        (liftM (CostSpec.query (.inl input)) >>= right)
  /-- Both tick the same amount. -/
  | tick (amount : ℕ) (left : Unit → OracleComp HonestCostSpec α)
      (right : Unit → OracleComp CostSpec α) (h : HonestCorr (left ()) (right ())) :
      HonestCorr (liftM (HonestCostSpec.query (.inr (.inl amount))) >>= left)
        (liftM (CostSpec.query (.inr (.inl amount))) >>= right)
  /-- An honest read of an input of no seed-naming length meets a counted read of the same input.
  -/
  | honest (input : HashInput) (hinput : ¬SeedInputLength input)
      (left : HashOutput → OracleComp HonestCostSpec α) (right : HashOutput → OracleComp CostSpec α)
      (h : ∀ value, HonestCorr (left value) (right value)) :
      HonestCorr (liftM (HonestCostSpec.query (.inr (.inr ⟨input⟩))) >>= left)
        (liftM (CostSpec.query (.inl (.inr (.inl input)))) >>= right)
  /-- The right program ticks alone. -/
  | extra (amount : ℕ) (left : OracleComp HonestCostSpec α) (right : Unit → OracleComp CostSpec α)
      (h : HonestCorr left (right ())) :
      HonestCorr left (liftM (CostSpec.query (.inr (.inl amount))) >>= right)

/-- At a budget the counted program never exhausts, it follows the honest one at any budget.

Its finished results keep the outcome and reveals, with at most the honest budget of seed marks. -/
theorem HonestCorr.sim {α : Type} {left : OracleComp HonestCostSpec α}
    {right : OracleComp CostSpec α} (h : HonestCorr left right) :
    ∀ budget budget', CostAtMost right budget' →
      SupportSim RunFinished (RelatedUpTo budget) (stoppedForm left budget)
        (stoppedForm right budget') := by
  induction h with
  | pure a =>
      intro budget budget' _
      rw [stoppedForm_pure, stoppedForm_pure]
      exact SupportSim.pure _ _ fun _ => ⟨rfl, Nat.zero_le _⟩
  | source input left right _ ih =>
      intro budget budget' hc
      rw [costAtMost_query_bind] at hc
      rw [stoppedForm_query_bind, stoppedForm_query_bind]
      rw [ite_eq_left hc.1]
      split_ifs with hb
      · refine SupportSim.query input _ _ fun value => SupportSim.map _ _ (fun _ hg => hg)
          (fun rH rC _ hr => ⟨?_, ?_⟩) (ih value _ _ (hc.2 value))
        · rw [revealed_source (H := HonestInput HashInput) (H' := Empty), hr.1]
        · rw [seedMarks_append]
          have h1 := seedMarks_recorded_le (R := HashOutput) (ι := Coordinate) (H := Empty)
            (Sum.inl input)
          have h2 := hr.2
          have h3 := sourceCost_source (H := HonestInput HashInput) (H' := Empty) input
          omega
      · exact SupportSim.escape _ _ fun a ha hg => by
          rw [support_pure, Set.mem_singleton_iff] at ha
          subst ha
          exact absurd hg (by simp [RunFinished])
  | tick amount left right _ ih =>
      intro budget budget' hc
      rw [costAtMost_query_bind] at hc
      rw [stoppedForm_query_bind, stoppedForm_query_bind]
      rw [ite_eq_left hc.1]
      split_ifs with hb
      · change SupportSim _ _ (Pure.pure () >>= _) (Pure.pure () >>= _)
        rw [pure_bind, pure_bind]
        refine SupportSim.map _ _ (fun _ hg => hg) (fun rH rC _ hr => ⟨?_, ?_⟩) (ih _ _ (hc.2 ()))
        · simp only [revealed, List.nil_append]
          exact hr.1
        · simp only [recorded, seedMarks_append]
          have h2 := hr.2
          have h3 : seedMarks [Sum.inr amount] = 0 := by simp [seedMarks, rawInputs]
          change amount ≤ budget at hb
          change seedMarks rC.2 ≤ budget - amount at h2
          omega
      · exact SupportSim.escape _ _ fun a ha hg => by
          rw [support_pure, Set.mem_singleton_iff] at ha
          subst ha
          exact absurd hg (by simp [RunFinished])
  | honest input hinput left right _ ih =>
      intro budget budget' hc
      rw [costAtMost_query_bind] at hc
      rw [stoppedForm_query_bind, stoppedForm_query_bind]
      rw [ite_eq_left hc.1]
      split_ifs with hb
      swap
      · exact absurd (Nat.zero_le budget) hb
      refine SupportSim.query (Sum.inr (Sum.inl input)) _ _ fun value =>
        SupportSim.map _ _ (fun _ hg => hg) (fun rH rC _ hr => ⟨?_, ?_⟩)
          (ih value _ _ (hc.2 value))
      · exact hr.1
      · have h2 := hr.2
        have h3 : seedMarks [Sum.inl input] = 0 := by simp [seedMarks, rawInputs, hinput]
        change seedMarks ([Sum.inl input] ++ rC.2) ≤ budget
        change seedMarks rC.2 ≤ budget - 0 at h2
        rw [seedMarks_append]
        omega
  | extra amount left right _ ih =>
      intro budget budget' hc
      rw [costAtMost_query_bind] at hc
      rw [stoppedForm_query_bind (H := Empty), ite_eq_left hc.1]
      change SupportSim _ _ _ (Pure.pure () >>= _)
      rw [pure_bind, ← id_map (stoppedForm left budget)]
      refine SupportSim.map id _ (fun _ hg => hg) (fun rH rC _ hr => ⟨?_, ?_⟩)
        (ih budget _ (hc.2 ()))
      · simp only [revealed, List.nil_append]
        exact hr.1
      · have h3 : seedMarks [Sum.inr amount] = 0 := by simp [seedMarks, rawInputs]
        simp only [recorded, seedMarks_append, h3, Nat.zero_add]
        exact hr.2

/-- The honest program's stopped form queries only short inputs where the counted one's does. -/
theorem HonestCorr.onlyShort {α : Type} {left : OracleComp HonestCostSpec α}
    {right : OracleComp CostSpec α} (h : HonestCorr left right) :
    ∀ budget budget', CostAtMost right budget' → OnlyShort (stoppedForm right budget') →
      OnlyShort (stoppedForm left budget) := by
  induction h with
  | pure a =>
      intro budget _ _ _
      rw [stoppedForm_pure]
      trivial
  | source input left right _ ih =>
      intro budget budget' hc hs
      rw [costAtMost_query_bind] at hc
      rw [stoppedForm_query_bind, ite_eq_left hc.1] at hs
      rw [stoppedForm_query_bind]
      split_ifs
      · change OnlyShort (liftM (_ : OracleQuery _ _) >>= _) at hs ⊢
        rw [onlyShort_query_bind_iff] at hs ⊢
        exact ⟨hs.1, fun value => (isQueryBoundP_map_iff _ _ _).2
          (ih value _ _ (hc.2 value) ((isQueryBoundP_map_iff _ _ _).1 (hs.2 value)))⟩
      · trivial
  | tick amount left right _ ih =>
      intro budget budget' hc hs
      rw [costAtMost_query_bind] at hc
      rw [stoppedForm_query_bind, ite_eq_left hc.1] at hs
      rw [stoppedForm_query_bind]
      split_ifs
      · change OnlyShort (Pure.pure () >>= _) at hs ⊢
        rw [pure_bind] at hs ⊢
        exact (isQueryBoundP_map_iff _ _ _).2
          (ih _ _ (hc.2 ()) ((isQueryBoundP_map_iff _ _ _).1 hs))
      · trivial
  | honest input _ left right _ ih =>
      intro budget budget' hc hs
      rw [costAtMost_query_bind] at hc
      rw [stoppedForm_query_bind, ite_eq_left hc.1] at hs
      rw [stoppedForm_query_bind]
      split_ifs with hb
      swap
      · exact absurd (Nat.zero_le budget) hb
      change OnlyShort (liftM ((HiddenRows.SourceSpec HashInput HashOutput Coordinate).query
        (.inr (.inl input))) >>= _) at hs ⊢
      rw [onlyShort_query_bind_iff] at hs ⊢
      exact ⟨hs.1, fun value => (isQueryBoundP_map_iff _ _ _).2
        (ih value _ _ (hc.2 value) ((isQueryBoundP_map_iff _ _ _).1 (hs.2 value)))⟩
  | extra amount left right _ ih =>
      intro budget budget' hc hs
      rw [costAtMost_query_bind] at hc
      rw [stoppedForm_query_bind, ite_eq_left hc.1] at hs
      change OnlyShort (Pure.pure () >>= _) at hs
      rw [pure_bind] at hs
      exact ih budget _ (hc.2 ()) ((isQueryBoundP_map_iff _ _ _).1 hs)

/-! ### The honest and the counted games are coupled -/

/-- A counted program against its honest form, then coupled continuations.

The honest form reads no input of a seed-naming length. -/
theorem corr_toHonest_bind {α β : Type} (computation : OracleComp CostSpec β)
    (left : β → OracleComp HonestCostSpec α) (right : β → OracleComp CostSpec α)
    (h : ∀ r, HonestCorr (left r) (right r))
    (hhonest : (simulateQ toHonest computation).AllQueriesSatisfy
      fun input => ∀ honest, input = .inr (.inr honest) → ¬SeedInputLength honest.input) :
    HonestCorr (simulateQ toHonest computation >>= left) (computation >>= right) := by
  induction computation using OracleComp.inductionOn with
  | pure r =>
      rw [simulateQ_pure, pure_bind, pure_bind]
      exact h r
  | query_bind input next ih =>
      rw [simulateQ_bind, simulateQ_spec_query] at hhonest ⊢
      rw [bind_assoc, bind_assoc]
      rcases input with (draw | bytes | coordinate) | (amount | honest)
      · change OracleComp.AllQueriesSatisfy
          ((liftM (HonestCostSpec.query (.inl (.inl draw))) : OracleComp HonestCostSpec _) >>= _)
          _ at hhonest
        rw [allQueriesSatisfy_query_bind_iff] at hhonest
        exact HonestCorr.source (.inl draw) _ _ fun value => ih value (hhonest.2 value)
      · change OracleComp.AllQueriesSatisfy
          ((liftM (HonestCostSpec.query (.inr (.inr ⟨bytes⟩))) : OracleComp HonestCostSpec _) >>=
            _) _ at hhonest
        rw [allQueriesSatisfy_query_bind_iff] at hhonest
        exact HonestCorr.honest bytes (hhonest.1 _ rfl) _ _ fun value => ih value (hhonest.2 value)
      · change OracleComp.AllQueriesSatisfy
          ((liftM (HonestCostSpec.query (.inl (.inr (.inr coordinate)))) :
            OracleComp HonestCostSpec _) >>= _) _ at hhonest
        rw [allQueriesSatisfy_query_bind_iff] at hhonest
        exact HonestCorr.source (.inr (.inr coordinate)) _ _ fun value => ih value (hhonest.2 value)
      · change OracleComp.AllQueriesSatisfy ((Pure.pure () : OracleComp HonestCostSpec _) >>= _)
          _ at hhonest
        change HonestCorr (Pure.pure () >>= _) _
        rw [pure_bind] at hhonest ⊢
        exact HonestCorr.extra amount _ _ (ih () hhonest)
      · exact Empty.elim honest

/-- A hash computation lifted on both sides, then coupled continuations. -/
theorem corr_liftM_bind {α β : Type} (computation : OracleComp HashSpec β)
    (left : β → OracleComp HonestCostSpec α) (right : β → OracleComp CostSpec α)
    (h : ∀ r, HonestCorr (left r) (right r)) :
    HonestCorr ((liftM computation : OracleComp HonestCostSpec β) >>= left)
      ((liftM computation : OracleComp CostSpec β) >>= right) := by
  induction computation using OracleComp.inductionOn with
  | pure r =>
      rw [liftM_pure, liftM_pure, pure_bind, pure_bind]
      exact h r
  | query_bind input next ih =>
      rw [liftM_bind, liftM_bind, bind_assoc, bind_assoc]
      exact HonestCorr.source (.inr (.inl input)) _ _ fun value => ih value

/-- The rest of the game, against two signers coupled on every message. -/
theorem corr_advProgWith (parameter : PublicParameter) (data : PublicData)
    (signH : Message → OracleComp HonestCostSpec (Option Signature))
    (signC : Message → OracleComp CostSpec (Option Signature))
    (hsign : ∀ message (left : Option Signature → OracleComp HonestCostSpec Outcome)
      (right : Option Signature → OracleComp CostSpec Outcome),
      (∀ r, HonestCorr (left r) (right r)) →
        HonestCorr (signH message >>= left) (signC message >>= right))
    (M : OracleComp (OracleWorld + SigningSpec) Forgery) :
    ∀ L, HonestCorr (ForsPotential.advProgWith parameter data signH M L)
      (ForsPotential.advProgWith parameter data signC M L) := by
  induction M using OracleComp.inductionOn with
  | pure forgery =>
      intro L
      rw [ForsPotential.advProgWith_pure, ForsPotential.advProgWith_pure,
        ForsPotential.finishGame, ForsPotential.finishGame]
      exact corr_liftM_bind _ _ _ fun _ => HonestCorr.pure _
  | query_bind input next ih =>
      intro L
      rcases input with (draw | bytes) | message
      · rw [ForsPotential.advProgWith_draw, ForsPotential.advProgWith_draw]
        exact HonestCorr.source (.inl draw) _ _ fun value => ih value L
      · rw [ForsPotential.advProgWith_hash, ForsPotential.advProgWith_hash]
        exact HonestCorr.source (.inr (.inl bytes)) _ _ fun value => ih value L
      · rw [ForsPotential.advProgWith_sign, ForsPotential.advProgWith_sign]
        exact hsign message _ _ fun r => ih r _

/-- The honest game, with its whole outcome, against the counted game. -/
theorem corr_costGameXWith_honestSignCostSource (parameter : PublicParameter) (data : PublicData)
    (adversary : Adversary) :
    HonestCorr (costGameXWith (honestSignCostSource parameter data) parameter data adversary)
      (costGameX parameter data adversary) := by
  unfold costGameX costGameXWith
  refine HonestCorr.tick _ _ _ ?_
  rw [ForsPotential.costRestXWith_eq, ForsPotential.costRestXWith_eq]
  refine corr_advProgWith parameter data _ _ (fun message left right h => ?_) _ []
  rw [honestSignCostSource_eq_simulateQ_toHonest]
  refine corr_toHonest_bind _ _ _ h ?_
  rw [← honestSignCostSource_eq_simulateQ_toHonest]
  -- The signer's honest reads have 68 or 84 bytes, and the inputs that name a seed 44 or 80.
  refine (AdvCount.allQueriesSatisfy_honestSignCostSource parameter data message).mono
    fun input hinput honest heq hseed => ?_
  rcases hinput honest heq with h | h <;> rcases hseed with h' | h' <;> omega

/-- A finished stopped run of the honest rich program is one of the counted rich program.

The counted run has some budget, the same outcome, reveals and final cache.

Its trace records at most `q` raw inputs of a seed-naming length. -/
theorem stopped_richProgramWith_honestSignCostSource {A : Type}
    (model : HiddenRows.Model HashInput HashOutput A Coordinate) (table : HiddenGraph.Table)
    (adversary : Adversary) (q : ℕ) (parameter : PublicParameter) (data : PublicData)
    (known : HiddenReveal.Knowledge Coordinate) (cache : QueryCache HashSpec)
    (value : Outcome) (reveals : List Coordinate) (entries : List (Entry HashInput))
    (cacheF : QueryCache HashSpec)
    (hstop : some (((some value, reveals), entries), cacheF) ∈ support
      (HiddenOutside.stopped model table
        (erase (trace (richProgramWith honestSignCostSource adversary q parameter data)))
        known cache)) :
    ∃ budget entries', seedMarks entries' ≤ q ∧ some (((some value, reveals), entries'), cacheF) ∈
      support (HiddenOutside.stopped model table
        (erase (trace (richProgram adversary budget parameter data))) known cache) := by
  obtain ⟨budget, hbudget⟩ := exists_costAtMost (costGameX parameter data adversary)
  obtain ⟨⟨⟨o, rv⟩, entries'⟩, ⟨heq, hmarks⟩, hstop'⟩ :=
    ((corr_costGameXWith_honestSignCostSource parameter data adversary).sim q budget
      hbudget).stopped model table known cache _ cacheF hstop (by simp [RunFinished])
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  exact ⟨budget, entries', hmarks, hstop'⟩

/-- A winning run of the honest rich program that does not stop yields the refined bad event.

The budget is below `2^256`.

The knowledge holds the fixed values, and otherwise only chain values above the word.

The table extends the knowledge. -/
theorem win_implies_badA_honestSignCostSource (hb : 0 < keptHeight topLayer)
    (adversary : Adversary) (q : Nat) (hq : q < 2 ^ 256)
    (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (steps : Message → Randomness)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation parameterOutput fixed highs remaining))
    (known : HiddenReveal.Knowledge Coordinate)
    (hknownOf : ∀ c v, knownOf (truncateHash parameterOutput) fixed c = some v → known c = some v)
    (hknown : ∀ c v, known c = some v →
      knownOf (truncateHash parameterOutput) fixed c = some v ∨ AboveWord
          (truncateHash parameterOutput) prepared.1 c)
    (table : HiddenGraph.Table) (htable : tableExtending known table = table)
    (outcome : Outcome) (reveals : List Coordinate) (entries : List (HiddenCost.Entry HashInput))
    (cacheF : QueryCache HashSpec)
    (hstop : some (((some outcome, reveals), entries), cacheF) ∈ support
      (HiddenOutside.stopped (sampleModel parameterOutput highs) table
        (HiddenCost.erase (HiddenCost.trace (richProgramWith honestSignCostSource
          (internalize adversary) q (truncateHash parameterOutput)
          (sampleData parameterOutput fixed highs remaining steps))))
        known prepared.2))
    (hwin : outcomeWins outcome = true) :
    badA parameterOutput fixed highs remaining prepared.1 table
        (((some outcome, reveals), entries), cacheF) := by
  obtain ⟨budget, entries', hmarks, hstop'⟩ :=
    stopped_richProgramWith_honestSignCostSource _ table _ q _ _ _ _ outcome reveals entries
      cacheF hstop
  -- The bad event does not look at the entries, so the counted entries stand for the honest ones.
  exact (badA_congr_entries parameterOutput fixed highs remaining prepared.1 table _ _ _ entries'
    cacheF).2 (win_implies_badA_of_seedMarks hb adversary budget parameterOutput fixed highs
      remaining steps prepared hprepared known hknownOf hknown table htable outcome reveals entries'
      cacheF hstop' hwin (lt_of_le_of_lt hmarks hq))

/-- The honest rich program's stopped form queries only short inputs. -/
theorem onlyShort_richProgramWith_honestSignCostSource (adversary : Adversary) (q : ℕ)
    (parameter : PublicParameter) (data : PublicData) :
    OnlyShort (erase (trace (richProgramWith honestSignCostSource (internalize adversary) q
      parameter data))) := by
  obtain ⟨budget, hbudget⟩ := exists_costAtMost (costGameX parameter data (internalize adversary))
  exact (corr_costGameXWith_honestSignCostSource parameter data (internalize adversary)).onlyShort
    q budget hbudget (OnlyC.erase (OnlyC.trace (OnlyC.withReveals
      (OnlyC.cap (OnlyC.costGameX parameter data adversary) budget))))

end SphincsSecurity.Security.HiddenBridge
