module

public import
    EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.SmallBudget.Contact.Signing

/-!
# The end of the game and the contact bound

The contact event has two forms.

One is a recorded contact at a revealed secret.

The other is a near cover with a recorded contact.

Against a completed table, its chance at the end is at most the weighted recorded contacts.

Each contact has the chance of its weight, times its coefficient.

A settled contact pays one, and a near cover makes the capped near potential one.

Over the whole game, the start potential pays the event.

Each FORS leaf query adds `2^-128 N rate + payB`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.ForsPotential

variable [Params]

open SphincsSecurity.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner
    HiddenBridge
open HiddenReveal PotentialA

set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable


/-! ### The event -/

/-- The contact event against a completed table.

It is a recorded contact at a revealed secret, or a near cover with a recorded contact. -/
def A4ev (K : Ctx) (root : Digest) (T : Coordinate → Digest) (s : State) (outcome : Outcome)
    (R : List Coordinate) : Prop :=
  (∃ index κ leaf, Coordinate.fors index κ leaf 0 ∈ R ∧ RecordedContactAt s T K index κ leaf) ∨
  ForsNearRecorded s T K root outcome R

/-- The final value of the contact bound.

It is the chance, over the completion, of a valid transcript and the contact event. -/
noncomputable def finalA4 (K : Ctx) (root : Digest) : FinalF := fun o R s =>
  o.elim 0 fun outcome =>
    Pr{let T ← completion s.known}[SigningTranscript.Valid outcome.2.1 ∧ A4ev K root T s outcome R]

/-- The final value of the contact bound is at most one. -/
theorem finalA4_le_one (K : Ctx) (root : Digest) (o : Option HiddenBridge.Outcome)
    (R : List Coordinate)
    (s : State) : finalA4 K root o R s ≤ 1 := by
  unfold finalA4
  cases o with
  | none => exact zero_le_one
  | some outcome => exact (prEvent_le_one _)

/-! ### The event is monotone in the cache -/

/-- A cached digest stays cached when the run caches more. -/
theorem cachedDigest_mono {s s' : State} (hext : Extends s s') {parameter : PublicParameter}
    {root : Digest} {message : Message} {randomness : Randomness} {digest : MessageDigest}
    (h : cachedDigest s.cache parameter root message randomness = some digest) :
    cachedDigest s'.cache parameter root message randomness = some digest := by
  unfold cachedDigest at h ⊢
  obtain ⟨w, h0, -⟩ := Option.map_eq_some_iff.mp h
  rwa [allSome_of_eq _ w fun call => hext.1 _ _ (allSome_some h0 call), ← h0]

/-- A fresh cache entry keeps the contact event.

Every part of the event is monotone in the cache and in the guesses. -/
theorem a4ev_store (K : Ctx) (root : Digest) (T : Coordinate → Digest) (s : State)
    (outcome : Outcome)
    (R : List Coordinate) (x : HashInput) (u : HashOutput) (hx : s.cache x = none)
    (h : A4ev K root T s outcome R) : A4ev K root T (s.store x u) outcome R := by
  have hext := extends_store s x u hx
  have hrec : ∀ index κ leaf, RecordedContactAt s T K index κ leaf →
      RecordedContactAt (s.store x u) T K index κ leaf := by
    rintro index κ leaf ⟨v, ⟨w, ⟨hc, hi⟩, ht⟩, hr⟩
    exact ⟨v, ⟨w, ⟨hext.1 _ _ hc, hi⟩, ht⟩, hext.2.2 _ hr⟩
  rcases h with ⟨index, κ, leaf, hmem, hc⟩ | ⟨hvalid, digest, hdig, hland, hunsigned, κ, hc, hcov⟩
  · exact Or.inl ⟨index, κ, leaf, hmem, hrec _ _ _ hc⟩
  · exact Or.inr ⟨hvalid, digest, cachedDigest_mono hext hdig, hland, hunsigned, κ, hrec _ _ _ hc,
      hcov⟩

/-- The final value of the contact bound grows with a fresh cache entry. -/
theorem finalA4_store (K : Ctx) (root : Digest) (o : Option HiddenBridge.Outcome)
    (R : List Coordinate)
    (s : State) (x : HashInput) (u : HashOutput) (hx : s.cache x = none) :
    finalA4 K root o R s ≤ finalA4 K root o R (s.store x u) := by
  unfold finalA4
  cases o with
  | none => exact le_rfl
  | some outcome =>
      simp only [Option.elim]
      exact prEvent_mono_of_support _ _ _ fun T _ h => ⟨h.1,
          a4ev_store K root T s outcome R x u hx h.2⟩

/-! ### The end of the game -/

section Final

variable (K : Ctx) (data : PublicData) (wbar κ : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
    (Qtot : ℕ)
  (model : HiddenRows.Model HashInput HashOutput Address Coordinate)

/-- A near cover of a valid finished game makes the near potential at least one. -/
theorem potNF_ge_of_near (hw : wbar ≤ 1) {budget : ℕ} {s : State} {P : List Pair}
    {Ms : List Message}
    {d : Multiset View}
    {L : QueryLog SigningSpec} {R : List Coordinate}
    (hB : BInvF K data Qtot model s P Ms L d R budget)
    {T : Coordinate → Digest} {forgery : Forgery} {verified : Bool}
    (h : ForsNearRecorded s T K data.root (forgery, L, verified) R) :
    1 ≤ potNF K data wbar Fail s P Ms L d budget := by
  obtain ⟨hvalid, digest, hdig, -, hunsigned, κ, -, hcov⟩ := h
  set q : Pair := (forgery.message, forgery.signature.randomness) with hq
  have hpb : cachedDigest s.cache K.p data.root forgery.message forgery.signature.randomness =
      (pcache K.p data q.1 s q.2).map truncateMessageDigest := rfl
  rw [hpb] at hdig
  cases h0 : pcache K.p data q.1 s q.2 with
  | none =>
      rw [h0] at hdig
      cases hdig
  | some u =>
      rw [h0] at hdig
      have hdig' : truncateMessageDigest u = digest := by simpa using hdig
      subst hdig'
      have hlanded : LandedIn K.p data s q :=
        ⟨u firstCall, cached_of_pcache K.p data (p := q) h0 firstCall, landed_full _ _⟩
      have hqP := (hB.pinv.mem q).2 hlanded
      have hv : pview K.p data s q = Lifetime.localDigestView (truncateMessageDigest u) :=
        pview_of_pcache (q := q) h0
      unfold potNF potG
      rw [ite_eq_right (by
        rintro (h | h)
        · exact h
        · exact absurd hvalid (by simp [SigningTranscript.Valid]; omega))]
      unfold coreG
      refine le_trans ?_ (le_trans (List.le_sum_of_mem (List.mem_map_of_mem hqP))
          (le_self_add.trans le_self_add))
      unfold candG
      rw [ite_eq_left (show Unsigned L q from hunsigned)]
      split_ifs
      · exact le_rfl
      · calc (1 : ℝ≥0∞) ≤ witnessNear (pview K.p data s q) d := by
              rw [hv]
              exact nearWitness_pos hB.dinv _ κ hcov
          _ ≤ _ := base_le_candValueG wbar witnessNear_props hw s Ms L d _ _ q

/-- The contact potential pays the final value at the end of the game. -/
theorem psiF_final (hw : wbar ≤ 1) (Lmax : ℕ) :
    FinalPaysF K data Qtot model (psiF K data wbar κ Fail Lmax) (finalA4 K data.root) := by
  intro budget s P Ms L d R hB forgery verified
  simp only [finalA4, Option.elim]
  by_cases hL : signatureLimit < L.length
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun T _ h => ?_) zero_le
    exact absurd h.1 (by simp [SigningTranscript.Valid]; omega)
  unfold psiF psiCoreF
  rw [ite_eq_right hL]
  refine le_trans ?_ (le_trans le_self_add (le_trans le_self_add le_self_add))
  set near : Prop := 1 ≤ potNF K data wbar Fail s P Ms L d budget with hnear
  have hsub : ∀ T, SigningTranscript.Valid L ∧ A4ev K data.root T s (forgery, L, verified) R →
      ∃ f ∈ (Finset.univ : Finset FIn), K.FCT T s f ∧ Ctx.Recd s f ∧ (Settled R f ∨ near) := by
    rintro T ⟨-, h | h⟩
    · obtain ⟨index, κ, leaf, hmem, v, hfct, hrec⟩ := h
      exact ⟨⟨index, κ, leaf, v⟩, Finset.mem_univ _, hfct, hrec, Or.inl hmem⟩
    · have hn := potNF_ge_of_near K data wbar Fail Qtot model hw hB h
      obtain ⟨-, digest, -, -, -, κ, ⟨v, hfct, hrec⟩, -⟩ := h
      exact ⟨_, Finset.mem_univ _, hfct, hrec, Or.inr hn⟩
  calc Pr{let T ← completion s.known}[SigningTranscript.Valid L ∧ A4ev K data.root T s
         (forgery, L, verified) R]
      ≤ Pr{let T ← completion s.known}[∃ f ∈ (Finset.univ : Finset FIn), K.FCT T s f ∧
          Ctx.Recd s f ∧ (Settled R f ∨ near)] :=
          prEvent_mono_of_support _ _ _ fun T _ h => hsub T h
    _ ≤ ∑ f ∈ (Finset.univ : Finset FIn),
          Pr{let T ← completion s.known}[K.FCT T s f ∧ Ctx.Recd s f ∧ (Settled R f ∨ near)] :=
        prEvent_exists_finset_le _ _ _
    _ ≤ K.wsum (gA R (coefU K data wbar Fail s P Ms L d budget)) s := by
        unfold Ctx.wsum
        refine Finset.sum_le_sum fun f _ => ?_
        by_cases hc : Ctx.Recd s f ∧ (Settled R f ∨ near)
        · rw [ite_eq_left hc.1]
          calc Pr{let T ← completion s.known}[K.FCT T s f ∧ Ctx.Recd s f ∧ (Settled R f ∨ near)]
              ≤ Pr{let T ← completion s.known}[K.FCT T s f] :=
                  prEvent_mono_of_support _ _ _ fun T _ h => h.1
            _ = K.cw s f := K.prob_fct s f
            _ ≤ gA R (coefU K data wbar Fail s P Ms L d budget) f * K.cw s f := by
                refine le_mul_of_one_le_left zero_le ?_
                unfold gA
                split_ifs with hS
                · exact le_rfl
                · rcases hc.2 with h | h
                  · exact absurd h hS
                  · unfold coefU
                    refine le_trans ?_ le_add_self
                    rw [min_eq_left h]
        · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun T _ h => hc h.2]
          exact zero_le

end Final

/-! ### The bound -/

section Bound

variable (K : Ctx) (data : PublicData) (wbar κ : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (model : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (hMp : model.parse = HiddenGraph.parse K.p (candidateActive K.p))
  (hMi : model.incoming = Address.inputCoordinate) (hMo : model.outgoing = Address.outputCoordinate)

include hMp hMi hMo in
/-- The contact bound, for an adversary that never repeats a message, against any signer.

The signer must pay the contact potential and keep the invariants.

Take the lazy run of the rest of the game.

A valid finished game has the contact event with chance at most a sum of two terms.

The first is the start potential.

It holds the coin risk, the near forecasts and the cap term.

The second is `2^-128 N rate + payB` per expected FORS leaf query.

The bound needs `2^-128 ≤ payB + κ 2^-128`. -/
theorem a4F_boundWith {H : Type} [HonestReads H HashInput]
    (sign : Message → OracleComp (CostSpec H) (Option Signature))
    (hparse : ∀ p call, model.parse (pblk K.p data p call) = none)
    (hmsg : ∀ x, IsMsgInput x → K.tg.kind x = .none)
    (hclean : ∀ p call, K.initial (pblk K.p data p call) = none)
    (total : ℕ) {Cmax Lmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : total ≤ Cmax)
    (hsign : SignPaysF K data total model sign (psiF K data wbar κ Fail Lmax))
    (hsinv : SignInvF K data total model sign)
    {payB : ℝ≥0∞} (hκ : ν ≤ payB + κ * ν)
    (M : OracleComp (OracleWorld + SigningSpec) Forgery) (hnr : NoRepeat M [])
    (known : HiddenReveal.Knowledge Coordinate) (hinv : K.Inv (DebtState.start K.initial known)) :
    ∑' out, Pr{let x ← interp K.tg K.initial model (advProgWith K.p data sign M []) total
                 (DebtState.start K.initial known)}[x = out] *
        finalA4 K data.root out.1.1 out.1.2.1 out.2 ≤
      (ν * (((Nat.choose total 2 : ℕ) : ℝ≥0∞) * rateS) +
        κ * ν * ∑ j ∈ Finset.range total, ((j : ℝ≥0∞) * (startNearF wbar j + failMass Fail) +
          signatureLimit * failMass Fail) + lam Lmax 0 total) +
        (ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB) *
          expCount K model (IsFleafIn K.p) (advProgWith K.p data sign M []) total
              (DebtState.start K.initial known) := by
  rw [← psiF_start K data wbar κ Fail Lmax known total]
  exact final_le_startFWith K data model (IsFleafIn K.p) _ sign hMp hMi hparse
    (fun p call => by
      rintro ⟨f, hf⟩
      exact msg_ne_fleaf (msgInput_digestInput K.p data.root p.1 p.2 call) hf) hmsg hclean total
    (fun _ _ => rfl) (finalA4_le_one K data.root) (finalA4_store K data.root)
    (psiF_newPair K data wbar κ Fail total model hfair hQ)
    (psiF_ordinary K data wbar κ Fail total model hMp hMi hfair.le_one hκ Lmax)
    hsign hsinv (psiF_final K data wbar κ Fail total model hfair.le_one Lmax) M hnr known hinv

include hMp hMi hMo in
/-- The contact bound against the counted signer, for an adversary that never repeats a message. -/
theorem a4F_bound (hparse : ∀ p call, model.parse (pblk K.p data p call) = none)
    (hmsg : ∀ x, IsMsgInput x → K.tg.kind x = .none)
    (hclean : ∀ p call, K.initial (pblk K.p data p call) = none)
    (hfail : ∀ m ρ digest budget (s1 : State), Prepared K.initial s1 →
      ∀ out ∈ support (interp K.tg K.initial model (finishRest K.p data m ρ digest) budget s1),
        out.1.1 = some none → (Lifetime.localDigestView digest).1 ∈ Fail)
    (total : ℕ) {Cmax Lmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : total ≤ Cmax)
    {payB : ℝ≥0∞} (hκ : ν ≤ payB + κ * ν)
    (M : OracleComp (OracleWorld + SigningSpec) Forgery) (hnr : NoRepeat M [])
    (known : HiddenReveal.Knowledge Coordinate) (hinv : K.Inv (DebtState.start K.initial known)) :
    ∑' out, Pr{let x ← interp K.tg K.initial model (advProg K.p data M []) total
                 (DebtState.start K.initial known)}[x = out] *
        finalA4 K data.root out.1.1 out.1.2.1 out.2 ≤
      (ν * (((Nat.choose total 2 : ℕ) : ℝ≥0∞) * rateS) +
        κ * ν * ∑ j ∈ Finset.range total, ((j : ℝ≥0∞) * (startNearF wbar j + failMass Fail) +
          signatureLimit * failMass Fail) + lam Lmax 0 total) +
        (ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB) *
          expCount K model (IsFleafIn K.p) (advProg K.p data M []) total
              (DebtState.start K.initial known) :=
  a4F_boundWith K data wbar κ Fail model hMp hMi hMo _ hparse hmsg hclean total hfair hQ
    (psiF_sign K data wbar κ Fail total model hMp hMi hMo hparse hmsg hfail hfair.le_one Lmax)
    (signInvF_sign hMp hMi hparse) hκ M hnr known hinv

end Bound

end SphincsSecurity.Security.ForsPotential
