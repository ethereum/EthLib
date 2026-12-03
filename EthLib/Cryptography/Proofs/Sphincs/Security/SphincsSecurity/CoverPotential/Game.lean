module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.CoverPotential.Basic

/-!
# The rest of the game as a cost program

The rest of the game of an adaptive adversary runs as a cost program.

Each adversary step is a draw, an ordinary hash query or a signing call.

Verification of the forgery is a lifted hash computation.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace SphincsSecurity.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner
    SphincsSecurity.Base.Domination

set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable


section Program

variable (parameter : PublicParameter) (data : PublicData) {H : Type}

/-- Verification of the forgery, with the log so far. -/
noncomputable def finishGame (L : QueryLog SigningSpec)
    (forgery : Forgery) : OracleComp (CostSpec H) HiddenBridge.Outcome := do
  let verified ← liftM (Concrete.verify (⟨data.root, parameter⟩ : PublicKey) forgery.message
      forgery.signature :
    OracleComp HashSpec Bool)
  return (forgery, L, verified)

/-- The rest of the game against a signer, from an adversary computation and a log prefix. -/
noncomputable def advProgWith (sign : Message → OracleComp (CostSpec H) (Option Signature))
    (M : OracleComp (OracleWorld + SigningSpec) Forgery) (L : QueryLog SigningSpec) :
    OracleComp (CostSpec H) HiddenBridge.Outcome :=
  (simulateQ (costInteractionWith sign) M).run >>= fun r => finishGame parameter data
      (L ++ r.2) r.1

/-- The rest of the game against the counted signer. -/
noncomputable abbrev advProg (M : OracleComp (OracleWorld + SigningSpec) Forgery)
    (L : QueryLog SigningSpec) :
    OracleComp CostSpec HiddenBridge.Outcome :=
  advProgWith parameter data (signCostSource parameter data) M L

/-- The rest of the game runs the adversary's main computation from the empty log. -/
theorem costRestXWith_eq (sign : Message → OracleComp (CostSpec H) (Option Signature))
    (adversary : Adversary) :
    HiddenBridge.costRestXWith sign parameter data adversary =
      advProgWith parameter data sign (adversary.main ⟨data.root, parameter⟩) [] := by
  unfold HiddenBridge.costRestXWith advProgWith finishGame
  refine bind_congr fun r => ?_
  rcases r with ⟨forgery, log⟩
  simp only [List.nil_append]

theorem costRestX_eq (adversary : Adversary) :
    HiddenBridge.costRestX parameter data adversary =
      advProg parameter data (adversary.main ⟨data.root, parameter⟩) [] :=
  costRestXWith_eq parameter data _ adversary

variable (sign : Message → OracleComp (CostSpec H) (Option Signature))

theorem advProgWith_pure (forgery : Forgery) (L : QueryLog SigningSpec) :
    advProgWith parameter data sign (pure forgery) L = finishGame parameter data L forgery := by
  unfold advProgWith
  rw [simulateQ_pure, WriterT.run_pure, pure_bind]
  simp

theorem advProgWith_draw (draw : ℕ)
    (next : Fin (draw + 1) → OracleComp (OracleWorld + SigningSpec) Forgery)
    (L : QueryLog SigningSpec) :
    advProgWith parameter data sign
        (liftM ((OracleWorld + SigningSpec).query (.inl (.inl draw))) >>= next) L =
      liftM ((CostSpec H).query (.inl (.inl draw))) >>= fun v =>
        advProgWith parameter data sign (next v) L := by
  unfold advProgWith
  rw [simulateQ_bind, WriterT.run_bind, simulateQ_spec_query]
  change (((fun v => (v, (∅ : QueryLog SigningSpec))) <$>
      (liftM ((CostSpec H).query (.inl (.inl draw))) :
      OracleComp (CostSpec H) _)) >>= _) >>= _ = _
  simp only [bind_map_left, bind_assoc]
  rfl

theorem advProgWith_hash (bytes : HashInput)
    (next : HashOutput → OracleComp (OracleWorld + SigningSpec) Forgery)
    (L : QueryLog SigningSpec) :
    advProgWith parameter data sign
        (liftM ((OracleWorld + SigningSpec).query (.inl (.inr bytes))) >>= next) L =
      liftM ((CostSpec H).query (.inl (.inr (.inl bytes)))) >>= fun v =>
        advProgWith parameter data sign (next v) L := by
  unfold advProgWith
  rw [simulateQ_bind, WriterT.run_bind, simulateQ_spec_query]
  change (((fun v => (v, (∅ : QueryLog SigningSpec))) <$>
      (liftM ((CostSpec H).query (.inl (.inr (.inl bytes)))) :
      OracleComp (CostSpec H) _)) >>= _) >>= _ = _
  simp only [bind_map_left, bind_assoc]
  rfl

theorem advProgWith_sign (message : Message)
    (next : Option Signature → OracleComp (OracleWorld + SigningSpec) Forgery)
    (L : QueryLog SigningSpec) :
    advProgWith parameter data sign
        (liftM ((OracleWorld + SigningSpec).query (.inr message)) >>= next) L =
      sign message >>= fun r => advProgWith parameter data sign (next r) (L ++ [⟨message, r⟩]) := by
  unfold advProgWith
  rw [simulateQ_bind, WriterT.run_bind, simulateQ_spec_query]
  change ((QueryImpl.withLogging (spec := SigningSpec) (m := OracleComp (CostSpec H))
      ⟨sign⟩ message).run >>= _) >>= _ = _
  rw [QueryImpl.run_withLogging_apply]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun r => ?_
  rw [bind_map_left]
  refine bind_congr fun r' => ?_
  simp only [List.append_assoc]

theorem advProg_pure (forgery : Forgery) (L : QueryLog SigningSpec) :
    advProg parameter data (pure forgery) L = finishGame parameter data L forgery :=
  advProgWith_pure parameter data _ forgery L

theorem advProg_draw (draw : ℕ) (next : Fin (draw + 1) → OracleComp
    (OracleWorld + SigningSpec) Forgery)
    (L : QueryLog SigningSpec) :
    advProg parameter data (liftM ((OracleWorld + SigningSpec).query (.inl (.inl draw))) >>= next)
        L =
      liftM (CostSpec.query (.inl (.inl draw))) >>= fun v => advProg parameter data (next v) L :=
  advProgWith_draw parameter data _ draw next L

theorem advProg_hash (bytes : HashInput)
    (next : HashOutput → OracleComp (OracleWorld + SigningSpec) Forgery)
    (L : QueryLog SigningSpec) :
    advProg parameter data (liftM ((OracleWorld + SigningSpec).query (.inl (.inr bytes))) >>= next)
        L =
      liftM (CostSpec.query (.inl (.inr (.inl bytes)))) >>= fun v => advProg parameter data
          (next v) L :=
  advProgWith_hash parameter data _ bytes next L

theorem advProg_sign (message : Message)
    (next : Option Signature → OracleComp (OracleWorld + SigningSpec) Forgery)
    (L : QueryLog SigningSpec) :
    advProg parameter data (liftM ((OracleWorld + SigningSpec).query (.inr message)) >>= next) L =
      signCostSource parameter data message >>= fun r => advProg parameter data (next r)
          (L ++ [⟨message, r⟩]) :=
  advProgWith_sign parameter data _ message next L

end Program

end SphincsSecurity.Security.ForsPotential
