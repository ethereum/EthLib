module

public import VCVio.OracleComp.Traversal

/-!
# Proofs: one computation follows the queries of another

The second computation asks the queries of the first, one by one, with the same answers.

It may stop following once the first can no longer return a good result.

Good results at the end of both are related.
-/

@[expose] public section

open OracleSpec

namespace OracleComp

variable {ι : Type} {spec : OracleSpec.{0, 0} ι}

/-- The right computation follows the queries of the left one until no good result is left.

Finished good results are related. -/
inductive SupportSim {α β : Type} (G : α → Prop) (R : α → β → Prop) :
    OracleComp spec α → OracleComp spec β → Prop
  /-- Both return, and a good left result is related to the right one. -/
  | pure (a : α) (b : β) (h : G a → R a b) : SupportSim G R (pure a) (pure b)
  /-- Both ask the same query, and follow each other at every answer. -/
  | query (input : spec.Domain) (left : spec.Range input → OracleComp spec α)
      (right : spec.Range input → OracleComp spec β)
      (h : ∀ value, SupportSim G R (left value) (right value)) :
      SupportSim G R (liftM (spec.query input) >>= left) (liftM (spec.query input) >>= right)
  /-- No result of the left computation is good. -/
  | escape (left : OracleComp spec α) (right : OracleComp spec β)
      (h : ∀ a ∈ support left, ¬G a) : SupportSim G R left right

/-- Following is kept under maps of both results that reflect goodness and carry the relation. -/
theorem SupportSim.map {α β α' β' : Type} {G : α → Prop} {R : α → β → Prop} {G' : α' → Prop}
    {R' : α' → β' → Prop} (f : α → α') (g : β → β') (hG : ∀ a, G' (f a) → G a)
    (hR : ∀ a b, G' (f a) → R a b → R' (f a) (g b))
    {x : OracleComp spec α} {y : OracleComp spec β} (h : SupportSim G R x y) :
    SupportSim G' R' (f <$> x) (g <$> y) := by
  induction h with
  | pure a b h => exact SupportSim.pure (f a) (g b) fun hg => hR a b hg (h (hG a hg))
  | query input left right _ ih =>
      rw [map_bind, map_bind]
      exact SupportSim.query input _ _ ih
  | escape left right h =>
      refine SupportSim.escape _ _ fun a ha hg => ?_
      rw [support_map] at ha
      obtain ⟨a0, ha0, rfl⟩ := ha
      exact h a0 ha0 (hG a0 hg)

end OracleComp
