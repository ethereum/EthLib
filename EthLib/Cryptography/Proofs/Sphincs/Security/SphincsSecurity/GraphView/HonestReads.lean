module

public import EthLib.Cryptography.Proofs.HashSig.CachedReads
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.GraphView.HonestGame

/-!
# The honest reads of the honest signer have 68 or 84 bytes

The signer reads honestly its message-digest inputs and the trials of its counter searches.

An input that names `SK.seed` or `SK.prf` has another length.
-/

@[expose] public section

open OracleComp OracleSpec

namespace SphincsSecurity.Security.GraphView

variable [Params]
open Concrete Completeness Prefix HiddenGraph HiddenCost
open EthLib.Cryptography.HashSig (allQueriesSatisfy_sequenceFin)

/-- Through honest reads, a hash computation reads honestly only the inputs it queries. -/
theorem allQueriesSatisfy_liftHonest (good : HashInput → Prop) {α : Type}
    {computation : OracleComp HashSpec α} (h : computation.AllQueriesSatisfy good) :
    (liftHonest computation).AllQueriesSatisfy
      fun input => ∀ honest, input = .inr (.inr honest) → good honest.input := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind input next ih =>
      obtain ⟨hin, hnext⟩ := (allQueriesSatisfy_query_bind_iff input next good).1 h
      rw [liftHonest_query_bind, HiddenCost.honestRead]
      exact (allQueriesSatisfy_query_bind_iff _ _ _).2
        ⟨fun honest heq => by cases heq; exact hin, fun value => ih value (hnext value)⟩

/-- A trial of a key's counter search on its public message has 68 bytes. -/
theorem encodeInput_keyMessage_length (parameter : PublicParameter) (data : PublicData)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (start : Nat) :
    (encodeInput parameter lay tree leaf (data.keyMessage lay tree leaf) start).length = 68 := by
  rw [encodeInput, tweakableHashInput_length, List.length_append,
    EthLib.Base.ByteOrder.length_toList_toBE]
  unfold PublicData.keyMessage
  split <;> rw [rootPayload_length]

/-- The honest reads of the signing attempts of the honest signer have 68 or 84 bytes. -/
theorem allQueriesSatisfy_honestSignCostSourceLoop (parameter : PublicParameter)
    (data : PublicData) (message : Message) (step : Randomness) (attempts : ℕ)
    (randomness : Randomness) :
    (honestSignCostSourceLoop parameter data message step attempts randomness).AllQueriesSatisfy
      fun input => ∀ honest, input = .inr (.inr honest) →
        honest.input.length = 68 ∨ honest.input.length = 84 := by
  set P : HonestCostSpec.Domain → Prop := fun input => ∀ honest, input = .inr (.inr honest) →
    honest.input.length = 68 ∨ honest.input.length = 84
  have hcall : ∀ randomness call, (liftHonest (messageDigestCall parameter data.root message
      randomness call : OracleComp HashSpec HashOutput)).AllQueriesSatisfy P := fun _ _ =>
    allQueriesSatisfy_liftHonest (fun input => input.length = 68 ∨ input.length = 84)
      ((allQueriesSatisfy_query_iff _ _).2 (Or.inr (messageDigestInput_length _ _ _ _ _)))
  have hfinish : ∀ randomness, (finishCostSourceWith liftHonest (fun _ => pure ()) parameter data
      message randomness).AllQueriesSatisfy P := by
    intro randomness
    rw [finishCostSourceWith]
    have hdigest : (messageDigest parameter data.root message randomness :
        OracleComp HashSpec MessageDigest).AllQueriesSatisfy
          fun input => input.length = 68 ∨ input.length = 84 := by
      rw [messageDigest]
      exact allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ _ fun call =>
        (allQueriesSatisfy_query_iff _ _).2 (Or.inr (messageDigestInput_length _ _ _ _ _)))
          fun _ => allQueriesSatisfy_pure _ _
    refine allQueriesSatisfy_bind (allQueriesSatisfy_liftHonest _ hdigest) fun digest => ?_
    refine allQueriesSatisfy_bind (allQueriesSatisfy_pure _ _) fun _ => ?_
    refine allQueriesSatisfy_bind (Concrete.allQueriesSatisfy_sequenceDep _ _ fun lay => ?_)
      fun found => ?_
    · rw [layerCostSearchWith]
      refine allQueriesSatisfy_bind (allQueriesSatisfy_liftHonest _
        (ReferenceChoice.allQueriesSatisfy_search parameter lay _ _ _
          (fun input => input.length = 68 ∨ input.length = 84)
          (fun start => Or.inl (encodeInput_keyMessage_length _ _ _ _ _ _)) _ _)) fun result => ?_
      cases result with
      | none => exact allQueriesSatisfy_pure _ _
      | some pair =>
          exact allQueriesSatisfy_bind (allQueriesSatisfy_pure _ _) fun _ =>
            allQueriesSatisfy_pure _ _
    cases found with
    | none => exact allQueriesSatisfy_pure _ _
    | some found =>
        have hreveal : ∀ coordinate, (HiddenCost.reveal (H := HonestInput HashInput)
            (D := HashInput) (R := HashOutput) coordinate).AllQueriesSatisfy P :=
          fun _ => (allQueriesSatisfy_query_iff _ _).2 fun _ heq => by cases heq
        refine allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ _ fun lay =>
          allQueriesSatisfy_sequenceFin _ _ fun chain => hreveal _) fun values => ?_
        refine allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ _ fun κ => ?_)
          fun _ => allQueriesSatisfy_pure _ _
        rw [treeCostSource]
        exact allQueriesSatisfy_bind (allQueriesSatisfy_sequenceFin _ _ fun _ => hreveal _)
          fun _ => allQueriesSatisfy_pure _ _
  rw [honestSignCostSourceLoop]
  induction attempts generalizing randomness with
  | zero => exact allQueriesSatisfy_pure _ _
  | succ attempts ih =>
      rw [signCostSourceLoopWith]
      refine allQueriesSatisfy_bind (hcall randomness firstCall) fun first => ?_
      split
      · exact hfinish randomness
      · exact ih (randomness + step)

/-- The honest reads of the honest signer have 68 or 84 bytes. -/
theorem allQueriesSatisfy_honestSignCostSource (parameter : PublicParameter) (data : PublicData)
    (message : Message) :
    (honestSignCostSource parameter data message).AllQueriesSatisfy
      fun input => ∀ honest, input = .inr (.inr honest) →
        honest.input.length = 68 ∨ honest.input.length = 84 := by
  rw [honestSignCostSource, signCostSourceWith]
  -- The start is a coin draw, which reads nothing honestly.
  exact allQueriesSatisfy_bind (GraphView.allQueriesSatisfy_liftM_prob _
    (fun _ hinput honest heq => absurd heq (hinput honest)) _) fun start =>
    allQueriesSatisfy_honestSignCostSourceLoop parameter data message _ _ start

end SphincsSecurity.Security.GraphView
