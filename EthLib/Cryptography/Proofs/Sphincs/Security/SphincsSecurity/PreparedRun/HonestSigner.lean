module

public import EthLib.Cryptography.Proofs.HashSig.CachedReads
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.GraphView.HonestGame
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LazyRun.HonestRead

/-!
# The honest signer reads only harmless inputs from a prepared state

Given harmless message-digest inputs, the signer's digest calls read only harmless inputs.

Given an initial cache that resolves its counter searches, the signer reads only cached trials.

The trials past a search's first success may not be harmless, but no such run reaches them.
-/

@[expose] public section

open OracleComp OracleSpec
open OracleSpec.QueryCache (CachedAnswer)
open EthLib.Cryptography.HashSig (allPathsSatisfy_sequenceFin)

namespace SphincsSecurity.Security.GraphView

variable [Params]
open Concrete Completeness Prefix HiddenGraph HiddenDebt HiddenCost
attribute [local irreducible] encodingAttemptLimit digestAttemptLimit

variable (Free : HashInput → Prop) (initial : QueryCache HashSpec)
  {A : Type} (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- Through honest reads, a hash computation reads honestly if every input it reaches is harmless.

It reaches only the inputs on the paths where the cache's answers are used. -/
theorem honestOkFrom_liftHonest {α : Type} (computation : OracleComp HashSpec α)
    (h : allPathsSatisfy (HonestGood Free initial model) (fun _ => True)
      (CachedAnswer initial)
      computation) :
    HonestOkFrom Free initial model (liftHonest computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact honestOkFrom_pure Free initial model value
  | query_bind input next ih =>
      obtain ⟨hin, hrest⟩ := (allPathsSatisfy_query_bind input next).1 h
      rw [liftHonest_query_bind]
      exact honestOkFrom_honestRead_bind Free initial model (HonestInput.mk input) _ hin
        fun value hv => ih value (hrest value hv)

/-- Lifted coin draws make no honest read. -/
theorem honestOkFrom_liftCoins {α : Type} (computation : ProbComp α) :
    HonestOkFrom Free initial model (liftM computation : OracleComp HonestCostSpec α) := by
  refine honestOkFrom_of_allQueriesSatisfy Free initial model ?_
  induction computation using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind draw rest ih =>
      rw [liftM_bind]
      exact (allQueriesSatisfy_query_bind_iff (spec := HonestCostSpec)
        (Sum.inl (Sum.inl draw)) _ _).2
        ⟨fun _ h => (by cases h), fun value => ih value⟩

/-- A lifted hash computation makes no honest read. -/
theorem honestOkFrom_liftM_hash {H : Type} [HonestReads H HashInput] {α : Type}
    (computation : OracleComp HashSpec α) :
    HonestOkFrom Free initial model (liftM computation : OracleComp (CostSpec H) α) :=
  honestOkFrom_of_allQueriesSatisfy Free initial model
    (allQueriesSatisfy_liftM_hash _ (fun _ h => h) computation)

/-! ### The signer's reads -/

variable {Free initial model} in
/-- A message-digest call reads one message-digest input. -/
theorem allPathsSatisfy_messageDigestCall (good : HashInput → Prop)
    (parameter : PublicParameter) (root : Digest)
    (hmsg : ∀ message randomness call,
      good (messageDigestInput parameter root message randomness call))
    (message : Message) (randomness : Randomness) (call : DigestCall) :
    allPathsSatisfy good (fun _ => True) (CachedAnswer initial)
      (messageDigestCall parameter root message randomness call :
        OracleComp HashSpec HashOutput) := by
  refine allPathsSatisfy_of_allQueriesSatisfy _ _ ?_
  rw [messageDigestCall]
  exact (allQueriesSatisfy_query_iff _ _).2 (hmsg _ _ _)

variable {Free initial model} in
theorem allPathsSatisfy_messageDigest (good : HashInput → Prop)
    (parameter : PublicParameter) (root : Digest)
    (hmsg : ∀ message randomness call,
      good (messageDigestInput parameter root message randomness call))
    (message : Message) (randomness : Randomness) :
    allPathsSatisfy good (fun _ => True) (CachedAnswer initial)
      (messageDigest parameter root message randomness : OracleComp HashSpec MessageDigest) := by
  rw [messageDigest]
  exact allPathsSatisfy_bind _ _ (allPathsSatisfy_sequenceFin _ _ _ fun call =>
    allPathsSatisfy_messageDigestCall good parameter root hmsg message randomness call)
      fun _ => by simp

/-- A counter search that the cache resolves reads only harmless inputs: cached and unparsed. -/
theorem allPathsSatisfy_search (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) (attempts start : ℕ)
    (hparse : ∀ start, model.parse (encodeInput parameter lay tree leaf message start) = none)
    (found : Option (Counter × Encoding))
    (hresolves : initial.Resolves
      (ReferenceChoice.search parameter lay tree leaf message attempts start) found) :
    allPathsSatisfy (HonestGood Free initial model) (fun _ => True) (CachedAnswer initial)
      (ReferenceChoice.search parameter lay tree leaf message attempts start) := by
  refine allPathsSatisfy_mono (fun input hin => ⟨hin.1, Or.inl hin.2⟩) (fun _ => id)
    (fun _ => Set.Subset.rfl)
    (hresolves.allPathsSatisfy_of_allQueriesSatisfy
      (ReferenceChoice.allQueriesSatisfy_search parameter lay tree leaf message
        (fun input => model.parse input = none) hparse attempts start))

/-! ### The honest signer -/

/-- The conditions under which the signer reads only harmless inputs.

Digest inputs are harmless, trials unparsed, and the cache resolves each key's counter search. -/
structure SignerReadsGood (parameter : PublicParameter) (data : PublicData) : Prop where
  digest : ∀ message randomness call,
    HonestGood Free initial model
      (messageDigestInput parameter data.root message randomness call)
  trialParse : ∀ lay tree leaf start,
    model.parse (encodeInput parameter lay tree leaf (data.keyMessage lay tree leaf) start) = none
  searched : ∀ lay tree leaf, ∃ found, initial.Resolves
    (ReferenceChoice.search parameter lay tree leaf (data.keyMessage lay tree leaf)
      encodingAttemptLimit 0) found

theorem honestOkFrom_honestFinishCostSource (parameter : PublicParameter) (data : PublicData)
    (hgood : SignerReadsGood Free initial model parameter data) (message : Message)
    (randomness : Randomness) :
    HonestOkFrom Free initial model
      (honestFinishCostSource parameter data message randomness) := by
  rw [honestFinishCostSource, finishCostSourceWith]
  refine (honestOkFrom_liftHonest Free initial model _
    (allPathsSatisfy_messageDigest _ parameter data.root hgood.digest message randomness)).bind
      Free initial model fun digest => ?_
  refine (honestOkFrom_pure Free initial model ()).bind Free initial model fun _ => ?_
  refine HonestOkFrom.bind Free initial model
    (honestOkFrom_sequenceDep Free initial model _ fun lay => ?_) fun found => ?_
  · rw [layerCostSearchWith]
    refine (honestOkFrom_liftHonest Free initial model _
      (allPathsSatisfy_search Free initial model parameter lay _ _ _ _ _
        (hgood.trialParse lay _ _) _ (hgood.searched lay _ _).choose_spec)).bind
          Free initial model fun result => ?_
    cases result with
    | none => exact honestOkFrom_pure Free initial model _
    | some pair =>
        exact (honestOkFrom_pure Free initial model ()).bind Free initial model
          fun _ => honestOkFrom_pure Free initial model _
  cases found with
  | none => exact honestOkFrom_pure Free initial model _
  | some found =>
      refine (honestOkFrom_sequenceFin Free initial model _ fun lay =>
        honestOkFrom_sequenceFin Free initial model _ fun chain =>
          honestOkFrom_reveal Free initial model _).bind Free initial model
            fun values => ?_
      refine (honestOkFrom_sequenceFin Free initial model _ fun κ => ?_).bind
        Free initial model
        fun _ => honestOkFrom_pure Free initial model _
      rw [treeCostSource]
      exact (honestOkFrom_sequenceFin Free initial model _ fun _ =>
        honestOkFrom_reveal Free initial model _).bind Free initial model
          fun _ => honestOkFrom_pure Free initial model _

theorem honestOkFrom_honestSignCostSourceLoop (parameter : PublicParameter) (data : PublicData)
    (hgood : SignerReadsGood Free initial model parameter data) (message : Message)
    (step : Randomness) :
    ∀ attempts randomness, HonestOkFrom Free initial model
      (honestSignCostSourceLoop parameter data message step attempts randomness)
  | 0, _ => by
      rw [honestSignCostSourceLoop, signCostSourceLoopWith]
      exact honestOkFrom_pure Free initial model _
  | attempts + 1, randomness => by
      rw [honestSignCostSourceLoop, signCostSourceLoopWith]
      refine (honestOkFrom_liftHonest Free initial model _
        (allPathsSatisfy_messageDigestCall _ parameter data.root hgood.digest message randomness
          firstCall)).bind Free initial model fun first => ?_
      split
      · exact honestOkFrom_honestFinishCostSource Free initial model parameter data hgood
          message
          randomness
      · exact honestOkFrom_honestSignCostSourceLoop parameter data hgood message step attempts
          (randomness + step)

/-- The honest signer reads only harmless inputs from a prepared state. -/
theorem honestOkFrom_honestSignCostSource (parameter : PublicParameter) (data : PublicData)
    (hgood : SignerReadsGood Free initial model parameter data) (message : Message) :
    HonestOkFrom Free initial model (honestSignCostSource parameter data message) := by
  rw [honestSignCostSource, signCostSourceWith]
  exact (honestOkFrom_liftCoins Free initial model _).bind Free initial model
    fun start => honestOkFrom_honestSignCostSourceLoop Free initial model parameter data
      hgood message _ _ start

end SphincsSecurity.Security.GraphView
