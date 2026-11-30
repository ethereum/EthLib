module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.PreparedRun.HonestSigner
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LazyRun.PreparedEncodings
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Forgery.Targeting

/-!
# The preparation resolves every key's counter search

The preparation runs every key's counter search against a lazily sampled oracle.

Its final cache replays that run, so it resolves each search at the preparation's result.

This is the cache condition under which the honest signer's searches read only prepared trials.

It follows that from a prepared cache, the sampled signer reads only harmless inputs.
-/

@[expose] public section

open OracleComp OracleSpec
open EthLib.Cryptography.HashSig (Resolves.of_sequenceFin)

namespace SphincsSecurity.Security.GraphView

variable [Params]
open Concrete Completeness Prefix HiddenGraph HiddenBridge

/-- After every key's counter search runs on a lazy oracle, the cache resolves each search. -/
theorem resolves_searchAll (parameter : PublicParameter) (message : OtsKey → HashInput)
    (base : QueryCache HashSpec)
    (result : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hresult : result ∈ support ((simulateQ randomOracle (searchAll parameter message)).run base))
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    result.2.Resolves (ReferenceChoice.search parameter lay tree leaf (message (lay, tree, leaf))
      encodingAttemptLimit 0) (result.1 (lay, tree, leaf)) := by
  have hrun : result.2.Resolves (searchAll parameter message) result.1 :=
    QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching _ _ hresult
  rw [searchAll] at hrun
  obtain ⟨found, hfound, hpure⟩ := QueryCache.Resolves.of_bind hrun
  have hvalue := QueryCache.Resolves.pure_inv hpure
  rw [← hvalue]
  exact Resolves.of_sequenceFin
    (Resolves.of_sequenceFin (Resolves.of_sequenceFin hfound lay) tree) leaf

section Game

open SeedModel Assembly Reduce Internalize

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable
  highsSampleable remainingSampleable

/-- The preparation's cache resolves every key's counter search. -/
theorem resolves_preparation (parameterOutput : HashOutput) (fixed : HiddenGraph.Table)
    (highs : CoordinateHighs) (remaining : RemainingOutputs) :
    ∀ prepared ∈ support (preparation parameterOutput fixed highs remaining), ∀ lay tree leaf,
      ∃ found, prepared.2.Resolves (ReferenceChoice.search (truncateHash parameterOutput) lay tree
        leaf ((sampleData parameterOutput fixed highs remaining).keyMessage lay tree leaf)
        encodingAttemptLimit 0) found :=
  fun prepared hprepared lay tree leaf =>
    ⟨_, resolves_searchAll _ _ _ prepared hprepared lay tree leaf⟩

/-- From a prepared cache, the sampled signer reads only harmless inputs.

The targeting must leave every message-digest input untargeted.

Any walk steps work, since the conditions cover every message and randomizer. -/
theorem signerReadsGood_preparation (tg : HiddenDebt.Targeting HashInput HashOutput Coordinate)
    (hmsg : ∀ x, ForsSigner.IsMsgInput x → tg.kind x = .none) (parameterOutput : HashOutput)
    (fixed : HiddenGraph.Table) (highs : CoordinateHighs) (remaining : RemainingOutputs)
    (steps : Message → Randomness)
    (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
    (hprepared : prepared ∈ support (preparation parameterOutput fixed highs remaining)) :
    SignerReadsGood tg prepared.2 (sampleModel parameterOutput highs) (truncateHash parameterOutput)
      (sampleData parameterOutput fixed highs remaining steps) where
  digest message randomness call := by
    have hin : ForsSigner.IsMsgInput (messageDigestInput (truncateHash parameterOutput)
        (sampleData parameterOutput fixed highs remaining steps).root message randomness call) :=
      ⟨_, _, message, randomness, call, rfl⟩
    exact ⟨by rw [sampleModel_parse]; exact parse_msg_none _ _ _ hin, Or.inr (hmsg _ hin)⟩
  trialParse lay tree leaf start := by
    rw [sampleModel_parse]
    exact parse_tweakable_none _ _ _ _
      (fun address => by cases address <;> simp [Address.position, Position.domain]) (by trivial)
  searched := resolves_preparation parameterOutput fixed highs remaining prepared hprepared

end Game

end SphincsSecurity.Security.GraphView
