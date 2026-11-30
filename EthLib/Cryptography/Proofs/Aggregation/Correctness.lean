module

public import EthLib.Cryptography.Aggregation.Interface

/-!
# Correctness of signature aggregation

The definition is inspired by Definition 8 of [Hofheinz et al.](https://eprint.iacr.org/2026/723).
-/

@[expose] public section

namespace EthLib.Cryptography.Aggregation

/-- Stateless signing correctness: an honest stateless signature verifies for its claim. -/
def StatelessSigningCorrect (S : Scheme) : Prop :=
  ∀ (seed : S.StatelessSeed) (m : S.Message),
    -- Read the public parameters once, and pass the same value to every algorithm.
    let par := S.setup
    -- Generate a stateless key pair from any seed.
    let (pk, sk) := S.genStateless par seed
    -- Sign the message, then check the signature against its one claim.
    S.verify par [.stateless pk m] (S.signStateless par sk m) = true

/-- Epoch-based signing correctness: an honest signature for an epoch verifies for its claim. -/
def EpochSigningCorrect (S : Scheme) : Prop :=
  ∀ (seed : S.EpochSeed) (epoch : S.Epoch) (m : S.Message),
    -- Read the public parameters once, and pass the same value to every algorithm.
    let par := S.setup
    -- Generate an epoch-based key pair from any seed.
    let (pk, sk) := S.genEpochBased par seed
    -- Sign the message for any epoch, then check the signature against its one claim.
    S.verify par [.epochBased pk epoch m] (S.signForEpoch par sk epoch m) = true

/-- Aggregation correctness: valid inputs give a signature that verifies for their union.

Correctness of nested aggregates follows by induction on the nesting. -/
def AggregationCorrect (S : Scheme) : Prop :=
  ∀ (inputs : List (List S.Claim × S.Signature)) (claims : List S.Claim),
    -- Read the public parameters once, and pass the same value to every algorithm.
    let par := S.setup
    -- Every input verifies for its claims:
    -- - a fresh signature comes with its one claim;
    -- - an earlier aggregate comes with all its claims, whoever built it;
    -- - stateless and epoch-based claims may mix.
    (∀ cs σ, (cs, σ) ∈ inputs → S.verify par cs σ = true) →
    -- The list to verify holds each claim once, for example:
    -- - a signature on claim 1, and earlier aggregates over 1, 2 and over 2, 3;
    -- - claims 1 and 2 are covered twice, yet the list is 1, 2, 3;
    -- - so verification cannot ask how often a claim was aggregated.
    claims.Nodup →
    -- The list holds exactly the claims of the inputs, in any order:
    -- - 1, 2, 3 and 3, 1, 2 must both verify;
    -- - so verification cannot depend on the order of the claims.
    (∀ c, c ∈ claims ↔ ∃ cs ∈ inputs.map Prod.fst, c ∈ cs) →
    -- Aggregation always returns a signature, and that signature verifies for the union.
    S.verify par claims (S.aggregate par inputs) = true

/-- Correctness of an aggregation scheme: both kinds of signing and aggregation are correct. -/
def Correct (S : Scheme) : Prop :=
  StatelessSigningCorrect S ∧ EpochSigningCorrect S ∧ AggregationCorrect S

end EthLib.Cryptography.Aggregation
