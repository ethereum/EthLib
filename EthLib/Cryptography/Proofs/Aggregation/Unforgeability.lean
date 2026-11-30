module

public import EthLib.Cryptography.Aggregation.Interface
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.SimSemantics.Append.Core
public import VCVio.OracleComp.SimSemantics.StateT.Basic

/-!
# Unforgeability of signature aggregation

The games are inspired by Definition 9 of [Hofheinz et al.](https://eprint.iacr.org/2026/723).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace EthLib.Cryptography.Aggregation

/-- An adversary that may query a signing oracle with the given interface.

It reads the parameters and the honest public key.

It may draw random coins and ask the signing oracle.

It outputs a list of claims with a signature. -/
structure Adversary (S : Scheme) {ι : Type} (spec : OracleSpec ι) where
  /-- The adversary's computation. -/
  run : S.Params → S.PublicKey → OracleComp (unifSpec + spec) (List S.Claim × S.Signature)

/-- A signing oracle with the given interface.

Its state is the list of claims it signed, in the order of the queries. -/
abbrev SigningOracle (S : Scheme) {ι : Type} (spec : OracleSpec ι) :=
  QueryImpl spec (StateT (List S.Claim) ProbComp)

/-- The forgery experiment that both unforgeability games share. -/
noncomputable def forgeryExperiment (S : Scheme) [DecidableEq S.PublicKey] [DecidableEq S.Epoch]
    [DecidableEq S.Message] {ι : Type} {spec : OracleSpec ι} (pk : S.PublicKey)
    (oracle : SigningOracle S spec) (A : Adversary S spec) : ProbComp Bool := do
  -- Run the adversary on the parameters and the honest public key:
  -- - its random coins pass through unchanged;
  -- - its signing queries go to the oracle, which starts with no signed claim.
  let ((claims, σ), signed) ←
    (simulateQ (QueryImpl.ofLift unifSpec (StateT (List S.Claim) ProbComp) + oracle)
      (A.run S.setup pk)).run []
  -- A claim is fresh when the oracle never signed it:
  -- - a claim on the same message in another epoch is fresh;
  -- - a claim whose kind does not match the honest key is fresh, since no query signs it;
  -- - a query the oracle refused signed nothing.
  let fresh (c : S.Claim) : Bool := !signed.contains c
  -- The adversary wins when two conditions hold:
  -- - the signature verifies for its claims;
  -- - one claim names the honest public key and is fresh.
  return S.verify S.setup claims σ && claims.any fun c => c.publicKey == pk && fresh c

/-- The interface of the stateless signing oracle: it signs any message. -/
abbrev StatelessSigningSpec (S : Scheme) :=
  S.Message →ₒ S.Signature

/-- The signing oracle of a stateless key pair. -/
def statelessOracle (S : Scheme) (pk : S.PublicKey) (sk : S.SecretKey) :
    SigningOracle S (StatelessSigningSpec S) :=
  fun m => do
    -- A stateless key may sign any number of messages, so the oracle never refuses.
    --
    -- It records the claim that the signature covers.
    modify (· ++ [.stateless pk m])
    return S.signStateless S.setup sk m

/-- The interface of the epoch-based signing oracle.

A query is an epoch and a message.

The answer is a signature, or nothing when the oracle refuses the query. -/
abbrev EpochSigningSpec (S : Scheme) :=
  S.Epoch × S.Message →ₒ Option S.Signature

/-- The signing oracle of an epoch-based key pair. -/
def epochOracle (S : Scheme) [DecidableEq S.Epoch] (pk : S.PublicKey) (sk : S.SecretKey) :
    SigningOracle S (EpochSigningSpec S) :=
  fun (epoch, m) => do
    let signed ← get
    -- The key signs at most once in each epoch:
    -- - the oracle refuses a query for an epoch it already signed in;
    -- - it records nothing for a refused query.
    if signed.any (·.epoch? == some epoch) then
      return none
    else
      -- Otherwise it signs, and records the claim that the signature covers.
      set (signed ++ [.epochBased pk epoch m])
      return some (S.signForEpoch S.setup sk epoch m)

/-- The unforgeability game of a stateless honest key, in the chosen-key model.

One key is honest, and the adversary chooses every other key. -/
noncomputable def statelessGame (S : Scheme) [DecidableEq S.PublicKey] [DecidableEq S.Epoch]
    [DecidableEq S.Message] [SampleableType S.StatelessSeed]
    (A : Adversary S (StatelessSigningSpec S)) : ProbComp Bool := do
  -- Step 1: draw a uniform seed, and generate the honest stateless key pair.
  let seed ← $ᵗ S.StatelessSeed
  let (pk, sk) := S.genStateless S.setup seed
  -- Step 2: run the forgery experiment with the stateless signing oracle.
  forgeryExperiment S pk (statelessOracle S pk sk) A

/-- The unforgeability game of an epoch-based honest key, in the chosen-key model.

One key is honest, and the adversary chooses every other key. -/
noncomputable def epochGame (S : Scheme) [DecidableEq S.PublicKey] [DecidableEq S.Epoch]
    [DecidableEq S.Message] [SampleableType S.EpochSeed]
    (A : Adversary S (EpochSigningSpec S)) : ProbComp Bool := do
  -- Step 1: draw a uniform seed, and generate the honest epoch-based key pair.
  let seed ← $ᵗ S.EpochSeed
  let (pk, sk) := S.genEpochBased S.setup seed
  -- Step 2: run the forgery experiment with the epoch-based signing oracle.
  forgeryExperiment S pk (epochOracle S pk sk) A

/-- The advantage of an adversary against a stateless honest key.

The adversary is bounded neither in time nor in signing queries.

A security theorem therefore bounds the advantage by a reduction, under a bound on the queries. -/
noncomputable def statelessAdvantage (S : Scheme) [DecidableEq S.PublicKey]
    [DecidableEq S.Epoch] [DecidableEq S.Message] [SampleableType S.StatelessSeed]
    (A : Adversary S (StatelessSigningSpec S)) : ℝ≥0∞ :=
  Pr{let won ← statelessGame S A}[won = true]

/-- The advantage of an adversary against an epoch-based honest key.

The adversary is bounded neither in time nor in signing queries.

A security theorem therefore bounds the advantage by a reduction, under a bound on the queries. -/
noncomputable def epochAdvantage (S : Scheme) [DecidableEq S.PublicKey] [DecidableEq S.Epoch]
    [DecidableEq S.Message] [SampleableType S.EpochSeed]
    (A : Adversary S (EpochSigningSpec S)) : ℝ≥0∞ :=
  Pr{let won ← epochGame S A}[won = true]

end EthLib.Cryptography.Aggregation
