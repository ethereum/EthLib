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
noncomputable def forgeryExperiment (S : Scheme) [DecidableEq S.PublicKey] [DecidableEq S.Context]
    [DecidableEq S.Message] {ι : Type} {spec : OracleSpec ι} (pk : S.PublicKey)
    (oracle : SigningOracle S spec) (A : Adversary S spec) : ProbComp Bool := do
  -- Run the adversary on the parameters and the honest public key:
  -- - its random coins pass through unchanged;
  -- - its signing queries go to the oracle, which starts with no signed claim.
  let ((claims, σ), signed) ←
    (simulateQ (QueryImpl.ofLift unifSpec (StateT (List S.Claim) ProbComp) + oracle)
      (A.run S.setup pk)).run []
  -- A claim is fresh when the oracle never signed it:
  -- - a claim on the same message in another context is fresh;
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
  .mk fun m => do
    -- A stateless key may sign any number of messages, so the oracle never refuses.
    --
    -- It records the claim that the signature covers.
    modify (· ++ [.stateless pk m])
    return S.signStateless S.setup sk m

/-- The interface of the stateful signing oracle.

A query is a context and a message.

The answer is a signature, or nothing when the oracle refuses the query. -/
abbrev StatefulSigningSpec (S : Scheme) :=
  S.Context × S.Message →ₒ Option S.Signature

/-- The signing oracle of a stateful key pair. -/
def statefulOracle (S : Scheme) [DecidableEq S.Context] (pk : S.PublicKey) (sk : S.SecretKey) :
    SigningOracle S (StatefulSigningSpec S) :=
  .mk fun (ctx, m) => do
    let signed ← get
    -- The key signs at most once in each context:
    -- - the oracle refuses a query in a context it already signed in;
    -- - it records nothing for a refused query.
    if signed.any (·.context? == some ctx) then
      return none
    else
      -- Otherwise it signs, and records the claim that the signature covers.
      set (signed ++ [.stateful pk ctx m])
      return some (S.signStateful S.setup sk ctx m)

/-- The unforgeability game of a stateless honest key, in the chosen-key model.

One key is honest, and the adversary chooses every other key. -/
noncomputable def statelessGame (S : Scheme) [DecidableEq S.PublicKey] [DecidableEq S.Context]
    [DecidableEq S.Message] [SampleableType S.Seed]
    (A : Adversary S (StatelessSigningSpec S)) : ProbComp Bool := do
  -- Step 1: draw a uniform seed, and generate the honest stateless key pair.
  let seed ← $ᵗ S.Seed
  let (pk, sk) := S.genStateless S.setup seed
  -- Step 2: run the forgery experiment with the stateless signing oracle.
  forgeryExperiment S pk (statelessOracle S pk sk) A

/-- The unforgeability game of a stateful honest key, in the chosen-key model.

One key is honest, and the adversary chooses every other key. -/
noncomputable def statefulGame (S : Scheme) [DecidableEq S.PublicKey] [DecidableEq S.Context]
    [DecidableEq S.Message] [SampleableType S.Seed]
    (A : Adversary S (StatefulSigningSpec S)) : ProbComp Bool := do
  -- Step 1: draw a uniform seed, and generate the honest stateful key pair.
  let seed ← $ᵗ S.Seed
  let (pk, sk) := S.genStateful S.setup seed
  -- Step 2: run the forgery experiment with the stateful signing oracle.
  forgeryExperiment S pk (statefulOracle S pk sk) A

/-- The advantage of an adversary against a stateless honest key.

The adversary is bounded neither in time nor in signing queries.

A security theorem therefore bounds the advantage by a reduction, under a bound on the queries. -/
noncomputable def statelessAdvantage (S : Scheme) [DecidableEq S.PublicKey]
    [DecidableEq S.Context] [DecidableEq S.Message] [SampleableType S.Seed]
    (A : Adversary S (StatelessSigningSpec S)) : ℝ≥0∞ :=
  Pr{let won ← statelessGame S A}[won = true]

/-- The advantage of an adversary against a stateful honest key.

The adversary is bounded neither in time nor in signing queries.

A security theorem therefore bounds the advantage by a reduction, under a bound on the queries. -/
noncomputable def statefulAdvantage (S : Scheme) [DecidableEq S.PublicKey] [DecidableEq S.Context]
    [DecidableEq S.Message] [SampleableType S.Seed]
    (A : Adversary S (StatefulSigningSpec S)) : ℝ≥0∞ :=
  Pr{let won ← statefulGame S A}[won = true]

end EthLib.Cryptography.Aggregation
