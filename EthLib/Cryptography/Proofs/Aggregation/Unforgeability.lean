module

public import EthLib.Cryptography.Aggregation.Interface
public import VCVio.OracleComp.Constructions.SampleableType.Basic
public import VCVio.OracleComp.SimSemantics.Append.Core
public import VCVio.OracleComp.SimSemantics.StateT.Basic

/-!
# Unforgeability of signature aggregation

The game is inspired by Definition 9 of [Hofheinz et al.](https://eprint.iacr.org/2026/723).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace EthLib.Cryptography.Aggregation

/-- The interface of the signing oracle.

A query is a context and a message.

The answer is a signature, or nothing when the oracle refuses the query. -/
abbrev SigningSpec (S : Scheme) :=
  S.SignContext × S.Message →ₒ Option S.Signature

/-- An adversary of the unforgeability game.

It reads the parameters and the honest public key.

It may draw random coins and ask the signing oracle.

It outputs a list of claims with a signature. -/
structure Adversary (S : Scheme) where
  /-- The adversary's computation. -/
  run : S.Params → S.PublicKey →
    OracleComp (unifSpec + SigningSpec S) (List S.Claim × S.Signature)

/-- The signing oracle of a secret key of a kind.

Its state is the list of queries it answered, each a context and a message. -/
def signingOracle (S : Scheme) [DecidableEq S.SignContext] (par : S.Params)
    (kind : S.KeyKind) (sk : S.SecretKey) :
    QueryImpl (SigningSpec S) (StateT (List (S.SignContext × S.Message)) ProbComp) :=
  fun (ctx, m) => do
    let answered ← get
    -- A stateful key signs at most once in each context:
    -- - the oracle refuses a query whose context it already signed in;
    -- - it records nothing for a refused query.
    --
    -- A stateless key signs every query, so its oracle never refuses.
    if S.stateful kind && answered.any (·.1 == ctx) then
      return none
    else
      -- Otherwise it signs, and records the query as answered.
      set (answered ++ [(ctx, m)])
      return some (S.sign par sk ctx m)

/-- The unforgeability game for an honest key of a given kind, in the chosen-key model.

One key is honest, and the adversary chooses every other key.

It departs from the paper in three ways:
- the forgery is a list of claims, because signers may sign different messages and contexts;
- a stateful key signs at most once in each context, and freshness is per context and message;
- the parameters are fixed once for the scheme, where the paper draws them at random. -/
noncomputable def unforgeabilityGame (S : Scheme) [DecidableEq S.PublicKey]
    [DecidableEq S.SignContext] [DecidableEq S.Message] (kind : S.KeyKind)
    [SampleableType (S.KeyGenInput kind)] (A : Adversary S) : ProbComp Bool := do
  -- Step 1: read the public parameters once, and pass the same value to every algorithm.
  let par := S.setup
  -- Step 2: draw the input of key generation for the kind uniformly, such as a uniform seed.
  --
  -- The kind is a parameter, so a security bound holds for each kind on its own.
  let input ← $ᵗ S.KeyGenInput kind
  -- Step 3: generate the honest key pair.
  let (pk, sk) := S.gen par kind input
  -- Step 4: run the adversary on the parameters and the honest public key:
  -- - its random coins pass through unchanged;
  -- - its signing queries go to the honest signer, which starts with no answered query.
  let ((claims, σ), answered) ←
    (simulateQ (QueryImpl.ofLift unifSpec
        (StateT (List (S.SignContext × S.Message)) ProbComp) + signingOracle S par kind sk)
      (A.run par pk)).run []
  -- A claim is fresh when the oracle never signed its message in its context:
  -- - a signature on the same message in another context does not make it stale;
  -- - a query the oracle refused does not make it stale either.
  let fresh (ctx : S.SignContext) (m : S.Message) : Bool := !answered.contains (ctx, m)
  -- Step 5: the adversary wins when two conditions hold:
  -- - the signature verifies for its claims;
  -- - one claim pairs the honest public key with a fresh context and message.
  return S.verify par claims σ && claims.any fun (key, ctx, m) => key == pk && fresh ctx m

/-- The advantage of an adversary: the probability that it wins the unforgeability game.

The adversary is not bounded in time, so a security theorem bounds it by a reduction. -/
noncomputable def unforgeabilityAdvantage (S : Scheme) [DecidableEq S.PublicKey]
    [DecidableEq S.SignContext] [DecidableEq S.Message] (kind : S.KeyKind)
    [SampleableType (S.KeyGenInput kind)] (A : Adversary S) : ℝ≥0∞ :=
  Pr{let won ← unforgeabilityGame S kind A}[won = true]

end EthLib.Cryptography.Aggregation
