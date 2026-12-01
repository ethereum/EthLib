module

/-!
# Signature aggregation

The model is inspired by Definition 8 of [Hofheinz et al.](https://eprint.iacr.org/2026/723).
-/

@[expose] public section

namespace EthLib.Cryptography.Aggregation

/-- A claim: a statement that a key signed a message. -/
inductive Claim (PublicKey Context Message : Type) where
  /-- A stateless key, such as a SPHINCS+ key, signed a message. -/
  | stateless (pk : PublicKey) (m : Message)

  /-- A stateful key, such as an XMSS key, signed a message in a context. -/
  | stateful (pk : PublicKey) (ctx : Context) (m : Message)
  deriving DecidableEq

namespace Claim

variable {PublicKey Context Message : Type}

/-- The public key that a claim names. -/
def publicKey : Claim PublicKey Context Message → PublicKey
  | stateless pk _ => pk
  | stateful pk _ _ => pk

/-- The context of a claim, or nothing for a claim of a stateless key. -/
def context? : Claim PublicKey Context Message → Option Context
  | stateless _ _ => none
  | stateful _ ctx _ => some ctx

end Claim

/-- A signature aggregation scheme over stateless and stateful keys.

One verifier checks every signature, fresh or aggregated, against the claims it covers. -/
structure Scheme where
  /-- The public parameters, which every algorithm reads. -/
  Params : Type

  /-- The public keys of both kinds. -/
  PublicKey : Type

  /-- The secret keys of both kinds. -/
  SecretKey : Type

  /-- The messages. -/
  Message : Type

  /-- The contexts in which a stateful key signs, such as the epochs of an XMSS key's lifetime.

  Every context is valid, so signing in a context cannot fail. -/
  Context : Type

  /-- The seeds of key generation, for both kinds of keys.

  Every seed is valid, so key generation cannot fail. -/
  Seed : Type

  /-- The signatures:
  - a fresh signature covers one claim;
  - an aggregate covers the claims of everything it combines. -/
  Signature : Type

  /-- The public parameters, fixed once for the scheme.

  The paper draws them at random; a transparent proof system needs no such draw. -/
  setup : Params

  /-- Generates a stateless key pair from a seed. -/
  genStateless : Params → Seed → PublicKey × SecretKey

  /-- Generates a stateful key pair from a seed. -/
  genStateful : Params → Seed → PublicKey × SecretKey

  /-- Signs a message under a stateless secret key.

  The key may sign any number of messages. -/
  signStateless : Params → SecretKey → Message → Signature

  /-- Signs a message under a stateful secret key, in a context.

  The key must sign at most once in each context: a second signature can leak its secret. -/
  signStateful : Params → SecretKey → Context → Message → Signature

  /-- Combines signatures into one, each given with the claims it covers:
  - an input may itself be an aggregate, so aggregates nest to any depth;
  - two inputs may cover the same claim;
  - aggregation is deterministic. -/
  aggregate : Params → List (List (Claim PublicKey Context Message) × Signature) → Signature

  /-- Checks a signature against the claims it covers.

  A claim of the wrong kind on an honest key must not verify:
  - a stateless claim on a stateful key would escape the one-signature-per-context rule;
  - the unforgeability games count such a claim as a forgery. -/
  verify : Params → List (Claim PublicKey Context Message) → Signature → Bool

/-- The claims of a scheme. -/
abbrev Scheme.Claim (S : Scheme) : Type :=
  Aggregation.Claim S.PublicKey S.Context S.Message

end EthLib.Cryptography.Aggregation
