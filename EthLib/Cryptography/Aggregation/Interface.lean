module

/-!
# Signature aggregation

The model is inspired by Definition 8 of [Hofheinz et al.](https://eprint.iacr.org/2026/723).
-/

@[expose] public section

namespace EthLib.Cryptography.Aggregation

/-- A claim: a statement that a key signed a message. -/
inductive Claim (PublicKey Epoch Message : Type) where
  /-- A stateless key, such as a SPHINCS+ key, signed a message. -/
  | stateless (pk : PublicKey) (m : Message)
  /-- An epoch-based key, such as an XMSS key, signed a message in an epoch. -/
  | epochBased (pk : PublicKey) (epoch : Epoch) (m : Message)
  deriving DecidableEq

namespace Claim

variable {PublicKey Epoch Message : Type}

/-- The public key that a claim names. -/
def publicKey : Claim PublicKey Epoch Message → PublicKey
  | stateless pk _ => pk
  | epochBased pk _ _ => pk

/-- The epoch of a claim, or nothing for a claim of a stateless key. -/
def epoch? : Claim PublicKey Epoch Message → Option Epoch
  | stateless _ _ => none
  | epochBased _ epoch _ => some epoch

end Claim

/-- A signature aggregation scheme over stateless and epoch-based keys.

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
  /-- The epochs of an epoch-based key's lifetime.

  Every epoch is valid, so signing for an epoch cannot fail. -/
  Epoch : Type
  /-- The seeds of stateless key generation.

  Every seed is valid, so key generation cannot fail. -/
  StatelessSeed : Type
  /-- The seeds of epoch-based key generation.

  Every seed is valid, so key generation cannot fail. -/
  EpochSeed : Type
  /-- The signatures:
  - a fresh signature covers one claim;
  - an aggregate covers the claims of everything it combines. -/
  Signature : Type
  /-- The public parameters, fixed once for the scheme.

  The paper draws them at random; a transparent proof system needs no such draw. -/
  setup : Params
  /-- Generates a stateless key pair from a seed. -/
  genStateless : Params → StatelessSeed → PublicKey × SecretKey
  /-- Generates an epoch-based key pair from a seed. -/
  genEpochBased : Params → EpochSeed → PublicKey × SecretKey
  /-- Signs a message under a stateless secret key.

  The key may sign any number of messages. -/
  signStateless : Params → SecretKey → Message → Signature
  /-- Signs a message under an epoch-based secret key, for an epoch.

  The key must sign at most once in each epoch: a second signature can leak its secret. -/
  signForEpoch : Params → SecretKey → Epoch → Message → Signature
  /-- Combines signatures into one, each given with the claims it covers:
  - an input may itself be an aggregate, so aggregates nest to any depth;
  - two inputs may cover the same claim;
  - aggregation is deterministic. -/
  aggregate : Params → List (List (Claim PublicKey Epoch Message) × Signature) → Signature
  /-- Checks a signature against the claims it covers.

  A claim of the wrong kind on an honest key must not verify:
  - a stateless claim on an epoch-based key would escape the one-signature-per-epoch rule;
  - the unforgeability games count such a claim as a forgery. -/
  verify : Params → List (Claim PublicKey Epoch Message) → Signature → Bool

/-- The claims of a scheme. -/
abbrev Scheme.Claim (S : Scheme) : Type :=
  Aggregation.Claim S.PublicKey S.Epoch S.Message

end EthLib.Cryptography.Aggregation
