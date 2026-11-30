module

/-!
# Signature aggregation

The model is inspired by Definition 8 of [Hofheinz et al.](https://eprint.iacr.org/2026/723).

The paper aggregates signatures on one common message; here each signer signs its own message.
-/

@[expose] public section

namespace EthLib.Cryptography.Aggregation

/-- A claim: a public key, a context and a message that the key signed in that context. -/
abbrev Claim (PublicKey SignContext Message : Type) : Type :=
  PublicKey × SignContext × Message

/-- A signature aggregation scheme: a signature scheme with a way to combine its signatures. -/
structure Scheme where
  /-- The public parameters, which every algorithm reads. -/
  Params : Type
  /-- The public keys. -/
  PublicKey : Type
  /-- The secret keys. -/
  SecretKey : Type
  /-- The messages. -/
  Message : Type
  /-- The contexts in which a key signs, such as the epochs of a key's lifetime.

  A signature binds its context, so a verifier reads the context as part of the claim. -/
  SignContext : Type
  /-- The kinds of keys:
  - a scheme with one kind of key, such as XMSS alone, has a single kind;
  - a scheme that mixes XMSS and SPHINCS+ keys has one kind for each. -/
  KeyKind : Type
  /-- The inputs of key generation for each kind of key, such as seeds of the right length.

  Every input is valid, so key generation cannot fail. -/
  KeyGenInput : KeyKind → Type
  /-- The signatures, each covering a list of claims:
  - a fresh signature covers one claim;
  - an aggregate covers the claims of everything it combines. -/
  Signature : Type
  /-- The public parameters, fixed once for the scheme.

  The paper draws them at random; a transparent proof system needs no such draw. -/
  setup : Params
  /-- Whether a key of a kind may sign at most once in each context:
  - an epoch-based key, such as an XMSS key, is stateful;
  - a stateless key, such as a SPHINCS+ key, is not.

  A stateful key that signs twice in one context can leak its secret. -/
  stateful : KeyKind → Bool
  /-- Generates a key pair of a kind from its input.

  The input carries all the randomness of key generation. -/
  gen : Params → (kind : KeyKind) → KeyGenInput kind → PublicKey × SecretKey
  /-- Signs a message under a secret key in a context.

  The signature covers one claim, and signing is deterministic. -/
  sign : Params → SecretKey → SignContext → Message → Signature
  /-- Combines signatures into one, each given with the claims it covers:
  - an input may itself be an aggregate, so aggregates nest to any depth;
  - two inputs may cover the same claim;
  - aggregation is deterministic. -/
  aggregate : Params → List (List (Claim PublicKey SignContext Message) × Signature) → Signature
  /-- Checks a signature against the claims it covers.

  It reads only the claims and the signature, never how the signature was built. -/
  verify : Params → List (Claim PublicKey SignContext Message) → Signature → Bool

/-- The claims of a scheme. -/
abbrev Scheme.Claim (S : Scheme) : Type :=
  Aggregation.Claim S.PublicKey S.SignContext S.Message

end EthLib.Cryptography.Aggregation
