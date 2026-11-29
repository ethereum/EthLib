# leanSPHINCS security proof

This directory holds a proof that leanSPHINCS is strongly unforgeable in the random oracle model.
Strong unforgeability means that an adversary who sees signatures of messages of its choice cannot produce a new valid pair of message and signature.
This includes a second signature of a message already signed.
The random oracle model treats the hash as an ideal random function that everyone, the adversary included, can only query.

`Unforgeability.Bridge.unforgeable` (`Proofs/Sphincs/Unforgeability.lean`) states the result for EthLib's leanSPHINCS.
For one key, an adversary whose game makes at most `q >= 1` hash calls forges with probability at most `q / 2^127`.
A run with more than `2^30` signing requests loses.
The count `q` includes the calls of key generation, of the signer and of the final verification.
The [comparison in `SOUNDNESS.md`](../../../../../SOUNDNESS.md#budgets-of-the-hash-based-signature-theorems) lists the bounds whose budget counts only the adversary's own calls.

The proof is a port.
This directory holds the whole proof about the model of the scheme.
`SphincsSecurity/Main.lean` states its theorem: in the model's game, an adversary whose runs make at most `q >= 1` hash calls forges with probability at most `q / 2^127`.
The model's game allows up to 1,182,000,000 signing requests.
The bridge in `Proofs/Sphincs/Unforgeability/Bridge/` carries the theorem over to EthLib's leanSPHINCS, in `Proofs/Sphincs/Unforgeability.lean`.

## The model

The proof does not reason about EthLib's algorithms directly.
It reasons about a model of leanSPHINCS: a functional description of key generation, signing and verification, with every hash a query to the random oracle.
The model is generic over a class of parameters.
They are the height of the key, its layers, the shape of the FORS forest and the cap on signatures.
The configuration that the proof uses has three layers of heights 10, 8 and 8, and a FORS forest of 24 trees of height 10.

`SphincsSecurity/Scheme.lean` defines the model.
Its hash inputs are byte lists, and its hash outputs are 256-bit vectors.
Its oracle world is a uniform sampler together with a hash oracle from byte lists to 256-bit outputs.
`SphincsSecurity/Statement.lean` defines the model's unforgeability game, and what it means for that game to have a given number of bits of classical security.
The files in `SphincsSecurity/Scheme/` prove facts about the model.
These facts cover the byte layout of its hash inputs, the encoding of digests and the recovery of public values from a signature.
They also cover correctness, the search for a valid encoding and the cost of a verification.

The files in `SphincsSecurity/Base/` prove probability bounds that do not mention the scheme.
They bound potentials of independent disclosures, and they bound tails with Chernoff and Poisson estimates.
`Base/Prelude.lean` holds generic lemmas about counted queries and uniform tables.

The files in `SphincsSecurity/Seed/` prepare the step that removes the hidden key seed from the game.
`Seed/Model.lean` describes the hash outputs that key generation derives from the seed, and the cache that programs them.
`Seed/Coupling.lean` proves that sampling these outputs and programming them into the cache before a computation leaves its distribution unchanged.

The other directories hold the game hops and the bounds.
`Classification/` gives the structural facts about signatures that the graph and the forgery classification share.
`Forgery/` describes what an accepted forgery must contain, and `RefinedForgery/` gives the extra events used for small budgets.
`HiddenOracle/` defines the hidden rows, their reveals and their hash costs.
`GraphView/`, `LazyRun/` and `ScanSigner/` analyse the signer's hash calls and the run that samples hidden values only when read.
`PreparedRun/` connects that run to the stopped experiment and the potentials that bound its win.
`Reduction/` moves the oracle and the seeds out of the game.
`Reduction/SeedElimination.lean` bounds the advantage by any bound on the win probability of a game without seeds, plus `3 q / 2^256`.
The extra term covers a hash call that names a hidden key value: the secret seed, or the PRF key `SK.prf` in a randomizer derivation.
The proof gives `2 q / 2^256`, and the statement keeps the slack of `3 q / 2^256` that its consumers use.
That proof is generic in how the signer reads the hash: its counted form charges each call, and its honest form reads each call for free.
`Reduction/AdversaryCount.lean` and `Reduction/AdversarySeed.lean` apply it to the honest signer.
There the budget counts only key generation, the adversary's own hash calls and the verification's.
So the extra term is `2 (keygenHashCost + q + V) / 2^256`, where `q` counts only the adversary's calls.
`CoverBound/` and `CoverPotential/` bound the chance that a forgery covers every FORS tree.
`SmallBudget/` and `LargeBudget/` bound the win for small and for large hash budgets.
`Certificates/` holds the numeric certificates of the configuration, which the kernel checks in exact rational arithmetic.
It also holds the closing argument that turns them into the theorem.
`Configurations.lean` proves, for the configuration of the proof, the size of a serialized signature and the cost of a verification.

The bridge in `Proofs/Sphincs/Unforgeability/Bridge/` connects the model to EthLib's leanSPHINCS, in `EthLib/Cryptography/Sphincs/`.
The model's signer signs the layers of the hypertree from the bottom up, as EthLib's signer does.
Both stop at the first layer whose counter search fails, so they reach the same layers.
Some hash calls are made by EthLib and not by the model, or the other way round.
The bridge compares the two signers under each fixed answer function, where every call is a value.
Under each such function, a signing request costs the model at most what it costs EthLib.
So a budget of `q` hash calls against EthLib is a budget of `q` against the model, and the bound `q / 2^127` holds for EthLib.

## Source

The proof is adapted from [leanEthereum/leanVM](https://github.com/leanEthereum/leanVM) at commit [`5e3ade21d339a45e1b3b0dba97ad9300ab50e49b`](https://github.com/leanEthereum/leanVM/tree/5e3ade21d339a45e1b3b0dba97ad9300ab50e49b/formal/lean_sphincs), directory `formal/lean_sphincs/`.
That commit merged [leanVM#662](https://github.com/leanEthereum/leanVM/pull/662), "leanSphincs closer to FIPS205", into `main`.
The pull request moves the scheme to the hash layout of FIPS 205.
EthLib first ported the proof from commit `1753fde3ee06e534db39487c88a13e29d4ed05bf`, and then applied the changes between the two commits.

## License

These files are under CC0, like the rest of EthLib (`LICENSE` at the root).
leanVM ships them under MIT or Apache-2.0, and their copyright holder, leanEthereum, releases them to EthLib under CC0.

## What changed here

leanVM builds the proof with Lean v4.31.0, Mathlib `fabf563a` and VCVio `cbd4144b`.
EthLib builds with Lean v4.36.0, VCVio `de1c84d` and the Mathlib that this VCVio uses.
The changes that follow from this are:

- VCVio now gives the distribution of a computation as a Mathlib measure, not as a sub-probability mass function.
  So a statement that two computations have the same distribution now says that they are equal in distribution.
  This means that every event has the same probability under both.
  The lemmas about uniform samples, events and sums of point masses use the new names of VCVio.
- VCVio's query cache is now a structure, not a function, so a cache is built and read through its constructor and its lookup.
- The modules use Lean's module system, as all of EthLib does.
  VCVio's tracing, logging and cost-writer handlers are built on PolyFun's trace handlers, which are not exposed to importers.
  So the statements that leanVM proves by unfolding these handlers are proved here with their simp lemmas.
  These are two statements about the hash trace of a computation, and seven about hash calls and costs in `GraphView/HashCalls.lean`, `GraphView/CountedGame.lean` and `Scheme/VerificationCost.lean`.
- On Lean v4.35.0 the simplifier does not read the length of a byte encoding of a fixed-width digest through the width's arithmetic.
  `Scheme/Bytes.lean` gains lemmas for the lengths of the byte widths that the model uses.
  So five files set the option that lets definitional unfolding cross reducibility boundaries, where leanVM does not, and each says why in a comment.
  Seventeen other files keep that option from leanVM.
  Two of them, `GraphView/Coordinates.lean` and `Seed/Coupling.lean`, say why in a comment, and the other fifteen do not.
- `Scheme/Uniform.lean` gains a lemma: the first coordinate of a uniform pair is uniform.
- The Mathlib that EthLib uses has no uniform probability mass function of a finite type.
  So `Base/Prelude.lean` and `LazyRun/Resample.lean` state their lemmas about uniform products, pairs and tables for uniform samples, as equalities in distribution.
- The fixed-function worlds of the reduction answer hash queries from a fixed function and make private draws.
  leanVM runs them in Mathlib's probability mass functions, and the Mathlib that EthLib uses has no uniform one of a finite type.
  Here they are probabilistic computations, and a private draw is a query to the uniform oracle.
  Three of their lemmas then hold as equalities of computations, which is stronger than the equalities of distributions of the source.
  The third is in `Reduction/SeedElimination.lean`.
  A lemma says that handlers with equal distributions give simulations with equal distributions.
  It now takes only handlers into probabilistic computations, the only handlers that the proof uses.
- `Base/Domination.lean` and `Base/Virtual.lean` import the parts of Mathlib that they use instead of all of Mathlib.
  A file that imports all of Mathlib needs more memory than EthLib's limit per file.
- `HiddenOracle/Reveal.lean` states that revealing a coordinate commutes with sampling the rest of a uniform table as an equality in distribution.
- `lake exe check-decls` rejects `opaque` declarations, so the sampling instances of `Seed/Model.lean`, `GraphView/Sampling.lean` and `GraphView/HiddenSampling.lean` are irreducible definitions instead.
- leanXMSS uses the same random oracle, and neither scheme imports the other.
  So the oracle, its inputs and answers and the truncation of an answer come from `Proofs/HashSig/Oracle.lean`.
  `Scheme.lean` exports them under their old names, so the proof keeps them.
- No file raises the heartbeat limit.
  leanVM raises it in eight files, among them `Scheme/Correctness.lean`, `Scheme/Recovery.lean` and `Certificates/H26.lean`.
  Here their proofs fit the default limit.
- Arguments that the simplifier does not use, deprecated lemma names and unused section variables are removed, so the files build without warnings.

The other changes are names and documentation:

- The root namespace `FORS` is renamed `SphincsSecurity`, because in EthLib FORS names a part of the scheme, not the whole proof.
- The Lean documentation follows EthLib's rules for doc comments: one sentence per line, at most 100 characters, no declaration names, and ASCII math.
