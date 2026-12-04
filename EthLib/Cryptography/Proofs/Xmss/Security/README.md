# leanXMSS security proof

This directory proves that leanXMSS, as EthLib computes it, is strongly unforgeable in the random oracle model, with the classical bound `q / 2^127` below.
Strong unforgeability means that an adversary who sees signatures of messages of its choice cannot produce any new valid pair of message and signature, not even a second signature of a message already signed.
The random oracle model treats the hash as an ideal random function that everyone, adversary included, can only query.
The theorem bounds the adversary's success by the number of those queries:

```text
    for every q >= 1 and every adversary whose real game makes at most q hash calls:
    Pr[strong forgery] <= q / 2^127
```

Here `q` counts every hash call of the game in the worst run, not only the adversary's.
Key generation alone makes about `2^23.7` calls, and a signing request can make more than `2^32`, one per randomizer trial.
A request that builds a bottom tree searches twice, so it can make more than `2^33`.
So the bound is never below about `2^-103.3`.
A budget that charges each signing request its calls on every path adds more than `2^-95` to the bound for each request.
For all `2^32` signatures of the key that budget exceeds `2^64`, so the bound it gives over the key's lifetime is above `2^-63`.
A run of positive probability makes every search try all its trials, so no budget of a smaller order applies to an adversary that makes all its requests.
The [comparison in `SOUNDNESS.md`](../../../../../SOUNDNESS.md#budgets-of-the-hash-based-signature-theorems) lists the bounds whose budget counts only the adversary's own calls.

The real game runs EthLib's own algorithms, with the hash a query to the random oracle, and its signer keeps its key across requests.
The theorem about it is `XmssSecurity.Bridge.realGame_security` (`XmssSecurity/Proof/Bridge/Security.lean`).
`Proofs/Xmss/Unforgeability.lean` proves that EthLib's game is that real game, and states the bound as `Unforgeability.unforgeable`.
The statement uses only EthLib's definitions of the scheme.

## The route

The proof does not reason about EthLib's algorithms all at once.
It first moves from EthLib's real game to a simpler model of the scheme, then bounds the adversary in that model.
The directories follow that route:

| Path | Content |
| --- | --- |
| `XmssSecurity/Proof/Bridge/` | EthLib's real game, step by step, to the model's game |
| `Fresh/` | the model's game for an adversary with `q` hash queries of its own: `(2q + 344) / 2^128` |
| `XmssSecurity/VerifierReserve/` | the model's game for a budget of `r` calls after key generation: `0` below `172`, else `r / 2^127` |
| `XmssSecurity/Scheme.lean` | the model: leanXMSS with precomputed keys |

`Fresh/Main.lean` proves the own-query bound, `XmssSecurity.Fresh.forgeAdvantage_le_of_adversaryBound`.
An accepting verification makes exactly `172` calls, so a budget after key generation leaves the adversary at most `r - 172` of its own (`XmssSecurity/VerifierReserve/`).
The modules of `XmssSecurity/Proof/` that the bridge does not import are an earlier proof of the model's bound, and no public theorem uses them.

The model is a device of the proof, not a second statement.
It holds every chain value and node in a table, so its signer makes only the calls an adversary can learn from.
Its hashes and its verifier are EthLib's, run with the oracle on the bytes of the model's values, so each hash and the verification have exactly one definition.
The hashes are EthLib's `messageDigest`, `chainStep`, `otsLeafHash` and `nodeHash`, and the verifier is EthLib's `verifyWith`.

`XmssSecurity/Translate.lean` names the oracle input each hash makes (`Concrete.encodingHash_eq` and the others), and the proof reasons about those inputs.
The same file proves that EthLib's chain walks and path climbs make the model's calls, call for call.
The `Bridge/` files then apply it to EthLib's algorithms directly, one step per file:

- `SchemeSeed` replaces the seed hash `S = H("leanXMSS" | S_0)` by a uniform `S`, at the cost of one guess of `S_0` per call.
- `Derivation` and `Program` answer every input that contains `S` from a table drawn up front.
- `Real` shows that EthLib's key generation from `S` makes `K = 13,434,881` calls and erases to the model's key.
- `Signer` shows that EthLib's signer, with a key the prepared cache knows, erases to the model's table signer.
- `Game`, `Reduction`, `Seed` and `Model` carry the rest of the game, then reach the model's game.
- `Security` states the bound.

The argument, its units and its two lanes are explained in leanerVM's [`lean_xmss/README.md`](https://github.com/Verified-zkEVM/leanerVM/blob/c27abd774a274f745921dc1dd14a6a2c1728c3de/lean_xmss/README.md), from the section "The random-oracle step".

## Source

The proof is adapted from [Verified-zkEVM/leanerVM](https://github.com/Verified-zkEVM/leanerVM) at commit [`c27abd774a274f745921dc1dd14a6a2c1728c3de`](https://github.com/Verified-zkEVM/leanerVM/tree/c27abd774a274f745921dc1dd14a6a2c1728c3de/lean_xmss), branch `mumbai`, directory `lean_xmss/XmssSecurity/`.
The scheme it is about is EthLib's leanXMSS, in `EthLib/Cryptography/Xmss/`.

## License

These files are under CC0, like the rest of EthLib (`LICENSE` at the root).
leanerVM ships them under MIT or Apache-2.0, and their copyright holder, leanEthereum, releases them to EthLib under CC0.

## What changed here

leanerVM proves the bound for its own copy of leanXMSS, `LeanXmss` (`Statement/LeanXmss.lean`, `lean_xmss/LeanXmss/`).
Here that copy is gone, so that the theorem is about the code EthLib runs.
The changes that follow from this are:

- `Statement/`, `lean_xmss/LeanXmss/`, `lean_xmss/LeanXmss.lean` and `XmssSecurity/Proof/Bridge/Translate.lean` are not copied.
- The model's hashes and verifier are EthLib's.
  The eight hashes of `Scheme.lean`, from `encodingHash` to `topNodeHash`, are EthLib's `messageDigest`, `chainStep`, `otsLeafHash` and `nodeHash` of either layer.
  `Concrete.verify`, `Concrete.verifyAfterLeaf` and `Concrete.verifyTop` are EthLib's `verifyWith`, `fold` and top-layer `layerRoot`.
  Both read the model's values through the byte conversions (`XmssSecurity/Convert.lean`).
  leanerVM's bodies of these definitions are theorems here (`Concrete.encodingHash_eq`, `Concrete.verify_eq` and the others, in `XmssSecurity/Translate.lean`), and the proof rewrites with them where leanerVM unfolds the definitions, often through the `tweakable_hashes` tactic.
  The model's types and hash inputs move to `XmssSecurity/Types.lean`, so the conversions can come before the model.
- `Bridge/Real.lean`, `Bridge/Signer.lean` and `Bridge/Game.lean` are rewritten to reason about EthLib's `keyGenWith`, `signWith` and `verifyWith`.
  EthLib's signer keeps its key, so the game after key generation is a simulation with a state.
  A key the prepared cache knows keeps that property after each request (`KeyResolves`), and `Deterministic/KeyedErasure.lean` carries each request's erasure to the whole run.
- `Bridge/Derivation.lean` names its inputs by the model's byte layout.
- `Bridge/SchemeSeed.lean`, `Reduction.lean`, `Seed.lean`, `Model.lean` and `Security.lean` take EthLib's adversary and state the real game (`realGame`) directly.
- The codeword count of `LeanXmss/Code.lean`, which `Proof/Scan/Card.lean` needs, is not copied.
  `XmssSecurity/Code.lean` reads it from the size of the code that `Proofs/Xmss/CodeSize.lean` proves.
- The Lean documentation follows EthLib's rules for doc comments: one sentence per line, at most 100 characters, and ASCII math.

leanerVM also proves the theorem in the random-permutation model, where Keccak-256 is a sponge over a random permutation.
That part is left out: `lean_xmss/XmssSecurity/Rpm.lean`, leanerVM's `common/` and the test target `lean_xmss/XmssSecurity/Tests/` are not copied.
Declarations the theorem does not use are removed too, about 1,600 lines, among them the model's own statement of security and its own seeded scheme.

The remaining changes adapt the proof to the versions of Lean, VCVio and EthLib used here:

- leanerVM builds with Lean v4.34.1 and VCVio `afa6593f`, while EthLib builds with Lean v4.36.0 and VCVio `de1c84d`, on the same Mathlib as EthLib.
- On Lean v4.35.0, unfolding `RevealProbeOracleSimulation.tableHits` at a concrete index type makes Lean evaluate its decision procedure over every index, past 30 GB of memory.
  So `XmssSecurity/Proof/RevealProbeOracleSimulation.lean` gains `tableHits_eq_true_iff` and `tableHits_eq_false_iff`, proved at a generic index type, and `CappedGlobalChainHighLocalCoupling.lean`, `CappedGlobalChainHighCoverage.lean` and `CappedGlobalChainHighReplay.lean` rewrite with them instead of unfolding.
- In the PolyFun that this VCVio pins, membership in the support of `pure x` is no longer equality with `x` by definition.
  So `CappedGlobalChainHighReplay.lean`, `CappedGlobalChainHighCoverage.lean` and `CappedExactFirstLaneTransportReduction.lean` rewrite with `mem_support_pure_iff` before they substitute a result.
- `lake exe check-decls` rejects `opaque` declarations, which the kernel cannot unfold.
  So the four sampling instances `randomizerOutputsSampleableType` (`Deterministic/TableSigner.lean`), `bottomSampleable`, `topOtsSampleable` and `topRndSampleable` (`Bridge/Program.lean`) are `@[irreducible] noncomputable def` instead.
- leanSPHINCS uses the same random oracle, and neither scheme imports the other.
  So the oracle, its inputs and answers, the truncation of an answer and the byte encoding `bytesLE` move to `Proofs/HashSig/Oracle.lean` and `Proofs/HashSig/Bytes.lean`.
  `XmssSecurity/Types.lean` and `XmssSecurity/Proof/RandomOracle.lean` export them under their old names, so the proof keeps them.
  `XmssSecurity/Proof/EvalDistEq.lean` moves to `Proofs/EvalDistEq.lean`, because other proofs use it as well.
