# VRF tree

A verifiable random function (VRF) gives one random-looking output per input, together with a proof that anyone can check.
What makes it useful is that each output is fixed before it is revealed, and the holder cannot change it afterwards.

The VRF tree is a hash-based VRF over `2^32` indices.
Its holder commits to one 32-byte secret per index, by placing the secrets as the leaves of a Merkle tree of height 32 and publishing the root.
Opening index `i` reveals secret `i` together with its path to the root, and the output at `i` is a hash of the index and that secret.
Since the root fixes every leaf, it fixes one output per index before any index is opened.

```text
    output_i = keccak256(PQ_VRF_OUTPUT | LE32(i) | s_i)
```

## Source

This module is the specification of the VRF tree.
The hash is Keccak-256, as in [FIPS 202](https://csrc.nist.gov/pubs/fips/202/final) but with Keccak's original padding (`EthLib/Cryptography/Hash/Keccak.lean`).
A VRF is defined in [Micali, Rabin and Vadhan, "Verifiable Random Functions", FOCS 1999](https://doi.org/10.1109/SFFCS.1999.814584) by three properties: provability, uniqueness and pseudorandomness.
The proofs here cover the first two.

## Use in EIP-8450

[EIP-8450](https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-8450.md#cryptographic-helpers) registers the root of a VRF tree for each validator.
It specifies the interface `vrf.Verify(root, index, opening)`, which returns the output at the index or nothing, and leaves its calls to a later fork.
It specifies that interface and the properties it relies on, not the construction, and this module keeps the interface.
Its rationale ([Two keys per validator](https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-8450.md#two-keys-per-validator)) says that the root fixes one output per index at registration, before the validator knows its inputs.
That holds, but the holder chose those outputs.
So a fork that selects with them must mix them, as [The holder chooses the outputs](#the-holder-chooses-the-outputs) explains.

## Operations

The module offers five groups of operations:

- `verify` (`Verify.lean`) returns the output at an index, or nothing.
- `verifyBytes` (`Serialization.lean`) does the same over bytes, and rejects a malformed root, opening or index.
- `root` and `opening` (`KeyGen.lean`) build the tree and open it, from any function that gives the secret of each index.
- `keyGen`, `prove` and `evaluate` (`KeyGen.lean`) do the same from one 32-byte seed.
- `mixOutput` (`Hash.lean`) mixes an output with randomness, for a selection (see [The holder chooses the outputs](#the-holder-chooses-the-outputs)).

The tree is the Merkle tree of [`EthLib.Cryptography.Merkle`](../Merkle/), with the VRF's node hash at every position.
Its two guarantees, completeness and binding, are proved there, and the proofs about the VRF build on them.

## Key generation

Storing `2^32` secrets of 32 bytes each would take 128 GiB, so the holder stores a single seed instead.
The seed is 32 uniformly random bytes, kept secret, and each leaf secret is derived from it:

```text
    s_i = keccak256(PQ_VRF_SECRET | seed | LE32(i))
```

Here `PQ_VRF_SECRET` is a fixed prefix and `LE32(i)` is the index on 4 bytes, little-endian.
Keyed by the seed and separated from the other hash inputs by its prefix, Keccak-256 acts as a pseudorandom function of the index.
The holder recomputes a secret, or a whole subtree, when it opens an index.

Verification never reads the seed, so this derivation is not consensus-critical.
It is specified anyway, so that every implementation rebuilds the same tree from the same seed.

## The holder chooses the outputs

Verification cannot tell a tree built from a seed from a tree whose secrets the holder chose.
So a dishonest holder can pick every secret before it registers the root, and keep only secrets whose output it likes.

The output hashes the index with the secret, so one secret gives a different output at each index, unless Keccak-256 collides.
Placing one secret at all `2^32` leaves still gives a valid tree: each level has one node value, so the tree costs 33 Keccak-256 calls, and every index opens.
But each index then has its own output.
If Keccak-256 behaves as a random oracle, a secret with a good output at one index is no better than any other at another index.
Without the index, one secret found in about 256 tries would make every output start with a zero byte.

Binding the index does not stop the holder from choosing, though: it only makes the holder choose index by index.
A threshold that one output in `2^k` passes costs about `2^k` tries per index, so about `2^(32 + k)` Keccak-256 calls make every index pass.
For a threshold of one in 256, that is about `2^40` calls, well within reach.
And a holder needs only the indices that its protocol will actually use.

So the outputs are fixed once the root is registered, but the holder chose them.
A protocol that compares outputs with a threshold, as a lottery does, must not use them alone.
It must compare the mixed value instead, which hashes the output with randomness `r` that becomes known only after the root is registered:

```text
    mixed = keccak256(PQ_VRF_MIX | output_i | r)
```

The holder cannot choose secrets for an `r` that it does not know yet, so each mixed value is a fresh random value for it.
`prEvent_selected_le` (`Proofs/Vrf/Selection.lean`) proves this in the random oracle model, for a holder that chose all its secrets.

The theorem draws `r` uniformly, independently of the holder.
A protocol must provide such randomness, and that is a property of the protocol, not of this module.
If `r` was already known when the root was registered, the holder can grind its secrets against it.
For example, randomness taken from the finalized checkpoint does not change while the chain does not finalize, so a holder could grind against it until it changes.
A protocol should therefore mix in randomness that is new for each duty.
That randomness must also be beyond the holder's influence.
Randomness that its last contributor can bias, for example by withholding its contribution, is outside the theorem.

The mix does not read the holder's identity either.
Two validators that register the same root have the same outputs and the same mixed values, so a fork must handle copied roots, as EIP-8450's security considerations ask.

## What is proved

The proofs are in `EthLib/Cryptography/Proofs/Vrf/`.
Two of the three properties of Micali, Rabin and Vadhan are proved: provability and uniqueness.
The third, pseudorandomness, is not proved (see [What is not proved](#what-is-not-proved)).
A weaker property, unpredictability, is proved in the random oracle model.

*Provability* says that an honest holder can always convince a verifier.
The opening of an honest tree at index `i` verifies, and gives the output of secret `i` (`verify_opening`, `Verify.lean`).

*Uniqueness* says that the holder cannot convince a verifier of two different outputs.
Two openings that verify at one index under one root give the same output, or `findHashCollision` returns two different inputs with one Keccak-256 hash (`verify_unique`, `Verify.lean`).
Uniqueness holds for every root, including one the holder built to cheat.
Against an honest tree, every valid opening gives the honest output, or `findHashCollision` returns a collision with the honest opening (`verify_root_unique`).

Every hash with 32-byte outputs has collisions, so the theorem names the one these two openings hash.
The search reads only the index and the two openings.
It is an efficient algorithm, so the theorem is a security reduction: whoever finds two outputs at one index also finds a Keccak-256 collision.
The search makes at most 68 Keccak-256 calls, no more than verifying the two openings.
A theorem bounds the two checks by 68 calls (`extractOutputs_queryBound`), but the count of the search is read from the definitions.
The variant over a permutation (`collisionSearch`) hashes each leaf once instead of twice, so it makes at most 66 calls to the permutation (`isQueryBoundP_collisionSearch`).

In the random oracle model, two outputs at one index are unlikely (`prEvent_outputsWin_le_of_adversary`, `Uniqueness.lean`).
There Keccak-256 is a random oracle on byte strings, for the leaves, the nodes and the outputs.
An adversary makes at most `q` classical queries to it, then outputs a root, an index and two openings.
Both openings verify, with two different outputs, with probability at most `(q + 68)^2 / 2^256`.
The 68 counts the queries of the two checks: for each, the leaf, 32 nodes and the output.
With `q = 2^64`, that is below `2^-127`.
The experiment checks the openings with the check of the specification, with a query for each Keccak-256 call.
With Keccak-256 in place of the oracle, a win is exactly two openings that verify with two different outputs (`outputsWin_keccak256_iff`).

Over a uniform permutation, two outputs at one index are unlikely too (`prEvent_outputsWin_keccak256With_le`, `UniquenessPermutation.lean`).
There every hash is Keccak-256 with a uniform permutation of the `2^1600` states in place of Keccak-f[1600].
With Keccak-f[1600] itself, a win is exactly two openings that verify with two different outputs (`outputsWin_keccak256With_keccakF_iff`).
An adversary makes at most `q` classical queries to the permutation and its inverse, then outputs a root, an index and two openings.
Every input of the tree fits in one block, so the search turns a win into a collision of Keccak-256 on one block.
`keccak256_collisionAdvantage_le` bounds that collision, with `Q = q + 68` calls: the adversary's, the 66 of the search and the 2 of the collision game.
Both openings verify, with two different outputs, with probability at most `(Q (Q - 1) / 2 * 2^1344 + Q * 2^1088) / (2^1600 - Q)`.
That is about `Q (Q - 1) / 2^257 + Q / 2^512`, and with `q = 2^64` it is below `2^-128`.

A third statement, which is not one of those properties, says exactly what verification checks.
An opening verifies if and only if its path leads from its leaf to the root, and its output is the hash of its index and its secret (`verify_eq_some_iff`).

The output binds its index (`Verify.lean`).
Two outputs are equal only for one index and one secret, or their two output inputs, which differ, are a Keccak-256 collision (`outputHash_binding`).
So two openings that verify at two different indices, under any roots and even with one secret, give two different outputs, or their output inputs collide (`verify_index_binding`).
In the random oracle model, the outputs of one secret at distinct indices are also independent uniform values (`run_outputs_evalDistEq`, `OutputRandomOracle.lean`).
That holds for a secret and indices fixed before the oracle answers any of their output inputs.
Over a uniform permutation in place of Keccak-f[1600], events on two such outputs hold with the product chance, up to `2^-1600 + 6 / 2^512`, below `2^-509` (`prEvent_outputs_pair_keccak256With_le_add`, `OutputPermutation.lean`).
Over that permutation, an event on `n` such outputs holds with its chance for independent uniform values, up to `n (n - 1) / 2^1601 + (n^2 + n) / 2^512`, below `2^-447` (`prEvent_outputs_keccak256With_le_add`, `OutputPermutation.lean`).
Both bounds hold for a secret, the indices and the events, fixed before the permutation is drawn.
A secret hashed from a seed depends on the permutation, so neither of these two bounds covers it.

The binding and uniqueness guarantees hold for a tree built from a seed (`KeyGen.lean`).
That tree verifies at every index, with the output of that index's secret (`verify_prove`).
Every valid opening of it gives that output, or `findHashCollision` returns a collision with the honest opening (`verify_keyGen_unique`).
In the random oracle model, its outputs at distinct indices are also independent uniform values (`run_seedOutputs_evalDistEq`, `SeedOutputRandomOracle.lean`).
That holds for a seed and indices fixed before the oracle answers the output input of each index with its secret.
At an index whose secret the oracle has not answered yet, that covers the output inputs of the index with any secret.
From the empty cache, the outputs are also independent of the root that the oracle computes before them (`prEvent_rootOf_seedOutputs_and`, `SeedRootRandomOracle.lean`).
Over a uniform permutation, with the seed, distinct indices and the event fixed before the draw, an event on `n` outputs holds with its chance for independent uniform values, up to `2 n (2 n - 1) / 2^1601 + (4 n^2 + 2 n) / 2^512`, below `2^-445` (`prEvent_seedOutputs_keccak256With_le_add`, `SeedOutputPermutation.lean`).
An event on the root, fixed before the draw too, and one on those outputs hold with nearly a product chance (`prEvent_rootOf_seedOutputs_keccak256With_le_add`, `SeedRootPermutation.lean`).
The factors are the chance of the root event over the permutation and that of the output event for uniform values.
With `ε(N) = N (N - 1) / 2^1601 + (N^2 + N) / 2^512` and `R = 3 * 2^32 - 1`, the difference is at most `ε(R) + ε(R + 2 n)`.
That sum is below `2^-442` for every list of distinct indices, a figure computed from the bound that no theorem states.
The two events are separate: no theorem covers one event that reads both the root and the outputs, or the secrets and openings.

Uniqueness turns two outputs into a collision only if no two different kinds of hash input can be confused.
The proofs establish this domain separation (`Hash.lean`, `KeyGen.lean`).
The leaf, node, output and mix inputs are 43, 75, 49 and 74 bytes long, so no input of one of these kinds is an input of another.
The secret inputs of key generation are 49 bytes too, like the output inputs, but they start with `PQ_VRF_SECRET` where an output input starts with `PQ_VRF_OUTPUT`.
So no input of one kind is an input of another.
Each input determines its arguments, and each prefix is the ASCII string of its name.

An opening also travels as bytes (`Serialization.lean`).
Decoding succeeds exactly on strings of 1056 bytes, and on those strings encoding and decoding are inverse bijections.
Verification over bytes rejects a root that is not 32 bytes, an opening that is not 1056 bytes, and an index outside `[0, 2^32)`.

*Unpredictability* says that no one without a secret can guess its output before it is opened.
Three theorems prove it, in three games.
The first theorem (`Unpredictability.lean`) takes the challenge secret uniform, not derived from a seed.
It is the residual unpredictability of Micali, Rabin and Vadhan, §3.2, in their definition of a verifiable unpredictable function.
The hash is a random oracle, the secret at the challenge index is uniform, and the other secrets are any fixed values.
The adversary gets the root, queries the hash `q_H` times, and asks for `q_O` openings at other indices.
Its guess of the output at the challenge index is right with probability at most `(1 + 2 Q) / 2^256`, where `Q = q_H + (q_O + 1) 2^33` (`prEvent_guess_le`).
With `q_H = 2^64` and `q_O = 2^32`, that is below `2^-189`.
The game computes the root and the openings with the tree of the specification, with the hash as an oracle.

That theorem fixes the challenge index before the game, where Micali, Rabin and Vadhan let the adversary choose it.
A second theorem lets the adversary choose it (`prEvent_adaptiveGame_le`, `AdaptiveIndex.lean`).
There all `2^32` secrets are uniform, and the adversary may ask for the opening at any index.
It wins if it names an index whose opening it never asked for, and guesses the output there.
The proof splits a win by the index named, so its bound is `2^32` times the first: `2^32 (1 + 2 Q) / 2^256`.
With `q_H = 2^64` and `q_O = 2^32`, that is below `2^-157`.

A third theorem covers the secrets of key generation, derived from a uniform seed (`prEvent_seedGame_le`, `SeedSecrets.lean`).
Its game is the second one, with each secret the hash of its secret input under the seed.
The secrets act as independent uniform values until a hash query hits a secret input of the seed.
Such an input fixes the seed, so each hash query hits with probability at most `2^-256`.
The bound gains one term for it: `2^32 (1 + 2 Q) / 2^256 + Q / 2^256`.
With `q_H = 2^64` and `q_O = 2^32`, that is still below `2^-157`.
The game computes the root and the openings of the tree of a seed, with the hash as an oracle (`rootOf_secret`, `openingOf_secret`).

None of these theorems covers a holder who chooses its own secrets: such a holder can bias its outputs.

*A mixed selection* is what covers such a holder (`prEvent_selected_le`, `Selection.lean`).
The game is EthLib's own, and no paper defines it.
There the mix is a random oracle, and the tree hash is Keccak-256 itself.
With the mix of the specification in place of the oracle, the event is exactly the protocol's check (`selected_iff_mixOutput`).
The holder chooses every secret of its tree, and queries the mix at most `q` times before the randomness `r` is drawn.
Then `r` is uniform, and the holder opens any index of a set `I` fixed in advance, with any opening.
It is selected when the opening verifies and the mixed value of its output is in a target set `S`.
That happens with probability at most `|I| |S| / 2^256 + q / 2^256`, plus the chance that `findHashCollision` returns a collision with the honest opening at that index.
The first term is one fresh uniform value per allowed index, and the second is a mix query that already used `r`.
Here `q` counts every evaluation of the mix by the holder, including its own Keccak-256 calls on mix inputs, as the random oracle assumption requires.
No theorem bounds the third term with Keccak-256 itself, which this theorem takes as the tree hash.
With one index, `|S| = 2^200` (a selection of one in `2^56`) and `q = 2^64`, the first two terms are below `2^-55`.
The theorem does not cover a holder that registers a root without knowing a tree under it.
Nor does it cover randomness that the holder knows at registration or can bias.

A separate theorem bounds the same search in an experiment of its own, with the tree hash a random oracle (`prEvent_extractCollision_isSome_le_of_adversary`, `SelectionRandomOracle.lean`).
There Keccak-256 is a random oracle on byte strings, for the leaves and the nodes.
An adversary makes at most `q` classical queries to it, then outputs the secrets of a tree, an index and an opening.
The experiment builds the honest opening at that index, then runs the search on the two openings, with a query for each Keccak-256 call.
The search finds a pair with probability at most `(q + 2^33 + 64)^2 / 2^256`.
The `2^33 + 64` counts the queries of the experiment: at most `2^33 - 2` for the honest opening, 2 for the leaves and at most 64 for the search.
With `q = 2^64`, that is below `2^-127`.
Here `q` counts tree hash queries; it is not the `q` of mix queries above.
With Keccak-256 in place of the oracle, the search of the experiment is exactly `findHashCollision` on the opening and the honest opening (`extractCollision_keccak256`).
The adversary of this experiment outputs the secrets, the index and the opening directly, and no theorem turns a selection holder into such an adversary.
This bound and the bound on two outputs take the tree hash as a random oracle, so no theorem composes them with `prEvent_selected_le`.
Over a uniform permutation in place of Keccak-f[1600], an adversary makes at most `q` classical queries to the permutation and its inverse.
The search then finds a pair with probability at most `(Q (Q - 1) / 2 * 2^1344 + Q * 2^1088) / (2^1600 - Q)` for `Q = q + 2^33 + 66` (`prEvent_extractCollision_isSome_keccak256With_le`, `SelectionPermutation.lean`).
That is below `2^-128` at `q = 2^64`, and no theorem composes this bound with `prEvent_selected_le` either.

## Test vectors

`tests/cryptography/vrf/` has cases for `verify`, `secret`, `evaluate` and `mix`, which the Python suite checks through the bindings.
One opening at index 0 and one at index `2^32 - 1` verify, with their outputs.
Each is rejected with a wrong secret, with a wrong sibling, and at another index.
The roots and outputs were computed outside EthLib, by an independent implementation of this specification.
The secrets and outputs of one seed at the same two indices, and the mixed value of the output at index 0, were computed outside EthLib too.

## What is not proved

Pseudorandomness is not proved: that an output is indistinguishable from random until it is opened.
It rests on Keccak-256 being a pseudorandom function keyed by the seed, and on its preimage resistance, and both need a model of the hash.
It could hold only for a tree whose secrets the holder did not choose.

No bound on the cost of a collision of Keccak-256 itself is proved either.
Uniqueness turns a second output into a collision, but how hard a collision is to find depends on the hash.
The generic cost of `2^128` hashes for a collision holds against a classical adversary.
The bound in the random oracle model reaches 1 near `2^128` queries, with an oracle in place of Keccak-256.
The bound over a uniform permutation reaches 1 near `2^128.5` queries, with that permutation in place of Keccak-f[1600].
A quantum search for collisions needs about `2^85` queries.
The same holds for the third term of a mixed selection: no theorem bounds its search with Keccak-256 itself.
