# leanSPHINCS signatures

leanSPHINCS is a stateless hash-based signature scheme, proposed for post-quantum transaction signatures on Ethereum.
It follows the hash layout of SLH-DSA in [FIPS 205](https://doi.org/10.6028/NIST.FIPS.205), with FORS few-time keys under a hypertree, but it is not an SLH-DSA parameter set.
Its tweakable hash is Keccak-256 truncated to 16 bytes, its one-time signature is WOTS+C, and the layers of its hypertree have different heights.
It signs a 32-byte message hash, which the caller computes.

This module specifies one configuration: Keccak-256, FORS, and a layered key for `2^30` signatures.

- The few-time signature is FORS: 24 trees of 1024 leaves, whose roots `T_k` hashes into the FORS public key.
- The one-time signature is WOTS+C: 64 chains of 4 positions, codewords of digit sum 128.
- The hypertree has three layers of heights 8, 8 and 10, from the bottom.

A message's digest picks a bottom leaf `idx`, and so one FORS instance, and one leaf in each FORS tree.
The FORS openings sign the digest.
The bottom one-time key signs the FORS public key, the middle key signs the bottom tree's root, and the top key signs the middle tree's root.
The top tree's root is `PK.root`.

A public key is `PK.seed | PK.root`, 32 bytes, and a signature is 7740 bytes.
Verification costs at most 515 Keccak-f[1600] permutations.

## Source

The hash layout is that of [FIPS 205](https://doi.org/10.6028/NIST.FIPS.205).
It takes the 32-byte address of §4.2, the hash inputs of §11.1, the digest split of Algorithm 19 and the order of the signature of §9.
The parameters are those of the layered key of `2^30` in §1 of the note [`leanSPHINCS.tex`](https://github.com/TomWambsgans/sphincs.art/blob/1538d0a97845c3b771088f09561ddf7607b560a1/leanSPHINCS.tex), at commit `1538d0a97845c3b771088f09561ddf7607b560a1` of `TomWambsgans/sphincs.art`.
That section also fixes WOTS+C, the hash truncated to 16 bytes, and the signature size of 7740 bytes.

Where leanSPHINCS departs from FIPS 205, the file says so.
For example:

- The one-time signature is WOTS+C, with a counter in place of the checksum (`Ots.lean`).
- The layers of the hypertree have different heights (`Constants.lean`).
- One more address type, for the WOTS+C encoding (`Address.lean`).
- The hash is Keccak-256 truncated to 16 bytes, and `H_msg` is MGF1 of [RFC 8017](https://www.rfc-editor.org/rfc/rfc8017) on it (`TweakableHash.lean`, `Digest.lean`).
- `PK.seed` and `SK.prf` derive from `SK.seed` (`KeyGen.lean`).
- Each layer of a signature starts with its WOTS+C counter, four bytes that FIPS 205's format does not have, before its chain values (`Serialization.lean`).

The known answer of an independent implementation is a test vector here, as [Test vectors](#test-vectors) describes, and not a source of rules.

Each file cites the parts of FIPS 205 and of the note that it follows:

- `Constants.lean`: §1 of the note.
- `Types.lean`: `toInt` and `toByte` of FIPS 205 (Algorithms 2 and 3), and the keys of a layer (§7).
- `Address.lean`: the address of FIPS 205 §4.2, with one more type.
- `TweakableHash.lean`: `F`, `H`, `T_l` and `PRF` as FIPS 205's SHAKE instances lay them out (§11.1).
- `Encoding.lean`: WOTS+C from [ePrint 2022/778](https://eprint.iacr.org/2022/778), digits read as FIPS 205's `base_2b`.
- `Ots.lean`: WOTS+C, hashed as WOTS+ of FIPS 205 §5.
- `Tree.lean`: the trees of FIPS 205 §6, built on the shared [Merkle trees](../Merkle/).
- `Fors.lean`: FORS of FIPS 205 §8, on the same Merkle trees.
- `Digest.lean`: the prefixed message `M'` of FIPS 205 Algorithm 22, `PRF_msg` as Algorithm 19 calls it, `H_msg` as MGF1 of RFC 8017, and the digest split of Algorithm 19.
- `KeyGen.lean`: key generation, after FIPS 205 Algorithm 18, with `PK.seed` and `SK.prf` derived from `SK.seed`.
- `Sign.lean`: signing, after FIPS 205 Algorithm 19, with a WOTS+C counter search on each layer.
- `Verify.lean`: verification, after FIPS 205 Algorithm 20, with WOTS+C on each layer.
- `Serialization.lean`: the public key of FIPS 205 §9.1, and the order of the signature of §9.2, with each layer's four-byte counter added.

Keccak-256 is [FIPS 202](https://csrc.nist.gov/pubs/fips/202/final) with Keccak's original padding (`EthLib/Cryptography/Hash/Keccak.lean`).
Every integer on the wire is big-endian, as in FIPS 205: the address words, the counters of `H_msg` and of the encoding, and the digest fields.

## Choices this module makes

The secret key is `SK.seed`, and the exports of key generation and signing take it alone.
So the signer rebuilds `PK.root`, which `H_msg` hashes, from the same secrets as key generation.
It builds the top tree, the two lower trees on the index's path and each FORS tree once.
Each build keeps every node, so it gives both the root and the path of a key.
A proof shows that the signatures are those of a signer that computes each path and each root apart.

The trees are built depth first by the shared Merkle definitions.
A signer that builds them level by level computes the same nodes, and so the same outputs.

Every chain start and every FORS secret is `PRF(PK.seed, SK.seed, ADRS)`, and the definitions that need one take the PRF as an argument.
A security proof can then replace these derivations as a whole, without reading `SK.seed`.

The key expansion hashes for `PK.seed` first and for `SK.prf` second, as the note's Lean model does.
The order changes no value.

## Operations

| Lean | File | C export | Python |
| --- | --- | --- | --- |
| `keyGen` | `KeyGen.lean` | `eth_sphincs_key_gen` | `sphincs.key_gen` |
| `sign` | `Sign.lean` | `eth_sphincs_sign` | `sphincs.sign` |
| `verify` | `Verify.lean` | `eth_sphincs_verify` | `sphincs.verify` |

The secret key is the 32-byte `SK.seed`, and everything else derives from it.
So the exports of `keyGen` and `sign` take the seed and rebuild what they need on each call.
`keyGen` builds the top tree, which means `2^10` one-time keys and 271,361 Keccak-f[1600] permutations.
`sign` builds the top tree, the FORS instance and both lower trees once each, and searches three counters.
`verify` makes at most 515 Keccak-f[1600] permutations.

Never sign more than `2^30` messages with one key.
The digest picks a FORS instance at random, so instances are reused, and each signature from an instance weakens it.
Nothing in EthLib counts signatures, so the caller must.

## Test vectors

`tests/cryptography/sphincs/` has cases for `key_gen`, `sign` and `verify`.

The `key_gen_known_answer` and `sign_known_answer` cases are the known answer of an independent implementation, pinned in `tests/sources.toml`.
The key is that of `SK.seed[i] = 37 i + 11 mod 256`, and the signature signs `M[i] = 7 i + 3`.
The Python suite checks both cases against those bytes on every run, and again when it regenerates them.
So the two cases fix every hash that key generation, signing and verification make.
A test also checks `PK.seed`, the first 16 bytes of the key, through the Keccak-256 binding rather than through key generation.
Two cases reject the known-answer signature with a zeroed FORS secret and with a zeroed top sibling.
The other cases come from the code under test.

## What is proved

The proofs are in `EthLib/Cryptography/Proofs/Sphincs/`.

Every definition that hashes takes the hash as an argument, as leanXMSS's definitions do.
`keyGen`, `sign` and `verify` pass Keccak-256.
Each theorem about such a definition holds for every hash function, run in the identity monad.
Keccak-256 is one such function, so the theorems cover the specification as it runs.
Definitions that derive a secret take the derivation function as an argument too, and their theorems hold for every such function.

- Correctness.
  A key from `keyGen` verifies every signature that `sign` makes with it (`verify_keyGen_sign`, `Correctness.lean`).
- What verification checks.
  `verify` accepts exactly when the three layers, from the recovered FORS public key up, lead to the key's root (`verify_iff`, `Verify.lean`).
- Signing.
  The counter search returns the least counter whose encoding is a codeword (`findFirst_spec`).
  leanXMSS shares that search and the hash chains, in [`Wots.lean`](../Wots.lean).
  Signing fails only when a one-time key finds no codeword (`sign_error`, `Sign.lean`).
- FORS (`Fors.lean`).
  An honest opening recovers its tree's root (`treeRecover_treeOpen`).
  Honest openings recover the instance's FORS public key, the hash `T_k` of the 24 roots (`forsRecover_forsSign`).
- The hypertree (`Tree.lean`, `Correctness.lean`).
  An honest path leads from a key's leaf to its tree's root (`fold_path_root`).
  A tree hashes only at its own levels, so every node address names the true level (`path_eq_of_agree`, `fold_eq_of_agree`).
  A FORS node at height `z` depends only on the node hash at heights 1 to `z`, so its root on heights 1 to 10 (`forsNode_eq_of_agree`, `forsRoot_eq_of_agree`).
  An opened path holds nodes below height 10, so it depends only on heights 1 to 9 (`treeOpen_path_eq_of_agree`).
  Each higher key signs the root of the tree its index names on the layer below (`OtsKey.ofIndex_child`).
- The digest (`Digest.lean`).
  The digest is the first 34 bytes of two Keccak-256 calls, split as FIPS 205's Algorithm 19 splits it.
  Read as a big-endian number, its top 240 bits are the 24 leaves of 10 bits, and its low 26 bits are the index (`digest_fields`).
  The 6 bits between them are not read, and two digests with the same index and leaves agree on all 266 bits that are read (`digest_fields_inj`).
- The code (`Encoding.lean`, `CodeSize.lean`).
  The digits of a digest are FIPS 205's `base_2b` with `b = 2`, most significant first (`digits_getElem_val_toInt`).
  They are a bijection from digests onto strings of 64 digits (`digits_bijective`).
  A codeword's digits sum to `T = 128` (`sum_of_codeword`).
  No two digests share a codeword (`eq_of_codeword`).
  Two distinct codewords are incomparable: each has a digit below the other's (`codeword_incomparable`).
  The code has `23195210617839120199658819909693679` words, counted two ways (`card_digitStrings_code`, `inclusion_exclusion_code`).
  So one counter succeeds with probability `2^-13.84`, if digests were uniform (`code_probability`).
  Then all `2^32` counters fail with probability below `exp(-2^18)` (`all_counters_fail_probability`).
  Exactly `|C|` of the `2^128` digests are codewords (`card_codeword`, `CodewordSearch.lean`).
- The counter search in the random oracle model (`CodewordSearch.lean`).
  All `2^32` counters of one search miss the code with probability exactly `(1 - |C| / 2^128)^(2^32)`, below `exp(-2^18)` (`prEvent_findCounter_none`, `prEvent_findCounter_none_le`).
  The theorem assumes that the oracle's cache holds none of the counters' inputs when the search starts, as an empty cache does.
- A whole signature in the random oracle model (`SignatureFailure.lean`).
  Signing fails with probability at most `3 exp(-2^18)`, one `exp(-2^18)` for each layer's search (`prEvent_signWith_error_le`).
  A trial input of a key is an input at the key's encoding address whose payload has the trial size.
  On every layer that size is 20 bytes: a 16-byte message and a 4-byte counter, so a trial input has 68 bytes.
  Before a key's search, the signer hashes no trial input of that key's layer.
  Its other calls are derivations, encodings on lower layers and hashes at addresses of other types.
  The inputs without an address have other lengths: 44 bytes for the key expansion, 93 for `PRF_msg` and 84 for `H_msg`.
  The theorem assumes that the cache holds no trial input of any key when signing starts, as an empty cache does (`prEvent_signWith_error_le_empty`).
- Domain separation (`Address.lean`, `TweakableHash.lean`).
  An address determines all six of its fields: the layer, the tree, the type and the three words that follow (`encodeAdrs_inj`).
  The eight address types have eight codes, 0 to 7 (`AdrsType.code_injective`).
  Each address of a key or a FORS instance determines its own arguments (`keyAdrs_inj`, `adrsNode_inj`, `adrsFors_forsTreeIndex_inj` and the others).
  A FORS node's tree index counts across the 24 trees, so it names its tree and node only for a node index below `2^(10 - z)` at height `z` (`adrsFors_forsTreeIndex_inj`).
  A hash input determines its `PK.seed`, address and payload (`thInput_inj`).
- Verification's hash calls (`Unforgeability/VerifyQueries.lean`).
  Verification makes at most 491 calls, with any hash that makes at most one oracle call (`verifyWith_isTotalQueryBound`, `verifyCalls_eq`).
  A signature that verifies is checked with exactly 491 calls (`length_verifyQueries_of_verify`).
  When a fixed function answers the oracle, verification computes EthLib's verification with that function as its hash (`evalWithAnswerFn_verifyWith`).
  Two answer functions that agree on the inputs verification hashes give the same verdict (`verifyWith_congr`).
- The permutations of key generation, signing and verification (`QueryBound.lean`).
  With each call of `H` charged the Keccak-f[1600] permutations of its input, key generation is charged 271,361 (`isChargeBound_keyGenWith_permutations`).
  Signing is charged `481350 + 3 * 2^32`, which counts every counter of the three searches (`isChargeBound_signWith_permutations`).
  Verification is charged at most 515 (`isChargeBound_verifyWith_permutations`).
  The bounds hold on every path.
  The inputs have fixed lengths, for example 44 bytes for the key expansion and 93 for `PRF_msg` (`size_expandInput`, `size_randomizerInput`).
- The hash calls of key generation and signing (`Unforgeability/HonestQueries.lean`).
  Key generation, signing and verification commute with every map of monads that keeps `pure` and `bind` (`keyGenWith_map_monad`, `signWith_map_monad`).
  Outside the derivations from the seed and the two calls of `H_msg`, every call hashes at an address of another type, with a payload of at least 16 bytes (`signDerived_isQueryBoundP_zero`, `publicKeyOf_isQueryBoundP_zero`, `verifyWith_isQueryBoundP_zero`).
  The lemmas for one layer take each key's encodings as a separate hypothesis, since a key's search queries its own (`EncodingAvoids`).
  So in the game, key generation and each signing request make at most two 44-byte queries, those of the key expansion of `SK.seed` (`keyGenWith_H_isQueryBoundP_seedLength`, `signWith_H_isQueryBoundP_seedLength`).
- Unforgeability in the random oracle model (`Unforgeability.lean`).
  Take an adversary whose experiment makes at most `q >= 1` hash calls in every run.
  The count `q` includes the calls of key generation, of every signing request and of the final verification.
  The adversary forges with probability at most `q / 2^127` (`unforgeable`).
  A run with more than `2^30` signing requests loses.
  On some path, each of the three counter searches of a request finds its codeword only at its last counter.
  So a budget that charges each request its calls on every path exceeds `2^30 * 3 * 2^32` at `2^30` requests, and gives a bound of about `2^-63.4`.
  A search with fresh counters reaches its last counter with positive probability, so an adversary that makes all its requests needs a budget of that order.
  The game is stated in `Unforgeability/Bridge/Statement.lean`.
  Two of the theorems whose budget counts only the adversary's own calls add an upper estimate of the scheme's calls for each request (`unforgeable_adversary`, `unforgeable_capped`).
  The next item gives the two theorems whose slack is a constant.
  The [comparison in `SOUNDNESS.md`](../../../SOUNDNESS.md#budgets-of-the-hash-based-signature-theorems) lists what each theorem charges.
- Strong unforgeability for the adversary's own calls (`Unforgeability.lean`, `Unforgeability/Permutation.lean`).
  Take an adversary that makes at most `q` hash calls of its own and at most `2^30` signing requests.
  It forges with probability at most `(q + 264684) / 2^127` (`stronglyUnforgeable`).
  With `H` Keccak-256 over a uniform permutation, `q` counts the adversary's calls of the permutation and its inverse.
  The bound is then `(q + 264685) / 2^127` (`stronglyUnforgeable_randomPermutationModel`).
  The extra unit is the sponge's distance from a random oracle.
  The step from that permutation to Keccak-f[1600] is an assumption, not a theorem.
- Signing inside the unforgeability game of `Unforgeability/Bridge/Statement.lean`, in the random-oracle model (`Unforgeability/Bridge/SigningFailure.lean`).
  Take an adversary that makes at most `q` hash calls of its own and at most `r` signing requests in every run of its game.
  Some request of its game gets no signature with probability at most `(q + C) (1 - p)^(2^32)` (`signingFailure_le`), so at most `(q + C) exp(-2^18)` (`signingFailure_le_exp`).
  Here `C = 264193 + r * (470595 + 3 * 2^32) + 491` bounds the calls of key generation, of the `r` requests and of the verification.
  `p` is the chance that one counter gives a codeword, about `2^-13.84`.
  A request with no signature leaves in the oracle's cache a search whose `2^32` counters all missed the code.
  The bound counts every hash call of the run, so it needs no assumption on the cache when a request starts.
- The security proof (`Security/`).
  It is a ported model of the scheme with its theorem for this configuration (`h26_layered`).
  The model's game allows up to 1,182,000,000 signing requests.
  In it, an adversary whose runs make at most `q >= 1` hash calls, the scheme's included, forges with probability at most `q / 2^127`.
  Its README gives the provenance and every change to the ported text.
  The model signs its layers from the bottom up, as EthLib does.
- The bridge to the model (`Unforgeability/Bridge/`).
  EthLib's bytes, addresses, keys and signatures translate to the model's and back.
  Key generation and verification make the model's calls, call for call (`keyGenWith_queryH`, `verifyWith_queryH`).
  Under every fixed answer of the oracle, the signer gives the model's signature under the model's key from the same seed, and both fail together (`signWith_answers`).
  So an EthLib forgery is a model forgery of a translated adversary (`forgeAdvantage_le`).
  Under every fixed answer of the oracle, a signing request costs the model at most what it costs EthLib (`hashCalls_sign_le`).
  Both signers stop at the same failing layer, and their counter searches and paths make the same number of calls.
  Before the layers, EthLib makes 337925 calls: it expands the key, builds the top tree, derives the randomizer, hashes the message and opens FORS.
  The model makes 73709 calls there.
  Below the top layer, the model recovers the layer's root from the signature with 74 calls, and EthLib builds the layer's tree with 66047.
  The model computes the top path with 263924 calls, and EthLib reads it from the top tree it built before the layers.
  So a budget of `q` hash calls against EthLib is a budget of `q` against the model (`hasHashQueryBound_translate_self`).
- Serialization (`Serialization.lean`).
  Decoding succeeds exactly on strings of the declared length, and encoding and decoding are inverse bijections there.

## What is not proved

- Security for more than one key, or for more than `2^30` signing requests.
- That signing fails with small probability when several keys share the oracle.
  The bound for signing inside the game is for its one key.
