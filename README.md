# EthLib

Formally verified Ethereum primitives, written in Lean.
EthLib is intended to be the shared home for Ethereum definitions and proofs, so that Lean projects can build on a common implementation instead of each maintaining its own.
Some of these primitives can also be used by Ethereum clients via bindings.
Clients may use the bindings temporarily until a native implementation exists, or permanently if the performance of this library is sufficient.

## Architecture

EthLib is organised in layers, from the bytes and integers of every specification up to the two protocol layers and the Engine layer above them.
A module imports only from its own layer or from those below it, and the execution and consensus layers never import each other.

[ARCHITECTURE.md](ARCHITECTURE.md) gives the scope, the rules behind each layer, the types that modules share and how forks are written.

## Where things live

| Layer | Module | What it specifies |
| --- | --- | --- |
| Base | [`U256`](EthLib/Base/U256.lean) | the 256-bit word of the EVM, and its two's complement reading |
| Cryptography | [`Hash`](EthLib/Cryptography/Hash/) | Keccak-256, Keccak-512, SHAKE256, SHA-256, RIPEMD-160, the BLAKE2b compression function, CRC-32, CRC-32C, HMAC-SHA-256, HKDF, the Concatenation KDF, PBKDF2, scrypt |
| Cryptography | [`Secp256k1`](EthLib/Cryptography/Secp256k1/) | the secp256k1 curve, ECDSA, public key recovery, addresses |
| Cryptography | [`Secp256r1`](EthLib/Cryptography/Secp256r1/) | the secp256r1 curve, also called P-256, and ECDSA verification |
| Cryptography | [`AltBn128`](EthLib/Cryptography/AltBn128/) | the alt_bn128 curve of EIP-196 and EIP-197, also called BN254, and its pairing |
| Cryptography | [`Aes`](EthLib/Cryptography/Aes/) | the AES block cipher for 128-bit and 256-bit keys, and the CTR and GCM modes |
| Cryptography | [`Ethash`](EthLib/Cryptography/Ethash/) | the proof of work before Paris: its sizes, seed, cache, dataset items and loop |
| Cryptography | [`Bls`](EthLib/Cryptography/Bls/) | BLS12-381, BLS signatures and validator key derivation |
| Cryptography | [`Kzg`](EthLib/Cryptography/Kzg/) | KZG commitments to blobs and cells |
| Cryptography | [`Merkle`](EthLib/Cryptography/Merkle/) | the perfect binary Merkle tree that SSZ builds on |
| Serialization | [`Rlp`](EthLib/Serialization/Rlp/) | Recursive Length Prefix, the encoding of the execution layer |
| Serialization | [`Ssz`](EthLib/Serialization/Ssz/) | Simple Serialize and its merkleization, the encoding of the consensus layer |
| Networking | [`Encoding`](EthLib/Networking/Encoding/) | the protobuf varint of req/resp messages |
| Networking | [`Enr`](EthLib/Networking/Enr/) | Ethereum Node Records of EIP-778, their text form, the "v4" identity scheme, node IDs and the consensus entries |
| Networking | [`Snappy`](EthLib/Networking/Snappy/) | Snappy block decompression and compression, and the framing format |
| Networking | [`Gossip`](EthLib/Networking/Gossip/) | topic strings, the message ID, the size limits and gossipsub parameters, and the attestation subnets of a node |
| Networking | [`Discv5`](EthLib/Networking/Discv5/) | the node distance, the "v4" handshake cryptography, the packets and the messages of discv5 |
| Networking | [`ReqResp`](EthLib/Networking/ReqResp/) | the `ssz_snappy` encoding of requests and response chunks, with its size bounds |
| Networking | [`Discv4`](EthLib/Networking/Discv4/) | the packets of discv4, with EIP-8 and EIP-868 |
| Networking | [`Rlpx`](EthLib/Networking/Rlpx/) | the RLPx transport: its ECIES encryption, its handshake and its frames |
| Networking | [`Devp2p`](EthLib/Networking/Devp2p/) | the Hello, Disconnect, Ping and Pong messages of the "p2p" capability |
| Execution | [`Fees`](EthLib/Execution/Fees/) | the EIP-1559 base fee and the blob base fee |
| Execution | [`Evm`](EthLib/Execution/Evm/) | the opcodes of each fork, the stack, frame and memory of the EVM, its stack and memory instructions, and the gas prices |
| Execution | [`Precompiles`](EthLib/Execution/Evm/Precompiles/) | all 18 precompiles, from ECRECOVER to P256VERIFY, each run by address from the fork that adds it |
| Execution | [`State`](EthLib/Execution/State/) | accounts, the state, the state and storage roots, and the writes of a block and a transaction with their rollback |
| Execution | [`Transactions`](EthLib/Execution/Transactions/) | the five kinds of transaction, their bytes and hashes, the sender at each fork, and the intrinsic gas and validity of one transaction |
| Execution | [`Blocks`](EthLib/Execution/Blocks/) | the header, withdrawals, logs, receipts and block of each fork, the logs bloom filter, the header hash, and before Paris the difficulty, the proof of work, the ommers, the rewards and the DAO Fork |
| Execution | [`Trie`](EthLib/Execution/Trie/) | the root of the Merkle Patricia Trie, plain and secured, its Merkle proofs, and the hex-prefix encoding of its paths |
| Consensus | [`Consensus`](EthLib/Consensus/) | the configuration, presets and constants, slots and epochs, the fork of an epoch, signing domains, the swap-or-not shuffle and committees, containers with the execution payload, the custody of data columns, the gossip topics of each fork and the subnets of messages, the request and response messages, the weak subjectivity period of a checkpoint, the duties of an honest validator and what it puts in a block it proposes, and models of Casper FFG and the LMD-GHOST fork choice |
| Engine | [`Engine`](EthLib/Engine/) | the Engine API between the two protocol layers, with its JSON form, its authentication and its methods, the execution block of a payload, the execution engine of the beacon chain, the payload attributes event of the Beacon API, and an execution node that keeps what the Engine API tells it |

The theorems about a module live under `Proofs/` in its layer, and the C exports that the bindings call under `Exports/`.

[`SOUNDNESS.md`](SOUNDNESS.md) says what the proofs establish, and what each use of EthLib trusts on top of them.

## PQ registration records

At Heze, validators and builders register post-quantum (PQ) material for the later switch to leanXMSS signatures.
EthLib uses the records of [EIP-8483 at `03b1c726`](https://github.com/ethereum/EIPs/blob/03b1c726e1f3c8a2a3ad3a9793e7253c110bb811/EIPS/eip-8483.md#pq-registration-request).
The [contract tests](bindings/python/tests/blocks/test_pq_registration_predeploys.py) check the code hashes and initial storage against Hegotá devnet 0.
The [PQ vectors](tests/consensus/pq/README.md#how-the-cases-were-produced) test the switch to leanXMSS separately.
[Fixture pins](tests/sources.toml) and [generators](tests/generators.toml) identify the revisions and tools for each suite.

Each record starts with a 20-byte address and a 48-byte BLS public key.
The sizes below exclude the type byte that precedes each list of records, `0x05` for validators and `0x06` for builders.
Only the first row describes EthLib.

| Revision | Validator record | Builder record | leanXMSS public key or message | Signature |
| --- | ---: | ---: | ---: | ---: |
| [PQ vectors at `ba67f6b0`](https://github.com/ethereum/consensus-specs/blob/ba67f6b06e2bfd082f0b70688c47b55c01b75a63/specs/heze/beacon-chain.md#validatorpqregistrationrequest) | 140 bytes | 104 bytes | 36 bytes | [1,894 bytes](https://github.com/leanEthereum/leanVM/blob/ae8153db6b1d4e1baa47e4921bbf64352d99e7f0/formal/Statement/LeanXmss.lean#L20-L26) |
| [PQ at `4aa9b2e5`](https://github.com/ethereum/consensus-specs/blob/4aa9b2e5dcb4062f6314ec48a780c80ff5673287/specs/heze/beacon-chain.md#validatorpqregistrationrequest) | 148 bytes | 108 bytes | 40 bytes | [2,264 bytes](https://github.com/ethereum/consensus-specs/blob/4aa9b2e5dcb4062f6314ec48a780c80ff5673287/specs/_features/pq/beacon-chain.md#xmss) |
| [Heze and Izar at `2c9db45b`](https://github.com/ethereum/consensus-specs/blob/2c9db45badf116acf6b96fb256cdeb47c04a9b1a/specs/heze/beacon-chain.md#validatorpqregistrationrequest) | 150 bytes | 108 bytes | 40 bytes | [2,264 bytes](https://github.com/ethereum/consensus-specs/blob/2c9db45badf116acf6b96fb256cdeb47c04a9b1a/specs/izar/beacon-chain.md#xmss) |

After the BLS key, EthLib's [validator record](tests/consensus/ssz_static/minimal/heze/ssz_static/ValidatorPQRegistrationRequest/ssz_random/case_0) holds a 36-byte leanXMSS public key and a 36-byte commitment to the validator's randomness.
The [builder record](tests/consensus/ssz_static/minimal/heze/ssz_static/BuilderPQRegistrationRequest/ssz_random/case_0) omits the commitment.
With 40 bytes each for the leanXMSS key and commitment, the validator record has 148 bytes.
The [150-byte format of EIP-8483](https://github.com/ethereum/EIPs/blob/328e598145cc640e765827db7f8ce2dca4a0ed9c/EIPS/eip-8483.md#pq-registration-request) adds a two-byte sweep threshold and also admits consolidation requests.

## PQ signature checks in Python

For post-quantum (PQ) aggregate verification, use Python 3.11 or later and install the `pq` extra.
From PyPI, run `pip install "ethlib[pq]"`; in this checkout, run `uv sync --frozen --extra pq`.
It installs [py-lean-pq 0.23.0](https://pypi.org/project/py-lean-pq/0.23.0/), which verifies leanVM protocol 6 proofs.

**At PQ, `verify=True` does not enforce the leaf rule of [draft EIP-8530](https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#keys-and-signatures).**
A leaf is a one-time signing key in the leanXMSS tree.
The draft requires the target epoch to determine which leaf may sign an attestation.

The bindings follow the [pinned PQ reference](https://github.com/ethereum/consensus-specs/blob/ba67f6b06e2bfd082f0b70688c47b55c01b75a63/specs/_features/pq/beacon-chain.md#L1075-L1165).
They verify each individual signature at the leaf it names.
A protocol 6 aggregate proof binds each attester's key to the signed message and omits the leaf index.
A successful check cannot tell you whether an attester used the permitted leaf.

The [pinned validator guide](https://github.com/ethereum/consensus-specs/blob/ba67f6b06e2bfd082f0b70688c47b55c01b75a63/specs/_features/pq/validator.md#protection-best-practices) leaves the choice of a fresh leaf to the signer.
The signer must account for earlier uses of the key, including [leaf zero for the registration proof of possession](https://github.com/ethereum/EIPs/blob/03b1c726e1f3c8a2a3ad3a9793e7253c110bb811/EIPS/eip-8483.md#reusing-leaf-0-for-proofs-of-possession).
The [150-byte revision of EIP-8483](https://github.com/ethereum/EIPs/blob/328e598145cc640e765827db7f8ce2dca4a0ed9c/EIPS/eip-8483.md#reusing-a-leaf-for-proofs-of-possession) accepts a proof at any leaf.
For consensus signing, the signer must exclude every leaf the registration tool may have used with that key, including on earlier attempts.

[Draft EIP-8559](https://github.com/ethereum/EIPs/blob/328e598145cc640e765827db7f8ce2dca4a0ed9c/EIPS/eip-8559.md#motivation) also assumes signer choice.
The signer must treat every leaf in an [imported range for that key](https://github.com/ethereum/EIPs/blob/328e598145cc640e765827db7f8ce2dca4a0ed9c/EIPS/eip-8559.md#additional-information) as used, even if the key never signed at that leaf.
The draft's [rules for importing signing history](https://github.com/ethereum/EIPs/blob/328e598145cc640e765827db7f8ce2dca4a0ed9c/EIPS/eip-8559.md#conditions) do not resolve which leaves a consensus verifier should accept.

If the package is missing or uses another protocol, the call raises an exception when it needs an aggregate proof.
Any other failure of the verifier, except a malformed or rejected proof, also raises.
This applies to blocks with attestations, attester slashings, gossip validation, pool and publish requests, and fork choice.
It also applies when `is_optimistic_node` or a Beacon, Builder or Engine API function replays fork choice steps to build a store.
Operations that need no aggregate proof can run without the extra.

In `ethlib.consensus.state_transition`, `verify=False` skips signature and aggregate verification.
Use it only when you have checked the input or are testing with placeholders.
Both settings check the state root and the proposer's VRF reveal.
A block without attestations must carry an empty block proof under either setting.

At PQ, an attestation step of fork choice carries neither a signature nor a proof.
Check the proof that came with the attestation before passing it as a step.
The reward calculations in `api_block_rewards` and `api_consensus_block_value` assume an imported block and skip signature checks altogether.

Building with `ETHLIB_TEST_EXPORTS=1` adds separate exports for the [PQ test vectors](tests/consensus/pq/README.md#the-test).
With verification on, those exports check concatenated leanXMSS signatures in place of a STARK proof.
The public functions keep the same checks in both builds.

## Contributing

Read [CONTRIBUTING.md](CONTRIBUTING.md) first.
It sets the rules and the terms under which you contribute.

### Prerequisites

Install [uv](https://docs.astral.sh/uv/getting-started/installation/) for repository Python checks.
CI uses uv 0.13.6.
The soundness checks select Python 3.12, which uv downloads if needed.

Install [elan](https://github.com/leanprover/elan):

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

Download [Mathlib](https://github.com/leanprover-community/mathlib4):

```bash
lake exe cache get
```

### Building

Compile the primitives and check every proof:

```bash
lake build
```

[BUILDING.md](BUILDING.md) covers module boundaries, CI caching and build timing reports.
When you refresh the dependencies, use `lake --keep-toolchain update`, so that the toolchain stays the one Mathlib expects.

### Testing

From the repository root, run the soundness checks used by CI:

```bash
uv run --no-project --python 3.12 python scripts/soundness_facts.py --check
uv run --no-project --python 3.12 python -m unittest discover -s scripts -p 'test_soundness_facts.py'
```

These checks use only the standard library.
`--no-project` runs them without installing the native bindings.

Run the binding test suite:

```bash
uv sync --frozen --extra test
uv run --no-sync pytest -n auto
```

`-n auto` runs one test process per core.
Run `uv sync --frozen --extra test` again after changing Lean or C sources.
Sync rebuilds the native extension when its source or build inputs change.
`uv run --no-sync` tests that build.
