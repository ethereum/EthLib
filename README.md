# EthLib

Formally verified Ethereum primitives, written in Lean.
The [site of statements](https://ethereum.github.io/EthLib/) shows each definition with the theorems proved about it.
[SOUNDNESS.md](SOUNDNESS.md) says what a user trusts, and [lists the main theorems](SOUNDNESS.md#what-the-proofs-say).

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

## Attester slashings in Python

[Draft EIP-8560](https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8560.md#specification) pauses attester slashings from Gloas up to but excluding Izar.
The PQ branch enables the pause by default.
Its fork schedule gives no rule for deriving the Izar epoch from `PQ_FORK_EPOCH`.
Supply the network's `IZAR_FORK_EPOCH` in the `config` argument of `ethlib.consensus.fork_choice`, `gossip_validation` or `api_post`.

This example sets Gloas at epoch 10 and Izar at epoch 12 on a test network.

```python
config = {"GLOAS_FORK_EPOCH": 10, "IZAR_FORK_EPOCH": 12}
```

At store epoch 11, gossip ignores a standalone attester slashing.
A block uses the epoch of its own slot.
A block from epoch 11 that carries an attester slashing still fails import at epoch 12.

To disable the pause, set `config["ENFORCE_EIP_8560"] = False`.
Ordinary validation can still reject the input.
If you omit both `IZAR_FORK_EPOCH` and `ENFORCE_EIP_8560`, the call raises `ForkChoiceError` with code 0 when it needs the end epoch.
A block needs that epoch if it carries an attester slashing and its slot falls at or after Gloas.
Standalone evidence needs it once the store reaches Gloas.

The same requirement applies when a query builds its store by replaying steps.
Queries without a replay configuration, such as `api_resolve`, cannot replay those steps.
See [the pause and its proofs](SOUNDNESS.md#temporary-pause-on-attester-slashings) for the exact scope.

## PQ signature checks in Python

For post-quantum (PQ) aggregate verification, use Python 3.11 or later and install the `pq` extra.
From PyPI, run `pip install "ethlib[pq]"`; in this checkout, run `uv sync --frozen --extra pq`.
It installs [py-lean-pq 0.25.0](https://pypi.org/project/py-lean-pq/0.25.0/), which verifies leanVM protocol 12 proofs.

The [verifier](https://github.com/leanEthereum/leanVM/blob/9e2be15fa108cebd2b374f20e7e5955af6cacdbf/formal/Spec/Schemes/LeanXmss.lean) reads the 20-byte public parameter first and the 20-byte Merkle root second.
This matches the [registration proof](tests/execution/pq_registration/README.md) and reverses the order described in the [PQ reference prose](https://github.com/ethereum/consensus-specs/blob/4aa9b2e5dcb4062f6314ec48a780c80ff5673287/specs/_features/pq/beacon-chain.md#new-xmsspubkey).
The first four bytes of each 2,264-byte signature encode the leaf index in big-endian order.

**At PQ, `verify=True` does not enforce the leaf rule of [draft EIP-8530](https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#keys-and-signatures).**
A leaf is a one-time signing key in the leanXMSS tree.
The draft requires the target epoch to determine which leaf may sign an attestation.

For verification at the supplied leaf, the bindings follow the [pinned PQ reference](https://github.com/ethereum/consensus-specs/blob/4aa9b2e5dcb4062f6314ec48a780c80ff5673287/specs/_features/pq/beacon-chain.md#L1075-L1165).
They verify each individual signature at the leaf it names.
A protocol 12 aggregate proof binds each attester's key to the signed message and omits the leaf index.
A successful check cannot tell you whether an attester used the permitted leaf.

The [pinned validator guide](https://github.com/ethereum/consensus-specs/blob/4aa9b2e5dcb4062f6314ec48a780c80ff5673287/specs/_features/pq/validator.md#protection-best-practices) leaves the choice of a fresh leaf to the signer.
The signer must account for earlier uses of the key, including [any leaf used for a registration proof of possession](https://github.com/ethereum/EIPs/blob/35150b7f2bd6bc6bb7291e2e370d09ddb7d24dc2/EIPS/eip-8483.md#reusing-a-leaf-for-proofs-of-possession).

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

Building with `ETHLIB_TEST_EXPORTS=1` adds separate exports with the STARK stand-in of the consensus-specs `pq` branch, which no test runs a vector through until the PQ vectors are pinned again.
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
