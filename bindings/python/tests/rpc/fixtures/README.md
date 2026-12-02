# Vendored JSON-RPC tests

Each `.io` file is one request of the execution JSON-RPC API and its response, from `tests/<method>/` of the source.
These directories keep the layout of the source, one directory for each method.

The directory `error-groups` holds the groups of error codes of the API, from `src/error-groups/` of the source.

- Source: [`ethereum/execution-apis`](https://github.com/ethereum/execution-apis) at commit `32fae20be73cdecc8881559682f533ec371e17d3`.
- Authors: the contributors of `ethereum/execution-apis`.
- Licence: CC0 1.0 Universal.

The directory `bal` holds `block-00057.json` through `block-00060.json` from `tools/chain/bal/` of the same pin.
They give the access lists and their hashes for the four Amsterdam blocks of the test chain.
Their JSON uses `null` for empty lists, `slot` and `slotChanges` for storage, `blockAccessIndex` for the index, and `postValue`, `postBalance` and `postNonce` for the new values.
Their storage keys and values are quantities, not 32-byte words.
The tests convert these fields to the API schema, compare the JSON answer, and check the raw answer against the pinned hash.
The files name no generator or version, as `tests/generators.toml` records.

The files are copied byte for byte, and `SHA256SUMS` pins them.
To check the pins, run this from the directory:

```text
sha256sum -c SHA256SUMS
```

The files `genesis.json`, `chain.rlp`, `forkenv.json` and `headfcu.json` are the test chain of the source, from `tests/`.
The chain is a genesis state and 60 blocks, and the forkchoice update names block 60 as head, safe and finalized.
The tests replay it through the state transition into a chain view, and send the requests of the methods that the view serves.
They compare a result as a JSON value, and an error by its code, and by its data where the file gives it.
A file marked `speconly` is checked against the schema of the result only, as `docs-api/docs/tests.md` of the source says.
The file of `eth_feeHistory` is marked `speconly`.
Its test still checks every value: those of the header of block 27, the next base fee by the rule of EIP-1559, the tips of its transactions, and the checks of its script.
The result of `eth_createAccessList` is an object, which the tests check against its schema in `src/eth/execute.yaml`.

The view serves `eth_blockNumber`, `eth_chainId`, `eth_config`, `net_version`, `eth_getTransactionByHash`, `eth_getTransactionByBlockHashAndIndex`, `eth_getTransactionByBlockNumberAndIndex`, `eth_getHeaderByHash`, `eth_getHeaderByNumber`, `eth_getBlockByHash`, `eth_getBlockByNumber`, `eth_getBlockTransactionCountByHash`, `eth_getBlockTransactionCountByNumber`, `eth_getTransactionReceipt`, `eth_getBlockReceipts`, `eth_getLogs`, the account queries `eth_getBalance`, `eth_getTransactionCount`, `eth_getCode`, `eth_getStorageAt` and `eth_getStorageValues`, the proof `eth_getProof`, the calls `eth_call`, `eth_estimateGas` and `eth_createAccessList`, the fee methods `eth_feeHistory` and `eth_baseFee`, and the four raw getters `debug_getRawHeader`, `debug_getRawBlock`, `debug_getRawTransaction` and `debug_getRawReceipts`.
The view also serves the submission `eth_sendRawTransaction`, and the opcode traces `debug_traceTransaction`, `debug_traceBlockByNumber` and `debug_traceBlockByHash`.
The tests compare each trace value for value, even in a file marked `speconly`.
The files whose names start with `calltracer-` ask for the call tracer, which EthLib does not specify yet ([#5347](https://github.com/ethereum/EthLib/issues/5347)), so they are not vendored.
The two block access-list methods run against the same chain and the `bal` files, since the pin has no `.io` fixture for them.
The files of the other methods run through the readers of the parameters, without a chain.

The view runs every file of `eth_simulateV1`, and compares its error code or its blocks.
Two files are expected to fail, for the reasons that `SOUNDNESS.md` gives.
The results of the calls in each block are not yet specified, so the comparison leaves them out.

The trie suite also checks each answer of `eth_getProof` against the state root of block 60.

Two files of `eth_getStorageAt` and one of `debug_traceBlockByNumber` answer with an error, because a reader rejects a parameter.
The files of `eth_getStorageAt` and of the raw getters that answer with an error go through the view, and also through the readers alone.
The tests compare only the code of that error, since the source fixes the code of an error and not its message.

Some files name a block by an object of EIP-1898, or by a hash written as a string.
The tests also check how the reader reads that block parameter.
For a method that the view does not serve, they do not check the result of the request.

## Methods that are not vendored

The source has thirteen method directories under `tests/` that EthLib does not vendor.
Nine of them answer from state of the node that the test chain alone does not fix:

- `eth_gasPrice` and `eth_maxPriorityFeePerGas` read the gas price oracle of the node;
- `eth_syncing` reads the sync state of the node;
- `net_listening` and `net_peerCount` read the peers of the node;
- `eth_capabilities` reads the retention policy of the node;
- `txpool_content`, `txpool_contentFrom` and `txpool_status` read the transaction pool of the node.

`testing_buildBlockV1` and `testing_commitBlockV1` build a new block, and the second one also makes it the head.
The chain view only reads the chain, so it serves neither.

`debug_traceCall` traces a call on the state of a block, which EthLib does not specify yet ([#5347](https://github.com/ethereum/EthLib/issues/5347)).

The thirteenth, `eth_blobBaseFee`, waits for [ethereum/execution-apis#1004](https://github.com/ethereum/execution-apis/pull/1004), which proposes that it return the blob base fee of the next block.

## Error groups

The tests compare the error codes of the bindings with these groups.
They take the order of the groups from the table of reserved ranges in `src/error-groups/README.md` of the source.
