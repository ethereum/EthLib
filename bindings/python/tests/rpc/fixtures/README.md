# Vendored JSON-RPC tests

Each `.io` file is one request of the execution JSON-RPC API and its response, from `tests/<method>/` of the source.
These directories keep the layout of the source, one directory for each method.

The directory `error-groups` holds the groups of error codes of the API, from `src/error-groups/` of the source.

- Source: [`ethereum/execution-apis`](https://github.com/ethereum/execution-apis) at commit `ea956d3f4e433b6896d5d7b23fd0e6f96aef424c`.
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

The view serves `eth_blockNumber`, `eth_chainId`, `eth_config`, `net_version`, `eth_getTransactionByHash`, `eth_getTransactionByBlockHashAndIndex`, `eth_getTransactionByBlockNumberAndIndex`, `eth_getHeaderByHash`, `eth_getHeaderByNumber`, `eth_getBlockByHash`, `eth_getBlockByNumber`, `eth_getBlockTransactionCountByHash`, `eth_getBlockTransactionCountByNumber`, `eth_getTransactionReceipt`, `eth_getBlockReceipts`, `eth_getLogs`, the account queries `eth_getBalance`, `eth_getTransactionCount`, `eth_getCode`, `eth_getStorageAt` and `eth_getStorageValues`, the proof `eth_getProof`, the calls `eth_call`, `eth_estimateGas` and `eth_createAccessList`, the fee methods `eth_feeHistory`, `eth_baseFee` and `eth_blobBaseFee`, and the four raw getters `debug_getRawHeader`, `debug_getRawBlock`, `debug_getRawTransaction` and `debug_getRawReceipts`.
The view also serves the submission `eth_sendRawTransaction`, the simulation `eth_simulateV1`, and the traces `debug_traceTransaction`, `debug_traceBlockByNumber`, `debug_traceBlockByHash` and `debug_traceCall`, with the opcode logger or the call tracer.
The tests compare each trace value for value, even in a file marked `speconly`.
The source leaves only the text of an error free, and for the call tracer the text of a `Panic(uint256)` revert reason, so the tests compare neither.
The two block access-list methods run against the same chain and the `bal` files, since the pin has no `.io` fixture for them.

The [tests of `eth_simulateV1`](../test_simulate.py) send every fixture request to the chain view.
For a JSON-RPC error, they compare only the code.
For a result, they compare every simulated block, including the results of its calls.
They omit the `message` field of each call error from the comparison.
For a revert (code `3`), they first check that the message starts with `execution reverted`.

The trie suite also checks each answer of `eth_getProof` against the state root of block 60.

Two files of `eth_getStorageAt` and one of `debug_traceBlockByNumber` answer with an error, because a reader rejects a parameter.
The files of `eth_getStorageAt` and of the raw getters that answer with an error go through the view, and also through the readers alone.
The tests compare only the code of that error, since the source fixes the code of an error and not its message.

Some files name a block by an object of EIP-1898, or by a hash written as a string.
The tests also check how the reader reads that block parameter.

## Opcode names at fork boundaries

The eleven added `debug_traceCall` fixtures from [execution-apis#1067](https://github.com/ethereum/execution-apis/pull/1067) are copied byte for byte from commit `ae0e320515aee838c51799b09d3cf782513cc9cf`.
They use the same chain pin: ten cases report opcodes absent from their fork, and one checks the name `PREVRANDAO` at Paris.
The two existing fixtures modified upstream by that PR stay at the original pin.

## Methods that are not vendored

The source has eleven method directories under `tests/` that EthLib does not vendor.
Nine of them answer from state of the node that the test chain alone does not fix:

- `eth_gasPrice` and `eth_maxPriorityFeePerGas` read the gas price oracle of the node;
- `eth_syncing` reads the sync state of the node;
- `net_listening` and `net_peerCount` read the peers of the node;
- `eth_capabilities` reads the retention policy of the node;
- `txpool_content`, `txpool_contentFrom` and `txpool_status` read the transaction pool of the node.

`testing_buildBlockV1` and `testing_commitBlockV1` build a new block, and the second one also makes it the head.
The chain view only reads the chain, so it serves neither.

## The blob base fee fixture

The file of `eth_blobBaseFee` expects 1 wei.
The head of the test chain has that blob base fee, and so would the block after it, so the file does not tell them apart.
The pinned file predates [ethereum/execution-apis#1004](https://github.com/ethereum/execution-apis/pull/1004), which defines the result as the blob base fee of the block after the latest one.
That pull request changes only the comment line of the file, so the expected value at the pin still holds.
The [fee tests](../test_fees.py) check that rule on synthetic chains, under the blob schedule at the time of the head.

## Error groups

The tests compare the error codes of the bindings with these groups.
They take the order of the groups from the table of reserved ranges in `src/error-groups/README.md` of the source.
