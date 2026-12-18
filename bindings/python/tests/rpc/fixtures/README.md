# Vendored JSON-RPC tests

Each `.io` file is one request of the execution JSON-RPC API and its response, from `tests/<method>/` of the source.
These directories keep the layout of the source, one directory for each method.

The directory `error-groups` holds the groups of error codes of the API, from `src/error-groups/` of the source.

The file `eth/sign.yaml` is `src/eth/sign.yaml` of the source, which defines `eth_sign`.
Its example signs the message `0xdeadbeaf` for one address, and the tests recover that address from its signature and the personal digest of ERC-191.

- Source: [`ethereum/execution-apis`](https://github.com/ethereum/execution-apis) at commit `074c220c6a19b89f5c75642c23a44e036c35a60c`.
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
The file of `eth_capabilities` is marked `speconly` too.
Its test checks the schema, the head of the chain, and block 0 as the oldest block of each resource.
The result of `eth_createAccessList` is an object, which the tests check against its schema in `src/eth/execute.yaml`.

The view serves `eth_blockNumber`, `eth_chainId`, `eth_config`, `net_version`, `eth_getTransactionByHash`, `eth_getTransactionByBlockHashAndIndex`, `eth_getTransactionByBlockNumberAndIndex`, `eth_getHeaderByHash`, `eth_getHeaderByNumber`, `eth_getBlockByHash`, `eth_getBlockByNumber`, `eth_getBlockTransactionCountByHash`, `eth_getBlockTransactionCountByNumber`, `eth_getTransactionReceipt`, `eth_getBlockReceipts`, `eth_getLogs`, the account queries `eth_getBalance`, `eth_getTransactionCount`, `eth_getCode`, `eth_getStorageAt` and `eth_getStorageValues`, the proof `eth_getProof`, the calls `eth_call`, `eth_estimateGas` and `eth_createAccessList`, the fee methods `eth_feeHistory`, `eth_baseFee` and `eth_blobBaseFee`, the report `eth_capabilities`, and the four raw getters `debug_getRawHeader`, `debug_getRawBlock`, `debug_getRawTransaction` and `debug_getRawReceipts`.
The view also serves the submission `eth_sendRawTransaction`, the simulation `eth_simulateV1`, and the traces `debug_traceTransaction`, `debug_traceBlockByNumber`, `debug_traceBlockByHash` and `debug_traceCall`, with the opcode logger or the call tracer.
The tests compare each trace value for value, even in a file marked `speconly`.
The source leaves only the text of an error free, and for the call tracer the text of a `Panic(uint256)` revert reason, so the tests compare neither.
Two files of `debug_traceCall`, `trace-call-omitted-block.io` and `trace-call-opcode-default.io`, trace a call at the Amsterdam head.
Their results also hold `regularGasUsed`, `stateGasUsed` and `gasRefund`, which go-ethereum writes for the gas of EIP-8037.
The schema at the pin does not define these fields, and [ethereum/execution-apis#852](https://github.com/ethereum/execution-apis/pull/852) proposes them.
EthLib does not write them yet, so the tests mark both files as planned: each must fail until EthLib writes the fields.
A separate test runs every other check of the two files, with the three fields left out of the expected result.
The two block access-list methods run against the same chain and the `bal` files, since the pin has no `.io` fixture for them.

The [tests of `eth_simulateV1`](../test_simulate.py) send every fixture request to the chain view.
For a JSON-RPC error, they compare only the code.
For a result, they compare every simulated block, including the results of its calls.
They omit the `message` field of each call error from the comparison.
For a revert (code `3`), they first check that the message starts with `execution reverted`.

The trie suite also checks each answer of `eth_getProof` against the state root of block 60.

The tests of `eth_estimateGas` also call with the estimate as the gas limit, and with one gas less.
The first call must complete, and the second must fail with a gas error, code 800 or 801.
Three files of Osaka blocks need exactly the cap of EIP-7825, `2^24`.
Their creation code reverts when it starts with less gas than it needs, so for them the second call must fail with code 3.

Two files of `eth_getStorageAt` and one of `debug_traceBlockByNumber` answer with an error, because a reader rejects a parameter.
The files of `eth_getStorageAt` and of the raw getters that answer with an error go through the view, and also through the readers alone.
The tests compare only the code of that error, since the source fixes the code of an error and not its message.

Some files name a block by an object of EIP-1898, or by a hash written as a string.
The tests also check how the reader reads that block parameter.

## Methods that are not vendored

The source has five method directories under `tests/` that EthLib does not vendor.
They answer from state of the node that the test chain alone does not fix:

- `eth_gasPrice` and `eth_maxPriorityFeePerGas` read the gas price oracle of the node;
- `eth_syncing` reads the sync state of the node;
- `net_listening` and `net_peerCount` read the peers of the node.

## The build fixtures

The files of `testing_buildBlockV1` build a block on the head and leave the chain as it is.
EthLib vendors three of them.
It leaves out `build-block-from-mempool.io`, which takes its transactions from the transaction pool of the node.

The file with an invalid transaction expects code -32000, which the method does not list; the tests compare only that code.

## The commit fixtures

The files of `testing_commitBlockV1` build a block on the head and make it the new head.
They run in the order of their names on one node, as the notes on ordering in `tools/testgen/generators.go` of the source say, so each starts from the head that the file before it left.
EthLib vendors four of them, and the tests run them in that order on one chain view.
It leaves out `commit-block-z-from-mempool.io`, which takes its transactions from the transaction pool of the node.

The file with an invalid transaction expects code -32000 too, and the head that it reads afterwards is the head before the call.

## The transaction pool fixtures

The files of `txpool_content`, `txpool_contentFrom` and `txpool_status` check the schema only.
Their pool is the choice of the node, and the test chain does not fix it.
The [pool tests](../test_txpool.py) give the transactions of the content file as the pool.
At the head of the test chain, one of their senders has nonce 0, so its nonces 1 to 3 are queued there.

## The blob base fee fixture

The file of `eth_blobBaseFee` expects 1 wei, the blob base fee of the block after the head.
The head of the test chain has the same blob base fee, so the file does not tell the two blocks apart.
The [fee tests](../test_fees.py) check the rule of the next block on synthetic chains, under the blob schedule at the time of the head.

## Error groups

The tests compare the error codes of the bindings with these groups.
They take the order of the groups from the table of reserved ranges in `src/error-groups/README.md` of the source.
