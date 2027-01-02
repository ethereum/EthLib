"""The runner of the reorg fixtures of execution-spec-tests, on the execution node of EthLib."""

import hashlib
import itertools
from dataclasses import dataclass, field

from archives import MismatchError
from ethlib import JsonValue, engine
from ethlib.cryptography.keccak import keccak256
from ethlib.execution.blocks import RecentBlock
from json_values import as_bool, as_list, as_object, as_optional_str, as_str, typed

# The source leaves the transactions of a build to each node, and EthLib specifies no pool.
# So a fixture that sends a transaction to the pool does not run.
POOL = "EthLib specifies no transaction pool, so the builder of the node export takes none"

# The tests of the source whose fixtures send transactions to the pool, by module and function.
# The catalogue plans their cases as not runnable, so that the report does not count them.
POOL_TESTS = frozenset(
    {
        "tests/reorg/test_payload_building_reorg.py::test_pool_tx_built_after_reorg_out",
        "tests/reorg/test_payload_building_reorg.py::test_pool_tx_reorged_out_of_built_payload",
        "tests/reorg/test_payload_building_reorg.py::test_two_built_payloads_same_parent",
        "tests/reorg/test_tx_receipts_logs_reorg.py::test_txpool_reinjection_after_reorg",
    }
)

# In the tests of peer sync, the node fetches a branch from a peer, not through the Engine API.
# The runner drives only the Engine API, so their cases do not run.
PEER = "the node syncs a branch from a peer, and the runner drives no peer"

# The reorg tests of execution-specs that serve a branch from a peer, by file and function.
PEER_TESTS = frozenset(
    {
        "tests/reorg/test_peer_sync_reorg.py::test_reorg_to_branch_from_peer",
        "tests/reorg/test_peer_sync_reorg.py::test_sync_head_from_peer",
    }
)

# The observations of the chain that the runner does not check, each with its reason.
UNCHECKED = {"assertTxStatus": POOL}

# The observations that the runner checks with JSON-RPC queries on the chain view of the node.
QUERIES = ("assertState", "assertReceipt", "assertLogs")

# The block tags of the JSON-RPC API; any other block of a step is a label.
TAGS = ("latest", "earliest", "safe", "finalized", "pending")

ZERO = "0x" + "00" * 32

# The version of `engine_newPayload` for a payload that a version of `engine_getPayload` returns.
# Version 5 of the request serves Osaka and the BPO forks, whose payloads take version 4.
NEW_PAYLOAD_VERSION = {1: 1, 2: 2, 3: 3, 4: 4, 5: 4, 6: 5}

# The version of `engine_forkchoiceUpdated` at the fork of a genesis block.
FORKCHOICE_VERSION = {
    "paris": 1,
    "shapella": 2,
    **dict.fromkeys(["dencun", "pectra", "fusaka", "bpo1", "bpo2", "bpo3", "bpo4", "bpo5"], 3),
    # The heze-devnet-0 note keeps Amsterdam's version 4 for Heze.
    # https://notes.ethereum.org/@ethpandaops/heze-devnet-0
    **dict.fromkeys(["glamsterdam", "heze"], 4),
}

# The prefix of a blob versioned hash, by EIP-4844.
VERSIONED_HASH_VERSION_KZG = b"\x01"


def sends_transactions(steps: list[JsonValue]) -> bool:
    """Whether a script, with its branches, sends a transaction to the pool."""
    return any(
        as_str(step, "type") == "sendRawTransaction"
        or any(
            sends_transactions(as_list(branch))
            for branch in as_object(as_object(step).get("branches", {})).values()
        )
        for step in steps
    )


def serves_peer(steps: list[JsonValue]) -> bool:
    """Whether a script, with its branches, serves a branch from a peer."""
    return any(
        as_str(step, "type") == "servePeer"
        or any(
            serves_peer(as_list(branch))
            for branch in as_object(as_object(step).get("branches", {})).values()
        )
        for step in steps
    )


def _versioned_hash(commitment: str) -> str:
    """The versioned hash of a KZG commitment: its SHA-256 hash with the first byte replaced."""
    digest = hashlib.sha256(bytes.fromhex(commitment.removeprefix("0x"))).digest()
    return "0x" + (VERSIONED_HASH_VERSION_KZG + digest[1:]).hex()


def _request(method: str, params: list[JsonValue]) -> dict[str, JsonValue]:
    return {"jsonrpc": "2.0", "id": 1, "method": method, "params": params}


def _integer(value: JsonValue) -> int:
    """An integer that a fixture or an answer writes as a number or as its decimal text."""
    if isinstance(value, bool) or not isinstance(value, (int, str)):
        raise TypeError(f"expected an integer or its decimal text, got {value!r}")
    return int(value)


def _has_error(status: dict[str, JsonValue]) -> bool:
    """Whether a payload status gives a validation error that is not empty."""
    error = status.get("validationError")
    return error is not None and error != ""


@dataclass
class ReorgScript:
    """The script of one fixture on one node: the requests sent so far, and the block labels."""

    fixture: dict[str, JsonValue]
    config: dict[str, object]
    state: bytes
    anchor: RecentBlock
    # The block hash of each label, and the parent hash and the number of each block hash.
    hashes: dict[str, str] = field(init=False, default_factory=dict)
    parents: dict[str, str] = field(init=False, default_factory=dict)
    numbers: dict[str, int] = field(init=False, default_factory=dict)
    # The `engine_newPayload` request of each label.
    payloads: dict[str, dict[str, JsonValue]] = field(init=False, default_factory=dict)
    # The requests sent, and the answers of the last run, which may run requests ahead.
    sent: list[dict[str, JsonValue]] = field(init=False, default_factory=list)
    answers: list[tuple[dict[str, JsonValue], dict[str, JsonValue]]] = field(
        init=False, default_factory=list
    )
    # The forkchoice state after the last request, and the attributes of each payload ID.
    forkchoice: dict[str, JsonValue] = field(init=False, default_factory=dict)
    attributes: dict[str, dict[str, JsonValue]] = field(init=False, default_factory=dict)
    payload_id: str | None = field(init=False, default=None)

    def __post_init__(self) -> None:
        genesis = "0x" + keccak256(self.anchor[1]).hex()
        self.hashes |= {"genesis": genesis, "zero": ZERO}
        self.numbers[genesis] = 0
        self.forkchoice = {"headBlockHash": genesis}
        for label, block in as_object(self.fixture, "blocks").items():
            payload = as_object(block, "payload")
            params = as_list(payload, "params")
            self._label(label, as_str(block, "parent"), as_object(params[0]))
            self.payloads[label] = _request(
                f"engine_newPayloadV{payload['newPayloadVersion']}", params
            )

    def _label(self, label: str, parent: str, payload: dict[str, JsonValue]) -> None:
        block = as_str(payload, "blockHash")
        self.hashes[label] = block
        self.parents[block] = self.hashes[parent]
        self.numbers[block] = int(as_str(payload, "blockNumber"), 16)

    def start(self) -> None:
        """Make the genesis block the head, as the consumer does before the steps."""
        version = FORKCHOICE_VERSION[self.anchor[0]]
        request = self._forkchoice_request({"head": "genesis", "version": version})
        answer = self._call(request, [])
        assert as_str(answer, "result", "payloadStatus", "status") == "VALID", answer

    def _call(
        self, request: dict[str, JsonValue], ahead: list[dict[str, JsonValue]]
    ) -> dict[str, JsonValue]:
        """The answer to a request after those sent, running the requests `ahead` too if needed."""
        index = len(self.sent)
        self.sent.append(request)
        # The node answers each request from those before it alone, so a run ahead stays valid.
        # A request ahead that the export refuses would fail the run, so the run is then redone.
        if index >= len(self.answers) or self.answers[index][0] != request:
            try:
                results = self._run(self.sent + ahead)
            except engine.EngineError:
                if not ahead:
                    raise
                results = self._run(self.sent)
            self.answers = results
        _, out = self.answers[index]
        self.forkchoice = as_object(out, "forkchoice")
        return as_object(out, "response")

    def _run(
        self, requests: list[dict[str, JsonValue]]
    ) -> list[tuple[dict[str, JsonValue], dict[str, JsonValue]]]:
        results = engine.run_node(self.config, self.state, self.anchor, requests)
        # The node answers in JSON values, read once here so that the script narrows each read.
        return [
            (request, as_object(typed(result)))
            for request, result in zip(requests, results, strict=True)
        ]

    def _forkchoice_request(self, step: dict[str, JsonValue]) -> dict[str, JsonValue]:
        state: dict[str, JsonValue] = {
            "headBlockHash": self.hashes[as_str(step, "head")],
            "safeBlockHash": self.hashes[as_str(step.get("safe", "zero"))],
            "finalizedBlockHash": self.hashes[as_str(step.get("finalized", "zero"))],
        }
        return _request(
            f"engine_forkchoiceUpdatedV{step['version']}", [state, step.get("payloadAttributes")]
        )

    def _ahead(self, steps: list[JsonValue]) -> list[dict[str, JsonValue]]:
        """The requests of the next steps, up to the first one that needs an answer first."""
        requests: list[dict[str, JsonValue]] = []
        for value in steps:
            step = as_object(value)
            kind = as_str(step, "type")
            if kind == "forkchoiceUpdated":
                labels = (
                    as_str(step, "head"),
                    as_str(step.get("safe", "zero")),
                    as_str(step.get("finalized", "zero")),
                )
                if not all(label in self.hashes for label in labels):
                    break
                requests.append(self._forkchoice_request(step))
            elif kind == "newPayload" and as_str(step, "block") in self.payloads:
                requests.append(self.payloads[as_str(step, "block")])
            elif kind in ("newPayload", "getPayload", *QUERIES):
                break
        return requests

    def run(self, steps: list[JsonValue]) -> None:
        """Run steps in order, each Engine API step followed by the branch of its outcome."""
        for i, value in enumerate(steps):
            step = as_object(value)
            kind = as_str(step, "type")
            if kind == "newPayload":
                request = self.payloads[as_str(step, "block")]
            elif kind == "forkchoiceUpdated":
                request = self._forkchoice_request(step)
            elif kind == "getPayload":
                self._get_payload(step)
                continue
            elif kind == "assertHead":
                self._assert_head(step)
                continue
            elif kind == "assertCanonical":
                self._assert_canonical(step)
                continue
            elif kind == "assertState":
                self._assert_state(step)
                continue
            elif kind == "assertReceipt":
                self._assert_receipt(step)
                continue
            elif kind == "assertLogs":
                self._assert_logs(step)
                continue
            else:
                assert kind in UNCHECKED, kind
                continue
            answer = self._call(request, self._ahead(steps[i + 1 :]))
            if kind == "forkchoiceUpdated" and "result" in answer:
                self._remember_build(step, as_object(answer, "result"))
            outcome = next(
                (
                    as_object(o)
                    for o in as_list(step, "expect")
                    if self._matches(step, as_object(o), answer)
                ),
                None,
            )
            if outcome is None and kind == "newPayload":
                # An ACCEPTED answer where the case lists only VALID is a difference, not a crash.
                block = as_str(step, "block")
                valid = {"id": "valid", "status": "VALID", "latestValidHash": block}
                accepted = {"status": "ACCEPTED", "latestValidHash": None, "validationError": None}
                if step["expect"] == [valid] and answer == {"result": accepted}:
                    raise MismatchError(
                        f"newPayload step {i} block {block} expected VALID got ACCEPTED"
                    )
            assert outcome is not None, (step, answer)
            branches = as_object(step.get("branches", {}))
            self.run(as_list(branches.get(as_str(outcome, "id"), [])))

    def _remember_build(self, step: dict[str, JsonValue], result: dict[str, JsonValue]) -> None:
        # A request for a payload reads the ID of the last update that did not fail.
        self.payload_id = as_optional_str(result, "payloadId")
        if self.payload_id is not None:
            self.attributes[self.payload_id] = as_object(step, "payloadAttributes")

    def _matches(
        self,
        step: dict[str, JsonValue],
        outcome: dict[str, JsonValue],
        answer: dict[str, JsonValue],
    ) -> bool:
        """Whether an answer meets every field that an outcome sets."""
        error = answer.get("error")
        if "errorCode" in outcome:
            return error is not None and _integer(as_object(error)["code"]) == _integer(
                outcome["errorCode"]
            )
        if as_bool(outcome.get("anyError", False)):
            return error is not None
        if error is not None:
            return False
        result = as_object(answer, "result")
        status = (
            as_object(result, "payloadStatus") if step["type"] == "forkchoiceUpdated" else result
        )
        checks = [
            "status" not in outcome or status["status"] == outcome["status"],
            self._latest_valid(
                as_str(outcome.get("latestValidHash", "any")),
                as_optional_str(status, "latestValidHash"),
            ),
            outcome.get("validationError") != "required" or _has_error(status),
            outcome.get("validationError") != "none" or not _has_error(status),
            outcome.get("payloadId") != "nonNull" or result.get("payloadId") is not None,
            outcome.get("payloadId") != "null" or result.get("payloadId") is None,
            "headMoved" not in outcome
            or (self.forkchoice["headBlockHash"] == self.hashes[as_str(step, "head")])
            == outcome["headMoved"],
        ]
        return all(checks)

    def _latest_valid(self, expected: str, got: str | None) -> bool:
        if expected == "any":
            return True
        if expected == "null":
            return got is None
        return got == self.hashes[expected]

    def _get_payload(self, step: dict[str, JsonValue]) -> None:
        """Read the build of the last payload ID, check it, and bind its label."""
        version = _integer(step["version"])
        assert self.payload_id is not None, step
        answer = self._call(_request(f"engine_getPayloadV{version}", [self.payload_id]), [])
        assert "result" in answer, (step, answer)
        result: dict[str, JsonValue] = (
            as_object(answer, "result") if version > 1 else {"executionPayload": answer["result"]}
        )
        payload = as_object(result, "executionPayload")
        assert payload["parentHash"] == self.hashes[as_str(step, "parent")], (step, payload)
        transactions = as_list(payload, "transactions")
        for ref in as_list(step.get("transactionsInclude", [])):
            assert self._transaction(as_object(ref)) in transactions, (step, ref)
        for ref in as_list(step.get("transactionsExclude", [])):
            assert self._transaction(as_object(ref)) not in transactions, (step, ref)
        params: list[JsonValue] = [payload]
        new_version = NEW_PAYLOAD_VERSION[version]
        if new_version >= 3:
            # The builder of the export takes no transaction, so the bundle is empty today.
            commitments = as_list(result, "blobsBundle", "commitments")
            versioned_hashes: list[JsonValue] = [_versioned_hash(as_str(c)) for c in commitments]
            root = self.attributes[self.payload_id]["parentBeaconBlockRoot"]
            params += [versioned_hashes, root]
        if new_version >= 4:
            params.append(result["executionRequests"])
        self._label(as_str(step, "bind"), as_str(step, "parent"), payload)
        self.payloads[as_str(step, "bind")] = _request(f"engine_newPayloadV{new_version}", params)

    def _transaction(self, ref: dict[str, JsonValue]) -> str:
        params = as_list(self.payloads[as_str(ref, "block")], "params")
        return as_str(params[0], "transactions", _integer(ref.get("index", 0)))

    def _assert_head(self, step: dict[str, JsonValue]) -> None:
        for name, key in (
            ("latest", "headBlockHash"),
            ("safe", "safeBlockHash"),
            ("finalized", "finalizedBlockHash"),
        ):
            if name in step:
                assert self.forkchoice[key] == self.hashes[as_str(step, name)], (
                    step,
                    self.forkchoice,
                )

    def _assert_canonical(self, step: dict[str, JsonValue]) -> None:
        # The canonical chain is the chain of the head, by the parents of the blocks.
        chain: dict[int, str] = {}
        block = as_str(self.forkchoice, "headBlockHash")
        while True:
            chain[self.numbers[block]] = block
            if block == self.hashes["genesis"]:
                break
            block = self.parents[block]
        for height, expected in as_object(step, "blocks").items():
            want = None if expected is None else self.hashes[as_str(expected)]
            assert chain.get(int(height, 16)) == want, (step, chain)

    def _query(self, method: str, params: list[JsonValue]) -> JsonValue:
        """The result of a JSON-RPC query on the chain view of the node after the requests sent."""
        answer = self._call(_request(method, params), [])
        assert "result" in answer, (method, params, answer)
        return answer["result"]

    def _block(self, at: str) -> str:
        return at if at in TAGS else self.hashes[at]

    def _assert_state(self, step: dict[str, JsonValue]) -> None:
        at = self._block(as_str(step, "at"))
        for address, value in as_object(step, "accounts").items():
            account = as_object(value)
            queries: list[tuple[str, str, list[JsonValue]]] = [
                ("balance", "eth_getBalance", [address, at]),
                ("nonce", "eth_getTransactionCount", [address, at]),
            ]
            for name, method, params in queries:
                if name in account:
                    got = int(as_str(self._query(method, params)), 16)
                    assert got == int(as_str(account, name), 16), (step, address, name, got)
            if "code" in account:
                code = self._query("eth_getCode", [address, at])
                assert code == account["code"], (step, address, code)
            for slot, stored in as_object(account.get("storage", {})).items():
                got = int(as_str(self._query("eth_getStorageAt", [address, slot, at])), 16)
                assert got == int(as_str(stored), 16), (step, address, slot, got)

    def _assert_receipt(self, step: dict[str, JsonValue]) -> None:
        # The receipt names the block of the step, or there is none on the canonical chain.
        raw = bytes.fromhex(self._transaction(as_object(step, "tx")).removeprefix("0x"))
        receipt = self._query("eth_getTransactionReceipt", ["0x" + keccak256(raw).hex()])
        got = None if receipt is None else as_object(receipt)["blockHash"]
        want = self.hashes[as_str(step, "block")] if "block" in step else None
        assert got == want, (step, receipt)

    def _assert_logs(self, step: dict[str, JsonValue]) -> None:
        # The logs of the address come from the listed blocks, in order.
        address = as_str(step, "address")
        query: dict[str, JsonValue] = {
            "address": address,
            "fromBlock": self._block(as_str(step, "fromBlock")),
            "toBlock": self._block(as_str(step, "toBlock")),
        }
        logs = [as_object(log) for log in as_list(self._query("eth_getLogs", [query]))]
        assert all(log["address"] == address.lower() for log in logs), (step, logs)
        got = [block for block, _ in itertools.groupby(log["blockHash"] for log in logs)]
        assert got == [self.hashes[as_str(label)] for label in as_list(step, "blocks")], (
            step,
            logs,
        )


def run(
    fixture: dict[str, JsonValue], config: dict[str, object], state: bytes, anchor: RecentBlock
) -> None:
    """Run the script of a fixture on a node that starts from its genesis block."""
    # `minReorgDepth` bounds the reorganizations of client software, and the node has no bound.
    steps = as_list(fixture, "steps")
    # A new test of the source that sends transactions fails here until it joins POOL_TESTS.
    assert not sends_transactions(steps), f"{POOL}; add the test of this fixture to POOL_TESTS"
    script = ReorgScript(fixture, config, state, anchor)
    script.start()
    script.run(steps)
