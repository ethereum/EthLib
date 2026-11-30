"""The vendored block access lists against the release archive of execution-specs."""

from functools import cache
from pathlib import Path

import pytest

from ethlib import JsonValue
from json_values import as_int, as_list, as_object, as_str, load

ARCHIVE = "execution-specs/tests@v21.0.3/fixtures"

_FILE = Path(__file__).resolve().parents[4] / "tests" / "execution" / "blocks"
CASES = as_list(load(_FILE / "block_access_lists.json"))

pytestmark = pytest.mark.archive(ARCHIVE, *sorted({as_str(case, "source") for case in CASES}))


@cache
def _fixture(root: Path, source: str) -> dict[str, JsonValue]:
    return as_object(load(root / source))


def test_cases(archive: Path) -> None:
    for case in CASES:
        fixture = _fixture(archive, as_str(case, "source"))
        payload = as_object(
            fixture, as_str(case, "test"), "engineNewPayloads", as_int(case, "payload")
        )
        params = as_object(payload, "params", 0)
        # The list, the gas limit and the error are those of the release.
        assert as_object(case)["bal"] == as_str(params, "blockAccessList").removeprefix("0x")
        assert as_object(case)["gasLimit"] == int(as_str(params, "gasLimit"), 16)
        assert as_object(case)["error"] == payload.get("validationError")
