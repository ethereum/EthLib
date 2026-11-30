"""Write the three case files of this directory from the EIP-2537 and EIP-7951 assets of EIPs."""

# Run it on the pinned commit of EIPs, with the directory of this file as the output:
#
#     python -I extract_eip_cases.py <EIPs>/assets .
#
# It keeps the fields that the tests read, in the order of the assets, and drops the others.

import json
import sys
from pathlib import Path
from typing import TypedDict

# The EIP-2537 files that succeed, in the order the cases file keeps them.
# Each has a file of failing cases, named with the prefix `fail-`.
EIP2537 = [
    "add_G1_bls",
    "add_G2_bls",
    "mul_G1_bls",
    "mul_G2_bls",
    "msm_G1_bls",
    "msm_G2_bls",
    "map_fp_to_G1_bls",
    "map_fp2_to_G2_bls",
    "pairing_check_bls",
]

# The size in bytes of one MSM pair: a point and a 32-byte scalar.
# A G1 point takes 128 bytes, and a G2 point 256.
PAIR_SIZE = {"msm_G1_bls": 160, "msm_G2_bls": 288}

# An MSM with more pairs than this is kept apart, as one pair and a count.
MAX_PAIRS = 8


class Eip2537Case(TypedDict):
    """A case of EIP-2537 that succeeds."""

    Name: str
    Input: str
    Expected: str
    Gas: int


class Eip2537Failure(TypedDict):
    """A case of EIP-2537 that fails."""

    Name: str
    Input: str
    ExpectedError: str


class MsmCase(TypedDict):
    """A large MSM case, its input written as the count of its one repeated pair."""

    Name: str
    Count: int
    Expected: str
    Gas: int


class MsmRepeated(TypedDict):
    """The pair that the large MSM cases of one file repeat, and those cases."""

    Pair: str
    Cases: list[MsmCase]


class Eip7951Case(TypedDict):
    """A case of EIP-7951."""

    Name: str
    Input: str
    Expected: str


def _str(value: object) -> str:
    """A string of an asset; any other value raises TypeError."""
    if not isinstance(value, str):
        raise TypeError(f"expected a string, got {value!r}")
    return value


def _int(value: object) -> int:
    """An integer of an asset; a bool or any other value raises TypeError."""
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"expected an integer, got {value!r}")
    return value


def _row(value: object) -> dict[str, object]:
    """An object of an asset, by its string keys; any other value raises TypeError."""
    if not isinstance(value, dict):
        raise TypeError(f"expected an object, got {value!r}")
    return {_str(key): member for key, member in value.items()}


def _rows(path: Path) -> list[dict[str, object]]:
    """The array of objects that an asset file holds; any other value raises TypeError."""
    rows = json.loads(path.read_text())
    if not isinstance(rows, list):
        raise TypeError(f"expected an array in {path}, got {rows!r}")
    return [_row(row) for row in rows]


def pairs(name: str, data: str) -> int:
    """The number of MSM pairs in the hex input of a case."""
    return len(bytes.fromhex(data)) // PAIR_SIZE[name]


def is_large(name: str, data: str) -> bool:
    """Whether a hex input is that of an MSM with more than `MAX_PAIRS` pairs."""
    return name in PAIR_SIZE and pairs(name, data) > MAX_PAIRS


def eip2537_cases(assets: Path) -> dict[str, list[Eip2537Case] | list[Eip2537Failure]]:
    """Every EIP-2537 case except the large MSMs, keyed by file name."""
    result: dict[str, list[Eip2537Case] | list[Eip2537Failure]] = {}
    for name in EIP2537:
        rows = _rows(assets / "eip-2537" / f"{name}.json")
        result[name] = [
            Eip2537Case(
                Name=_str(c["Name"]),
                Input=_str(c["Input"]),
                Expected=_str(c["Expected"]),
                Gas=_int(c["Gas"]),
            )
            for c in rows
            if not is_large(name, _str(c["Input"]))
        ]
    for name in EIP2537:
        rows = _rows(assets / "eip-2537" / f"fail-{name}.json")
        result[f"fail-{name}"] = [
            Eip2537Failure(
                Name=_str(c["Name"]),
                Input=_str(c["Input"]),
                ExpectedError=_str(c["ExpectedError"]),
            )
            for c in rows
        ]
    return result


def eip2537_msm_repeated(assets: Path) -> dict[str, MsmRepeated]:
    """The large MSM cases, each input written as one pair and its count."""
    result: dict[str, MsmRepeated] = {}
    for name, size in PAIR_SIZE.items():
        rows = _rows(assets / "eip-2537" / f"{name}.json")
        large = [c for c in rows if is_large(name, _str(c["Input"]))]
        # Every large input repeats one pair, so the pair and the count give the input back.
        pair = _str(large[0]["Input"])[: 2 * size]
        cases: list[MsmCase] = []
        for c in large:
            data, case_name = _str(c["Input"]), _str(c["Name"])
            count = pairs(name, data)
            assert data == pair * count, case_name
            cases.append(
                MsmCase(
                    Name=case_name, Count=count, Expected=_str(c["Expected"]), Gas=_int(c["Gas"])
                )
            )
        result[name] = MsmRepeated(Pair=pair, Cases=cases)
    return result


def eip7951_cases(assets: Path) -> list[Eip7951Case]:
    """Every EIP-7951 case, without its price and its benchmark flag."""
    rows = _rows(assets / "eip-7951" / "test-vectors.json")
    return [
        Eip7951Case(Name=_str(c["Name"]), Input=_str(c["Input"]), Expected=_str(c["Expected"]))
        for c in rows
    ]


def main() -> None:
    assets, out = Path(sys.argv[1]), Path(sys.argv[2])
    (out / "eip2537_cases.json").write_text(json.dumps(eip2537_cases(assets), indent=1) + "\n")
    (out / "eip2537_msm_repeated.json").write_text(
        json.dumps(eip2537_msm_repeated(assets), indent=1) + "\n"
    )
    (out / "eip7951_cases.json").write_text(json.dumps(eip7951_cases(assets), indent=1))


if __name__ == "__main__":
    main()
