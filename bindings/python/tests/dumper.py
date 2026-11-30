"""The YAML emission and the on-disk layout shared by the test-vector generators."""

import io
from collections.abc import Iterable, Mapping
from pathlib import Path

from ruamel.yaml import YAML
from ruamel.yaml.nodes import ScalarNode
from ruamel.yaml.representer import RoundTripRepresenter

# A case goes to `tests/cryptography/<spec>/<handler>/<case>/data.yaml`.
# The emitter is `ruamel.yaml` with `default_flow_style=None`.
# A representer writes each `0x…` string in single quotes.


def _build_data_yaml() -> YAML:
    yaml = YAML(pure=True)
    yaml.default_flow_style = None

    def _repr_none(self: RoundTripRepresenter, _: None) -> ScalarNode:
        return self.represent_scalar("tag:yaml.org,2002:null", "null")

    def _repr_str(self: RoundTripRepresenter, data: str) -> ScalarNode:
        # Without a style, the scalar is written as the representer's own `represent_str` writes it.
        style = "'" if data.startswith("0x") else None
        return self.represent_scalar("tag:yaml.org,2002:str", data, style=style)

    yaml.representer.add_representer(type(None), _repr_none)
    yaml.representer.add_representer(str, _repr_str)
    return yaml


_DATA_YAML = _build_data_yaml()


# ---- Hex encoding ---------------------------------------------------------


def hex_str(b: bytes) -> str:
    return "0x" + b.hex()


def hex_list(bs: Iterable[bytes]) -> list[str]:
    return [hex_str(b) for b in bs]


# ---- On-disk layout -------------------------------------------------------

# Output goes to the repo's top-level `tests/` directory.
_REPO = Path(__file__).resolve().parents[3]
ROOT = _REPO / "tests" / "cryptography"


def _dump(yaml: YAML, data: object) -> str:
    sio = io.StringIO()
    yaml.dump(data, sio)
    return sio.getvalue()


def write_case(spec: str, handler: str, case: str, data: Mapping[str, object]) -> Path:
    case_dir = ROOT / spec / handler / case
    case_dir.mkdir(parents=True, exist_ok=True)
    (case_dir / "data.yaml").write_text(_dump(_DATA_YAML, data))
    return case_dir
