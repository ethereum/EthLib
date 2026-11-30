"""AES-GCM against the test vectors of NIST CAVP, `gcmtestvectors.zip`."""

from dataclasses import dataclass
from pathlib import Path
from typing import TypeAlias

import pytest

from ethlib.cryptography import aes
from ethlib.errors import AesError
from raising import raises

CAVP = Path(__file__).resolve().parent / "cavp"

# The archive that holds the whole files; the weekly job reads it.
ARCHIVE = "nist-cavp/gcmtestvectors"

# The encryption and decryption files for the two key sizes that EthLib implements.
ENCRYPT = ["gcmEncryptExtIV128.rsp", "gcmEncryptExtIV256.rsp"]
DECRYPT = ["gcmDecrypt128.rsp", "gcmDecrypt256.rsp"]

# EthLib accepts tags of 96 to 128 bits, the lengths of SP 800-38D §5.2.1.2 without Appendix C.
# The files also hold 32-bit and 64-bit tags, which EthLib rejects with its `shortTag` error.
SHORT_TAGS = (32, 64)
TAGS = {32, 64, 96, 104, 112, 120, 128}

SECTION = ("Keylen", "IVlen", "PTlen", "AADlen", "Taglen")

# The sections that the vendored excerpt of each file keeps, with every tag length.
# Each IV length of the files is there, with a text and data that end in a partial block.
EXCERPT = {"IVlen": {8, 96, 1024}, "PTlen": {104}, "AADlen": {160}}

# A section: its parameters in bits, and its text.
Section: TypeAlias = tuple[dict[str, int], str]


@dataclass(slots=True)
class GcmCase:
    """A case: its count, the parameters of its section, its byte fields, and its FAIL mark."""

    count: int
    params: dict[str, int]
    fields: dict[str, bytes]
    fail: bool = False


def _sections(text: str) -> tuple[str, list[Section]]:
    """The header of a file, and each section with its parameters and its text."""
    lines = text.splitlines(keepends=True)
    starts = [i for i, line in enumerate(lines) if line.startswith("[Keylen")]
    header = "".join(lines[: starts[0]])
    sections: list[Section] = []
    for start, end in zip(starts, starts[1:] + [len(lines)], strict=True):
        body = "".join(lines[start:end])
        params: dict[str, int] = {}
        for line in lines[start:end]:
            line = line.strip()
            if line.startswith("[") and " = " in line:
                key, value = line[1:-1].split(" = ")
                params[key] = int(value)
        sections.append((params, body))
    return header, sections


def excerpt(text: str) -> str:
    """The header of a file, and its sections that `EXCERPT` selects, unchanged."""
    header, sections = _sections(text)
    kept = [
        body
        for params, body in sections
        if all(params[key] in values for key, values in EXCERPT.items())
    ]
    return header + "".join(kept)


def _cases(params: dict[str, int], body: str) -> list[GcmCase]:
    """Each case of a section, with the parameters of the section in bits."""
    cases: list[GcmCase] = []
    case: GcmCase | None = None
    for line in body.splitlines():
        line = line.strip()
        if line.startswith("Count = "):
            case = GcmCase(count=int(line.split(" = ")[1]), params=params, fields={})
            cases.append(case)
        elif line == "FAIL":
            # A FAIL line follows the Count line of its case.
            if case is None:
                raise ValueError("a FAIL line before the first case")
            case.fail = True
        elif " = " in line and case is not None:
            key, value = line.split(" = ")
            case.fields[key] = bytes.fromhex(value)
        elif line.endswith(" =") and case is not None:
            case.fields[line[:-2]] = b""
    return cases


def _excerpt_name(name: str) -> str:
    return name.replace(".rsp", ".excerpt.rsp")


def _named_sections(names: list[str]) -> list[tuple[str, Section]]:
    """Each section of each vendored excerpt, with the name of its file."""
    return [
        (name, section)
        for name in names
        for section in _sections((CAVP / _excerpt_name(name)).read_text())[1]
    ]


def _params(sections: list[tuple[str, Section]]) -> list[pytest.ParameterSet]:
    """One test per section of each vendored excerpt."""
    params: list[pytest.ParameterSet] = []
    for name, section in sections:
        label = "-".join(str(section[0][key]) for key in SECTION)
        params.append(pytest.param(name, section, id=f"{name[:-4]}-{label}"))
    return params


ENCRYPT_SECTIONS = _named_sections(ENCRYPT)
DECRYPT_SECTIONS = _named_sections(DECRYPT)


def test_excerpt_covers_every_tag_length() -> None:
    for sections in (ENCRYPT_SECTIONS, DECRYPT_SECTIONS):
        # 3 IV lengths and 7 tag lengths for each of the 2 files, 15 cases a section.
        assert len(sections) == 2 * 3 * 7
        assert {section[0]["Taglen"] for _, section in sections} == TAGS
        for _, section in sections:
            cases = _cases(*section)
            assert len(cases) == 15
            for case in cases:
                assert len(case.fields["Key"]) * 8 == case.params["Keylen"]
                assert len(case.fields["IV"]) * 8 == case.params["IVlen"]
                assert len(case.fields["Tag"]) * 8 == case.params["Taglen"]
                assert len(case.fields["AAD"]) * 8 == case.params["AADlen"]
    # The decryption excerpts hold tags that do not authenticate their input.
    assert any(c.fail for _, section in DECRYPT_SECTIONS for c in _cases(*section))


@pytest.mark.parametrize("name, section", _params(ENCRYPT_SECTIONS))
def test_encrypt(name: str, section: Section) -> None:
    for case in _cases(*section):
        _encrypt(case)


@pytest.mark.parametrize("name, section", _params(DECRYPT_SECTIONS))
def test_decrypt(name: str, section: Section) -> None:
    for case in _cases(*section):
        _decrypt(case)


@pytest.mark.archive(ARCHIVE, *ENCRYPT, *DECRYPT)
@pytest.mark.parametrize("name", ENCRYPT + DECRYPT)
def test_excerpt_of_the_archive(archive: Path, name: str) -> None:
    # Each vendored excerpt is the selected sections of the NIST file, byte for byte.
    text = (archive / name).read_bytes().decode()
    assert excerpt(text).encode() == (CAVP / _excerpt_name(name)).read_bytes()


@pytest.mark.archive(ARCHIVE, *ENCRYPT, *DECRYPT)
@pytest.mark.parametrize("name", ENCRYPT + DECRYPT)
def test_whole_file(archive: Path, name: str) -> None:
    # Each file has 7875 cases: 525 sections of 15.
    # The sections cover every combination of the IV, text, data and tag lengths of the file.
    _, sections = _sections((archive / name).read_text())
    assert len(sections) == 525
    check = _encrypt if name in ENCRYPT else _decrypt
    for params, body in sections:
        cases = _cases(params, body)
        assert len(cases) == 15
        for case in cases:
            check(case)


def _encrypt(case: GcmCase) -> None:
    fields = case.fields
    tag_length = case.params["Taglen"] // 8
    if case.params["Taglen"] in SHORT_TAGS:
        with raises(AesError, f"EthLib.Cryptography.Aes.Gcm.Error.shortTag {tag_length}") as error:
            aes.gcm_encrypt(fields["Key"], fields["IV"], fields["PT"], fields["AAD"], tag_length)
        assert error.value.code == 2
        return
    out = aes.gcm_encrypt(fields["Key"], fields["IV"], fields["PT"], fields["AAD"], tag_length)
    assert out == fields["CT"] + fields["Tag"], case.count


def _decrypt(case: GcmCase) -> None:
    fields = case.fields
    tag_length = case.params["Taglen"] // 8
    args = (fields["Key"], fields["IV"], fields["CT"], fields["AAD"], fields["Tag"], tag_length)
    if case.params["Taglen"] in SHORT_TAGS:
        with raises(AesError, f"EthLib.Cryptography.Aes.Gcm.Error.shortTag {tag_length}") as error:
            aes.gcm_decrypt(*args)
        assert error.value.code == 2
    elif case.fail:
        # The file marks a case FAIL when the tag does not authenticate the input.
        assert "PT" not in case.fields
        with raises(AesError, "EthLib.Cryptography.Aes.Gcm.Error.authentication") as error:
            aes.gcm_decrypt(*args)
        assert error.value.code == 6
    else:
        assert aes.gcm_decrypt(*args) == fields["PT"], case.count
