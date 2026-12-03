"""The BIP-39 seed against the vectors that BIP-39 links, and against hashlib."""

import hashlib
import unicodedata
from pathlib import Path

import pytest

from ethlib.cryptography.bip39 import mnemonic_to_seed
from json_values import as_list, load
from raising import raises

# The vectors of trezor/python-mnemonic, vectors.json, at b57a5ad77a981e743f4167ab2f7927a55c1e82a8.
#
# Each is [entropy, mnemonic, seed, extended key], and every seed takes the passphrase TREZOR.
VECTORS = Path(__file__).resolve().parent / "vectors" / "vectors.json"

# BIP-39, section "Test vectors": the passphrase of every vector.
PASSPHRASE = "TREZOR"


def _vectors() -> list[tuple[str, str, bytes]]:
    """The (language, mnemonic, seed) triples of the file, in order."""
    data = load(VECTORS)
    assert isinstance(data, dict)
    out: list[tuple[str, str, bytes]] = []
    for language in data:
        for vector in as_list(data, language):
            assert isinstance(vector, list) and len(vector) == 4
            mnemonic, seed = vector[1], vector[2]
            assert isinstance(mnemonic, str) and isinstance(seed, str)
            out.append((language, mnemonic, bytes.fromhex(seed)))
    return out


CASES = _vectors()


def test_file_is_read_whole() -> None:
    # Twelve word lists of 24 vectors each.
    assert len(CASES) == 12 * 24


@pytest.mark.parametrize(("language", "mnemonic", "seed"), CASES)
def test_vector(language: str, mnemonic: str, seed: bytes) -> None:
    assert mnemonic_to_seed(mnemonic, PASSPHRASE) == seed, language


@pytest.mark.parametrize(("language", "mnemonic", "seed"), CASES)
def test_vector_from_composed_text(language: str, mnemonic: str, seed: bytes) -> None:
    # The sentence in NFC, so Hangul syllables and accented letters reach the seed precomposed.
    assert mnemonic_to_seed(unicodedata.normalize("NFC", mnemonic), PASSPHRASE) == seed, language


def test_some_sentences_need_normalization() -> None:
    # The Japanese sentences separate words with U+3000, which NFKD maps to a space.
    # So the vectors above check the normalization of the sentence.
    changed = {language for language, m, _ in CASES if unicodedata.normalize("NFKD", m) != m}
    assert changed == {"japanese"}


def _reference(mnemonic: str, passphrase: str) -> bytes:
    """BIP-39 "From mnemonic to seed" with hashlib, as an independent oracle."""
    password = unicodedata.normalize("NFKD", mnemonic).encode()
    salt = unicodedata.normalize("NFKD", "mnemonic" + passphrase).encode()
    return hashlib.pbkdf2_hmac("sha512", password, salt, 2048, 64)


# Pairs of strings that differ before NFKD and agree after it.
#
# - A precomposed letter and a letter followed by its combining mark.
# - A compatibility ligature and its letters.
# - Two combining marks in the two orders that canonical ordering makes one.
# - A full-width letter and its ASCII letter.
EQUIVALENT = [
    ("caf\u00e9", "cafe\u0301"),
    ("\ufb01ve", "five"),
    ("a\u0323\u0301", "a\u0301\u0323"),
    ("\uff21", "A"),
]


@pytest.mark.parametrize(("left", "right"), EQUIVALENT)
def test_equivalent_sentences_give_one_seed(left: str, right: str) -> None:
    assert left != right
    assert mnemonic_to_seed(left) == mnemonic_to_seed(right) == _reference(left, "")


@pytest.mark.parametrize(("left", "right"), EQUIVALENT)
def test_equivalent_passphrases_give_one_seed(left: str, right: str) -> None:
    sentence = "abandon " * 11 + "about"
    seed = mnemonic_to_seed(sentence, left)
    assert seed == mnemonic_to_seed(sentence, right) == _reference(sentence, left)


@pytest.mark.parametrize(
    ("mnemonic", "passphrase"),
    [
        ("", ""),
        ("not a valid sentence", ""),
        ("x" * 200, "y" * 200),
        ("\U0001f511", "\u00df"),
        # A passphrase of a leading combining mark, a Hangul syllable, U+3000 and a ligature.
        ("abandon", "\u0301\uac00\u3000\ufb01"),
    ],
)
def test_any_sentence_gives_a_seed(mnemonic: str, passphrase: str) -> None:
    # BIP-39 checks no word and no checksum, and a long sentence is hashed down by HMAC.
    seed = mnemonic_to_seed(mnemonic, passphrase)
    assert len(seed) == 64
    assert seed == _reference(mnemonic, passphrase)


def test_absent_passphrase_is_empty() -> None:
    assert mnemonic_to_seed("abandon") == mnemonic_to_seed("abandon", "")


def test_rejects_non_str() -> None:
    # Wrong types on purpose: the test asserts the runtime rejection.
    with raises(TypeError, "mnemonic must be str"):
        mnemonic_to_seed(b"abandon")  # ty: ignore[invalid-argument-type]
    with raises(TypeError, "passphrase must be str"):
        mnemonic_to_seed("abandon", b"")  # ty: ignore[invalid-argument-type]
