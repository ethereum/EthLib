"""BIP-39 sentences of entropy against the vectors that BIP-39 links, and against hashlib."""

import hashlib
import random
from pathlib import Path

import pytest

from ethlib.cryptography.bip39 import Bip39Error, entropy_to_mnemonic, mnemonic_to_entropy
from json_values import as_list, load
from raising import raises

# The vectors of trezor/python-mnemonic, vectors.json, at b57a5ad77a981e743f4167ab2f7927a55c1e82a8.
#
# Each is [entropy, mnemonic, seed, extended key].
VECTORS = Path(__file__).resolve().parent / "vectors" / "vectors.json"

# The English list of BIP-39, at bitcoin/bips 1c7f8c0385d6984efd52e6e05f9cc087f9608b54.
WORDLIST = Path(__file__).resolve().parents[4] / "tests" / "cryptography" / "bip39" / "english.txt"
WORDS = WORDLIST.read_text(encoding="ascii").split("\n")[:-1]

# The error of each failure, as `MnemonicError` names it.
PREFIX = "EthLib.Cryptography.Bip39.MnemonicError."

# BIP-39 "Generating the mnemonic": the entropy lengths in bytes, 128 to 256 bits.
SIZES = (16, 20, 24, 28, 32)


def _english() -> list[tuple[bytes, str]]:
    """The (entropy, mnemonic) pairs of the English vectors, in order."""
    data = load(VECTORS)
    assert isinstance(data, dict)
    out: list[tuple[bytes, str]] = []
    for vector in as_list(data, "english"):
        assert isinstance(vector, list) and len(vector) == 4
        entropy, mnemonic = vector[0], vector[1]
        assert isinstance(entropy, str) and isinstance(mnemonic, str)
        out.append((bytes.fromhex(entropy), mnemonic))
    return out


CASES = _english()


def _sentence(entropy: bytes, checksum_flip: int = 0) -> str:
    """BIP-39 "Generating the mnemonic" with hashlib, as an independent oracle.

    `checksum_flip` is XORed into the checksum, so a nonzero value gives a wrong checksum.
    """
    bits = 8 * len(entropy)
    checksum_bits = bits // 32
    checksum = hashlib.sha256(entropy).digest()[0] >> (8 - checksum_bits)
    value = (int.from_bytes(entropy, "big") << checksum_bits) | (checksum ^ checksum_flip)
    count = (bits + checksum_bits) // 11
    return " ".join(WORDS[(value >> (11 * (count - 1 - k))) & 0x7FF] for k in range(count))


def test_word_list_is_read_whole() -> None:
    # 2048 distinct words, sorted, so a binary search would also find each one.
    assert len(WORDS) == 2048
    assert WORDS == sorted(set(WORDS))


def test_file_is_read_whole() -> None:
    # 24 English vectors: 8 of each of 128, 192 and 256 bits.
    assert len(CASES) == 24
    assert sorted({len(entropy) for entropy, _ in CASES}) == [16, 24, 32]


@pytest.mark.parametrize(("entropy", "mnemonic"), CASES)
def test_vector_to_mnemonic(entropy: bytes, mnemonic: str) -> None:
    assert entropy_to_mnemonic(entropy) == mnemonic == _sentence(entropy)


@pytest.mark.parametrize(("entropy", "mnemonic"), CASES)
def test_vector_to_entropy(entropy: bytes, mnemonic: str) -> None:
    assert mnemonic_to_entropy(mnemonic) == entropy


@pytest.mark.parametrize("size", SIZES)
def test_random_entropy_against_hashlib(size: int) -> None:
    # Fixed seeds, so a failure reproduces.
    rng = random.Random(size)
    for _ in range(64):
        entropy = rng.randbytes(size)
        mnemonic = entropy_to_mnemonic(entropy)
        assert mnemonic == _sentence(entropy)
        assert len(mnemonic.split(" ")) == (8 * size + 8 * size // 32) // 11
        assert mnemonic_to_entropy(mnemonic) == entropy


@pytest.mark.parametrize("size", [n for n in range(40) if n not in SIZES])
def test_entropy_of_another_length_is_rejected(size: int) -> None:
    with raises(Bip39Error, f"{PREFIX}entropyLength {8 * size}") as caught:
        entropy_to_mnemonic(bytes(size))
    assert caught.value.code == 1


@pytest.mark.parametrize("count", [0, 1, 3, 9, 11, 13, 14, 16, 23, 25, 27, 30])
def test_another_word_count_is_rejected(count: int) -> None:
    # The empty sentence has one empty word.
    words = max(count, 1)
    with raises(Bip39Error, f"{PREFIX}wordCount {words}") as caught:
        mnemonic_to_entropy(" ".join(["abandon"] * count))
    assert caught.value.code == 2


@pytest.mark.parametrize(
    ("mnemonic", "count"),
    [
        # A trailing space adds an empty word, and a tab does not separate words.
        ("abandon " * 11 + "about ", 13),
        ("abandon\t" + "abandon " * 10 + "about", 11),
    ],
)
def test_other_separators_change_the_word_count(mnemonic: str, count: int) -> None:
    with raises(Bip39Error, f"{PREFIX}wordCount {count}") as caught:
        mnemonic_to_entropy(mnemonic)
    assert caught.value.code == 2


@pytest.mark.parametrize(
    ("mnemonic", "position"),
    [
        # A word outside the list, a capital letter, and an empty word between two spaces.
        ("abandon " * 9 + "abandonx abandon about", 9),
        ("Abandon " + "abandon " * 10 + "about", 0),
        ("abandon  " + "abandon " * 9 + "about", 1),
        # A leading space, a line break after the last word, and a full-width first letter.
        (" " + "abandon " * 10 + "about", 0),
        ("abandon " * 11 + "about\n", 11),
        ("ａbandon " + "abandon " * 10 + "about", 0),
    ],
)
def test_unknown_word_is_rejected(mnemonic: str, position: int) -> None:
    with raises(Bip39Error, f"{PREFIX}unknownWord {position}") as caught:
        mnemonic_to_entropy(mnemonic)
    assert caught.value.code == 3


@pytest.mark.parametrize(("entropy", "mnemonic"), CASES)
def test_flipped_checksum_bit_is_rejected(entropy: bytes, mnemonic: str) -> None:
    # Each checksum bit of each vector, flipped alone.
    for bit in range(8 * len(entropy) // 32):
        flipped = _sentence(entropy, 1 << bit)
        assert flipped != mnemonic
        with raises(Bip39Error, f"{PREFIX}checksum") as caught:
            mnemonic_to_entropy(flipped)
        assert caught.value.code == 4


def test_rejects_wrong_types() -> None:
    # Wrong types on purpose: the test asserts the runtime rejection.
    with raises(TypeError, "entropy must be bytes"):
        entropy_to_mnemonic(bytearray(16))  # ty: ignore[invalid-argument-type]
    with raises(TypeError, "mnemonic must be str"):
        mnemonic_to_entropy(b"abandon")  # ty: ignore[invalid-argument-type]
