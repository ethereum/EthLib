"""Tests of `generate_bip39_wordlist.py` on small word lists written here."""

import hashlib
import re
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import generate_bip39_wordlist as generate


class Generate(unittest.TestCase):
    def generate_from(self, text: str, words: int) -> str:
        """The Lean module generated from `text`, taken as the pinned file of `words` words."""
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "english.txt"
            source.write_bytes(text.encode("ascii"))
            digest = hashlib.sha256(source.read_bytes()).hexdigest()
            with (
                mock.patch.object(generate, "SOURCE", source),
                mock.patch.object(generate, "DIGEST", digest),
                mock.patch.object(generate, "WORDS", words),
            ):
                return generate.generate()

    def test_another_file_is_an_error(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "english.txt"
            source.write_bytes(b"abandon\n")
            message = "english.txt differs from the pinned BIP-39 word list"
            with (
                mock.patch.object(generate, "SOURCE", source),
                self.assertRaisesRegex(ValueError, rf"\A{re.escape(message)}\Z"),
            ):
                generate.generate()

    def test_a_wrong_word_count_is_an_error(self):
        message = "english.txt has 2 words, not 3"
        with self.assertRaisesRegex(ValueError, rf"\A{re.escape(message)}\Z"):
            self.generate_from("abandon\nability\n", 3)

    def test_a_word_with_a_space_is_an_error(self):
        message = "the word 'aban don' is not a lowercase ASCII word"
        with self.assertRaisesRegex(ValueError, rf"\A{re.escape(message)}\Z"):
            self.generate_from("aban don\nability\n", 2)

    def test_words_keep_their_order(self):
        module = self.generate_from("abandon\nability\n", 2)
        self.assertIn('  "abandon", "ability"]', module)


if __name__ == "__main__":
    unittest.main()
