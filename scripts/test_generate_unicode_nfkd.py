"""Tests of `generate_unicode_nfkd.py` on a small `UnicodeData.txt` written here."""

import hashlib
import re
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import generate_unicode_nfkd as generate


def entry(code: int, mapping: str) -> str:
    """One `UnicodeData.txt` line: a code point with a compatibility decomposition."""
    return f"{code:04X};TEST;Lu;0;L;{mapping};;;;N;;;;;\n"


class Generate(unittest.TestCase):
    def generate_from(self, text: str) -> str:
        """The table generated from `text`, taken as the pinned file."""
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "UnicodeData.txt"
            source.write_bytes(text.encode("utf-8"))
            digest = hashlib.sha256(source.read_bytes()).hexdigest()
            with (
                mock.patch.object(generate, "SOURCE", source),
                mock.patch.object(generate, "DIGEST", digest),
            ):
                return generate.generate()

    def test_a_surrogate_in_a_mapping_is_an_error_with_the_facts(self):
        message = (
            "U+D800 in the mapping of U+0041 is not a Unicode scalar value "
            "(U+0000 to U+10FFFF, without U+D800 to U+DFFF)"
        )
        with self.assertRaisesRegex(ValueError, rf"\A{re.escape(message)}\Z"):
            self.generate_from(entry(0x41, "D800"))

    def test_a_code_point_beyond_the_range_is_an_error_with_the_facts(self):
        message = (
            "U+110000 in the mapping of U+110000 is not a Unicode scalar value "
            "(U+0000 to U+10FFFF, without U+D800 to U+DFFF)"
        )
        with self.assertRaisesRegex(ValueError, rf"\A{re.escape(message)}\Z"):
            self.generate_from(entry(0x110000, "0041"))

    def test_scalar_values_generate_a_table(self):
        self.assertIn("(0x41, [0x42])", self.generate_from(entry(0x41, "0042")))


if __name__ == "__main__":
    unittest.main()
