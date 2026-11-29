"""Tests that a docstring and a comment of the same lines wrap a sentence at the same lines."""

import unittest
from collections.abc import Sequence

import check_docstrings
import check_python_comments

# The line of the file that holds the first line of the prose, in each form.
DOCSTRING_START = 3
COMMENT_START = 1


def as_docstring(lines: Sequence[str]) -> str:
    """Return a file whose one function has the lines as its docstring."""
    body = "".join(f"    {line}\n" if line else "\n" for line in lines)
    return f'def f():\n    """\n{body}    """\n'


def as_comment(lines: Sequence[str]) -> str:
    """Return a file whose one comment holds the lines."""
    return "".join(f"# {line}\n" if line else "#\n" for line in lines)


class OneRule(unittest.TestCase):
    def assert_wraps(self, lines: Sequence[str], expected: list[int]) -> None:
        """Check that both checks report the expected lines, counted from the first line."""
        docstring = [
            int(problem.split(":")[1]) - DOCSTRING_START
            for problem in check_docstrings.check_text("t.py", as_docstring(lines))
        ]
        comment = [
            finding.line - COMMENT_START
            for finding in check_python_comments.check_text("t.py", as_comment(lines))
        ]
        self.assertEqual((docstring, comment), (expected, expected))

    def test_a_lowercase_line_after_a_colon_continues_the_sentence(self) -> None:
        self.assert_wraps(["The bytes it shares:", "h, then m."], [1])

    def test_a_capital_after_a_colon_starts_a_sentence(self) -> None:
        self.assert_wraps(["A label:", "A new sentence."], [])

    def test_a_sentence_may_end_before_a_closing_bracket_or_quote(self) -> None:
        self.assert_wraps(["One (`a.`)", "Two."], [])

    def test_a_bracket_without_a_full_stop_ends_nothing(self) -> None:
        self.assert_wraps(["One (a)", "two."], [1])

    def test_a_field_of_a_provenance_record_is_not_a_sentence(self) -> None:
        self.assert_wraps(["Commit: d17cc89fa5c8f4f4d378b5385ebf75da5d0926c9", "Next."], [])

    def test_a_heading_is_not_a_sentence(self) -> None:
        self.assert_wraps(["## A heading", "Text."], [])

    def test_a_line_without_a_letter_or_a_digit_is_not_a_sentence(self) -> None:
        self.assert_wraps(["A title", "---", "Text."], [])

    def test_a_link_reference_is_not_a_sentence(self) -> None:
        self.assert_wraps(["[the source]: https://example.org/a", "Text."], [])

    def test_a_doctest_is_not_a_sentence(self) -> None:
        self.assert_wraps([">>> f(1)", "2"], [])

    def test_a_fence_closes_the_colon_above_it(self) -> None:
        self.assert_wraps(["Usage:", "```", "```", "then more."], [])

    def test_a_run_on_after_a_colon_keeps_running(self) -> None:
        self.assert_wraps(["Usage:", "then this runs", "onto here."], [1, 2])

    def test_a_blank_line_closes_the_colon_above_it(self) -> None:
        self.assert_wraps(["Usage:", "", "then more."], [])

    def test_a_digit_after_a_colon_starts_a_sentence(self) -> None:
        self.assert_wraps(["Values:", "2 bytes."], [])

    def test_code_after_a_colon_starts_a_sentence(self) -> None:
        self.assert_wraps(["Values:", "`x` is one."], [])

    def test_an_indent_of_less_than_four_spaces_is_prose(self) -> None:
        self.assert_wraps(["A sentence that", "   runs on."], [1])

    def test_a_list_marker_alone_starts_an_item(self) -> None:
        self.assert_wraps(["Steps", "1."], [])

    def test_a_wrapped_sentence_is_found_in_both(self) -> None:
        self.assert_wraps(["A sentence that runs", "onto the next line."], [1])


if __name__ == "__main__":
    unittest.main()
