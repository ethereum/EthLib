"""The check of a returned value against a type of the stub accepts its shape and nothing else."""

from typing import Literal, Optional, TypedDict

import pytest

from raising import raises
from records import conforms


class Leaf(TypedDict):
    """A record with a literal, an optional value and a list, as the generated records have."""

    tag: Literal[1]
    root: bytes
    weight: int | None
    votes: list[bool | None]


class Tree(TypedDict):
    """A record that holds another record."""

    leaf: Leaf
    finalized: bool


LEAF: Leaf = {"tag": 1, "root": b"\x01", "weight": None, "votes": [True, None]}


@pytest.mark.parametrize(
    ("value", "annotation"),
    [
        pytest.param(LEAF, Leaf, id="record"),
        pytest.param({**LEAF, "weight": 7}, Leaf, id="record-with-the-other-union-member"),
        pytest.param({"leaf": LEAF, "finalized": False}, Tree, id="nested-record"),
        pytest.param([], list[int], id="empty-list"),
        pytest.param(None, None, id="none"),
        pytest.param(b"", bytes | int, id="union"),
        pytest.param((b"", 1), tuple[bytes, int], id="tuple"),
        pytest.param((1, 2, 3), tuple[int, ...], id="tuple-of-any-length"),
        # The typing form of a union, which the matcher reads as well as the `|` form.
        pytest.param(None, Optional[int], id="typing-union"),  # noqa: UP045 - the form under test
    ],
)
def test_a_value_of_the_type_conforms(value: object, annotation: object) -> None:
    assert conforms(value, annotation)


@pytest.mark.parametrize(
    ("value", "annotation"),
    [
        pytest.param({k: v for k, v in LEAF.items() if k != "votes"}, Leaf, id="missing-key"),
        pytest.param({**LEAF, "extra": 0}, Leaf, id="extra-key"),
        pytest.param({**LEAF, "root": "01"}, Leaf, id="wrong-value-type"),
        pytest.param({**LEAF, "tag": 2}, Leaf, id="other-literal"),
        pytest.param({**LEAF, "tag": True}, Leaf, id="bool-for-an-int-literal"),
        pytest.param({**LEAF, "votes": (True,)}, Leaf, id="tuple-for-a-list"),
        pytest.param({**LEAF, "votes": [1]}, Leaf, id="wrong-list-item"),
        pytest.param({"leaf": {**LEAF, "root": None}, "finalized": False}, Tree, id="nested"),
        pytest.param(True, int, id="bool-for-an-int"),
        pytest.param([b"", 1], tuple[bytes, int], id="list-for-a-tuple"),
        pytest.param((b"",), tuple[bytes, int], id="short-tuple"),
        pytest.param((b"", "1"), tuple[bytes, int], id="wrong-tuple-item"),
        pytest.param((1, "2"), tuple[int, ...], id="wrong-item-of-a-tuple-of-any-length"),
        pytest.param([1, 2], tuple[int, ...], id="list-for-a-tuple-of-any-length"),
        pytest.param(0, None, id="int-for-none"),
        pytest.param([], Leaf, id="list-for-a-record"),
    ],
)
def test_a_value_of_another_shape_does_not_conform(value: object, annotation: object) -> None:
    assert not conforms(value, annotation)


def test_a_type_with_no_rule_is_rejected() -> None:
    with raises(TypeError, "no rule for the type dict[str, int]"):
        conforms({}, dict[str, int])
