"""The Beacon API answer that reports whether validators were observed live in an epoch."""

from ethlib import consensus
from raising import raises


def test_reports_each_requested_index() -> None:
    """A requested index is live when the epoch and the index are among the observed pairs."""
    response = consensus.api_liveness(5, [1, 2, 3], observed=[(5, 1), (5, 3)])
    assert response == {
        "data": [
            {"index": "1", "is_live": True},
            {"index": "2", "is_live": False},
            {"index": "3", "is_live": True},
        ]
    }


def test_liveness_is_scoped_to_the_epoch() -> None:
    """A validator observed live in one epoch is not live in another."""
    response = consensus.api_liveness(6, [1], observed=[(5, 1)])
    assert response == {"data": [{"index": "1", "is_live": False}]}


def test_repeated_index_repeats_its_answer() -> None:
    """The entries keep the order of the request, so a repeated index repeats its answer."""
    response = consensus.api_liveness(5, [1, 1], observed=[(5, 1)])
    assert response == {"data": [{"index": "1", "is_live": True}, {"index": "1", "is_live": True}]}


def test_no_observation_is_never_live() -> None:
    """Without observations no validator is live."""
    response = consensus.api_liveness(5, [7])
    assert response == {"data": [{"index": "7", "is_live": False}]}


def test_empty_request_raises() -> None:
    """The source asks for at least one index, so an empty request raises code 400."""
    with raises(consensus.ConsensusError, "No validator index was requested") as error:
        consensus.api_liveness(5, [])
    assert error.value.code == 400
