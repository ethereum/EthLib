"""Era1, e2hs and ere files, which hold the execution blocks of the chain."""

from dataclasses import dataclass

# Every domain links into one extension module.
# That module lives in the `cryptography` package.
from ethlib.cryptography import _native
from ethlib.errors import E2hsError, Era1Error, EreError


@dataclass(frozen=True, slots=True, kw_only=True)
class Era1Block:
    """One block of an era1 file: its header, body and receipts as RLP, and its total difficulty."""

    header: bytes
    body: bytes
    receipts: bytes
    total_difficulty: int


@dataclass(frozen=True, slots=True, kw_only=True)
class Era1File:
    """The contents of an era1 file."""

    starting_number: int
    blocks: tuple[Era1Block, ...]
    # The records between the blocks and the accumulator, each as its type and its data.
    others: tuple[tuple[int, bytes], ...]
    accumulator: bytes


def decode_era1(data: bytes) -> Era1File:
    """The contents of an era1 file; a file that does not verify raises Era1Error."""
    starting_number, blocks, others, accumulator = _native.era1_decode(data)
    return Era1File(
        starting_number=starting_number,
        blocks=tuple(
            Era1Block(
                header=header, body=body, receipts=receipts, total_difficulty=total_difficulty
            )
            for header, body, receipts, total_difficulty in blocks
        ),
        others=tuple(others),
        accumulator=accumulator,
    )


@dataclass(frozen=True, slots=True, kw_only=True)
class E2hsBlock:
    """One block of an e2hs file: its header, body and receipts as RLP, and its header proof."""

    header: bytes
    # The SSZ bytes of the proof of the header, which EthLib does not decode.
    proof: bytes
    body: bytes
    receipts: bytes


@dataclass(frozen=True, slots=True, kw_only=True)
class E2hsFile:
    """The contents of an e2hs file."""

    starting_number: int
    blocks: tuple[E2hsBlock, ...]
    # The records between the blocks and the index, each as its type and its data.
    others: tuple[tuple[int, bytes], ...]


def decode_e2hs(data: bytes) -> E2hsFile:
    """The contents of an e2hs file; a file that does not verify raises E2hsError."""
    starting_number, blocks, others = _native.e2hs_decode(data)
    return E2hsFile(
        starting_number=starting_number,
        blocks=tuple(
            E2hsBlock(header=header, proof=proof, body=body, receipts=receipts)
            for header, proof, body, receipts in blocks
        ),
        others=tuple(others),
    )


def e2hs_file_name(network: str, data: bytes) -> str:
    """The name of an e2hs file on a network; a file that does not verify raises E2hsError."""
    return _native.e2hs_file_name(network, data)


@dataclass(frozen=True, slots=True, kw_only=True)
class EreProof:
    """The proof of a block of an ere file: its type, 0 to 4, and the SSZ bytes of its object."""

    # No type for block 0, whose proof a reader ignores: then the proof is its record, unread.
    proof_type: int | None
    proof: bytes


@dataclass(frozen=True, slots=True, kw_only=True)
class EreBlock:
    """One block of an ere file, with the parts that the file holds."""

    header: bytes
    body: bytes
    # The receipts without their Bloom filters, if the file holds receipts.
    receipts: bytes | None
    total_difficulty: int | None
    proof: EreProof | None
    # The difficulty that the header carries: zero after the Merge.
    difficulty: int


@dataclass(frozen=True, slots=True, kw_only=True)
class EreFile:
    """The contents of an ere file."""

    starting_number: int
    # The record type of each part of a block, in the order of the index.
    components: tuple[int, ...]
    blocks: tuple[EreBlock, ...]
    # The records between the parts of the blocks and the index, each as its type and its data.
    others: tuple[tuple[int, bytes], ...]
    accumulator: bytes | None


def decode_ere(data: bytes) -> EreFile:
    """The contents of an ere file; a file that does not verify raises EreError."""
    starting_number, components, blocks, others, accumulator = _native.ere_decode(data)
    return EreFile(
        starting_number=starting_number,
        components=tuple(components),
        blocks=tuple(
            EreBlock(
                header=header,
                body=body,
                receipts=receipts,
                total_difficulty=total_difficulty,
                proof=None if proof is None else EreProof(proof_type=proof[0], proof=proof[1]),
                difficulty=difficulty,
            )
            for header, body, receipts, total_difficulty, proof, difficulty in blocks
        ),
        others=tuple(others),
        accumulator=accumulator,
    )


def ere_file_name(network: str, data: bytes) -> str:
    """The name of an ere file on a network; a file that does not verify raises EreError."""
    return _native.ere_file_name(network, data)


__all__ = [
    "E2hsBlock",
    "E2hsError",
    "E2hsFile",
    "Era1Block",
    "Era1Error",
    "Era1File",
    "EreBlock",
    "EreError",
    "EreFile",
    "EreProof",
    "decode_e2hs",
    "decode_era1",
    "decode_ere",
    "e2hs_file_name",
    "ere_file_name",
]
