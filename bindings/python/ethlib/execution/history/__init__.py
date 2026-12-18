"""Era1, e2hs and ere files, which hold the execution blocks of the chain."""

from collections.abc import Sequence
from dataclasses import dataclass

# Every domain links into one extension module.
# That module lives in the `cryptography` package.
from ethlib.cryptography import _native
from ethlib.errors import E2hsError, Era1Error, EreError, HeaderProofError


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


def encode_era1(era1: Era1File) -> bytes:
    """The bytes of an era1 file with these contents and new offsets; read them back to check."""
    # The writer copies the accumulator, which must be `era1_accumulator_root` of the blocks.
    blocks = [
        (block.header, block.body, block.receipts, block.total_difficulty) for block in era1.blocks
    ]
    return _native.era1_encode(era1.starting_number, blocks, list(era1.others), era1.accumulator)


def era1_accumulator_root(blocks: Sequence[Era1Block]) -> bytes:
    """The accumulator of an era1 file with these blocks: the root of their hashes and totals."""
    return _native.era1_accumulator_root([(b.header, b.total_difficulty) for b in blocks])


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


def encode_e2hs(e2hs: E2hsFile) -> bytes:
    """The bytes of an e2hs file with new offsets, for old archives (deprecated); read them back."""
    blocks = [(block.header, block.proof, block.body, block.receipts) for block in e2hs.blocks]
    return _native.e2hs_encode(e2hs.starting_number, blocks, list(e2hs.others))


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


@dataclass(frozen=True, slots=True, kw_only=True)
class HistoryRoots:
    """The roots that a header proof ends at, which the verifier trusts."""

    # The root of each epoch of the accumulator before the Merge.
    epoch_roots: Sequence[bytes]
    # Every historical root of the beacon state: the summaries are numbered after the last one.
    historical_roots: Sequence[bytes]
    # The block summary root of each historical summary of the beacon state, from Capella.
    block_summary_roots: Sequence[bytes]


def frozen_accumulator_root(epochs: Sequence[bytes]) -> bytes:
    """The root of the frozen accumulator whose closed epochs have the given roots."""
    return _native.history_frozen_accumulator_root(list(epochs))


def check_mainnet_epoch_roots(epochs: Sequence[bytes]) -> None:
    """Check that the epoch roots give the mainnet accumulator root of EIP-7643."""
    _native.history_check_mainnet_epoch_roots(list(epochs))


def verify_header_proof(
    network: str, roots: HistoryRoots, header: bytes, proof_type: int, proof: bytes
) -> None:
    """Check a typed proof of a header, as ere writes it; a rejected one raises HeaderProofError."""
    _native.history_verify_header_proof(
        network,
        list(roots.epoch_roots),
        list(roots.historical_roots),
        list(roots.block_summary_roots),
        header,
        proof_type,
        proof,
    )


def verify_ere_proof(
    network: str, roots: HistoryRoots, header: bytes, proof: EreProof | None
) -> None:
    """Check the proof of a block of an ere file; a rejected one raises HeaderProofError."""
    _native.history_verify_ere_proof(
        network,
        list(roots.epoch_roots),
        list(roots.historical_roots),
        list(roots.block_summary_roots),
        header,
        None if proof is None else (proof.proof_type, proof.proof),
    )


def verify_e2hs_proof(network: str, roots: HistoryRoots, header: bytes, proof: bytes) -> None:
    """Check the proof of a header of an e2hs file; a rejected one raises HeaderProofError."""
    _native.history_verify_e2hs_proof(
        network,
        list(roots.epoch_roots),
        list(roots.historical_roots),
        list(roots.block_summary_roots),
        header,
        proof,
    )


def check_epoch_root(
    epoch_roots: Sequence[bytes], starting_number: int, accumulator: bytes
) -> None:
    """Check the accumulator of a file against the trusted root of its epoch."""
    _native.history_check_epoch_root(list(epoch_roots), starting_number, accumulator)


def encode_ere(ere: EreFile) -> bytes:
    """The bytes of an ere file with these contents, new offsets and new parts; read them back."""
    # The writer finds the parts from the blocks, and reads no difficulty.
    # It copies the accumulator, which must be `ere_accumulator_root` of the blocks.
    # In the epoch of the Merge, the blocks after it carry the final total difficulty.
    blocks = [
        (
            block.header,
            block.body,
            block.receipts,
            block.total_difficulty,
            None if block.proof is None else (block.proof.proof_type, block.proof.proof),
        )
        for block in ere.blocks
    ]
    return _native.ere_encode(ere.starting_number, blocks, list(ere.others), ere.accumulator)


def ere_accumulator_root(blocks: Sequence[EreBlock]) -> bytes:
    """The accumulator of an ere file with these blocks: the root of those before the Merge."""
    # Each block needs its total difficulty; its header gives its difficulty.
    return _native.ere_accumulator_root([(b.header, b.total_difficulty) for b in blocks])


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
    "HeaderProofError",
    "HistoryRoots",
    "check_epoch_root",
    "check_mainnet_epoch_roots",
    "decode_e2hs",
    "decode_era1",
    "decode_ere",
    "e2hs_file_name",
    "encode_e2hs",
    "encode_era1",
    "encode_ere",
    "era1_accumulator_root",
    "ere_accumulator_root",
    "ere_file_name",
    "frozen_accumulator_root",
    "verify_e2hs_proof",
    "verify_ere_proof",
    "verify_header_proof",
]
