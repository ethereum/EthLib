module

public import EthLib.Base.Except
public import EthLib.Execution.Blocks.Block
public import EthLib.Execution.Blocks.Errors

/-!
# `Blocks.Size`

From Fusaka, the bound on the size of the RLP form of a block.

Source: [EIP-7934][eip-7934].

[eip-7934]: https://eips.ethereum.org/EIPS/eip-7934#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Serialization.Rlp

/-- The block size that the cap starts from: `MAX_BLOCK_SIZE` of [EIP-7934][eip-7934], 10 MiB.

[eip-7934]: https://eips.ethereum.org/EIPS/eip-7934#block-size-cap -/
def MAX_BLOCK_SIZE : Nat := 10 * 2 ^ 20

/-- The margin for the size of the beacon block: `SAFETY_MARGIN` of [EIP-7934][eip-7934], 2 MiB.

[eip-7934]: https://eips.ethereum.org/EIPS/eip-7934#block-size-cap -/
def SAFETY_MARGIN : Nat := 2 * 2 ^ 20

/-- The most bytes of the RLP form of a block: `MAX_RLP_BLOCK_SIZE` of [EIP-7934][eip-7934].

[eip-7934]: https://eips.ethereum.org/EIPS/eip-7934#block-size-cap -/
def MAX_RLP_BLOCK_SIZE : Nat := MAX_BLOCK_SIZE - SAFETY_MARGIN

/-- From Fusaka, a block whose RLP form exceeds the cap of [EIP-7934][eip-7934] is invalid.

[eip-7934]: https://eips.ethereum.org/EIPS/eip-7934#specification -/
def validateBlockSize {fork : Fork} {Tx : Type} [Codec Tx] (block : Block fork Tx) :
    Except BlockError Unit :=
  if fork ≥ .fusaka then do
    -- The EIP measures the RLP encoding of the whole block.
    let bytes ← block.encode.mapError .encoding
    -- The block is invalid when it has more than `MAX_RLP_BLOCK_SIZE` bytes.
    firstFailure [(decide (bytes.size ≤ MAX_RLP_BLOCK_SIZE), .blockTooLarge bytes.size)]
  else .ok ()

end EthLib.Execution.Blocks
