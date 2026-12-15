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

/-- From Fusaka, the most bytes of the RLP form of a block: 10 MiB minus a margin of 2 MiB.

It is `MAX_BLOCK_SIZE - SAFETY_MARGIN` of [EIP-7934][eip-7934].

[eip-7934]: https://eips.ethereum.org/EIPS/eip-7934#specification -/
def MAX_RLP_BLOCK_SIZE : Nat := 10 * 2 ^ 20 - 2 * 2 ^ 20

/-- Check the RLP size of a block: from Fusaka, at most the most bytes. -/
def validateBlockSize {fork : Fork} {Tx : Type} [Codec Tx] (block : Block fork Tx) :
    Except BlockError Unit :=
  if fork ≥ .fusaka then do
    -- EIP-7934: a block whose RLP encoding exceeds `MAX_RLP_BLOCK_SIZE` bytes is invalid.
    let bytes ← block.encode.mapError .encoding
    firstFailure [(decide (bytes.size ≤ MAX_RLP_BLOCK_SIZE), .blockTooLarge bytes.size)]
  else .ok ()

end EthLib.Execution.Blocks
