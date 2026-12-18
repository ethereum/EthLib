module

public import EthLib.Execution.Evm.Gas.Prices
public import EthLib.Execution.Evm.Words

/-!
# `Evm.Gas.Memory`

The price of memory, and the growth of memory that an instruction pays for.

Appendix H.1 of the Yellow Paper, Shanghai version, defines the price and the growth of memory.

Source: [`Paper.tex` at `efc5f9a`][yp] of the Yellow Paper.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (U256)
open GasCosts

/-- The price of a memory of `sizeInBytes` bytes.

The size rounds up to whole words.

Each word costs 3, and the square of the words over 512 is added.

Source: the memory cost `C_mem` of Appendix H.1 of the Yellow Paper. -/
def memoryGasCost (sizeInBytes : Nat) : Nat :=
  -- The words `a`, the size rounded up to whole words.
  let sizeInWords := wordCount sizeInBytes
  -- `C_mem(a) = G_memory · a + floor(a^2 / 512)`, with `G_memory = 3`.
  let linearCost := sizeInWords * MEMORY_PER_WORD
  -- The square term makes a large memory cost quadratic gas.
  let quadraticCost := sizeInWords ^ 2 / 512
  linearCost + quadraticCost

/-- What an instruction pays to grow memory, and the number of bytes it grows by. -/
structure ExtendMemory where
  /-- The gas to pay for the growth. -/
  cost : Nat
  /-- The number of bytes that memory grows by. -/
  expandBy : Nat
  deriving DecidableEq, Repr

/-- The growth of a memory of `currentSize` bytes for a list of ranges.

Each range is a start and a size, read in order.

Source: the memory growth `M` of Appendix H.1 of the Yellow Paper. -/
def extendMemory (currentSize : Nat) : List (U256 × U256) → ExtendMemory
  | [] => { cost := 0, expandBy := 0 }
  | (startPosition, size) :: extensions =>
    -- `M(s, f, l) = s` for `l = 0`: a range of size 0 never grows memory.
    if size = 0 then
      extendMemory currentSize extensions
    else
      -- Else `M(s, f, l) = max(s, ceil((f + l) / 32))`, in bytes, so 32 times `M`.
      --
      -- The `if` below takes the max.
      --
      -- A range that ends past the rounded memory grows it to the rounded end of the range.
      let beforeSize := ceil32 currentSize
      let afterSize := ceil32 (startPosition.toNat + size.toNat)
      if afterSize ≤ beforeSize then
        extendMemory currentSize extensions
      else
        -- The next range starts from the grown size, as in `M(M(s, f_1, l_1), f_2, l_2)`.
        let rest := extendMemory afterSize extensions
        -- The growth pays the price of the new size minus the price of the old size.
        --
        -- Appendix H.1: `C_mem(mu'_i) - C_mem(mu_i)`, as a sum of one difference per growing range.
        { cost := memoryGasCost afterSize - memoryGasCost beforeSize + rest.cost
          expandBy := afterSize - beforeSize + rest.expandBy }

end EthLib.Execution.Evm
