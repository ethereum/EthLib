module

/-!
# `Evm.Words`

The EVM prices many operations per 32-byte word, so it rounds byte counts up to whole words.

The word of the EVM is 256 bits, by §9.1 Basics of the [Yellow Paper][yp].

For example, 33 bytes take 2 words, since the 33rd byte starts a second word.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
-/

@[expose] public section

namespace EthLib.Execution.Evm

/-- The size of an EVM word in bytes: the 256-bit word of §9.1 Basics of the Yellow Paper. -/
def WORD_BYTES : Nat := 32

/-- The least multiple of 32 that is at least `value`. -/
def ceil32 (value : Nat) : Nat :=
  if value % WORD_BYTES = 0 then value else value + WORD_BYTES - value % WORD_BYTES

/-- The number of 32-byte words that cover `size` bytes: `size` rounded up to 32, over 32. -/
def wordCount (size : Nat) : Nat := ceil32 size / WORD_BYTES

/-- The price of `size` bytes: `base`, plus `perWord` for each 32-byte word. -/
@[inline] def wordPrice (base perWord size : Nat) : Nat :=
  base + perWord * wordCount size

end EthLib.Execution.Evm
