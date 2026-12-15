module

public import EthLib.Base.Uint64

/-!
# `Base.GasLimit`

How far a block's gas limit may move from its parent's, for both consensus and Engine.

Section 4.4.4 of the Yellow Paper, Shanghai version, states the bound: [`Paper.tex`][yp].

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
-/

@[expose] public section

namespace EthLib.Base

open Uint64 (addChecked saturatingSub)

/-- The gas limit closest to a target, within one step of a parent's limit. -/
def gasLimitToward (parentGasLimit target : Nat) : Nat :=
  -- A block may change the gas limit by less than a 1024th of the parent's.
  --
  -- Section 4.4.4: `p - floor(p / 1024) < H_l < p + floor(p / 1024)`, for the parent's limit `p`.
  --
  -- So the step is a 1024th of the parent's limit, minus one, and 0 for a limit below 2048.
  let step := parentGasLimit / 1024 - 1
  -- A target below the parent's limit minus the step gives that lower bound.
  --
  -- It is the lowest limit that one block allows.
  if target < parentGasLimit - step then parentGasLimit - step
  -- A target above the parent's limit plus the step gives that upper bound.
  --
  -- It is the highest limit that one block allows.
  else if parentGasLimit + step < target then parentGasLimit + step
  -- Any other target, within one step, is the gas limit itself.
  else target

/-- The highest gas limit within one step of a parent's limit.

A limit past `2^64 - 1` is an error. -/
def maxGasLimitAfter (parentGasLimit : UInt64) : Except ArithError UInt64 :=
  -- Section 4.4.4 of the Yellow Paper: `H_l < p + floor(p / 1024)`, for the parent's limit `p`.
  --
  -- So the highest under this bound is `p + floor(p / 1024) - 1` for a `p` of at least 1024.
  --
  -- Below 1024 the two bounds of Section 4.4.4 allow no limit, and the result is `p`.
  addChecked parentGasLimit (saturatingSub (parentGasLimit / 1024) 1)

end EthLib.Base
