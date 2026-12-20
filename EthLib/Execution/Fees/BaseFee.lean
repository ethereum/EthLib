module

/-!
# `Fees.BaseFee`

The base fee per gas of a block from its parent: the base fee check of [EIP-1559][eip-1559].

[eip-1559]: https://eips.ethereum.org/EIPS/eip-1559#specification
-/

@[expose] public section

namespace EthLib.Execution.Fees.BaseFee

/-- `ELASTICITY_MULTIPLIER` of [EIP-1559][eip-1559]: the gas target is the gas limit over it.

The division rounds down.

[eip-1559]: https://eips.ethereum.org/EIPS/eip-1559#specification -/
def ELASTICITY_MULTIPLIER : Nat := 2

/-- `BASE_FEE_MAX_CHANGE_DENOMINATOR` of [EIP-1559][eip-1559]: the divisor of a change of base fee.

[eip-1559]: https://eips.ethereum.org/EIPS/eip-1559#specification -/
def BASE_FEE_MAX_CHANGE_DENOMINATOR : Nat := 8

/-- The base fee of a block, from the gas limit `l`, gas used `u` and base fee `f` of its parent.

It is the expected base fee of the validation of [EIP-1559][eip-1559], for a parent from London on.

The validity of a header checks the gas limit and the gas used rules of that validation.

It gives the first London block the initial base fee instead.

[eip-1559]: https://eips.ethereum.org/EIPS/eip-1559#specification -/
def calculateBaseFeePerGas (parentGasLimit parentGasUsed parentBaseFeePerGas : Nat) : Nat :=
  -- `t = floor(l / 2)`, the gas target of the parent.
  --
  -- A parent with `l < 4997` has no valid child, so the value at `t = 0` never decides a block.
  --
  -- Here `x / 0 = 0`, so at `t = 0` a parent with `u > 0` gives `f + 1`.
  let parentGasTarget := parentGasLimit / ELASTICITY_MULTIPLIER
  -- From Glamsterdam `u` is the larger of the execution and state gas of the parent, by EIP-8037:
  -- <https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#block-level-gas-accounting>
  --
  -- `u = t`: the base fee stays `f`.
  if parentGasUsed = parentGasTarget then
    parentBaseFeePerGas
  -- `u > t`: the base fee rises.
  else if parentGasUsed > parentGasTarget then
    -- `u - t`, the gas above the target.
    let gasUsedDelta := parentGasUsed - parentGasTarget
    -- `f * (u - t)`.
    let parentFeeGasDelta := parentBaseFeePerGas * gasUsedDelta
    -- `floor(f * (u - t) / t)`.
    let targetFeeGasDelta := parentFeeGasDelta / parentGasTarget
    -- `max(floor(floor(f * (u - t) / t) / 8), 1)`: the rise, at least 1.
    let baseFeePerGasDelta := max (targetFeeGasDelta / BASE_FEE_MAX_CHANGE_DENOMINATOR) 1
    -- `f` plus the rise.
    parentBaseFeePerGas + baseFeePerGasDelta
  -- `u < t`: the base fee falls.
  else
    -- `t - u`, the gas below the target.
    let gasUsedDelta := parentGasTarget - parentGasUsed
    -- `f * (t - u)`.
    let parentFeeGasDelta := parentBaseFeePerGas * gasUsedDelta
    -- `floor(f * (t - u) / t)`.
    let targetFeeGasDelta := parentFeeGasDelta / parentGasTarget
    -- `floor(floor(f * (t - u) / t) / 8)`: the fall, at most `floor(f / 8)` since `t - u <= t`.
    let baseFeePerGasDelta := targetFeeGasDelta / BASE_FEE_MAX_CHANGE_DENOMINATOR
    -- `f` minus the fall, which never truncates.
    parentBaseFeePerGas - baseFeePerGasDelta

end EthLib.Execution.Fees.BaseFee
