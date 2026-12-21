module

public import EthLib.Base.Fork
public import EthLib.Execution.Evm.Gas.Prices

/-!
# `Blocks.Difficulty`

The difficulty of a block before Paris, from its parent's difficulty and the time between them.

A block that comes soon after its parent raises the difficulty, and a late one lowers it.

Section 4.3.4 of the Yellow Paper, Berlin version, gives the rule from Byzantium: [`Paper.tex`][yp].

[EIP-2][eip-2] gives the Frontier rule and replaces it at Homestead.

[EIP-100][eip-100] counts the parent's ommers from Byzantium.

[yp]: https://github.com/ethereum/yellowpaper/blob/beacfbd29ccc04dfd790f2282d4c4b1c0afc9b5a/Paper.tex
[eip-2]: https://eips.ethereum.org/EIPS/eip-2#specification
[eip-100]: https://eips.ethereum.org/EIPS/eip-100#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base

/-- The least difficulty of a block before Paris.

It is `D_min = 2^17` in §4.3.4 of the [Yellow Paper][yp], Berlin version.

[yp]: https://github.com/ethereum/yellowpaper/blob/beacfbd29ccc04dfd790f2282d4c4b1c0afc9b5a/Paper.tex -/
def MINIMUM_DIFFICULTY : Nat := 2 ^ 17

/-- The parent's difficulty over this is the step by which the difficulty moves.

It is the 2048 of `x = ⌊P(H)_H_d / 2048⌋` in §4.3.4 of the [Yellow Paper][yp], Berlin version.

[yp]: https://github.com/ethereum/yellowpaper/blob/beacfbd29ccc04dfd790f2282d4c4b1c0afc9b5a/Paper.tex -/
def DIFFICULTY_BOUND_DIVISOR : Nat := 2048

/-- The blocks in one period of the bomb, whose term, once not 0, doubles each period.

It is the 100000 of `ε = ⌊2^(⌊H'_i / 100000⌋ - 2)⌋`.

That is the bomb in §4.3.4 of the [Yellow Paper][yp], Berlin version.

[yp]: https://github.com/ethereum/yellowpaper/blob/beacfbd29ccc04dfd790f2282d4c4b1c0afc9b5a/Paper.tex -/
def BOMB_PERIOD : Nat := 100000

/-- The blocks by which a fork delays the bomb: `κ` of the Yellow Paper, 4.3.4.

- Frontier to Spurious Dragon: no delay.
- [EIP-649](https://eips.ethereum.org/EIPS/eip-649#specification), Byzantium: 3,000,000.
- [EIP-1234](https://eips.ethereum.org/EIPS/eip-1234#specification), Constantinople: 5,000,000.
- [EIP-2384](https://eips.ethereum.org/EIPS/eip-2384#specification), Muir Glacier: 9,000,000.
- [EIP-3554](https://eips.ethereum.org/EIPS/eip-3554#specification), London: 9,700,000.
- [EIP-4345](https://eips.ethereum.org/EIPS/eip-4345#specification), Arrow Glacier: 10,700,000.
- [EIP-5133](https://eips.ethereum.org/EIPS/eip-5133#specification), Gray Glacier: 11,400,000.

A fork keeps the delay of the last fork before it that set one.

From Paris on there is no bomb, and the delay is not read. -/
def bombDelay (fork : Fork) : Nat :=
  -- No delay before Byzantium, where EIP-2 reads `H_i` itself.
  if fork < .byzantium then 0
  -- 3,000,000 from Byzantium (EIP-649).
  else if fork < .constantinople then 3000000
  -- 5,000,000 from Constantinople (EIP-1234).
  else if fork < .muirGlacier then 5000000
  -- 9,000,000 from Muir Glacier (EIP-2384).
  else if fork < .london then 9000000
  -- 9,700,000 from London (EIP-3554).
  else if fork < .arrowGlacier then 9700000
  -- 10,700,000 from Arrow Glacier (EIP-4345).
  else if fork < .grayGlacier then 10700000
  -- 11,400,000 from Gray Glacier (EIP-5133).
  else 11400000

/-- The bomb of a block: `ε = ⌊2^(⌊H'_i / 100000⌋ - 2)⌋` of the Yellow Paper, 4.3.4.

`H'_i` is the block number less the delay, or 0 below the delay.

The floor makes the term 0 while the exponent is negative, in the first two periods. -/
def bomb (fork : Fork) (number : Nat) : Nat :=
  -- `floor(H'_i / 100000)`, with `H'_i = max(H_i - kappa, 0)`: natural subtraction stops at 0.
  let periods := (number - bombDelay fork) / BOMB_PERIOD
  -- `epsilon = floor(2^(floor(H'_i / 100000) - 2))`, which is 0 while the exponent is negative.
  if 2 ≤ periods then 2 ^ (periods - 2) else 0

/-- The factor of the step that the time since the parent gives, before the bomb.

- Frontier: 1 below 13 seconds, else -1 ([EIP-2][eip-2], Specification, item 4).
- Homestead: `max(1 - ⌊Δ / 10⌋, -99)` ([EIP-2][eip-2]).
- Byzantium on: `max(y - ⌊Δ / 9⌋, -99)`, with `y = 2` if the parent has ommers, else 1.

`Δ` is the time from the parent to the block, in seconds.

The last form is `ς_2` of the Yellow Paper, 4.3.4, and [EIP-100][eip-100] gives it.

[eip-2]: https://eips.ethereum.org/EIPS/eip-2#specification
[eip-100]: https://eips.ethereum.org/EIPS/eip-100#specification -/
def timeFactor (fork : Fork) (timestamp parentTimestamp : Nat) (parentHasOmmers : Bool) : Int :=
  -- Section 4.3.4 of the Yellow Paper requires a block to be later than its parent.
  --
  -- The rule is for such blocks, so `Δ` is positive.
  let elapsed : Int := timestamp - parentTimestamp
  -- Frontier, EIP-2 item 4: 1 if `H_s - P(H)_H_s < 13`, else -1.
  if fork < .homestead then
    if timestamp < parentTimestamp + 13 then 1 else -1
  -- Homestead, EIP-2: `max(1 - floor((H_s - P(H)_H_s) / 10), -99)`.
  else if fork < .byzantium then
    max (1 - elapsed / 10) (-99)
  -- From Byzantium, `varsigma_2 = max(y - floor((H_s - P(H)_H_s) / 9), -99)` of §4.3.4.
  --
  -- `y = 2` if the parent has ommers, else 1, by EIP-100.
  else
    max ((if parentHasOmmers then 2 else 1) - elapsed / 9) (-99)

/-- The difficulty of a block at a fork: `D(H)` of the Yellow Paper, 4.3.4, before Paris.

It is `D(H) = max(D_min, P_d + ⌊P_d / 2048⌋ · factor + ε)`.

`P_d` is the parent's difficulty, and `ε` is the bomb.

The factor is the one of the time since the parent.

From Paris on, [EIP-3675] sets it to 0.

The genesis block has no parent, and its difficulty is part of the chain's configuration.

[EIP-3675]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-3675.md#block-structure
-/
def blockDifficulty (fork : Fork) (number timestamp parentTimestamp parentDifficulty : Nat)
    (parentHasOmmers : Bool) : Nat :=
  -- From Paris, EIP-3675: the difficulty is 0.
  if .paris ≤ fork then 0
  else
    -- `x = floor(P(H)_H_d / 2048)`.
    let step : Int := parentDifficulty / DIFFICULTY_BOUND_DIVISOR
    let factor := timeFactor fork timestamp parentTimestamp parentHasOmmers
    -- `D(H) = max(D_min, P(H)_H_d + x × varsigma_2 + epsilon)`: the minimum comes after the bomb.
    --
    -- EIP-100 floors at `min(P(H)_H_d, D_min)` before the bomb; this follows §4.3.4.
    max MINIMUM_DIFFICULTY (parentDifficulty + step * factor + bomb fork number).toNat

end EthLib.Execution.Blocks
