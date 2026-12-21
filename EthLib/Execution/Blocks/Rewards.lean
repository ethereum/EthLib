module

public import EthLib.Execution.Blocks.Header
public import EthLib.Execution.Evm.Gas.Prices
public import EthLib.Execution.State.Tracker

/-!
# `Blocks.Rewards`

The mining rewards of a block before Paris.

The [Yellow Paper][yp], Berlin version, defines them in section 11.3, equations (171) to (176).

[EIP-649][eip-649] and [EIP-1234][eip-1234] lower the block reward.

[yp]: https://github.com/ethereum/yellowpaper/blob/beacfbd29ccc04dfd790f2282d4c4b1c0afc9b5a/Paper.tex
[eip-649]: https://eips.ethereum.org/EIPS/eip-649#specification
[eip-1234]: https://eips.ethereum.org/EIPS/eip-1234#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.State

/-- The block reward in wei: `R_block` of the [Yellow Paper][yp], equation (176).

- 5 ether before Byzantium.
- 3 ether from Byzantium, by [EIP-649][eip-649].
- 2 ether from Constantinople, by [EIP-1234][eip-1234].
- 0 from Paris, where [EIP-3675][eip-3675] removes the rewards.

[yp]: https://github.com/ethereum/yellowpaper/blob/beacfbd29ccc04dfd790f2282d4c4b1c0afc9b5a/Paper.tex
[eip-649]: https://eips.ethereum.org/EIPS/eip-649#specification
[eip-1234]: https://eips.ethereum.org/EIPS/eip-1234#specification
[eip-3675]: https://eips.ethereum.org/EIPS/eip-3675#block-and-ommer-rewards -/
def blockReward (fork : Fork) : Nat :=
  -- `R_block = 10^18 × 5` before Byzantium (Yellow Paper, equation (176)).
  if fork < .byzantium then 5 * WEI_PER_ETHER
  -- `10^18 × 3` from Byzantium (EIP-649, Specification).
  else if fork < .constantinople then 3 * WEI_PER_ETHER
  -- `10^18 × 2` from Constantinople (EIP-1234, Specification).
  else if fork < .paris then 2 * WEI_PER_ETHER
  -- 0 from Paris, which removes the block and ommer rewards (EIP-3675).
  else 0

/-- The reward of the beneficiary of a block: the block reward, and a 32nd of it per ommer.

It is `(1 + ||B_U|| / 32) R_block` of the [Yellow Paper][yp], equation (172).

[yp]: https://github.com/ethereum/yellowpaper/blob/beacfbd29ccc04dfd790f2282d4c4b1c0afc9b5a/Paper.tex -/
def minerReward (fork : Fork) (ommers : Nat) : Nat :=
  -- `R_block`, the reward of the fork.
  let reward := blockReward fork
  -- `R_block + ||B_U|| * (R_block / 32)`, exact since 32 divides each `R_block`.
  reward + ommers * (reward / 32)

/-- The reward of the beneficiary of an ommer `age` blocks older than the block.

It is the block reward, less an 8th of it per block of its age.

It is `R = (1 + (U_i - B_H_i) / 8) R_block` of the [Yellow Paper][yp], equation (175).

[yp]: https://github.com/ethereum/yellowpaper/blob/beacfbd29ccc04dfd790f2282d4c4b1c0afc9b5a/Paper.tex -/
def ommerReward (fork : Fork) (age : Nat) : Nat :=
  -- `R_block`, the reward of the fork.
  let reward := blockReward fork
  -- Yellow Paper (175) with `U_i - B_H_i = -age`: `R_block - age * (R_block / 8)`.
  --
  -- The floor is exact, since 8 divides each `R_block`.
  reward - age * (reward / 8)

/-- Pay the rewards of a block at `number`: `Omega` of the [Yellow Paper][yp], equation (171).

The beneficiary of the block is paid first, then that of each ommer, given with its number.

From Paris, [EIP-3675][eip-3675] ends the rewards, and the state is unchanged.

[yp]: https://github.com/ethereum/yellowpaper/blob/beacfbd29ccc04dfd790f2282d4c4b1c0afc9b5a/Paper.tex
[eip-3675]: https://eips.ethereum.org/EIPS/eip-3675#block-and-ommer-rewards -/
def payRewards (fork : Fork) (tx : TransactionState) (coinbase : Address) (number : Nat)
    (ommers : List (Address × Nat)) : Except StateError TransactionState :=
  -- From Paris, no reward.
  if .paris ≤ fork then .ok tx
  else do
    -- Yellow Paper (172): the beneficiary of the block gains `(1 + ||B_U|| / 32) R_block`.
    let tx ← tx.createEther fork coinbase (BitVec.ofNat 256 (minerReward fork ommers.length))
    -- Yellow Paper (173) and (174): each ommer's beneficiary gains `R`, summed per address.
    ommers.foldlM
      (fun tx (beneficiary, ommerNumber) => tx.createEther fork beneficiary
        (BitVec.ofNat 256 (ommerReward fork (number - ommerNumber))))
      tx

end EthLib.Execution.Blocks
