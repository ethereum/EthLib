module

public import EthLib.Consensus.ForkChoice.Store

/-!
# The temporary pause on attester slashings

[EIP-8560, Activation and End, Blocks, Attester Slashings Outside Blocks and Configuration][pause]

[pause]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8560.md#activation-and-end
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- A node enforces the pause until the supplied Izar epoch unless the operator disables it. -/
inductive SlashingPause where
  /-- The schedule has no Izar entry, so the caller supplies IZAR_FORK_EPOCH. -/
  | untilIzar (izarForkEpoch : Epoch)
  /-- Use the ordinary rules, even for a block rejected while enforcement was on. -/
  | disabled

namespace SlashingPause

variable {preset : Preset} {fork : Fork}

/-- Configure EIP-8560 for a network, with enforcement on by default. -/
def configure (izarForkEpoch : Epoch) (enabled : Bool := true) : SlashingPause :=
  if enabled then .untilIzar izarForkEpoch else .disabled

/-- The pause lasts through all intervening upgrades. -/
def active (policy : SlashingPause) (config : Config) (epoch : Epoch) : Bool :=
  match policy with
  | .disabled => false
  | .untilIzar izar => config.GLOAS_FORK_EPOCH ≤ epoch && epoch < izar

/-- Whether EIP-8560 permits production, gossip validation and import of this block. -/
def allowsBlock (policy : SlashingPause) (config : Config) (block : BeaconBlock preset fork) :
    Bool :=
  -- Only the epoch of the block matters, even if it arrives late.
  !policy.active config (computeEpochAtSlot preset block.slot) ||
    block.body.attesterSlashings.data.isEmpty

/-- Whether EIP-8560 permits handling or broadcasting a slashing outside a block. -/
def allowsStandalone (policy : SlashingPause) (config : Config) (store : Store preset) :
    Except ForkChoiceError Bool := do
  -- Disabling the pause restores the ordinary checks even if the store clock cannot be read.
  match policy with
  | .disabled => return true
  | .untilIzar _ => return !policy.active config (← store.getCurrentStoreEpoch config)

end SlashingPause

end EthLib.Consensus
