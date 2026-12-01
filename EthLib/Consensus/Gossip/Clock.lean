module

public import EthLib.Consensus.Time

/-!
# `Consensus.Gossip.Clock`

Whether a slot starts after the clock of a node, with the maximum gossip clock disparity.

The gossip checks of blocks, attestations, sidecars and light client updates share it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- Whether a slot starts after the clock plus the maximum gossip disparity, from genesis.

If the clock plus the maximum gossip disparity is before genesis, every slot is future.

A time that leaves the 64-bit range is an error. -/
def isFutureSlotAt (config : Config) (genesisTimeMs : UInt64) (slot : Slot)
    (currentTimeMs : UInt64) : Except ArithError Bool := do
  -- Let `t` be the clock plus `MAXIMUM_GOSSIP_CLOCK_DISPARITY`, since the clock may run ahead.
  let latest ← addChecked currentTimeMs config.MAXIMUM_GOSSIP_CLOCK_DISPARITY
  -- Every slot starts after a time `t` before genesis.
  if latest < genesisTimeMs then return true
  -- The slot is after the slot at the time `t`, compared as slots and never as times.
  return (← computeSlotAtTimeMs config genesisTimeMs latest) < slot

end EthLib.Consensus
