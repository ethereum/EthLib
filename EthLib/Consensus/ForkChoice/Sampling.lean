module

public import EthLib.Consensus.DataAvailability.Sampling
public import EthLib.Consensus.ForkChoice.Handlers

/-!
# Sampling columns for fork choice

From Fulu a node samples at least the columns of its selected groups at every slot.

[EIP-7594](https://eips.ethereum.org/EIPS/eip-7594#specification) describes the sampling rule.
-/

@[expose] public section

namespace EthLib.Consensus.BlockSources

open Base DataAvailability

/-- Add the sampling columns of a node to the columns it requests for each block.

The search takes at most `fuel` steps and can fail before the node requests any columns. -/
def withSampling {fork : Fork} (config : Config) (preset : Preset) (nodeId : NodeID)
    (custodyGroupCount : UInt64) (fuel : Nat) :
    Except CustodyError (BlockSources preset fork → BlockSources preset fork) := do
  -- Select the columns once, independently of the sidecars the source returns.
  let columns ← getSamplingColumns config preset nodeId custodyGroupCount fuel
  -- Keep any other requests for this root, even if they overlap the selection.
  return fun sources => { sources with sampled := fun root => columns ++ sources.sampled root }

end EthLib.Consensus.BlockSources
