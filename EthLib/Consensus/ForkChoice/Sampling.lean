module

public import EthLib.Consensus.DataAvailability.Sampling
public import EthLib.Consensus.ForkChoice.Handlers

/-!
# Sampling columns for fork choice

From Fulu, [EIP-7594] asks a node to sample at least the columns of its selected groups.

Added to the requests of a node, each of them must then be available for data with blobs.

[EIP-7594]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-7594.md#specification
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
