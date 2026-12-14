module

public import EthLib.Consensus.ForkChoice.Sampling

/-!
# Fork choice with the sampling columns of a node

Adding the sampling columns succeeds exactly when their search does, and keeps every other request.
-/

public section

namespace EthLib.Consensus

open Base DataAvailability

variable {preset : Preset} {fork : Fork} {config : Config} {nodeId : NodeID}
  {count : UInt64} {fuel : Nat} {adjust : BlockSources preset fork → BlockSources preset fork}

/-- The selection succeeds exactly when the search does.

For each root, the node then requests its selection followed by the original requests. -/
theorem BlockSources.withSampling_eq_ok_iff :
    BlockSources.withSampling config preset nodeId count fuel = .ok adjust ↔
      ∃ columns, getSamplingColumns config preset nodeId count fuel = .ok columns ∧
        adjust = fun sources =>
          { sources with sampled := fun root => columns ++ sources.sampled root } := by
  simp only [BlockSources.withSampling, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    eq_comm (a := adjust)]

end EthLib.Consensus
