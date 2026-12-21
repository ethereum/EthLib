module

public import EthLib.Execution.Proofs.Blocks.Codes
public import EthLib.Execution.Proofs.Blocks.Reaches
public import EthLib.Execution.Proofs.Blocks.Replay

/-!
# Proofs: code availability along a run

Blocks that pass their transitions keep every code available.

It must be available before the first of them.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base (Fork)
open EthLib.Execution.State (State)
open EthLib.Execution.Transactions (Transaction)

variable {chain last : BlockChain}

/-- A run witnesses reachability without a further restriction on the blocks. -/
theorem ChainRunTo.reaches {blocks : List ((fork : Fork) × Block fork Transaction)}
    (run : ChainRunTo chain blocks last) :
    chain.Reaches (fun _ _ _ => True) last := by
  induction run with
  | nil => exact .refl _
  | cons checkSeal transition _ ih => exact .step trivial checkSeal transition ih

/-- A reached chain holds the code of every account if the first chain did. -/
theorem BlockChain.Reaches.hasCodes
    {allowed : BlockChain → (fork : Fork) → Block fork Transaction → Prop}
    (reaches : chain.Reaches allowed last) (available : chain.state.HasCodes) :
    last.state.HasCodes :=
  reaches.invariant (P := State.HasCodes)
    (fun _ h codes => stateTransition_hasCodes codes h) available

end EthLib.Execution.Blocks
