module

public import EthLib.Execution.Proofs.Blocks.Codes
public import EthLib.Execution.Proofs.Blocks.NoncesFit
public import EthLib.Execution.Proofs.Blocks.Reaches

/-!
# Proofs: nonce bounds and code availability along a run

A run of blocks keeps every nonce within 64 bits and the code of every account available.

Both must hold before the run.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base (Fork)
open EthLib.Execution.State (State)
open EthLib.Execution.Transactions (Transaction)

variable {chain last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}

/-- A run witnesses reachability without a further restriction on the blocks. -/
theorem ChainRunTo.reaches (run : ChainRunTo chain blocks last) :
    chain.Reaches (fun _ _ _ => True) last := by
  induction run with
  | nil => exact .refl _
  | cons checkSeal transition _ ih => exact .step trivial checkSeal transition ih

/-- After a run, every nonce is at most `2^64 - 1` if every nonce was before it. -/
theorem ChainRunTo.noncesFit (run : ChainRunTo chain blocks last)
    (hfit : chain.state.NoncesFit) : last.state.NoncesFit :=
  run.reaches.invariant (P := State.NoncesFit) (fun _ h fit => stateTransition_noncesFit fit h) hfit

/-- After a run, the state holds the code of every account if it did before the run. -/
theorem ChainRunTo.hasCodes (run : ChainRunTo chain blocks last)
    (available : chain.state.HasCodes) : last.state.HasCodes :=
  run.reaches.invariant (P := State.HasCodes)
    (fun _ h codes => stateTransition_hasCodes codes h) available

end EthLib.Execution.Blocks
