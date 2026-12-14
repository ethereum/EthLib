module

public import EthLib.Execution.Proofs.Blocks.Codes
public import EthLib.Execution.Proofs.Blocks.NoncesFit
public import EthLib.Execution.Proofs.Blocks.Reaches
public import EthLib.Execution.Proofs.Blocks.Replay

/-!
# Proofs: the chain before a block of a run

The preceding blocks reach the chain on which the block passes its transition.

The remaining blocks run from the chain after it.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base (Fork)
open EthLib.Execution.State (State)
open EthLib.Execution.Transactions (Transaction)

/-- A run of the given blocks from one chain to another, with a seal choice at each step. -/
inductive ChainRunTo : BlockChain → List ((fork : Fork) × Block fork Transaction) →
    BlockChain → Prop
  /-- An empty run leaves the chain unchanged. -/
  | nil (chain : BlockChain) : ChainRunTo chain [] chain
  /-- The next block passes its transition and the run continues from the resulting chain. -/
  | cons {chain last : BlockChain} {fork : Fork} {block : Block fork Transaction}
      {post : State} {rest : List ((fork : Fork) × Block fork Transaction)} (checkSeal : Bool)
      (transition : stateTransition chain block checkSeal = .ok post)
      (tail : ChainRunTo (chain.addBlock block post) rest last) :
      ChainRunTo chain (⟨fork, block⟩ :: rest) last

variable {chain last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}

/-- Forget the final chain of the run. -/
theorem ChainRunTo.chainRun (run : ChainRunTo chain blocks last) : ChainRun chain blocks := by
  induction run with
  | nil => exact .nil _
  | cons checkSeal transition _ ih => exact .cons checkSeal transition ih

/-- A run witnesses reachability without a further restriction on the blocks. -/
theorem ChainRunTo.reaches (run : ChainRunTo chain blocks last) :
    chain.Reaches (fun _ _ _ => True) last := by
  induction run with
  | nil => exact .refl _
  | cons checkSeal transition _ ih => exact .step trivial checkSeal transition ih

variable {i : Nat} {fork : Fork} {block : Block fork Transaction}

/-- The first `i` blocks reach the chain on which the block at `i` passes its transition.

The suffix starts from the chain after that block. -/
theorem ChainRun.split_at (run : ChainRun chain blocks)
    (hAt : blocks[i]? = some ⟨fork, block⟩) :
    ∃ before checkSeal post, ChainRunTo chain (blocks.take i) before ∧
      stateTransition before block checkSeal = .ok post ∧
      ChainRun (before.addBlock block post) (blocks.drop (i + 1)) := by
  induction run generalizing i with
  | nil => simp at hAt
  | @cons chain f b post rest checkSeal transition tail ih =>
    cases i with
    | zero =>
      -- At the first position the prefix is empty and the tail is the entire suffix.
      simp only [List.getElem?_cons_zero, Option.some.injEq, Sigma.mk.injEq] at hAt
      obtain ⟨rfl, hBlock⟩ := hAt
      cases eq_of_heq hBlock
      exact ⟨chain, checkSeal, post, .nil _, transition, tail⟩
    | succ j =>
      -- Prepend this transition to the prefix of the tail, keeping the same endpoint.
      obtain ⟨before, checked, after, prefixRun, step, suffixRun⟩ := ih (i := j) hAt
      exact ⟨before, checked, after, .cons checkSeal transition prefixRun, step, suffixRun⟩

/-- At each block of the run, all nonces fit in 64 bits and all account code is available.

Both must hold at the start of the run and then hold before and after the block. -/
theorem ChainRun.noncesFit_hasCodes (run : ChainRun chain blocks)
    (hfit : chain.state.NoncesFit) (available : chain.state.HasCodes)
    (hAt : blocks[i]? = some ⟨fork, block⟩) :
    ∃ before checkSeal post, ChainRunTo chain (blocks.take i) before ∧
      stateTransition before block checkSeal = .ok post ∧
      ChainRun (before.addBlock block post) (blocks.drop (i + 1)) ∧
      before.state.NoncesFit ∧ before.state.HasCodes ∧ post.NoncesFit ∧ post.HasCodes := by
  obtain ⟨before, checked, post, prefixRun, step, suffixRun⟩ := run.split_at hAt
  -- Carry both hypotheses through exactly the blocks before the selected one.
  have fit := prefixRun.reaches.invariant (P := State.NoncesFit)
    (fun _ h fit => stateTransition_noncesFit fit h) hfit
  have codes := prefixRun.reaches.invariant (P := State.HasCodes)
    (fun _ h codes => stateTransition_hasCodes codes h) available
  exact ⟨before, checked, post, prefixRun, step, suffixRun, fit, codes,
    stateTransition_noncesFit fit step, stateTransition_hasCodes codes step⟩

end EthLib.Execution.Blocks
