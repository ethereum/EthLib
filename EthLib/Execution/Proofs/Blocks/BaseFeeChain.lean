module

public import EthLib.Execution.Proofs.Blocks.BaseFeeBound
public import EthLib.Execution.Proofs.Blocks.Replay

/-!
# Proofs: the base fee along a run of blocks

From London, each block of a run that passes its transition has a base fee below `2^256`.

The run needs only the base fee that its chain gives its first block below `2^256`.

Source: [EIP-1559][eip1559], the base fee of a block from its parent.

[eip1559]: https://eips.ethereum.org/EIPS/eip-1559#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base (Fork)
open EthLib.Execution.State (State)
open EthLib.Execution.Transactions (Transaction)

/-- From London, a block that passes its transition has the base fee that its parent gives.

The parent is the last recent block of its chain. -/
theorem stateTransition_baseFee_eq {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hLondon : .london ≤ fork) (h : stateTransition chain block checkSeal = .ok post) :
    ∃ parent, chain.recent.getLast? = some parent ∧
      block.header.baseFeePerGas hLondon = expectedBaseFeeAcross parent.header := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨parent, hLast, _, hHead⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
  obtain ⟨-, -, -, -, -, fee, -⟩ := checkHeaderWithoutSeal_eq_ok_iff.mp hHead
  exact ⟨parent, hLast, fee hLondon⟩

/-- The base fee that a block that passes its transition gives the next block is below `2^256`.

The block's own base fee, from London, must be below `2^256`. -/
private theorem expectedBaseFeeAcross_lt_two_pow_256 {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (h : stateTransition chain block checkSeal = .ok post)
    (fee : ∀ hLondon : .london ≤ fork, block.header.baseFeePerGas hLondon < 2 ^ 256) :
    expectedBaseFeeAcross block.header < 2 ^ 256 := by
  unfold expectedBaseFeeAcross
  split
  · rename_i hLondon
    exact stateTransition_expectedBaseFee_lt_two_pow_256 hLondon h (fee hLondon)
  · -- The first London block takes the initial base fee.
    decide

/-- From London, every block of a run that passes its transition has a base fee below `2^256`.

The base fee that the chain gives the first block of the run must be below `2^256`.

It holds when the last block of the chain is before London, which gives the initial base fee.

A genesis can set any base fee, so it stays a premise. -/
theorem ChainRun.baseFee_lt_two_pow_256 {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    (first : ∀ last, chain.recent.getLast? = some last →
      expectedBaseFeeAcross last.header < 2 ^ 256)
    {i : Nat} {fork : Fork} {block : Block fork Transaction}
    (hAt : blocks[i]? = some ⟨fork, block⟩) (hLondon : .london ≤ fork) :
    block.header.baseFeePerGas hLondon < 2 ^ 256 := by
  induction run generalizing i with
  | nil => simp at hAt
  | @cons chain f₀ b₀ post rest checkSeal transition tail ih =>
    -- The first block of the run has the base fee that the chain gives it.
    have own : ∀ hLondon : .london ≤ f₀, b₀.header.baseFeePerGas hLondon < 2 ^ 256 := by
      intro hLondon
      obtain ⟨parent, hLast, hFee⟩ := stateTransition_baseFee_eq hLondon transition
      rw [hFee]
      exact first parent hLast
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Sigma.mk.injEq] at hAt
      obtain ⟨rfl, hBlock⟩ := hAt
      cases eq_of_heq hBlock
      exact own hLondon
    | succ j =>
      -- The chain after the first block gives the next block a base fee below `2^256`.
      simp only [List.getElem?_cons_succ] at hAt
      refine ih (fun last hLast => ?_) hAt
      rw [BlockChain.addBlock_getLast?, Option.some.injEq] at hLast
      subst hLast
      exact expectedBaseFeeAcross_lt_two_pow_256 transition own

end EthLib.Execution.Blocks
