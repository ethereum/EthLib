module

public import EthLib.Execution.Proofs.Blocks.BaseFeeBound
public import EthLib.Execution.Proofs.Blocks.Replay
import EthLib.Execution.Proofs.Blocks.Header
import EthLib.Execution.Proofs.Blocks.Validity

/-!
# Proofs: the base fee along a run of blocks

From London, each block of a run that passes its transition has a base fee below `2^256`.

It needs only that the chain give the first block of the run a base fee below `2^256`.

Every block of the run but the last has a header hash: the parent hash of the next block.

The last has one under bounds on its number, gas limit, difficulty and base fee.

Source: [EIP-1559][eip1559], the base fee of a block from its parent.

[eip1559]: https://eips.ethereum.org/EIPS/eip-1559#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base (Fork)
open EthLib.Execution.State (State)
open EthLib.Execution.Transactions (Transaction)

/-- The base fee that a block that passes its transition gives the next block is below `2^256`.

The block's own base fee, from London, must be below `2^256`. -/
private theorem stateTransition_expectedBaseFeeAcross_lt_two_pow_256 {chain : BlockChain}
    {fork : Fork} {block : Block fork Transaction} {checkSeal : Bool} {post : State}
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

That holds when the last block of the chain is before London: the next takes the initial base fee.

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
      obtain ⟨run, -⟩ := stateTransition_steps transition
      obtain ⟨parent, hLast, -⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
      rw [stateTransition_baseFee_eq hLondon transition hLast]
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
      exact stateTransition_expectedBaseFeeAcross_lt_two_pow_256 transition own

/-- The header hash of a block of a run is the parent hash of the next block of the run.

The header check of the next block requires it. -/
theorem ChainRun.header_hash_eq_parentHash {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    {i : Nat} {fork fork' : Fork} {block : Block fork Transaction}
    {next : Block fork' Transaction} (hAt : blocks[i]? = some ⟨fork, block⟩)
    (hNext : blocks[i + 1]? = some ⟨fork', next⟩) :
    block.header.hash = .ok next.header.parentHash := by
  induction run generalizing i with
  | nil => simp at hAt
  | @cons chain f₀ b₀ post rest checkSeal transition tail ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Sigma.mk.injEq] at hAt
      obtain ⟨rfl, hBlock⟩ := hAt
      cases eq_of_heq hBlock
      cases tail with
      | nil => simp at hNext
      | cons _ step _ =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Sigma.mk.injEq] at hNext
        obtain ⟨rfl, hNextBlock⟩ := hNext
        cases eq_of_heq hNextBlock
        -- The parent of the next block is the first block, the last of the chain after it.
        obtain ⟨steps, -⟩ := stateTransition_steps step
        obtain ⟨parent, hLast, _, header⟩ := checkBlock_checkHeaderWithoutSeal steps.checksOk
        rw [BlockChain.addBlock_getLast?, Option.some.injEq] at hLast
        subst hLast
        exact (checkHeaderWithoutSeal_eq_ok_iff.mp header).2.2.2.2.2.2.2.2.2.2.2
    | succ j =>
      simp only [List.getElem?_cons_succ] at hAt hNext
      exact ih hAt hNext

/-- A block of a run that passes its transition has a header hash under size bounds. -/
theorem ChainRun.header_hash_exists_ok
    -- The chain and the blocks of the run.
    {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)}
    -- Each block passes its transition on the chain after the blocks before it.
    (run : ChainRun chain blocks)
    -- An index, and the fork and the block there.
    {i : Nat} {fork : Fork} {block : Block fork Transaction}
    -- When the block is from London, the chain gives the first block a base fee below `2^256`.
    (first : .london ≤ fork → ∀ last, chain.recent.getLast? = some last →
      expectedBaseFeeAcross last.header < 2 ^ 256)
    -- The block at index `i` of the run is `block`, at `fork`.
    (hAt : blocks[i]? = some ⟨fork, block⟩)
    -- The number of the block is below `2^256`.
    (number : block.header.number < 2 ^ 256)
    -- The gas limit of the block is below `2^256`.
    (gasLimit : block.header.gasLimit < 2 ^ 256)
    -- Before Paris, the difficulty of the block is below `2^256`.
    (difficulty : fork < .paris → block.header.difficulty < 2 ^ 256) :
    -- The header of the block has a hash `digest`.
    ∃ digest, block.header.hash = .ok digest := by
  -- The bounds add something only for the last block of the run.
  obtain ⟨_, _, _, transition⟩ := run.exists_stateTransition hAt
  obtain ⟨steps, -⟩ := stateTransition_steps transition
  obtain ⟨_, _, _, header⟩ := checkBlock_checkHeaderWithoutSeal steps.checksOk
  -- The header check caps the extra data at 32 bytes and the gas used at the gas limit.
  --
  -- From Paris it requires a difficulty of 0.
  obtain ⟨-, -, -, gasUsed, -, -, -, -, extra, -, paris, -⟩ :=
    checkHeaderWithoutSeal_eq_ok_iff.mp header
  have hDifficulty : block.header.difficulty < 2 ^ 256 := by
    by_cases h : fork < .paris
    · exact difficulty h
    · rw [(paris h).1]
      decide
  -- The header needs the base fee bound only from London, when the field is present.
  refine block.header.hash_exists_ok ?_
    (fun hLondon => run.baseFee_lt_two_pow_256 (first hLondon) hAt hLondon)
    (by unfold MAX_EXTRA_DATA_BYTES at extra; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨hDifficulty, number, gasLimit, by omega⟩

end EthLib.Execution.Blocks
