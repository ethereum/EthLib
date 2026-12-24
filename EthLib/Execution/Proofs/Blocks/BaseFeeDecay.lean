module

public import EthLib.Execution.Proofs.Blocks.BaseFeeBound
public import EthLib.Execution.Proofs.Blocks.Replay
import EthLib.Execution.Proofs.Blocks.Header
import EthLib.Execution.Proofs.Blocks.Validity

/-!
# Proofs: a large base fee falls along a run of blocks

No sender can pay a base fee of `2^243` for a transaction, so such a block is empty.

An empty block lowers the base fee by an eighth, and 68 of them bring any fee below `2^243`.

Source: [EIP-1559][eip1559], the base fee of a block from its parent.

[eip1559]: https://eips.ethereum.org/EIPS/eip-1559#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base (Fork)
open EthLib.Execution.Fees.BaseFee
open EthLib.Execution.State (State)
open EthLib.Execution.Transactions (Transaction)

/-- A block with a transaction that passes its transition has a base fee below `2^256 / 12000`.

The sender holds at least 12000 gas at the base fee in a balance below `2^256`. -/
theorem stateTransition_mul_baseFee_lt_of_ne_nil {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hLondon : .london ≤ fork) (h : stateTransition chain block checkSeal = .ok post)
    (nonempty : block.transactions ≠ []) :
    12000 * block.header.baseFeePerGas hLondon < 2 ^ 256 := by
  obtain ⟨tx, listed⟩ := List.exists_mem_of_ne_nil _ nonempty
  have paid := stateTransition_baseFee_mul_txGas_lt hLondon h tx listed
  have gas := Nat.mul_le_mul_left (block.header.baseFeePerGas hLondon)
    (stateTransition_txGas_ge h tx listed)
  simp only [Evm.GasCosts.TX_BASE_COST] at gas
  omega

/-- From London, a block passes on seven eighths of its base fee, or a base fee below `2^243`. -/
private theorem stateTransition_expectedBaseFeeAcross_cases {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hLondon : .london ≤ fork) (h : stateTransition chain block checkSeal = .ok post) :
    expectedBaseFeeAcross block.header =
        block.header.baseFeePerGas hLondon - block.header.baseFeePerGas hLondon / 8 ∨
      expectedBaseFeeAcross block.header < 2 ^ 243 := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨_, _, _, header⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
  obtain ⟨-, -, -, used, limitOk, -⟩ := checkHeaderWithoutSeal_eq_ok_iff.mp header
  have limit : 5000 ≤ block.header.gasLimit :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp limitOk).2
  have across : expectedBaseFeeAcross block.header = calculateBaseFeePerGas block.header.gasLimit
      block.header.gasUsed (block.header.baseFeePerGas hLondon) := dite_eq_left hLondon
  rw [across]
  by_cases empty : block.transactions = []
  · left
    rw [stateTransition_gasUsed_of_nil h empty]
    exact calculateBaseFeePerGas_empty _
      (Nat.div_pos (by unfold ELASTICITY_MULTIPLIER; omega) (by decide))
  · right
    have paid := stateTransition_mul_baseFee_lt_of_ne_nil hLondon h empty
    have rise := calculateBaseFeePerGas_le_of_le_gasLimit (block.header.baseFeePerGas hLondon) used
    -- The target is at least 2500, so the rise is at most an eighth of the fee and a bit more.
    have small : block.header.baseFeePerGas hLondon / (block.header.gasLimit / 2) ≤
        block.header.baseFeePerGas hLondon / 2500 :=
      Nat.div_le_div_left (by omega) (by decide)
    change _ ≤ block.header.baseFeePerGas hLondon + max ((block.header.baseFeePerGas hLondon +
      block.header.baseFeePerGas hLondon / (block.header.gasLimit / 2)) / 8) 1 at rise
    omega

/-- The base fee after `i` empty blocks, from a base fee `fee`. -/
def baseFeeAfterEmpty (fee : Nat) : Nat → Nat
  | 0 => fee
  | i + 1 => baseFeeAfterEmpty (fee - fee / 8) i

/-- At index `i` of a run, a base fee is at most `i` empty blocks from `start`, or below `2^243`. -/
theorem ChainRun.baseFee_le_afterEmpty_or_lt {chain : BlockChain}
    -- A run of blocks on the chain, each of which passes its transition.
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    {start : Nat}
    -- The chain gives the first block a base fee at most `start`, or below `2^243`.
    (first : ∀ last, chain.recent.getLast? = some last →
      expectedBaseFeeAcross last.header ≤ start ∨ expectedBaseFeeAcross last.header < 2 ^ 243)
    {i : Nat} {fork : Fork} {block : Block fork Transaction}
    -- Take any block of the run.
    (hAt : blocks[i]? = some ⟨fork, block⟩)
    -- The block is from London.
    (hLondon : .london ≤ fork) :
    -- Either its base fee is at most `start` lowered by `i` empty blocks,
    block.header.baseFeePerGas hLondon ≤ baseFeeAfterEmpty start i ∨
      -- or its base fee is below `2^243`.
      block.header.baseFeePerGas hLondon < 2 ^ 243 := by
  induction run generalizing i start with
  | nil => simp at hAt
  | @cons chain f₀ b₀ post rest checkSeal transition tail ih =>
    -- The first block of the run has the base fee that the chain gives it.
    have own : ∀ hLondon : .london ≤ f₀, b₀.header.baseFeePerGas hLondon ≤ start ∨
        b₀.header.baseFeePerGas hLondon < 2 ^ 243 := by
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
      simp only [List.getElem?_cons_succ] at hAt
      refine ih (start := start - start / 8) (fun last hLast => ?_) hAt
      rw [BlockChain.addBlock_getLast?, Option.some.injEq] at hLast
      subst hLast
      change expectedBaseFeeAcross b₀.header ≤ _ ∨ expectedBaseFeeAcross b₀.header < _
      by_cases hL : Fork.london ≤ f₀
      · rcases stateTransition_expectedBaseFeeAcross_cases hL transition with step | step
        · rw [step]
          rcases own hL with low | low <;> omega
        · exact .inr step
      · -- The first London block takes the initial base fee.
        rw [show expectedBaseFeeAcross b₀.header = INITIAL_BASE_FEE from dite_eq_right hL]
        exact .inr (by decide)

private theorem baseFeeAfterEmpty_le (fee i : Nat) : baseFeeAfterEmpty fee i ≤ fee := by
  induction i generalizing fee with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.le_trans (ih _) (Nat.sub_le _ _)

private theorem baseFeeAfterEmpty_add (fee i j : Nat) :
    baseFeeAfterEmpty fee (i + j) = baseFeeAfterEmpty (baseFeeAfterEmpty fee i) j := by
  induction i generalizing fee with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add]; exact ih _

/-- Along a run from London, a base fee below `2^243` stays below `2^243`. -/
theorem ChainRun.baseFee_lt_two_pow_243 {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    (first : ∀ last, chain.recent.getLast? = some last →
      expectedBaseFeeAcross last.header < 2 ^ 243)
    {i : Nat} {fork : Fork} {block : Block fork Transaction}
    (hAt : blocks[i]? = some ⟨fork, block⟩) (hLondon : .london ≤ fork) :
    block.header.baseFeePerGas hLondon < 2 ^ 243 := by
  rcases run.baseFee_le_afterEmpty_or_lt (start := 0) (fun last found => .inr (first last found))
    hAt hLondon with low | low
  · have := Nat.le_trans low (baseFeeAfterEmpty_le 0 i)
    omega
  · exact low

/-- From index 68 of a run, every base fee is below `2^243`.

The base fee that the chain gives the first block must be below `2^256`. -/
theorem ChainRun.baseFee_lt_two_pow_243_of_le {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    (first : ∀ last, chain.recent.getLast? = some last →
      expectedBaseFeeAcross last.header < 2 ^ 256)
    {i : Nat} (late : 68 ≤ i) {fork : Fork} {block : Block fork Transaction}
    (hAt : blocks[i]? = some ⟨fork, block⟩) (hLondon : .london ≤ fork) :
    block.header.baseFeePerGas hLondon < 2 ^ 243 := by
  rcases run.baseFee_le_afterEmpty_or_lt
    (fun last found => .inl (Nat.le_sub_one_of_lt (first last found))) hAt hLondon with low | low
  · obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le late
    rw [baseFeeAfterEmpty_add] at low
    have top : baseFeeAfterEmpty (2 ^ 256 - 1) 68 < 2 ^ 243 := by decide +kernel
    exact Nat.lt_of_le_of_lt (Nat.le_trans low (baseFeeAfterEmpty_le _ _)) top
  · exact low

end EthLib.Execution.Blocks
