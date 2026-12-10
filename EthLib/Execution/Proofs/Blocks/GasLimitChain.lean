module

public import EthLib.Execution.Proofs.Blocks.BodyGas
public import EthLib.Execution.Proofs.Blocks.Replay
import EthLib.Execution.Proofs.Fees.GasLimit

/-!
# Proofs: the gas limit along a run of blocks

The gas limit rule lets each block raise the gas limit by less than a 1024th of its parent's.

So up to position `i` of a run, the gas limit grows by less than `(1025 / 1024)^(i + 1)`.

It grows from the gas limit of the block before the run.

While `(1025 / 1024)^i` times it, as the block reads it, is below `2^63`, the block's gas fits.

The bound grows with the length of the run, so it is no cap on the gas limit.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base (Fork)
open EthLib.Execution.State (State)
open EthLib.Execution.Transactions (Transaction)
open EthLib.Execution.Fees.GasLimit (parentGasLimitForCheck)

/-- The block at position `i` of a run, and the chain that starts the rest of the run.

Its parent is at a fork between that of the block before the run and that of the block.

Its parent has a gas limit within `(1025 / 1024)^i` of the block before the run.

The block has a gas limit below `(1025 / 1024)^(i + 1)` times that one.

Each gas limit is read as the rule reads it at a London block. -/
private theorem ChainRun.gasLimit_at {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks) :
    ∀ {first : RecentBlock}, chain.recent.getLast? = some first →
      ∀ {i : Nat} {fork : Fork} {block : Block fork Transaction},
        blocks[i]? = some ⟨fork, block⟩ →
        ∃ chain', ChainRun chain' (blocks.drop i) ∧ ∃ parent,
          chain'.recent.getLast? = some parent ∧ first.fork ≤ parent.fork ∧ parent.fork ≤ fork ∧
          1024 ^ i * parentGasLimitForCheck parent.fork .london parent.header.gasLimit ≤
            1025 ^ i * parentGasLimitForCheck first.fork .london first.header.gasLimit ∧
          1024 ^ (i + 1) * parentGasLimitForCheck fork .london block.header.gasLimit <
            1025 ^ (i + 1) * parentGasLimitForCheck first.fork .london first.header.gasLimit := by
  induction run with
  | nil => intro _ _ _ _ _ hAt; simp at hAt
  | @cons chain f₀ b₀ post rest checkSeal transition tail ih =>
    intro first hFirst i fork block hAt
    -- The first block is within `1025 / 1024` of the block before the run, at a later fork.
    obtain ⟨parent, hParent, hFork₀, hLimit⟩ := stateTransition_checkGasLimitAcross transition
    have hStep := Fees.GasLimit.mul_lt_london_of_checkGasLimitAcross hFork₀ hLimit
    rw [hFirst, Option.some.injEq] at hParent
    subst hParent
    -- The gas limits that the bounds compare.
    generalize hA : parentGasLimitForCheck first.fork .london first.header.gasLimit = a at *
    generalize hB : parentGasLimitForCheck f₀ .london b₀.header.gasLimit = b at *
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Sigma.mk.injEq] at hAt
      obtain ⟨rfl, hBlock⟩ := hAt
      cases eq_of_heq hBlock
      refine ⟨chain, .cons checkSeal transition tail, first, hFirst, Nat.le_refl _, hFork₀,
        by simp [hA], ?_⟩
      rw [hB]
      simpa using hStep
    | succ j =>
      -- The rest of the run starts from the chain after the first block, its last block.
      simp only [List.getElem?_cons_succ] at hAt
      obtain ⟨chain', run', last, hLast, hFirstFork, hLastFork, hLastLe, hBlockLt⟩ :=
        ih BlockChain.addBlock_getLast? hAt
      rw [hB] at hLastLe hBlockLt
      refine ⟨chain', run', last, hLast, Nat.le_trans hFork₀ hFirstFork, hLastFork, ?_, ?_⟩
      · -- One more factor `1025 / 1024`, through the first block.
        calc 1024 ^ (j + 1) * parentGasLimitForCheck last.fork .london last.header.gasLimit
            = 1024 * (1024 ^ j * parentGasLimitForCheck last.fork .london
                last.header.gasLimit) := by rw [Nat.pow_succ]; ring
          _ ≤ 1024 * (1025 ^ j * b) := Nat.mul_le_mul_left _ hLastLe
          _ = 1025 ^ j * (1024 * b) := by ring
          _ ≤ 1025 ^ j * (1025 * a) := Nat.mul_le_mul_left _ (Nat.le_of_lt hStep)
          _ = 1025 ^ (j + 1) * a := by rw [Nat.pow_succ]; ring
      · calc 1024 ^ (j + 1 + 1) * parentGasLimitForCheck fork .london block.header.gasLimit
            = 1024 * (1024 ^ (j + 1) * parentGasLimitForCheck fork .london
                block.header.gasLimit) := by rw [Nat.pow_succ]; ring
          _ < 1024 * (1025 ^ (j + 1) * b) := Nat.mul_lt_mul_of_pos_left hBlockLt (by decide)
          _ = 1025 ^ (j + 1) * (1024 * b) := by ring
          _ ≤ 1025 ^ (j + 1) * (1025 * a) := Nat.mul_le_mul_left _ (Nat.le_of_lt hStep)
          _ = 1025 ^ (j + 1 + 1) * a := by rw [Nat.pow_succ]; ring

/-- Up to position `i` of a run, the gas limit grows by less than `(1025 / 1024)^(i + 1)`.

It grows from the gas limit of the block before the run.

Both are read as the rule reads them at a London block, so that one before London is doubled. -/
theorem ChainRun.gasLimit_lt {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    {first : RecentBlock} (hFirst : chain.recent.getLast? = some first) {i : Nat} {fork : Fork}
    {block : Block fork Transaction} (hAt : blocks[i]? = some ⟨fork, block⟩) :
    1024 ^ (i + 1) * parentGasLimitForCheck fork .london block.header.gasLimit <
      1025 ^ (i + 1) * parentGasLimitForCheck first.fork .london first.header.gasLimit :=
  let ⟨_, _, _, _, _, _, _, hBlock⟩ := run.gasLimit_at hFirst hAt
  hBlock

/-- The block at position `i` of a run reads a gas limit of its parent below `2^63`.

It holds when `(1025 / 1024)^i` times the gas limit before the run, as the block reads it, is too.
-/
theorem ChainRun.parentGasLimitForCheck_lt {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    {first : RecentBlock} (hFirst : chain.recent.getLast? = some first) {i : Nat} {fork : Fork}
    {block : Block fork Transaction} (hAt : blocks[i]? = some ⟨fork, block⟩)
    (hBound : 1025 ^ i * parentGasLimitForCheck first.fork fork first.header.gasLimit <
      2 ^ 63 * 1024 ^ i) :
    -- The block runs on the chain that starts the rest of the run.
    ∃ chain', ChainRun chain' (blocks.drop i) ∧ ∀ parent, chain'.recent.getLast? = some parent →
      parentGasLimitForCheck parent.fork fork parent.header.gasLimit < 2 ^ 63 := by
  obtain ⟨chain', run', parent, hLast, hFirstFork, hParentFork, hParentLe, -⟩ :=
    run.gasLimit_at hFirst hAt
  refine ⟨chain', run', fun other hOther => ?_⟩
  rw [hLast, Option.some.injEq] at hOther
  subst hOther
  -- Both forks are at most that of the block, so both London readings scale its reading alike.
  rw [Fees.GasLimit.parentGasLimitForCheck_london_eq hParentFork,
    Fees.GasLimit.parentGasLimitForCheck_london_eq (Nat.le_trans hFirstFork hParentFork)]
    at hParentLe
  have hScale : 0 < (if fork < .london then 2 else 1) := by split <;> decide
  generalize (if fork < .london then 2 else 1) = c at hScale hParentLe
  -- Cancelling that factor, then `1024^i`, leaves the gas limit that the block reads below `2^63`.
  have hRead : 1024 ^ i * parentGasLimitForCheck parent.fork fork parent.header.gasLimit ≤
      1025 ^ i * parentGasLimitForCheck first.fork fork first.header.gasLimit := by
    refine Nat.le_of_mul_le_mul_left ?_ hScale
    calc c * (1024 ^ i * parentGasLimitForCheck parent.fork fork parent.header.gasLimit)
        = 1024 ^ i * (c * parentGasLimitForCheck parent.fork fork parent.header.gasLimit) := by
          ring
      _ ≤ 1025 ^ i * (c * parentGasLimitForCheck first.fork fork first.header.gasLimit) :=
          hParentLe
      _ = c * (1025 ^ i * parentGasLimitForCheck first.fork fork first.header.gasLimit) := by
          ring
  refine Nat.lt_of_mul_lt_mul_left (a := 1024 ^ i) ?_
  rw [Nat.mul_comm (1024 ^ i) (2 ^ 63)]
  exact Nat.lt_of_le_of_lt hRead hBound

/-- Up to BPO5, the block at position `i` of a run records its gas in 64 bits.

It runs on the chain that starts the rest of the run.

It needs `(1025 / 1024)^i` times the gas limit before the run, as the block reads it, below `2^63`.
-/
theorem ChainRun.gas_lt_of_lt {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    {first : RecentBlock} (hFirst : chain.recent.getLast? = some first) {i : Nat} {fork : Fork}
    {block : Block fork Transaction} (hAt : blocks[i]? = some ⟨fork, block⟩)
    (hlt : fork < .glamsterdam)
    (hBound : 1025 ^ i * parentGasLimitForCheck first.fork fork first.header.gasLimit <
      2 ^ 63 * 1024 ^ i) :
    ∃ chain', ChainRun chain' (blocks.drop i) ∧ ∃ checkSeal post,
      stateTransition chain' block checkSeal = .ok post ∧
      -- Each of its transactions has a gas limit below `2^64`.
      (∀ tx ∈ block.transactions, tx.gas.toNat < 2 ^ 64) ∧
      ∃ hashes output, recentHashes chain'.recent = .ok hashes ∧
        applyBody chain'.config (blockEnvironment chain'.config hashes block.header) block
          ⟨chain'.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
        -- Each receipt that its body gives has a cumulative gas below `2^64`.
        ∀ p ∈ output.receipts, p.2.cumulativeGasUsed < 2 ^ 64 := by
  obtain ⟨chain', run', hParent⟩ := run.parentGasLimitForCheck_lt hFirst hAt hBound
  -- The rest of the run starts with the block, which passes its transition on that chain.
  have hDrop : blocks.drop i = ⟨fork, block⟩ :: blocks.drop (i + 1) := by
    obtain ⟨hi, hEq⟩ := List.getElem?_eq_some_iff.mp hAt
    rw [List.drop_eq_getElem_cons hi, hEq]
  refine ⟨chain', run', ?_⟩
  rw [hDrop] at run'
  cases run' with
  | cons checkSeal transition _ =>
    exact ⟨checkSeal, _, transition, stateTransition_gas_lt_of_lt hlt transition hParent⟩

/-! ## How far the bound reaches -/

-- From a London block with a gas limit of 30,000,000, the bound holds at position 27,099.
example : 1025 ^ 27099 * 30000000 < 2 ^ 63 * 1024 ^ 27099 := by decide +kernel

-- It fails at position 27,100, so it covers the first 27,100 blocks of a run and no more.
example : ¬ 1025 ^ 27100 * 30000000 < 2 ^ 63 * 1024 ^ 27100 := by decide +kernel

-- Before London the bound reads the gas limit as the block does, not doubled.
--
-- So at position 0 after a Berlin block with a gas limit of `2^62`, it holds.
example : 1025 ^ 0 * parentGasLimitForCheck .berlin .berlin (2 ^ 62) < 2 ^ 63 * 1024 ^ 0 := by
  decide +kernel

-- The rule has no cap: a parent below `2^63` may have a block with a gas limit of `2^63`.
example : Fees.GasLimit.checkGasLimit (2 ^ 63) (2 ^ 63 - 2 ^ 52) = true := by decide +kernel

end EthLib.Execution.Blocks
