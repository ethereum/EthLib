module

public import EthLib.Execution.Proofs.Blocks.BodyGas
public import EthLib.Execution.Proofs.Blocks.Replay
import EthLib.Execution.Proofs.Fees.GasLimit

/-!
# Proofs: the gas limit along a run of blocks

Read as the gas limit rule reads it at a London block, a gas limit before London counts double.

In that reading each block raises the gas limit by less than a 1024th, the first London block too.

So at position `i` of a run it is below `(1025 / 1024)^(i + 1)` times the one before the run.

Its parent's is below `2^63` while `(1025 / 1024)^i` times the one before the run is.

Before Glamsterdam the block then records its gas in 64 bits.

The bound grows with the length of the run, so it is no cap on the gas limit.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base (Fork)
open EthLib.Execution.State (State)
open EthLib.Execution.Transactions (Transaction)
open EthLib.Execution.Fees.GasLimit (parentGasLimitForCheck)

/-- Read at London, each block retains more than 1023 parts in 1024 of the parent's gas limit. -/
private theorem lt_mul_london_of_checkGasLimitAcross {parentFork fork : Fork}
    {gasLimit parentGasLimit : Nat} (ordered : parentFork ≤ fork)
    (passed : Fees.GasLimit.checkGasLimitAcross parentFork fork gasLimit parentGasLimit = true) :
    1023 * parentGasLimitForCheck parentFork .london parentGasLimit <
      1024 * parentGasLimitForCheck fork .london gasLimit := by
  have step := Fees.GasLimit.lt_mul_of_checkGasLimit passed
  -- Both sides of the check scale by the same factor, even at the first London block.
  rw [Fees.GasLimit.parentGasLimitForCheck_london_eq ordered,
    Fees.GasLimit.parentGasLimitForCheck_london_eq (show fork ≤ fork from Nat.le_refl _)]
  have same : parentGasLimitForCheck fork fork gasLimit = gasLimit := by
    unfold parentGasLimitForCheck
    split
    · rename_i both
      exact absurd both.1 (Nat.not_lt.mpr both.2)
    · rfl
  rw [same, Nat.mul_left_comm 1023, Nat.mul_left_comm 1024]
  exact Nat.mul_lt_mul_of_pos_left step (by split <;> decide)

/-- The gas limit of the block at position `i` of a run, against that of `first`. -/
private theorem ChainRun.gasLimit_at {chain : BlockChain}
    -- The blocks, each with its fork.
    {blocks : List ((fork : Fork) × Block fork Transaction)}
    -- Each block passes its transition on the chain after the blocks before it.
    (run : ChainRun chain blocks)
    -- A recent block to compare the gas limits with.
    {first : RecentBlock} :
    -- For a position `k`, the last recent block of the chain is `last`.
    ∀ {k : Nat} {last : RecentBlock}, chain.recent.getLast? = some last →
      -- `last` is within `(1025 / 1024)^k` of `first`, each gas limit read as at a London block.
      1024 ^ k * parentGasLimitForCheck last.fork .london last.header.gasLimit ≤
        1025 ^ k * parentGasLimitForCheck first.fork .london first.header.gasLimit →
      -- The lower bound uses the same reading of both limits.
      1023 ^ k * parentGasLimitForCheck first.fork .london first.header.gasLimit ≤
        1024 ^ k * parentGasLimitForCheck last.fork .london last.header.gasLimit →
      -- Take the block at position `i` of the run, at its fork.
      ∀ {i : Nat} {fork : Fork} {block : Block fork Transaction},
        blocks[i]? = some ⟨fork, block⟩ →
        -- That block is at position `k + i + 1`, within `(1025 / 1024)^(k + i + 1)` of `first`.
        1024 ^ (k + i + 1) * parentGasLimitForCheck fork .london block.header.gasLimit <
          1025 ^ (k + i + 1) * parentGasLimitForCheck first.fork .london first.header.gasLimit ∧
        -- At the same position the limit also exceeds the lower bound.
        1023 ^ (k + i + 1) * parentGasLimitForCheck first.fork .london first.header.gasLimit <
          1024 ^ (k + i + 1) * parentGasLimitForCheck fork .london block.header.gasLimit := by
  induction run with
  | nil => intro _ _ _ _ _ _ _ _ hAt; simp at hAt
  | @cons chain f₀ b₀ post rest checkSeal transition tail ih =>
    intro k last hLast hLe hFloor i fork block hAt
    -- The first block is within `1025 / 1024` of the last block of the chain.
    obtain ⟨parent, hParent, hFork₀, hLimit⟩ := stateTransition_checkGasLimitAcross transition
    rw [hLast, Option.some.injEq] at hParent
    subst hParent
    have hNext := Fees.GasLimit.pow_succ_mul_lt_of_mul_lt hLe
      (Fees.GasLimit.mul_lt_london_of_checkGasLimitAcross hFork₀ hLimit)
    have hLower := Fees.GasLimit.lt_pow_succ_mul_of_lt_mul hFloor
      (lt_mul_london_of_checkGasLimitAcross hFork₀ hLimit)
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Sigma.mk.injEq] at hAt
      obtain ⟨rfl, hBlock⟩ := hAt
      cases eq_of_heq hBlock
      exact ⟨hNext, hLower⟩
    | succ j =>
      -- The rest of the run starts from the chain after the first block, its last block.
      simp only [List.getElem?_cons_succ] at hAt
      have := ih BlockChain.addBlock_getLast? (Nat.le_of_lt hNext) (Nat.le_of_lt hLower) hAt
      rwa [show k + 1 + j + 1 = k + (j + 1) + 1 by omega] at this

/-- Up to position `i` of a run, the gas limit grows by less than `(1025 / 1024)^(i + 1)`.

It grows from the gas limit of the block before the run.

Both are read as the rule reads them at a London block, so a gas limit before London counts double.
-/
theorem ChainRun.gasLimit_lt {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    {first : RecentBlock} (hFirst : chain.recent.getLast? = some first) {i : Nat} {fork : Fork}
    {block : Block fork Transaction} (hAt : blocks[i]? = some ⟨fork, block⟩) :
    1024 ^ (i + 1) * parentGasLimitForCheck fork .london block.header.gasLimit <
      1025 ^ (i + 1) * parentGasLimitForCheck first.fork .london first.header.gasLimit := by
  simpa only [Nat.zero_add] using
    (run.gasLimit_at (first := first) (k := 0) hFirst (by simp) (by simp) hAt).1

/-- Along a run the gas limit stays above the compounded lower bound, even across London. -/
theorem ChainRun.lt_gasLimit {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)}
    -- Each block passes its transition after the preceding blocks.
    (run : ChainRun chain blocks) {first : RecentBlock}
    -- The last block before the run supplies the starting limit.
    (hFirst : chain.recent.getLast? = some first) {i : Nat} {fork : Fork}
    -- The block at position `i` is the result of `i + 1` steps.
    {block : Block fork Transaction} (hAt : blocks[i]? = some ⟨fork, block⟩) :
    -- Count a gas limit before London twice on either side.
    1023 ^ (i + 1) * parentGasLimitForCheck first.fork .london first.header.gasLimit <
      1024 ^ (i + 1) * parentGasLimitForCheck fork .london block.header.gasLimit := by
  simpa only [Nat.zero_add] using
    (run.gasLimit_at (first := first) (k := 0) hFirst (by simp) (by simp) hAt).2

/-- A parent within `(1025 / 1024)^i` of `first` reads a gas limit below `2^63` at the block.

It holds when `(1025 / 1024)^i` times the gas limit of `first`, as the block reads it, is too. -/
private theorem parentGasLimitForCheck_lt_of_le {first parent : RecentBlock} {fork : Fork}
    {i : Nat} (hFirstFork : first.fork ≤ parent.fork) (hParentFork : parent.fork ≤ fork)
    (hParentLe : 1024 ^ i * parentGasLimitForCheck parent.fork .london parent.header.gasLimit ≤
      1025 ^ i * parentGasLimitForCheck first.fork .london first.header.gasLimit)
    (hBound : 1025 ^ i * parentGasLimitForCheck first.fork fork first.header.gasLimit <
      2 ^ 63 * 1024 ^ i) :
    parentGasLimitForCheck parent.fork fork parent.header.gasLimit < 2 ^ 63 := by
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

/-- From position `i` on, each block of a run passes its transition on the chain that it runs on.

The chain before each later block is the chain after the block before it.

While `(1025 / 1024)^i` times the gas limit of `first`, as the block reads it, is below `2^63`:

- the block reads a gas limit of its parent, the last recent block, below `2^63`;
- before Glamsterdam it records its gas in 64 bits. -/
def GasLimitsFit (first : RecentBlock) :
    Nat → BlockChain → List ((fork : Fork) × Block fork Transaction) → Prop
  | _, _, [] => True
  | i, chain, ⟨fork, block⟩ :: rest => ∃ checkSeal post,
      stateTransition chain block checkSeal = .ok post ∧
      (1025 ^ i * parentGasLimitForCheck first.fork fork first.header.gasLimit <
          2 ^ 63 * 1024 ^ i →
        (∀ parent, chain.recent.getLast? = some parent →
          parentGasLimitForCheck parent.fork fork parent.header.gasLimit < 2 ^ 63) ∧
        (fork < .glamsterdam →
          -- Each of its transactions has a gas limit below `2^64`.
          (∀ tx ∈ block.transactions, tx.gas.toNat < 2 ^ 64) ∧
          ∃ hashes output, recentHashes chain.recent = .ok hashes ∧
            applyBody chain.config (blockEnvironment chain.config hashes block.header) block
              { preState := chain.state
                accountWrites := ∅
                storageWrites := ∅
                codeWrites := ∅
                storageClears := ∅ } = .ok output ∧
            -- Each receipt that its body gives has a cumulative gas below `2^64`.
            ∀ p ∈ output.receipts, p.2.cumulativeGasUsed < 2 ^ 64)) ∧
      GasLimitsFit first (i + 1) (chain.addBlock block post) rest

/-- A run whose chain ends at position `k`, within `(1025 / 1024)^k` of `first`, fits from `k` on.
-/
private theorem ChainRun.gasLimitsFit_from {chain : BlockChain}
    -- The blocks, each with its fork.
    {blocks : List ((fork : Fork) × Block fork Transaction)}
    -- Each block passes its transition on the chain after the blocks before it.
    (run : ChainRun chain blocks)
    -- A recent block to compare the gas limits with.
    {first : RecentBlock} :
    -- For a position `k`, the last recent block of the chain is `last`.
    ∀ {k : Nat} {last : RecentBlock}, chain.recent.getLast? = some last →
      -- The fork of `first` is at or before that of `last`.
      first.fork ≤ last.fork →
      -- `last` is within `(1025 / 1024)^k` of `first`, each gas limit read as at a London block.
      1024 ^ k * parentGasLimitForCheck last.fork .london last.header.gasLimit ≤
        1025 ^ k * parentGasLimitForCheck first.fork .london first.header.gasLimit →
      -- The blocks of the run fit their gas limits from position `k` on, against `first`.
      GasLimitsFit first k chain blocks := by
  induction run with
  | nil => intros; trivial
  | @cons chain f₀ b₀ post rest checkSeal transition tail ih =>
    intro k last hLast hFork hLe
    -- The parent of the first block is the last block of the chain.
    obtain ⟨parent, hParent, hFork₀, hLimit⟩ := stateTransition_checkGasLimitAcross transition
    rw [hLast, Option.some.injEq] at hParent
    subst hParent
    have hBelow (hBound : 1025 ^ k * parentGasLimitForCheck first.fork f₀ first.header.gasLimit <
        2 ^ 63 * 1024 ^ k) (other : RecentBlock) (hOther : chain.recent.getLast? = some other) :
        parentGasLimitForCheck other.fork f₀ other.header.gasLimit < 2 ^ 63 := by
      rw [hLast, Option.some.injEq] at hOther
      subst hOther
      exact parentGasLimitForCheck_lt_of_le hFork hFork₀ hLe hBound
    -- The next chain ends at the first block, within one more factor `1025 / 1024`.
    have hNext := Fees.GasLimit.pow_succ_mul_lt_of_mul_lt hLe
      (Fees.GasLimit.mul_lt_london_of_checkGasLimitAcross hFork₀ hLimit)
    exact ⟨checkSeal, post, transition, fun hBound => ⟨hBelow hBound,
      fun hlt => stateTransition_gas_lt_of_lt hlt transition (hBelow hBound)⟩,
      ih BlockChain.addBlock_getLast? (Nat.le_trans hFork hFork₀) (Nat.le_of_lt hNext)⟩

/-- On a run of blocks, every block within the bound reads its parent's gas limit below `2^63`.

The bound is on `(1025 / 1024)^i` times the gas limit before the run, as the block reads it.

Before Glamsterdam such a block records its gas in 64 bits.

Each block runs on the chain that the run reaches after the blocks before it. -/
theorem ChainRun.gasLimitsFit {chain : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} (run : ChainRun chain blocks)
    {first : RecentBlock} (hFirst : chain.recent.getLast? = some first) :
    GasLimitsFit first 0 chain blocks :=
  run.gasLimitsFit_from (first := first) (k := 0) (last := first) hFirst (Nat.le_refl _) (by simp)

/-! ## How far the bound reaches -/

-- From a London block with a gas limit of 30,000,000, the bound holds at position 27,099.
example : 1025 ^ 27099 * 30000000 < 2 ^ 63 * 1024 ^ 27099 := by decide +kernel

-- It fails at position 27,100, so it covers the first 27,100 blocks of a run and no more.
example : ¬ 1025 ^ 27100 * 30000000 < 2 ^ 63 * 1024 ^ 27100 := by decide +kernel

end EthLib.Execution.Blocks
