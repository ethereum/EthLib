module

public import EthLib.Execution.Proofs.Blocks.BodyGas
public import EthLib.Execution.Proofs.Blocks.Supply
public import EthLib.Execution.Proofs.Blocks.Validate
public import EthLib.Execution.Proofs.Fees.BaseFee

/-!
# Proofs: the supply of ether bounds the base fee that a block passes on

A block burns its base fee for each unit of gas it uses, out of the supply before it.

The base fee rises only after a block above its target, so it is at most what that supply pays.

So the base fee that a block passes on stays below `2^64` when its own does.

That needs the supply over the target below `2^63`.

It also stays below `2^256` when its own does, since a sender pays it from a balance in a word.

Source: [EIP-1559][eip1559], the base fee and its burn.

[eip1559]: https://eips.ethereum.org/EIPS/eip-1559#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Fees.BaseFee
open EthLib.Execution.State (State)
open EthLib.Execution.Transactions (Transaction)

/-- A block burns its gas used at its base fee out of the supply before it and what it creates.

It also uses at most its gas limit.

The block passes the transition, from London to before Glamsterdam. -/
private theorem paid_of_stateTransition {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hLondon : .london ≤ fork) (hFork : fork < .glamsterdam)
    (h : stateTransition chain block checkSeal = .ok post) :
    block.header.gasUsed ≤ block.header.gasLimit ∧
      block.header.baseFeePerGas hLondon * block.header.gasUsed ≤
        chain.state.supply + createdWei block := by
  obtain ⟨hashes, -, hle⟩ := stateTransition_supply_le_of_lt_glamsterdam hFork h
  -- The burn of the header counts the gas used at the base fee of the block.
  have burn : block.header.gasUsed * block.header.baseFeePerGas hLondon ≤
      headerBurnedWei (blockEnvironment chain.config hashes block.header) block.header := by
    simp only [headerBurnedWei, Transactions.baseFeeOf, hLondon, ↓reduceDIte, blockEnvironment]
    exact Nat.le_add_right _ _
  -- A block that passes its checks uses at most its gas limit.
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨parent, -, hParent, hhead⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
  obtain ⟨-, -, -, used, -⟩ := checkHeaderWithoutSeal_eq_ok_iff.mp hhead
  refine ⟨used, ?_⟩
  rw [Nat.mul_comm]
  omega

/-- From London, a transaction of a block that passes its transition pays the base fee in a word.

Its sender holds its gas limit at the base fee in a balance below `2^256`.

The gas limit is at least 12000, the least that a transaction may give. -/
theorem stateTransition_baseFee_mul_txGas_lt {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hLondon : .london ≤ fork) (h : stateTransition chain block checkSeal = .ok post) :
    ∀ tx ∈ block.transactions, Evm.GasCosts.TX_BASE_COST ≤ tx.gas.toNat ∧
      block.header.baseFeePerGas hLondon * tx.gas.toNat < 2 ^ 256 := by
  intro tx htx
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨_, -, hApply, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨_, _, _, -, -, hTxs, -⟩ := applyBody_receipts hApply
  obtain ⟨_, state, included, hIncluded⟩ := applyTransactions_checkInclusion hTxs tx htx
  -- The base fee of the block is the base fee that the check reads.
  have hBase := Transactions.checkInclusion_baseFee_le hIncluded
  simp only [Transactions.baseFeeOf, hLondon, ↓reduceDIte, blockEnvironment] at hBase
  -- The sender holds the gas limit at the price, which is at least the base fee.
  have hPaid := Transactions.checkInclusion_no_overdraw hIncluded
  -- The balance is a word.
  have hBalance := BitVec.isLt (state.getAccount included.sender).balance
  have hGas := Transactions.validateTransaction_gas_ge
    (Transactions.checkInclusion_validateTransaction hIncluded)
  refine ⟨hGas, ?_⟩
  have hMul := Nat.mul_le_mul_right tx.gas.toNat hBase
  rw [Nat.mul_comm included.gasPrice] at hMul
  omega

/-- The base fee that a block passes on is at most its own, or what the supply before it pays.

What the supply pays is the fee after a full block at `S / (t + 1)`.

Here `S` is the supply before the block plus the ether it creates, and `t` is its target.

The block passes the transition, from London to before Glamsterdam. -/
theorem stateTransition_expectedBaseFee_le {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hLondon : .london ≤ fork) (hFork : fork < .glamsterdam)
    (h : stateTransition chain block checkSeal = .ok post) :
    expectedBaseFee hLondon block.header ≤
      max (block.header.baseFeePerGas hLondon)
        (calculateBaseFeePerGas block.header.gasLimit block.header.gasLimit
          ((chain.state.supply + createdWei block) /
            (block.header.gasLimit / ELASTICITY_MULTIPLIER + 1))) :=
  let ⟨used, paid⟩ := paid_of_stateTransition hLondon hFork h
  calculateBaseFeePerGas_le_of_mul_le used paid

/-- The base fee that a block passes on is below `2^64` while the supply over the target is small.

The block's own base fee is below `2^64`.

The supply before it plus the ether it creates, over its target plus one, is below `2^63`.

The block passes the transition, from London to before Glamsterdam. -/
theorem stateTransition_expectedBaseFee_lt_two_pow_64 {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hLondon : .london ≤ fork) (hFork : fork < .glamsterdam)
    (h : stateTransition chain block checkSeal = .ok post)
    (fee : block.header.baseFeePerGas hLondon < 2 ^ 64)
    (small : (chain.state.supply + createdWei block) /
      (block.header.gasLimit / ELASTICITY_MULTIPLIER + 1) < 2 ^ 63) :
    expectedBaseFee hLondon block.header < 2 ^ 64 :=
  let ⟨used, paid⟩ := paid_of_stateTransition hLondon hFork h
  calculateBaseFeePerGas_lt_two_pow_64 used paid fee small

/-- From London, the base fee that a block passes on is below `2^256` when its own is.

The block passes the transition. -/
theorem stateTransition_expectedBaseFee_lt_two_pow_256 {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hLondon : .london ≤ fork) (h : stateTransition chain block checkSeal = .ok post)
    (fee : block.header.baseFeePerGas hLondon < 2 ^ 256) :
    expectedBaseFee hLondon block.header < 2 ^ 256 := by
  unfold expectedBaseFee
  rcases Nat.lt_or_ge (block.header.gasLimit / ELASTICITY_MULTIPLIER) block.header.gasUsed with
    above | atMost
  · -- A block above its target uses gas, so it holds a transaction.
    --
    -- Its base fee is then below `2^256 / 12000`, and the rise is at most the base fee plus 1.
    obtain ⟨tx, htx⟩ : ∃ tx, tx ∈ block.transactions := by
      cases hTxs : block.transactions with
      | nil =>
        rw [stateTransition_gasUsed_of_nil h hTxs] at above
        exact absurd above (Nat.not_lt_zero _)
      | cons tx _ => exact ⟨tx, List.mem_cons_self⟩
    obtain ⟨hGas, hPaid⟩ := stateTransition_baseFee_mul_txGas_lt hLondon h tx htx
    -- The block uses at most its gas limit, so the rise is at most the base fee plus 1.
    obtain ⟨run, -⟩ := stateTransition_steps h
    obtain ⟨_, _, _, hHead⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
    obtain ⟨-, -, -, used, -⟩ := checkHeaderWithoutSeal_eq_ok_iff.mp hHead
    have rise := calculateBaseFeePerGas_le_of_le_gasLimit
      (block.header.baseFeePerGas hLondon) used
    have small := Nat.div_le_self (block.header.baseFeePerGas hLondon)
      (block.header.gasLimit / ELASTICITY_MULTIPLIER)
    have half := Nat.div_le_self (block.header.baseFeePerGas hLondon +
      block.header.baseFeePerGas hLondon / (block.header.gasLimit / ELASTICITY_MULTIPLIER))
      BASE_FEE_MAX_CHANGE_DENOMINATOR
    have hMul := Nat.mul_le_mul_left (block.header.baseFeePerGas hLondon) hGas
    simp only [Evm.GasCosts.TX_BASE_COST] at hMul
    have hMax := Nat.max_le.mpr ⟨Nat.le_add_right ((block.header.baseFeePerGas hLondon +
      block.header.baseFeePerGas hLondon / (block.header.gasLimit / ELASTICITY_MULTIPLIER)) /
        BASE_FEE_MAX_CHANGE_DENOMINATOR) 1, Nat.le_add_left 1 ((block.header.baseFeePerGas hLondon +
      block.header.baseFeePerGas hLondon / (block.header.gasLimit / ELASTICITY_MULTIPLIER)) /
        BASE_FEE_MAX_CHANGE_DENOMINATOR)⟩
    omega
  · -- At or below its target the base fee does not rise.
    exact Nat.lt_of_le_of_lt (calculateBaseFeePerGas_le_self _ atMost) fee

end EthLib.Execution.Blocks
