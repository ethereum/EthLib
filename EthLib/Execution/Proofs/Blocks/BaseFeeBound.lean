module

public import EthLib.Execution.Proofs.Blocks.BodyGas
public import EthLib.Execution.Proofs.Blocks.Supply
public import EthLib.Execution.Proofs.Blocks.Validity
public import EthLib.Execution.Proofs.Transactions.FrameFees
public import EthLib.Execution.Proofs.Transactions.FrameGas
public import EthLib.Execution.Proofs.Transactions.FrameValidity
public import EthLib.Execution.Proofs.Fees.BaseFee

/-!
# Proofs: bounds on the base fee that a block passes on

A block burns its base fee for each unit of gas it uses, out of the supply before it.

The base fee rises only after a block above its target, so it is at most what that supply pays.

It stays below `2^64` when its own does and that supply is small for the target.

From Glamsterdam the burn covers at least 4/5 of the header's gas, so a form uses 5/4 of the supply.

From London, a block that passes its transition preserves the bound `base fee < 2^256`.

Sources: [EIP-1559][eip1559], [EIP-3529][eip3529], and [EIP-7778][eip7778] with [EIP-8037][eip8037].

[eip1559]: https://eips.ethereum.org/EIPS/eip-1559#specification
[eip3529]: https://eips.ethereum.org/EIPS/eip-3529#specification
[eip7778]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7778.md#specification
[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#block-level-gas-accounting
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Fees.BaseFee
open EthLib.Execution.State (State)
open EthLib.Execution.Transactions (Transaction)

/-- A block that passes the transition uses at most its gas limit. -/
private theorem gasUsed_le_gasLimit_of_stateTransition {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (h : stateTransition chain block checkSeal = .ok post) :
    block.header.gasUsed ≤ block.header.gasLimit := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨_, _, _, hHead⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
  obtain ⟨-, -, -, used, -⟩ := checkHeaderWithoutSeal_eq_ok_iff.mp hHead
  exact used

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
      headerBurnedWei (blockEnvironment chain.config hashes block.header
          none chain.verifiers) block.header := by
    simp only [headerBurnedWei, Transactions.baseFeeOf, hLondon, ↓reduceDIte, blockEnvironment]
    exact Nat.le_add_right _ _
  -- A block that passes its checks uses at most its gas limit.
  refine ⟨gasUsed_le_gasLimit_of_stateTransition h, ?_⟩
  rw [Nat.mul_comm]
  omega

/-- From London, a block burns its base fee for at least four fifths of its gas used.

That burn comes out of the supply before it and what it creates.

It also uses at most its gas limit.

The block passes the transition. -/
private theorem paid_five_fourths_of_stateTransition {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hLondon : .london ≤ fork)
    (h : stateTransition chain block checkSeal = .ok post) :
    block.header.gasUsed ≤ block.header.gasLimit ∧
      4 * (block.header.baseFeePerGas hLondon * block.header.gasUsed) ≤
        5 * (chain.state.supply + createdWei block) := by
  obtain ⟨hashes, output, hHashes, hOutput, hle⟩ := stateTransition_supply_le h
  -- The block uses at most its gas limit.
  refine ⟨gasUsed_le_gasLimit_of_stateTransition h, ?_⟩
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨hashes', hHashes', hOutput', -⟩ := runBody_eq_ok.mp run.bodyOk
  cases Except.ok.inj (hHashes'.symm.trans hHashes)
  -- The transition ran the same body, so its output checks hold of the same output.
  have hChecks := run.outputChecksOk
  rw [Except.ok.inj (hOutput'.symm.trans hOutput)] at hChecks
  -- The gas used of the header is the larger count of the body.
  obtain ⟨bodyRun, rfl⟩ := applyBody_steps hOutput
  have hBound := applyTransactions_gas_le_cumulativeGasUsed bodyRun.txsOk
  have hUsed : block.header.gasUsed = bodyRun.result.gas.gasUsed :=
    (of_outputChecks hChecks).1.symm
  -- The burn counts the gas used after the refunds at the base fee.
  simp only [burnedWei, Transactions.baseFeeOf, hLondon, ↓reduceDIte, blockEnvironment] at hle
  have hBurn : bodyRun.txs.cumulativeGasUsed * block.header.baseFeePerGas hLondon ≤
      chain.state.supply + createdWei block :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_left _ post.supply) hle)
  have hGas : 4 * block.header.gasUsed ≤ 5 * bodyRun.txs.cumulativeGasUsed := by
    rw [hUsed]
    show 4 * max bodyRun.txs.gas.execution bodyRun.txs.gas.state ≤ _
    omega
  have hMul := Nat.mul_le_mul_left (block.header.baseFeePerGas hLondon) hGas
  -- Four fifths of the gas used at the base fee is within the burn, which the supply pays.
  rw [Nat.mul_left_comm]
  calc _ ≤ _ := hMul
    _ = 5 * (bodyRun.txs.cumulativeGasUsed * block.header.baseFeePerGas hLondon) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left 5 hBurn

/-- From London, a block that passes its transition has the base fee that its parent gives.

The parent is the last recent block of the chain. -/
theorem stateTransition_baseFee_eq {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State} {parent : RecentBlock}
    (hLondon : .london ≤ fork) (h : stateTransition chain block checkSeal = .ok post)
    (hLast : chain.recent.getLast? = some parent) :
    block.header.baseFeePerGas hLondon = expectedBaseFeeAcross parent.header := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨parent', hLast', _, hHead⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
  obtain ⟨-, -, -, -, -, fee, -⟩ := checkHeaderWithoutSeal_eq_ok_iff.mp hHead
  -- The check reads the same last recent block.
  cases hLast.symm.trans hLast'
  exact fee hLondon

/-- From London, the base fee times the gas limit of a transaction is below `2^256`.

The transaction is in a block that passes its transition.

For an ordinary transaction, the sender's balance covers the gas limit at the base fee.

For a frame transaction, the gas limit in this product is zero. -/
theorem stateTransition_baseFee_mul_txGas_lt {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hLondon : .london ≤ fork) (h : stateTransition chain block checkSeal = .ok post) :
    ∀ tx ∈ block.transactions, block.header.baseFeePerGas hLondon * tx.gas.toNat < 2 ^ 256 := by
  intro tx htx
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨_, -, hApply, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨_, _, _, -, -, hTxs, -⟩ := applyBody_receipts hApply
  rcases applyTransactions_checkInclusion hTxs tx htx with
    ⟨frame, rfl, -⟩ | ⟨_, state, included, hIncluded⟩
  · -- A frame transaction sets limits per frame, so the transaction gas field reads as zero.
    simp [Transaction.gas]
  -- The base fee of the block is the base fee that the check reads.
  have hBase := Transactions.checkInclusion_baseFee_le hIncluded
  simp only [Transactions.baseFeeOf, hLondon, ↓reduceDIte, blockEnvironment] at hBase
  -- The sender holds the gas limit at the price, which is at least the base fee.
  have hPaid := Transactions.checkInclusion_no_overdraw hIncluded
  -- The balance is a word.
  have hBalance := BitVec.isLt (state.getAccount included.sender).balance
  have hMul := Nat.mul_le_mul_right tx.gas.toNat hBase
  rw [Nat.mul_comm included.gasPrice] at hMul
  omega

/-- The base fee that a block passes on is at most its own, or what the supply before it pays. -/
theorem stateTransition_expectedBaseFee_le
    -- The chain, the fork, the block, the seal flag and the post state.
    {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is London or later.
    (hLondon : .london ≤ fork)
    -- The fork is before Glamsterdam.
    (hFork : fork < .glamsterdam)
    -- The block passes the transition.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The base fee that the block passes on is at most the larger of two fees.
    expectedBaseFee hLondon block.header ≤
      -- The first is the base fee of the block.
      max (block.header.baseFeePerGas hLondon)
        -- The second is the fee after a full block at `S / (t + 1)`.
        (calculateBaseFeePerGas block.header.gasLimit block.header.gasLimit
          -- Here `S` is the supply before the block plus the ether that the block creates.
          ((chain.state.supply + createdWei block) /
            -- The target `t` is the gas limit over the elasticity multiplier.
            (block.header.gasLimit / ELASTICITY_MULTIPLIER + 1))) :=
  let ⟨used, paid⟩ := paid_of_stateTransition hLondon hFork h
  calculateBaseFeePerGas_le_of_mul_le used paid

/-- The base fee a block passes on is below `2^64` while the supply over the target is small. -/
theorem stateTransition_expectedBaseFee_lt_two_pow_64
    -- The chain, the fork, the block, the seal flag and the post state.
    {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is London or later.
    (hLondon : .london ≤ fork)
    -- The fork is before Glamsterdam.
    (hFork : fork < .glamsterdam)
    -- The block passes the transition.
    (h : stateTransition chain block checkSeal = .ok post)
    -- The block's own base fee is below `2^64`.
    (fee : block.header.baseFeePerGas hLondon < 2 ^ 64)
    -- The supply before it plus the ether it creates, over its target plus one, is below `2^63`.
    (small : (chain.state.supply + createdWei block) /
      (block.header.gasLimit / ELASTICITY_MULTIPLIER + 1) < 2 ^ 63) :
    -- The base fee that the block passes on is below `2^64`.
    expectedBaseFee hLondon block.header < 2 ^ 64 :=
  let ⟨used, paid⟩ := paid_of_stateTransition hLondon hFork h
  calculateBaseFeePerGas_lt_two_pow_64 used paid fee small

/-- From London, a block passes on at most its own base fee, or what the supply pays. -/
theorem stateTransition_expectedBaseFee_le_five_fourths
    -- The chain, the fork, the block, the seal flag and the post state.
    {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is London or later.
    (hLondon : .london ≤ fork)
    -- The block passes the transition.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The base fee that the block passes on is at most the larger of two fees.
    expectedBaseFee hLondon block.header ≤
      -- The first is the base fee of the block.
      max (block.header.baseFeePerGas hLondon)
        -- The second is the fee after a full block at `(5 S / 4) / (t + 1)`.
        (calculateBaseFeePerGas block.header.gasLimit block.header.gasLimit
          -- Here `S` is the supply before the block plus the ether that the block creates.
          (5 * (chain.state.supply + createdWei block) / 4 /
            -- The target `t` is the gas limit over the elasticity multiplier.
            (block.header.gasLimit / ELASTICITY_MULTIPLIER + 1))) :=
  let ⟨used, paid⟩ := paid_five_fourths_of_stateTransition hLondon h
  calculateBaseFeePerGas_le_of_mul_le used (by omega)

/-- From London, the base fee that a block passes on is below `2^64` while the supply is small. -/
theorem stateTransition_expectedBaseFee_lt_two_pow_64_five_fourths
    -- The chain, the fork, the block, the seal flag and the post state.
    {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is London or later.
    (hLondon : .london ≤ fork)
    -- The block passes the transition.
    (h : stateTransition chain block checkSeal = .ok post)
    -- The block's own base fee is below `2^64`.
    (fee : block.header.baseFeePerGas hLondon < 2 ^ 64)
    -- Five fourths of the supply plus the created ether, over the target plus one, is below `2^63`.
    (small : 5 * (chain.state.supply + createdWei block) / 4 /
      (block.header.gasLimit / ELASTICITY_MULTIPLIER + 1) < 2 ^ 63) :
    -- The base fee that the block passes on is below `2^64`.
    expectedBaseFee hLondon block.header < 2 ^ 64 :=
  let ⟨used, paid⟩ := paid_five_fourths_of_stateTransition hLondon h
  calculateBaseFeePerGas_lt_two_pow_64 used (by omega) fee small

/-- From London, a frame transaction in a passing block keeps twice the base fee below `2^256`.

Its [fee budget][budget], below `2^256`, covers its maximum gas of at least 2 at the base fee.

[budget]: https://github.com/ethereum/EIPs/blob/cd68a8f704038dd75361225044e852582f1d4ed1/EIPS/eip-8141.md#fee-budget
-/
private theorem two_mul_baseFee_lt_of_frame {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    {frame : FrameTransactions.FrameTransaction}
    (hLondon : .london ≤ fork) (h : stateTransition chain block checkSeal = .ok post)
    (htx : .frame frame ∈ block.transactions) :
    2 * block.header.baseFeePerGas hLondon < 2 ^ 256 := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨_, -, hApply, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨_, _, _, -, -, hTxs, -⟩ := applyBody_receipts hApply
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem htx
  obtain ⟨-, hSteps⟩ := applyTransactions_steps (fun _ _ => True) (fun _ => trivial)
    (fun _ _ => trivial) (fun _ => trivial) hTxs
  obtain ⟨before, next, -, hNext, -⟩ := hSteps i hi
  rw [hget] at hNext
  rcases applyBodyTransaction_cases hNext with ⟨hreg, -⟩ | ⟨frame', hf, -, hFrame⟩
  · simp [Transaction.isFrame] at hreg
  cases hf
  -- The inclusion checks the static rules and the fee budget at the base fee of the block.
  obtain ⟨included, -, hIncluded, -⟩ := applyFrameTransaction_eq_ok hFrame
  obtain ⟨hv, -, -, -, hfees, -⟩ := Transactions.checkFrameInclusion_eq_ok_iff.mp hIncluded
  obtain ⟨-, -, -, -, hMaxFee, -, -, -, -, hIntr, -, hStd, hMaxGas⟩ :=
    Transactions.validateFrameTransaction_ok (Transactions.validateFrameTransaction_of_check hv)
  obtain ⟨_, -, hExec, -⟩ := Transactions.frameIntrinsicGas_ok hIntr
  have hReq := (Transactions.frameFees_isOk_iff _ _ _ _).mp (by rw [hfees]; rfl)
  simp only [Transactions.requiredMaxFee, Transactions.baseFeeOf, hLondon, ↓reduceDIte,
    blockEnvironment] at hReq
  -- The maximum gas is at least 2 because it includes the base cost of 9000 gas.
  have hGas : 2 ≤ included.validation.maxGas := by
    simp only [Transactions.frameBaseGas, Transactions.FRAME_TX_INTRINSIC_COST] at hExec
    omega
  have hMul := Nat.mul_le_mul_right (block.header.baseFeePerGas hLondon) hGas
  omega

/-- From London, the base fee that a block passes on is below `2^256` when its own is.

The block passes the transition. -/
theorem stateTransition_expectedBaseFee_lt_two_pow_256 {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hLondon : .london ≤ fork) (h : stateTransition chain block checkSeal = .ok post)
    (fee : block.header.baseFeePerGas hLondon < 2 ^ 256) :
    expectedBaseFee hLondon block.header < 2 ^ 256 := by
  unfold expectedBaseFee
  -- The block uses at most its gas limit.
  have used := gasUsed_le_gasLimit_of_stateTransition h
  rcases Nat.lt_or_ge (block.header.gasLimit / ELASTICITY_MULTIPLIER) block.header.gasUsed with
    above | atMost
  · -- A block above its target uses gas, so it holds a transaction.
    obtain ⟨tx, htx⟩ : ∃ tx, tx ∈ block.transactions := by
      cases hTxs : block.transactions with
      | nil =>
        rw [stateTransition_gasUsed_of_nil h hTxs] at above
        exact absurd above (Nat.not_lt_zero _)
      | cons tx _ => exact ⟨tx, List.mem_cons_self⟩
    -- In either case, twice the base fee is below `2^256`.
    cases hFrame : tx.isFrame
    · -- An ordinary transaction has a gas limit of at least 12000.
      have hPaid := stateTransition_baseFee_mul_txGas_lt hLondon h tx htx
      have hGas := Nat.mul_le_mul_left (block.header.baseFeePerGas hLondon)
        (stateTransition_txGas_ge h tx htx hFrame)
      simp only [Evm.GasCosts.TX_BASE_COST] at hGas
      exact calculateBaseFeePerGas_lt_two_pow_256 used (by omega)
    · -- A frame transaction bounds the base fee through its fee budget.
      cases tx <;> simp only [Transaction.isFrame, reduceCtorEq] at hFrame
      exact calculateBaseFeePerGas_lt_two_pow_256 used (two_mul_baseFee_lt_of_frame hLondon h htx)
  · -- At or below its target the base fee does not rise.
    exact Nat.lt_of_le_of_lt (calculateBaseFeePerGas_le_self _ atMost) fee

end EthLib.Execution.Blocks
