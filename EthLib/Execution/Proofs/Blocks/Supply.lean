module

public import EthLib.Execution.Proofs.Blocks.Burn

/-!
# Proofs: the supply bound of a block and the Glamsterdam equality

A block leaves at most the supply before it, plus its created wei, minus its burned fees.

From Glamsterdam, that bound is an equality.

The sources are these:

- [EIP-1559][e1559] and [EIP-4844][e4844], for the burned fees.
- [EIP-8246][e8246], for the Glamsterdam equality.

[e1559]: https://eips.ethereum.org/EIPS/eip-1559#specification
[e4844]: https://eips.ethereum.org/EIPS/eip-4844#gas-accounting
[e8246]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8246.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState State TransactionState)
open EthLib.Execution.Transactions

variable {fork : Fork}

/-! ## The fees that the header states -/

/-- The fees that a header states, in wei, at the base fees of the environment `env`.

It is the gas used at the base fee per gas, plus the blob gas used at the base fee per blob gas.

Before Dencun the header has no blob gas used, which counts as 0. -/
def headerBurnedWei (env : BlockEnvironment fork) (header : Header fork) : Nat :=
  -- Before London the base fee per gas is 0.
  header.gasUsed * baseFeeOf env +
    -- Before Dencun the base fee per blob gas is 0.
    (if h : .dencun ≤ fork then (header.blobGasUsed h).toNat else 0) * blobGasPriceOf env

/-! ## The body -/

/-- After the body of a block, the supply plus its burned fees is at most the supply before. -/
theorem applyBody_supply {config : ChainConfig} {env : BlockEnvironment fork}
    -- The block, the block state at the start of its body, and its output.
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    -- Before Paris, the block has at most two ommers, as the checks of the block enforce.
    (hOmmers : fork < .paris → block.ommers.length ≤ 2)
    -- The body of the block runs from the start state to the output.
    (h : applyBody config env block start = .ok output) :
    -- The supply after plus the burned fees is at most the supply before plus the created ether.
    (TransactionState.ofBlock output.block).supply + burnedWei env output.toBodyOutput ≤
        (TransactionState.ofBlock start).supply + createdWei block ∧
      -- From Glamsterdam, the two are equal.
      (.glamsterdam ≤ fork → (TransactionState.ofBlock output.block).supply +
        burnedWei env output.toBodyOutput = (TransactionState.ofBlock start).supply +
          createdWei block) := by
  -- The exact supply equation counts created wei, burned fees and other losses.
  --
  -- Those losses are the surviving burns of SELFDESTRUCT.
  --
  -- They also count the balances that transactions delete.
  obtain ⟨losses, certificate⟩ := applyBody_bodyBurns h
  have hSupply := certificate.supply_eq hOmmers
  -- Those losses are never negative, so dropping them gives a bound at every fork.
  refine ⟨by omega, fun hFork => ?_⟩
  -- From Glamsterdam, every surviving burn and every deleted balance is 0, by EIP-8246.
  have hZero := certificate.total_eq_zero_of_glamsterdam hFork
  omega

/-- After the body of a block, the supply plus its burned fees is at most the supply before.

To the supply before, it adds the ether that the block creates.

The bound holds at every fork that the transition runs.

Before Paris, the block must have at most two ommers, as the checks of the block enforce. -/
theorem applyBody_supply_le {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (hOmmers : fork < .paris → block.ommers.length ≤ 2)
    (h : applyBody config env block start = .ok output) :
    (TransactionState.ofBlock output.block).supply + burnedWei env output.toBodyOutput ≤
      (TransactionState.ofBlock start).supply + createdWei block :=
  (applyBody_supply hOmmers h).1

/-- From Glamsterdam, a block body adds the ether it creates and removes the fees it burns. -/
theorem applyBody_supply_of_glamsterdam {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (hFork : .glamsterdam ≤ fork) (h : applyBody config env block start = .ok output) :
    (TransactionState.ofBlock output.block).supply + burnedWei env output.toBodyOutput =
      (TransactionState.ofBlock start).supply + createdWei block :=
  (applyBody_supply (fun hlt => absurd (Nat.lt_of_lt_of_le hlt (by decide)) (Nat.not_lt.mpr hFork))
    h).2 hFork

/-! ## The state transition -/

/-- After a block that passes the transition, the supply plus its burned fees is at most before. -/
theorem stateTransition_supply_le {chain : BlockChain} {block : Block fork Transaction}
    -- The seal flag, and the state after the block.
    {checkSeal : Bool} {post : State}
    -- The block passes its transition to `post`.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- There are hashes of recent blocks and an output of the body.
    ∃ hashes output,
      -- The chain gives those hashes of its recent blocks.
      recentHashes chain.recent = .ok hashes ∧
      -- The body that the transition runs gives that output, from the state before the block.
      applyBody chain.config (blockEnvironment chain.config hashes block.header) block
        { preState := chain.state
          accountWrites := ∅
          storageWrites := ∅
          codeWrites := ∅
          storageClears := ∅ } = .ok output ∧
      -- The supply after plus those fees is at most the supply before plus the created ether.
      post.supply + burnedWei (blockEnvironment chain.config hashes block.header)
          output.toBodyOutput ≤ chain.state.supply + createdWei block := by
  obtain ⟨hashes, output, _, hHashes, hOutput, -, hSupply⟩ := stateTransition_supply_eq h
  exact ⟨hashes, output, hHashes, hOutput, by omega⟩

/-- From Glamsterdam, a block that passes the transition changes the supply by exactly its terms. -/
theorem stateTransition_supply_of_glamsterdam {chain : BlockChain}
    -- The block, the seal flag, and the state after the block.
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- The block passes its transition, with the state `post` after it.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- There are hashes of recent blocks and an output of the body.
    ∃ hashes output,
      -- The chain gives those hashes of its recent blocks.
      recentHashes chain.recent = .ok hashes ∧
      -- The body that the transition runs gives that output, from the state before the block.
      applyBody chain.config (blockEnvironment chain.config hashes block.header) block
        { preState := chain.state
          accountWrites := ∅
          storageWrites := ∅
          codeWrites := ∅
          storageClears := ∅ } = .ok output ∧
      -- The supply after plus the fees of that body equals the supply before plus created ether.
      post.supply + burnedWei (blockEnvironment chain.config hashes block.header)
          output.toBodyOutput = chain.state.supply + createdWei block := by
  obtain ⟨hashes, output, _, hHashes, hOutput, certificate, hSupply⟩ :=
    stateTransition_supply_eq h
  have hZero := certificate.total_eq_zero_of_glamsterdam hFork
  exact ⟨hashes, output, hHashes, hOutput, by omega⟩

/-- A block that passes the transition meets its output checks on the body of its supply bound. -/
private theorem stateTransition_supply_le_outputChecks {chain : BlockChain}
    -- The block, the seal flag, and the state after the block.
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The block passes its transition, with the state `post` after it.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- There are hashes of recent blocks, an output of the body and roots.
    ∃ hashes output roots,
      -- The body gives that output, from the state before the block.
      applyBody chain.config (blockEnvironment chain.config hashes block.header) block
        { preState := chain.state
          accountWrites := ∅
          storageWrites := ∅
          codeWrites := ∅
          storageClears := ∅ } = .ok output ∧
      -- The chain gives those hashes of its recent blocks.
      recentHashes chain.recent = .ok hashes ∧
      -- The output passes the checks against the header.
      firstFailure (outputChecks block.header output roots) = .ok () ∧
      -- The supply after plus the fees of that body is at most before plus the created ether.
      post.supply + burnedWei (blockEnvironment chain.config hashes block.header)
          output.toBodyOutput ≤ chain.state.supply + createdWei block := by
  obtain ⟨hashes, output, hHashes, hOutput, hle⟩ := stateTransition_supply_le h
  obtain ⟨transitionRun, -⟩ := stateTransition_steps h
  obtain ⟨hashes', hHashes', hOutput', -⟩ := runBody_eq_ok.mp transitionRun.bodyOk
  cases Except.ok.inj (hHashes'.symm.trans hHashes)
  -- The transition ran the same body, so its output checks hold of the same output.
  have hChecks := transitionRun.outputChecksOk
  rw [Except.ok.inj (hOutput'.symm.trans hOutput)] at hChecks
  exact ⟨hashes, output, _, hOutput, hHashes, hChecks, hle⟩

/-- Before Glamsterdam, a block lowers the supply by at least the fees that its header states.

Those are its gas used at the base fee per gas, and its blob gas used at the base fee per blob gas.

It also adds the ether that it creates.

The block must pass the transition. -/
theorem stateTransition_supply_le_of_lt_glamsterdam {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hFork : fork < .glamsterdam) (h : stateTransition chain block checkSeal = .ok post) :
    ∃ hashes, recentHashes chain.recent = .ok hashes ∧
      post.supply + headerBurnedWei (blockEnvironment chain.config hashes block.header)
          block.header ≤ chain.state.supply + createdWei block := by
  obtain ⟨hashes, output, roots, hOutput, hHashes, hChecks, hle⟩ :=
    stateTransition_supply_le_outputChecks h
  refine ⟨hashes, hHashes, ?_⟩
  suffices burned : burnedWei (blockEnvironment chain.config hashes block.header)
      output.toBodyOutput = headerBurnedWei (blockEnvironment chain.config hashes block.header)
        block.header by
    rwa [← burned]
  obtain ⟨bodyRun, rfl⟩ := applyBody_steps hOutput
  -- The header records the gas used that the receipts add up, with no state gas.
  have hUsed : bodyRun.result.cumulativeGasUsed = block.header.gasUsed :=
    (applyTransactions_gasUsed_of_lt hFork bodyRun.txsOk).symm.trans (of_outputChecks hChecks).1
  -- The burned fees are the base fee per gas times the gas used after the refunds.
  --
  -- They add the base fee per blob gas times the blob gas, by EIP-1559 and EIP-4844.
  unfold burnedWei headerBurnedWei
  rw [hUsed]
  split
  · rename_i hDencun
    rw [blobGasUsed_of_outputChecks hDencun hChecks]
  · rename_i hDencun
    simp only [blobGasPriceOf, hDencun, ↓reduceDIte, Nat.mul_zero]

/-- From Dencun, a block lowers the supply by at least its blob fee, and adds the ether it creates.

The blob fee is its blob gas used at its base fee per blob gas, by [EIP-4844][e4844].

Unlike the bound on the fees that the header states, this holds from Glamsterdam too.

The block must pass the transition. -/
theorem stateTransition_supply_add_blobFee_le {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The block is from Dencun.
    (hFork : .dencun ≤ fork)
    -- The block passes its transition, with the state `post` after it.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The supply after plus the blob fee is at most the supply before plus the created ether.
    post.supply + (block.header.blobGasUsed hFork).toNat *
        Fees.BlobBaseFee.getBaseFeePerBlobGas
          (Fees.BlobBaseFee.chainBlobSchedule chain.config fork block.header.number
            block.header.timestamp.toNat hFork) (block.header.excessBlobGas hFork).toNat ≤
      chain.state.supply + createdWei block := by
  obtain ⟨hashes, output, roots, -, -, hChecks, hle⟩ := stateTransition_supply_le_outputChecks h
  refine Nat.le_trans (Nat.add_le_add_left ?_ _) hle
  unfold burnedWei
  rw [blobGasUsed_of_outputChecks hFork hChecks, blobGasPriceOf, dite_eq_left hFork]
  exact Nat.le_add_left _ _

end EthLib.Execution.Blocks
