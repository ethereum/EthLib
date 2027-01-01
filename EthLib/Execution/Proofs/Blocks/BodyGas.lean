module

public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Transactions.Inclusion
public import EthLib.Execution.Proofs.Transactions.StateGas
import Mathlib.Data.List.Induction
import EthLib.Execution.Proofs.Fees.GasLimit

/-!
# Proofs: the gas counts of a block body

Before it runs a transaction, a block checks that the transaction fits in what the block has left.

So at every fork, each gas count of the body is within its bound.

A block that passes its transition records its gas in 64 bits.

Before Fusaka the proof assumes a bound on the gas limit of the block or parent, from Fusaka none.

[EIP-4844][e4844] asks for the bound on the blob gas.

[EIP-8037][e8037] counts the execution gas and the state gas apart.

[e4844]: https://eips.ethereum.org/EIPS/eip-4844#execution-layer-validation
[e8037]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8037.md#block-level-gas-accounting
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.Transactions

variable {fork : Fork}

/-- A successful fold adds the blob gas of each transaction to the initial count. -/
private theorem foldlM_blob {env : BlockEnvironment fork} :
    ∀ (txs : List Transaction) (n : Nat) (init out : BodyOutput fork),
    (txs.zipIdx n).foldlM (fun before (tx, index) => applyTransaction env index before tx) init =
      .ok out →
    out.gas.blob = init.gas.blob + (txs.map calculateTotalBlobGas).sum
  | [], _, _, _, h => by
    cases h
    simp
  | tx :: txs, n, init, out, h => by
    simp only [List.zipIdx_cons, List.foldlM_cons] at h
    obtain ⟨mid, hMid, h⟩ := bind_ok_iff.mp h
    obtain ⟨txRun, rfl⟩ := applyTransaction_steps hMid
    rw [foldlM_blob txs (n + 1) _ out h]
    -- The gas counts after the run are those before it, with those of the run added.
    dsimp only [ApplyTransactionRun.result]
    rw [BlockGas.add, processTransaction_blockGas_blob txRun.outOk]
    simp only [List.map_cons, List.sum_cons, Nat.add_assoc]

/-- When the transactions run, the blob gas of the body is the sum of their blob gas. -/
theorem applyTransactions_blob_eq_sum {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) :
    output.gas.blob = (transactions.map calculateTotalBlobGas).sum := by
  rw [applyTransactions_unfold] at h
  simpa only [BlockGas.zero, Nat.zero_add] using foldlM_blob transactions 0 _ output h

/-- The blob gas of a body that runs is at most the blob gas limit of its block, at every fork. -/
theorem applyTransactions_blob_le {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) :
    -- Before Dencun the blob gas limit of the block is 0, so a body that runs uses no blob gas.
    output.gas.blob ≤ maxBlobGasPerBlock env := by
  refine foldlM_ok_invariant (fun before : BodyOutput fork => before.gas.blob ≤
    maxBlobGasPerBlock env) ?_ (Nat.zero_le _) h
  rintro before ⟨tx, index⟩ after hBefore hStep
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps hStep
  obtain ⟨run, -⟩ := checkInclusion_steps txRun.includedOk
  have hFits := run.blobGasOk
  -- The gas counts after the run are those before it, with those of the run added.
  dsimp only [ApplyTransactionRun.result]
  rw [BlockGas.add, processTransaction_blockGas_blob txRun.outOk]
  dsimp only
  omega

/-- Up to BPO5, the gas of a body that runs is at most the gas limit of its block. -/
theorem applyTransactions_execution_le_of_lt {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork} (hlt : fork < .glamsterdam)
    (h : applyTransactions env body transactions = .ok output) :
    output.gas.execution ≤ env.gasLimit := by
  refine foldlM_ok_invariant (fun before : BodyOutput fork =>
    before.gas.execution ≤ env.gasLimit) ?_ (Nat.zero_le _) h
  rintro before ⟨tx, index⟩ after hExecution hStep
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps hStep
  obtain ⟨run, -⟩ := checkInclusion_steps txRun.includedOk
  have hFits := run.gasOk
  rw [executionCapacity_of_lt hlt] at hFits
  have hTx := processTransaction_blockGas_execution_le_of_lt hlt
    (validateTransaction_ok (checkInclusion_validateTransaction txRun.includedOk)).2.1 txRun.outOk
  -- The gas counts after the run are those before it, with those of the run added.
  dsimp only [ApplyTransactionRun.result]
  rw [BlockGas.add]
  dsimp only
  omega

/-- Up to BPO5, a body that runs counts no state gas. -/
theorem applyTransactions_state_of_lt {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork} (hlt : fork < .glamsterdam)
    (h : applyTransactions env body transactions = .ok output) :
    output.gas.state = 0 := by
  refine foldlM_ok_invariant (fun before : BodyOutput fork => before.gas.state = 0) ?_ rfl h
  rintro before ⟨tx, index⟩ after hState hStep
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps hStep
  have hTx := processTransaction_blockGas_state_of_lt hlt txRun.outOk
  -- The gas counts after the run are those before it, with those of the run added.
  dsimp only [ApplyTransactionRun.result]
  rw [BlockGas.add]
  dsimp only
  omega

/-- Up to BPO5, the gas of a body that runs is the gas used that its receipts add up.

That gas used is counted after the refunds. -/
theorem applyTransactions_execution_of_lt {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork} (hlt : fork < .glamsterdam)
    (h : applyTransactions env body transactions = .ok output) :
    output.gas.execution = output.cumulativeGasUsed := by
  refine foldlM_ok_invariant (fun before : BodyOutput fork =>
    before.gas.execution = before.cumulativeGasUsed) ?_ rfl h
  rintro before ⟨tx, index⟩ after hExecution hStep
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps hStep
  have hTx := processTransaction_blockGas_execution_of_lt hlt txRun.outOk
  -- The gas counts and the gas used after the run grow by those of the run.
  dsimp only [ApplyTransactionRun.result]
  rw [BlockGas.add]
  dsimp only
  omega

/-- Before Glamsterdam, the gas a body that runs counts for its header is the cumulative gas.

With the output checks, it gives the header equation of the [Yellow Paper][yp], Shanghai version.

Sections 12.2 and 12.3 there state that equation.

The Specification of [EIP-1559][e1559] checks the same equation at the end of a block.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[e1559]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-1559.md#specification -/
theorem applyTransactions_gasUsed_of_lt {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork} (hlt : fork < .glamsterdam)
    (h : applyTransactions env body transactions = .ok output) :
    output.gas.gasUsed = output.cumulativeGasUsed :=
  (BlockGas.gasUsed_of_state_eq_zero (applyTransactions_state_of_lt hlt h)).trans
    (applyTransactions_execution_of_lt hlt h)

/-- From Glamsterdam, the execution gas of a body that runs is at most its block gas limit. -/
theorem applyTransactions_execution_le_of_glamsterdam {env : BlockEnvironment fork}
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    (hGlam : .glamsterdam ≤ fork) (h : applyTransactions env body transactions = .ok output) :
    output.gas.execution ≤ env.gasLimit := by
  refine foldlM_ok_invariant (fun before : BodyOutput fork =>
    before.gas.execution ≤ env.gasLimit) ?_ (Nat.zero_le _) h
  rintro before ⟨tx, index⟩ after hExecution hStep
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps hStep
  obtain ⟨run, -⟩ := checkInclusion_steps txRun.includedOk
  have hFits := run.gasOk
  have hTx := processTransaction_blockGas_execution_le_of_glamsterdam hGlam
    (checkInclusion_validateTransaction txRun.includedOk) txRun.outOk
  -- The gas counts after the run are those before it, with those of the run added.
  dsimp only [ApplyTransactionRun.result]
  rw [BlockGas.add]
  dsimp only
  omega

/-- From Glamsterdam, the state gas of a body that runs is at most its block gas limit. -/
theorem applyTransactions_state_le_of_glamsterdam {env : BlockEnvironment fork}
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    (hGlam : .glamsterdam ≤ fork) (h : applyTransactions env body transactions = .ok output) :
    output.gas.state ≤ env.gasLimit := by
  refine foldlM_ok_invariant (fun before : BodyOutput fork =>
    before.gas.state ≤ env.gasLimit) ?_ (Nat.zero_le _) h
  rintro before ⟨tx, index⟩ after hState hStep
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps hStep
  obtain ⟨run, -⟩ := checkInclusion_steps txRun.includedOk
  have hTx := processTransaction_blockGas_state_le_of_glamsterdam hGlam txRun.outOk
  have hFits := run.stateGasOk hGlam
  -- The gas counts after the run are those before it, with those of the run added.
  dsimp only [ApplyTransactionRun.result]
  rw [BlockGas.add]
  dsimp only
  omega

/-- Each count of a body that runs is within its bound, at every fork.

The execution gas and the state gas are at most the gas limit of the block.

The blob gas is at most the blob gas limit of the block. -/
theorem applyTransactions_gas_le {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) :
    output.gas.execution ≤ env.gasLimit ∧ output.gas.state ≤ env.gasLimit ∧
      output.gas.blob ≤ maxBlobGasPerBlock env := by
  refine ⟨?_, ?_, applyTransactions_blob_le h⟩
  · by_cases hGlam : .glamsterdam ≤ fork
    · exact applyTransactions_execution_le_of_glamsterdam hGlam h
    · exact applyTransactions_execution_le_of_lt (Nat.lt_of_not_le hGlam) h
  · by_cases hGlam : .glamsterdam ≤ fork
    · exact applyTransactions_state_le_of_glamsterdam hGlam h
    · rw [applyTransactions_state_of_lt (Nat.lt_of_not_le hGlam) h]
      exact Nat.zero_le _

/-- The execution gas and the state gas of a body that runs are each at most 5/4 of its gas.

That gas is the gas used of the receipts, counted after the refunds. -/
theorem applyTransactions_gas_le_cumulativeGasUsed {env : BlockEnvironment fork}
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) :
    4 * output.gas.execution ≤ 5 * output.cumulativeGasUsed ∧
      4 * output.gas.state ≤ 5 * output.cumulativeGasUsed := by
  by_cases hGlam : .glamsterdam ≤ fork
  · refine foldlM_ok_invariant (fun before : BodyOutput fork =>
      4 * before.gas.execution ≤ 5 * before.cumulativeGasUsed ∧
        4 * before.gas.state ≤ 5 * before.cumulativeGasUsed) ?_ ⟨Nat.le_refl _, Nat.le_refl _⟩ h
    rintro before ⟨tx, index⟩ after hBefore hStep
    obtain ⟨txRun, rfl⟩ := applyTransaction_steps hStep
    have hTx := processTransaction_blockGas_le_gasUsed_of_glamsterdam hGlam txRun.outOk
    -- The gas counts and the gas used after the run grow by those of the run.
    dsimp only [ApplyTransactionRun.result]
    rw [BlockGas.add]
    dsimp only
    omega
  · -- Before Glamsterdam, the execution gas is the gas used and the state gas is 0.
    have hlt := Nat.lt_of_not_le hGlam
    rw [applyTransactions_execution_of_lt hlt h, applyTransactions_state_of_lt hlt h]
    omega

/-! ## The gas that the receipts record -/

/-- The last receipt records the cumulative gas of the run; with no receipt, both are zero. -/
theorem applyTransactions_last_cumulativeGasUsed {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {overrides : BodyOverrides} {output : BodyOutput fork}
    (h : applyTransactions env body transactions overrides = .ok output) :
    (output.receipts.map (·.2.cumulativeGasUsed)).getLast?.getD 0 = output.cumulativeGasUsed := by
  refine foldlM_ok_invariant (fun b : BodyOutput fork =>
    (b.receipts.map (·.2.cumulativeGasUsed)).getLast?.getD 0 = b.cumulativeGasUsed) ?_ rfl h
  rintro before ⟨tx, index⟩ after _ hStep
  -- Each step appends a receipt with the updated total, whatever the earlier receipts hold.
  obtain ⟨run, rfl⟩ := applyTransaction_steps hStep
  simp [makeReceipt]

/-- From Glamsterdam, the excess of each transaction: its two block counts less its sender's gas.

Each excess comes from the message of the transaction at that position in the body. -/
def GasExcesses (env : BlockEnvironment fork) (body : BodyState) (transactions : List Transaction)
    (excesses : List Nat) : Prop :=
  excesses.length = transactions.length ∧
    ∀ i (hi : i < transactions.length), ∃ before,
      -- The transactions before this one give its starting state and the gas counts so far.
      applyTransactions env body (transactions.take i) = .ok before ∧
      -- The inclusion check and the transaction run on that state, even if the message fails.
      ∃ step : ApplyTransactionRun env i before transactions[i] {},
      ∃ target bought message output settled,
        TransactionRun StateGasMeter env before.block step.included transactions[i] step.out
          target bought message output settled ∧
        -- The gas used before the refund and the floor: the limit less the gas left in both pools.
        let used := transactions[i].gas.toNat - (output.gasLeft + output.reservoir)
        excesses[i]? = some (blockGasExcess used (gasRefund fork used output.refund)
          (calldataFloor fork step.included.sender transactions[i]) output.stateGasUsed.toNat)

/-- From Glamsterdam, the two gas counts sum to the cumulative gas plus the excesses. -/
theorem applyTransactions_gas_eq_cumulativeGasUsed_add_excesses {env : BlockEnvironment fork}
    -- The starting body, its transactions and the output.
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    -- The block counts execution gas before refunds and state gas separately.
    (hFork : .glamsterdam ≤ fork)
    -- The body accepts every transaction.
    (h : applyTransactions env body transactions = .ok output) :
    -- Each transaction gives its own excess.
    ∃ excesses, GasExcesses env body transactions excesses ∧
      -- Adding them to the gas paid by senders gives the sum of the two counts.
      output.gas.execution + output.gas.state = output.cumulativeGasUsed + excesses.sum := by
  -- Add one transaction at the end so that the earlier runs keep their starting states.
  induction transactions using List.reverseRecOn generalizing output with
  | nil =>
    cases h
    exact ⟨[], ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩, rfl⟩
  | append_singleton rest tx ih =>
    rw [applyTransactions_append] at h
    obtain ⟨before, hBefore, hStep⟩ := bind_ok_iff.mp h
    obtain ⟨excesses, ⟨hlen, hRuns⟩, hSum⟩ := ih hBefore
    obtain ⟨step, rfl⟩ := applyTransaction_steps hStep
    -- Read the gas and the refund from the very message that the body settled.
    have ran := step.outOk
    rw [processTransaction_of_glamsterdam hFork] at ran
    obtain ⟨target, bought, message, call, settled, hRun⟩ := runTransaction_eq_ok ran
    let used := tx.gas.toNat - (call.gasLeft + call.reservoir)
    let excess := blockGasExcess used (gasRefund fork used call.refund)
      (calldataFloor fork step.included.sender tx) call.stateGasUsed.toNat
    refine ⟨excesses ++ [excess], ⟨by simp [hlen], ?_⟩, ?_⟩
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_or_ge i rest.length with earlier | last
      · rw [List.take_append_of_le_length (Nat.le_of_lt earlier),
          List.getElem_append_left earlier,
          List.getElem?_append_left (show i < excesses.length by omega)]
        exact hRuns i earlier
      · obtain rfl : i = rest.length := by omega
        have hLast : (rest ++ [tx])[rest.length] = tx := by simp
        rw [List.take_left, hLast]
        exact ⟨before, hBefore, step, target, bought, message, call, settled, hRun, by
          simp [hlen, excess, used]⟩
    · obtain ⟨-, -, -, -, hGas, hSettle, -⟩ := hRun
      have hTx : step.out.blockGas.execution + step.out.blockGas.state =
          step.out.gasUsed + excess := by
        rw [hGas, settleGas_gasUsed hSettle]
        exact transactionBlockGas_eq_gasUsed_add_excess hFork _ _ _ _ _
      simp only [BlockGas.add, List.sum_append, List.sum_singleton]
      omega

/-- Each transaction of a body that runs passes the inclusion check of its block.

The check runs against some gas used and some state. -/
theorem applyTransactions_checkInclusion {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) :
    ∀ tx ∈ transactions, ∃ used state included,
      checkInclusion env.chainId env used state tx = .ok included := by
  intro tx htx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem htx
  obtain ⟨-, hSteps⟩ := applyTransactions_steps (fun _ _ => True) (fun _ => trivial)
    (fun _ _ => trivial) (fun _ => trivial) h
  obtain ⟨before, next, -, hNext, -⟩ := hSteps i hi
  obtain ⟨txRun, -⟩ := applyTransaction_steps hNext
  exact ⟨_, _, txRun.included, txRun.includedOk⟩

/-- Each transaction of a body that runs has a gas limit of at most the gas limit of its block. -/
theorem applyTransactions_txGas_le {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) :
    ∀ tx ∈ transactions, tx.gas.toNat ≤ env.gasLimit := by
  intro tx htx
  obtain ⟨_, _, included, hIncluded⟩ := applyTransactions_checkInclusion h tx htx
  obtain ⟨run, -⟩ := checkInclusion_steps hIncluded
  have hFits := run.gasOk
  by_cases hGlam : .glamsterdam ≤ fork
  · have := run.stateGasOk hGlam
    omega
  · rw [executionCapacity_of_lt (Nat.lt_of_not_le hGlam)] at hFits
    omega

/-- From Fusaka, each transaction of a body that runs has a gas limit of at most `2^32 - 1`. -/
theorem applyTransactions_txGas_le_of_fusaka {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork} (hFork : .fusaka ≤ fork)
    (h : applyTransactions env body transactions = .ok output) :
    ∀ tx ∈ transactions, tx.gas.toNat ≤ GasCosts.TX_MAX_TOTAL_GAS_LIMIT := by
  intro tx htx
  obtain ⟨_, _, included, hIncluded⟩ := applyTransactions_checkInclusion h tx htx
  exact validateTransaction_gas_le_of_fusaka hFork (checkInclusion_validateTransaction hIncluded)

/-- Each transaction of a body that runs has a type that exists at the fork of its block. -/
theorem applyTransactions_type_since_le {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) :
    ∀ tx ∈ transactions, tx.type.since ≤ fork := by
  intro tx htx
  obtain ⟨_, _, included, hIncluded⟩ := applyTransactions_checkInclusion h tx htx
  exact checkInclusion_type_since_le hIncluded

/-- Each transaction of a block that passes its transition has a type that exists at its fork. -/
theorem stateTransition_type_since_le {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State.State} (h : stateTransition chain block checkSeal = .ok post) :
    ∀ tx ∈ block.transactions, tx.type.since ≤ fork := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨_, -, hApply, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨state, body, txs, -, -, hTxs, -⟩ := applyBody_receipts hApply
  exact applyTransactions_type_since_le hTxs

/-- A block that passes its transition with no transaction uses no gas, at every fork.

The system calls, the withdrawals and the requests of a block add no gas to its header. -/
theorem stateTransition_gasUsed_of_nil {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State.State} (h : stateTransition chain block checkSeal = .ok post)
    (empty : block.transactions = []) : block.header.gasUsed = 0 := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨_, -, hApply, -⟩ := runBody_eq_ok.mp run.bodyOk
  have hChecks := run.outputChecksOk
  obtain ⟨bodyRun, hOutput⟩ := applyBody_steps hApply
  have hTxs := bodyRun.txsOk
  -- With no transaction, the body's gas counts are those it starts with, which are zero.
  rw [empty, applyTransactions_unfold, List.zipIdx_nil, List.foldlM_nil] at hTxs
  rw [← (of_outputChecks hChecks).1, hOutput]
  show bodyRun.txs.gas.gasUsed = 0
  rw [← Except.ok.inj hTxs]
  rfl

/-- Each transaction of a block that passes its transition has a gas limit of at least 12000.

That is a bound on the intrinsic gas at every fork: 21000 before Glamsterdam, 12000 from it. -/
theorem stateTransition_txGas_ge {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State.State} (h : stateTransition chain block checkSeal = .ok post) :
    ∀ tx ∈ block.transactions, Evm.GasCosts.TX_BASE_COST ≤ tx.gas.toNat := by
  intro tx htx
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨_, -, hApply, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨_, _, _, -, -, hTxs, -⟩ := applyBody_receipts hApply
  obtain ⟨_, _, _, hIncluded⟩ := applyTransactions_checkInclusion hTxs tx htx
  exact Transactions.validateTransaction_gas_ge
    (Transactions.checkInclusion_validateTransaction hIncluded)

/-- Each transaction of a block that passes its transition has gas limit at most the block's. -/
theorem stateTransition_txGas_le {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State.State} (h : stateTransition chain block checkSeal = .ok post) :
    ∀ tx ∈ block.transactions, tx.gas.toNat ≤ block.header.gasLimit := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨_, -, hApply, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨state, body, txs, -, -, hTxs, -⟩ := applyBody_receipts hApply
  exact applyTransactions_txGas_le hTxs

/-- A block that passes its transition uses at most its gas limit. -/
theorem stateTransition_gasUsed_le {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State.State} (h : stateTransition chain block checkSeal = .ok post) :
    block.header.gasUsed ≤ block.header.gasLimit := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨_, _, _, hHead⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
  obtain ⟨-, -, -, used, -⟩ := checkHeaderWithoutSeal_eq_ok_iff.mp hHead
  exact used

/-- Up to BPO5, each receipt of a body that runs records at most the gas limit of its block. -/
theorem applyTransactions_cumulativeGasUsed_le_of_lt {env : BlockEnvironment fork}
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    (hlt : fork < .glamsterdam) (h : applyTransactions env body transactions = .ok output) :
    ∀ p ∈ output.receipts, p.2.cumulativeGasUsed ≤ env.gasLimit := by
  intro p hp
  have hReceipt := (applyTransactions_receipts h).2.2 p hp
  rw [← applyTransactions_execution_of_lt hlt h] at hReceipt
  exact Nat.le_trans hReceipt (applyTransactions_execution_le_of_lt hlt h)

/-- A body that runs records in each receipt at most its execution gas plus its state gas.

It holds at every fork. -/
theorem applyTransactions_cumulativeGasUsed_le_add {env : BlockEnvironment fork}
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) :
    ∀ p ∈ output.receipts, p.2.cumulativeGasUsed ≤ output.gas.execution + output.gas.state := by
  have hSum : output.cumulativeGasUsed ≤ output.gas.execution + output.gas.state := by
    refine foldlM_ok_invariant (fun before : BodyOutput fork =>
      before.cumulativeGasUsed ≤ before.gas.execution + before.gas.state) ?_ (Nat.zero_le _) h
    rintro before ⟨tx, index⟩ after hBefore hStep
    obtain ⟨txRun, rfl⟩ := applyTransaction_steps hStep
    have hTx := processTransaction_gasUsed_le_add txRun.outOk
    -- The gas counts and the gas used after the run grow by those of the run.
    dsimp only [ApplyTransactionRun.result]
    rw [BlockGas.add]
    dsimp only
    omega
  intro p hp
  exact Nat.le_trans ((applyTransactions_receipts h).2.2 p hp) hSum

/-- A body that runs records in each receipt at most the sum of the gas limits of its transactions.

It holds at every fork. -/
theorem applyTransactions_cumulativeGasUsed_le_sum {env : BlockEnvironment fork}
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) :
    ∀ p ∈ output.receipts, p.2.cumulativeGasUsed ≤ (transactions.map (·.gas.toNat)).sum := by
  -- Each transaction adds to the cumulative gas at most its gas limit.
  have hFold := foldlM_ok_le_add_sum (·.cumulativeGasUsed)
    (fun x : Transaction × Nat => x.1.gas.toNat) (fun _ _ _ hStep => by
      obtain ⟨txRun, rfl⟩ := applyTransaction_steps hStep
      have hMin :=
        (validateTransaction_ok (checkInclusion_validateTransaction txRun.includedOk)).2.1
      have hUsed := processTransaction_gasUsed_le_gas hMin txRun.outOk
      -- The gas used after the run grows by the gas used of the run.
      dsimp only [ApplyTransactionRun.result]
      omega) h
  -- The fold pairs each transaction with its index, which the sum ignores.
  have hSum : output.cumulativeGasUsed ≤ (transactions.map (·.gas.toNat)).sum := by
    rw [← List.zipIdx_map_fst 0 transactions, List.map_map]
    simpa [Function.comp_def] using hFold
  intro p hp
  exact Nat.le_trans ((applyTransactions_receipts h).2.2 p hp) hSum

/-- A block that passes its transition has a parent at an earlier or the same fork.

That parent is the last recent block.

Its gas limit passes the gas limit rule against that of the parent. -/
theorem stateTransition_checkGasLimitAcross {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State.State} (h : stateTransition chain block checkSeal = .ok post) :
    ∃ parent, chain.recent.getLast? = some parent ∧ parent.fork ≤ fork ∧
      Fees.GasLimit.checkGasLimitAcross parent.fork fork block.header.gasLimit
        parent.header.gasLimit = true := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨parent, hLast, hFork, hHead⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
  obtain ⟨-, -, -, -, hLimit, -⟩ := checkHeaderWithoutSeal_eq_ok_iff.mp hHead
  exact ⟨parent, hLast, hFork, hLimit⟩

/-- A block that passes its transition has a gas limit of at least the floor of the rule, 5000. -/
theorem stateTransition_limitMinimum_le_gasLimit {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State.State}
    (h : stateTransition chain block checkSeal = .ok post) :
    Fees.GasLimit.LIMIT_MINIMUM ≤ block.header.gasLimit := by
  obtain ⟨_, -, -, hLimit⟩ := stateTransition_checkGasLimitAcross h
  exact ((Fees.GasLimit.checkGasLimit_iff _ _).mp hLimit).2.2

/-- A block that passes its transition has a parent, the last recent block.

The gas limit rule keeps 1024 times the gas limit of the block below 1025 times that of the parent.

That gas limit of the parent is the one that the rule reads, doubled at the first London block. -/
theorem stateTransition_gasLimit_mul_lt {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State.State} (h : stateTransition chain block checkSeal = .ok post) :
    ∃ parent, chain.recent.getLast? = some parent ∧ 1024 * block.header.gasLimit <
      1025 * Fees.GasLimit.parentGasLimitForCheck parent.fork fork parent.header.gasLimit :=
  let ⟨parent, hLast, _, hLimit⟩ := stateTransition_checkGasLimitAcross h
  ⟨parent, hLast, Fees.GasLimit.mul_lt_of_checkGasLimit hLimit⟩

/-- Up to BPO5, a block that passes its transition records its gas in 64 bits. -/
theorem stateTransition_gas_lt_of_lt {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State.State}
    -- The fork is before Glamsterdam.
    (hlt : fork < .glamsterdam)
    -- The block passes its transition on the chain, with the post-state `post`.
    (h : stateTransition chain block checkSeal = .ok post)
    -- The parent, the last recent block, has a gas limit below `2^63` as the rule reads it.
    (hParent : ∀ parent, chain.recent.getLast? = some parent →
      -- The rule reads the gas limit of the parent, doubled at the first London block.
      Fees.GasLimit.parentGasLimitForCheck parent.fork fork parent.header.gasLimit < 2 ^ 63) :
    -- Each transaction of the block has a gas limit below `2^64`.
    (∀ tx ∈ block.transactions, tx.gas.toNat < 2 ^ 64) ∧
      -- The recent blocks of the chain give the block hashes `hashes`.
      ∃ hashes output, recentHashes chain.recent = .ok hashes ∧
        -- The body of the block applies on the state of the chain, with the output `output`.
        applyBody chain.config (blockEnvironment chain.config hashes block.header) block
          ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
        -- Each receipt of that output has a cumulative gas below `2^64`.
        ∀ p ∈ output.receipts, p.2.cumulativeGasUsed < 2 ^ 64 := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨hashes, hHashes, hApply, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨parent, hLast, hRule⟩ := stateTransition_gasLimit_mul_lt h
  have hGas : block.header.gasLimit < 2 ^ 64 := by
    have hBound := hParent parent hLast
    omega
  obtain ⟨state, body, txs, -, -, hTxs, hReceipts⟩ := applyBody_receipts hApply
  refine ⟨fun tx htx => Nat.lt_of_le_of_lt (applyTransactions_txGas_le hTxs tx htx) hGas,
    hashes, run.body.output, hHashes, hApply, fun p hp => ?_⟩
  rw [hReceipts] at hp
  exact Nat.lt_of_le_of_lt (applyTransactions_cumulativeGasUsed_le_of_lt hlt hTxs p hp) hGas

/-- From Fusaka, a block that passes its transition records its gas in 64 bits, for any parent. -/
theorem stateTransition_gas_lt_of_fusaka {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State.State}
    -- The fork is Fusaka or later.
    (hFork : .fusaka ≤ fork)
    -- The block passes its transition, with the post-state `post`, after a parent of any gas limit.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- Each transaction of the block has a gas limit below `2^64`.
    (∀ tx ∈ block.transactions, tx.gas.toNat < 2 ^ 64) ∧
      -- The recent blocks of the chain give the block hashes `hashes`.
      ∃ hashes output, recentHashes chain.recent = .ok hashes ∧
        -- The body of the block applies on the state of the chain, with the output `output`.
        applyBody chain.config (blockEnvironment chain.config hashes block.header) block
          ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
        -- Each receipt of that output has a cumulative gas below `2^64`.
        ∀ p ∈ output.receipts, p.2.cumulativeGasUsed < 2 ^ 64 := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨hashes, hHashes, hApply, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨state, body, txs, -, -, hTxs, hReceipts⟩ := applyBody_receipts hApply
  have hCap := applyTransactions_txGas_le_of_fusaka hFork hTxs
  simp only [GasCosts.TX_MAX_TOTAL_GAS_LIMIT] at hCap
  -- Fewer than `2^32 - 1` transactions of at most `2^32 - 1` gas each sum below `2^64`.
  have hCount := length_transactions_lt_of_checkBlock hFork run.checksOk
  have hSum := sum_map_le (f := fun tx : Transaction => tx.gas.toNat) hCap
  refine ⟨fun tx htx => ?_, hashes, run.body.output, hHashes, hApply, fun p hp => ?_⟩
  · have hTx := hCap tx htx
    omega
  · rw [hReceipts] at hp
    have hReceipt := applyTransactions_cumulativeGasUsed_le_sum hTxs p hp
    omega

/-- A block that passes its transition records its gas in 64 bits, at every fork, for any parent.

Before Fusaka, that needs the gas limit of the block below `2^64`. -/
theorem stateTransition_gas_lt_of_gasLimit {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State.State}
    -- Before Fusaka, assume the gas limit of the block below `2^64`.
    (hGas : fork < .fusaka → block.header.gasLimit < 2 ^ 64)
    -- The block passes its transition on the chain, with the post-state `post`.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- Each transaction of the block has a gas limit below `2^64`.
    (∀ tx ∈ block.transactions, tx.gas.toNat < 2 ^ 64) ∧
      -- The recent blocks of the chain give the block hashes `hashes`.
      ∃ hashes output, recentHashes chain.recent = .ok hashes ∧
        -- The body of the block applies on the state of the chain, with the output `output`.
        applyBody chain.config (blockEnvironment chain.config hashes block.header) block
          { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅
            storageClears := ∅ } = .ok output ∧
        -- Each receipt of that output has a cumulative gas below `2^64`.
        ∀ p ∈ output.receipts, p.2.cumulativeGasUsed < 2 ^ 64 := by
  by_cases early : fork < .fusaka
  · -- Before Fusaka, each gas limit and each cumulative gas is at most the gas limit of the block.
    have hlt : fork < .glamsterdam := Nat.lt_of_lt_of_le early (by decide)
    obtain ⟨run, -⟩ := stateTransition_steps h
    obtain ⟨hashes, hHashes, hApply, -⟩ := runBody_eq_ok.mp run.bodyOk
    obtain ⟨state, body, txs, -, -, hTxs, hReceipts⟩ := applyBody_receipts hApply
    refine ⟨fun tx htx =>
      Nat.lt_of_le_of_lt (applyTransactions_txGas_le hTxs tx htx) (hGas early),
      hashes, run.body.output, hHashes, hApply, fun p hp => ?_⟩
    rw [hReceipts] at hp
    exact Nat.lt_of_le_of_lt (applyTransactions_cumulativeGasUsed_le_of_lt hlt hTxs p hp)
      (hGas early)
  · -- From Fusaka, the caps on the transactions bound both, for a block of any gas limit.
    exact stateTransition_gas_lt_of_fusaka (Nat.not_lt.mp early) h

/-- A block that passes its transition records its gas in 64 bits, at every fork. -/
theorem stateTransition_gas_lt {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State.State}
    -- The block passes its transition on the chain, with the post-state `post`.
    (h : stateTransition chain block checkSeal = .ok post)
    -- The parent, the last recent block, has a gas limit below `2^62` as the rule reads it.
    (hParent : ∀ parent, chain.recent.getLast? = some parent →
      -- The rule reads the gas limit of the parent, doubled at the first London block.
      Fees.GasLimit.parentGasLimitForCheck parent.fork fork parent.header.gasLimit < 2 ^ 62) :
    -- Each transaction of the block has a gas limit below `2^64`.
    (∀ tx ∈ block.transactions, tx.gas.toNat < 2 ^ 64) ∧
      -- The recent blocks of the chain give the block hashes `hashes`.
      ∃ hashes output, recentHashes chain.recent = .ok hashes ∧
        -- The body of the block applies on the state of the chain, with the output `output`.
        applyBody chain.config (blockEnvironment chain.config hashes block.header) block
          ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
        -- Each receipt of that output has a cumulative gas below `2^64`.
        ∀ p ∈ output.receipts, p.2.cumulativeGasUsed < 2 ^ 64 := by
  -- The gas limit rule keeps the gas limit of the block below `2^63`.
  obtain ⟨parent, hLast, hRule⟩ := stateTransition_gasLimit_mul_lt h
  have hBound := hParent parent hLast
  exact stateTransition_gas_lt_of_gasLimit (fun _ => by omega) h

end EthLib.Execution.Blocks
