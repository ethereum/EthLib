module

public import Batteries.Data.List.Basic
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Transactions.FrameInclusion
public import EthLib.Execution.Proofs.Transactions.Inclusion
public import EthLib.Execution.Proofs.Transactions.StateGas
import EthLib.Execution.Proofs.Fees.GasLimit
import EthLib.Execution.Proofs.Transactions.FrameGasBound

/-!
# Proofs: the gas counts of a block body

Before it runs a transaction, a block checks that the transaction fits in what the block has left.

So at every fork, each gas count of the body is within its bound.

A block that passes its transition records its gas in 64 bits.

Before Fusaka the proof assumes a bound on the gas limit of the parent, and from Fusaka none.

[EIP-4844][e4844] asks for the bound on the blob gas.

[EIP-8037][e8037] counts the execution gas and the state gas apart.

[e4844]: https://eips.ethereum.org/EIPS/eip-4844#execution-layer-validation
[e8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#block-level-gas-accounting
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
    (txs.zipIdx n).foldlM (fun before (tx, index) => applyBodyTransaction env index before tx)
      init = .ok out →
    out.gas.blob = init.gas.blob + (txs.map calculateTotalBlobGas).sum
  | [], _, _, _, h => by
    cases h
    simp
  | tx :: txs, n, init, out, h => by
    simp only [List.zipIdx_cons, List.foldlM_cons] at h
    obtain ⟨mid, hMid, h⟩ := bind_ok_iff.mp h
    rw [foldlM_blob txs (n + 1) _ out h]
    -- Each kind of transaction adds its own blob gas to the count.
    have hStep : mid.gas.blob = init.gas.blob + calculateTotalBlobGas tx := by
      rcases applyBodyTransaction_cases hMid with ⟨-, hMid⟩ | ⟨frame, rfl, -, hMid⟩
      · obtain ⟨txRun, rfl⟩ := applyTransaction_steps hMid
        -- The gas counts after the run are those before it, with those of the run added.
        dsimp only [ApplyTransactionRun.result]
        rw [BlockGas.add, processTransaction_blockGas_blob txRun.outOk]
      · obtain ⟨_, _, -, -, -, hGas, -⟩ := applyFrameTransaction_eq_ok hMid
        rw [hGas, BlockGas.add]
    rw [hStep]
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
  refine applyTransactions_invariant (fun before : BodyOutput fork => before.gas.blob ≤
    maxBlobGasPerBlock env) ?_ (Nat.zero_le _) h
  intro index before after tx _ hBefore hStep
  rcases applyBodyTransaction_cases hStep with ⟨-, hStep⟩ | ⟨frame, rfl, -, hStep⟩
  · obtain ⟨txRun, rfl⟩ := applyTransaction_steps hStep
    obtain ⟨run, -⟩ := checkInclusion_steps txRun.includedOk
    have hFits := run.blobGasOk
    -- The gas counts after the run are those before it, with those of the run added.
    dsimp only [ApplyTransactionRun.result]
    rw [BlockGas.add, processTransaction_blockGas_blob txRun.outOk]
    dsimp only
    omega
  · -- A frame transaction adds its blob gas, which fits in the blob gas left.
    obtain ⟨included, out, hIncluded, -, -, hGas, -⟩ := applyFrameTransaction_eq_ok hStep
    have hFits := (checkFrameInclusion_ok hIncluded).2.2.2
    rw [hGas, BlockGas.add]
    dsimp only
    omega

/-- Up to BPO5, the gas of a body that runs is at most the gas limit of its block. -/
theorem applyTransactions_execution_le_of_lt {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork} (hlt : fork < .glamsterdam)
    (h : applyTransactions env body transactions = .ok output) :
    output.gas.execution ≤ env.gasLimit := by
  refine applyTransactions_invariant_regular
    (.inl (Nat.lt_of_lt_of_le hlt (by decide))) (fun before : BodyOutput fork =>
    before.gas.execution ≤ env.gasLimit) ?_ (Nat.zero_le _) h
  intro index before after tx hExecution hStep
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
  refine applyTransactions_invariant_regular
    (.inl (Nat.lt_of_lt_of_le hlt (by decide)))
    (fun before : BodyOutput fork => before.gas.state = 0) ?_ rfl h
  intro index before after tx hState hStep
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
  refine applyTransactions_invariant_regular
    (.inl (Nat.lt_of_lt_of_le hlt (by decide))) (fun before : BodyOutput fork =>
    before.gas.execution = before.cumulativeGasUsed) ?_ rfl h
  intro index before after tx hExecution hStep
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
  refine applyTransactions_invariant (fun before : BodyOutput fork =>
    before.gas.execution ≤ env.gasLimit) ?_ (Nat.zero_le _) h
  intro index before after tx _ hExecution hStep
  rcases applyBodyTransaction_cases hStep with ⟨-, hStep⟩ | ⟨frame, rfl, -, hStep⟩
  · obtain ⟨txRun, rfl⟩ := applyTransaction_steps hStep
    obtain ⟨run, -⟩ := checkInclusion_steps txRun.includedOk
    have hFits := run.gasOk
    have hTx := processTransaction_blockGas_execution_le_of_glamsterdam hGlam
      (checkInclusion_validateTransaction txRun.includedOk) txRun.outOk
    -- The gas counts after the run are those before it, with those of the run added.
    dsimp only [ApplyTransactionRun.result]
    rw [BlockGas.add]
    dsimp only
    omega
  · -- A frame transaction settles at most the execution gas it reserves, which fits.
    obtain ⟨included, out, hIncluded, hOut, -, hGas, -⟩ := applyFrameTransaction_eq_ok hStep
    obtain ⟨hCheck, hFits, -⟩ := checkFrameInclusion_ok hIncluded
    have hTx := processFrameTransaction_executionGas_le hCheck rfl hOut
    dsimp only [FrameIncluded.env] at hTx
    simp only [frameReservations] at hFits
    rw [hGas, BlockGas.add]
    dsimp only
    omega

/-- From Glamsterdam, the state gas of a body that runs is at most its block gas limit. -/
theorem applyTransactions_state_le_of_glamsterdam {env : BlockEnvironment fork}
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    (hGlam : .glamsterdam ≤ fork) (h : applyTransactions env body transactions = .ok output) :
    output.gas.state ≤ env.gasLimit := by
  refine applyTransactions_invariant (fun before : BodyOutput fork =>
    before.gas.state ≤ env.gasLimit) ?_ (Nat.zero_le _) h
  intro index before after tx _ hState hStep
  rcases applyBodyTransaction_cases hStep with ⟨-, hStep⟩ | ⟨frame, rfl, -, hStep⟩
  · obtain ⟨txRun, rfl⟩ := applyTransaction_steps hStep
    obtain ⟨run, -⟩ := checkInclusion_steps txRun.includedOk
    have hTx := processTransaction_blockGas_state_le_of_glamsterdam hGlam txRun.outOk
    have hFits := run.stateGasOk hGlam
    -- The gas counts after the run are those before it, with those of the run added.
    dsimp only [ApplyTransactionRun.result]
    rw [BlockGas.add]
    dsimp only
    omega
  · -- A frame transaction settles at most its state gas limits, which fit.
    obtain ⟨included, out, hIncluded, hOut, -, hGas, -⟩ := applyFrameTransaction_eq_ok hStep
    obtain ⟨-, -, hFits, -⟩ := checkFrameInclusion_ok hIncluded
    have hTx := processFrameTransaction_stateGas_le hOut
    rw [← processFrameTransaction_stateGas hOut] at hTx
    dsimp only [FrameIncluded.env] at hTx
    simp only [frameReservations] at hFits
    rw [hGas, BlockGas.add]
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
    rcases applyBodyTransaction_cases hStep with ⟨-, hStep⟩ | ⟨frame, rfl, -, hStep⟩
    · obtain ⟨txRun, rfl⟩ := applyTransaction_steps hStep
      have hTx := processTransaction_blockGas_le_gasUsed_of_glamsterdam hGlam txRun.outOk
      -- The gas counts and the gas used after the run grow by those of the run.
      dsimp only [ApplyTransactionRun.result]
      rw [BlockGas.add]
      dsimp only
      omega
    · -- A frame transaction settles at most 5/4 of the gas it uses, whatever its refund.
      obtain ⟨included, out, -, hOut, -, hGas, hUsed, -⟩ := applyFrameTransaction_eq_ok hStep
      obtain ⟨unused, refund, hs⟩ := processFrameTransaction_settlement hOut
      have hState := processFrameTransaction_stateGas hOut
      have hFloor := processFrameTransaction_calldataFloor_le_gasUsed hOut
      rw [hGas, BlockGas.add]
      dsimp only
      rw [hUsed, hs]
      rw [hs] at hFloor
      simp only [settleFrameGas] at hFloor ⊢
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
  refine applyTransactions_invariant (fun b : BodyOutput fork =>
    (b.receipts.map (·.2.cumulativeGasUsed)).getLast?.getD 0 = b.cumulativeGasUsed) ?_ rfl h
  intro index before after tx _ _ hStep
  -- Each step appends a receipt with the updated total, whatever the earlier receipts hold.
  obtain ⟨receipt, hReceipts, hCumulative, -⟩ := applyBodyTransaction_receipts hStep
  simp [hReceipts, hCumulative]

/-- Each transaction of a body that runs is a frame transaction from Hegotá, or passes the check.

Any other transaction passes the inclusion check of its block, against some gas used and state. -/
theorem applyTransactions_checkInclusion {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) :
    ∀ tx ∈ transactions, (∃ frame, tx = .frame frame ∧ Fork.hegota ≤ fork) ∨
      ∃ used state included, checkInclusion env.chainId env used state tx = .ok included := by
  intro tx htx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem htx
  obtain ⟨-, hSteps⟩ := applyTransactions_steps (fun _ _ => True) (fun _ => trivial)
    (fun _ _ => trivial) (fun _ => trivial) h
  obtain ⟨before, next, -, hNext, -⟩ := hSteps i hi
  rcases applyBodyTransaction_cases hNext with ⟨-, hNext⟩ | ⟨frame, hf, hle, hApply⟩
  · obtain ⟨txRun, -⟩ := applyTransaction_steps hNext
    exact .inr ⟨_, _, txRun.included, txRun.includedOk⟩
  · exact .inl ⟨frame, hf, hle⟩

/-- Each transaction of a body that runs has a gas limit of at most the gas limit of its block. -/
theorem applyTransactions_txGas_le {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) :
    ∀ tx ∈ transactions, tx.gas.toNat ≤ env.gasLimit := by
  intro tx htx
  rcases applyTransactions_checkInclusion h tx htx with
    ⟨frame, rfl, -⟩ | ⟨_, _, included, hIncluded⟩
  · -- A frame transaction has no gas limit field, so this projection returns zero.
    exact Nat.zero_le _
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
  rcases applyTransactions_checkInclusion h tx htx with
    ⟨frame, rfl, -⟩ | ⟨_, _, included, hIncluded⟩
  · exact Nat.zero_le _
  exact validateTransaction_gas_le_of_fusaka hFork (checkInclusion_validateTransaction hIncluded)

/-- Each transaction of a body that runs has a type that exists at the fork of its block. -/
theorem applyTransactions_type_since_le {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) :
    ∀ tx ∈ transactions, tx.type.since ≤ fork := by
  intro tx htx
  rcases applyTransactions_checkInclusion h tx htx with
    ⟨frame, rfl, hle⟩ | ⟨_, _, included, hIncluded⟩
  · -- EIP-8141 adds the frame transaction at Hegotá.
    exact hle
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

/-- Ordinary transactions in a block that passes its transition have gas limits of at least 12000.

Their intrinsic gas is at least 21000 before Glamsterdam and at least 12000 from Glamsterdam.

The bound excludes frame transactions, which have no gas limit field. -/
theorem stateTransition_txGas_ge {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State.State} (h : stateTransition chain block checkSeal = .ok post) :
    ∀ tx ∈ block.transactions, tx.isFrame = false →
      Evm.GasCosts.TX_BASE_COST ≤ tx.gas.toNat := by
  intro tx htx regular
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨_, -, hApply, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨_, _, _, -, -, hTxs, -⟩ := applyBody_receipts hApply
  rcases applyTransactions_checkInclusion hTxs tx htx with
    ⟨frame, rfl, -⟩ | ⟨_, _, _, hIncluded⟩
  · simp [Transaction.isFrame] at regular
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
    refine applyTransactions_invariant (fun before : BodyOutput fork =>
      before.cumulativeGasUsed ≤ before.gas.execution + before.gas.state) ?_ (Nat.zero_le _) h
    intro index before after tx _ hBefore hStep
    rcases applyBodyTransaction_cases hStep with ⟨-, hStep⟩ | ⟨frame, rfl, -, hStep⟩
    · obtain ⟨txRun, rfl⟩ := applyTransaction_steps hStep
      have hTx := processTransaction_gasUsed_le_add txRun.outOk
      -- The gas counts and the gas used after the run grow by those of the run.
      dsimp only [ApplyTransactionRun.result]
      rw [BlockGas.add]
      dsimp only
      omega
    · -- The payer pays at most the execution gas and the state gas that the block counts.
      obtain ⟨_, out, _, hOut, _, hGas, hCumulative, -⟩ := applyFrameTransaction_eq_ok hStep
      have hTx := processFrameTransaction_gasUsed_le hOut
      rw [hGas, hCumulative, BlockGas.add]
      dsimp only
      omega
  intro p hp
  exact Nat.le_trans ((applyTransactions_receipts h).2.2 p hp) hSum

/-- A fold whose step from an item of the list adds at most the weight of the item. -/
private theorem foldlM_le_add_sum_of_mem {α β ε : Type} {g : β → α → Except ε β}
    (measure : β → Nat) (weight : α → Nat) {xs : List α}
    (step : ∀ b x b', x ∈ xs → g b x = .ok b' → measure b' ≤ measure b + weight x)
    {b b' : β} (computed : xs.foldlM g b = .ok b') :
    measure b' ≤ measure b + (xs.map weight).sum := by
  induction xs generalizing b with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp
  | cons x xs ih =>
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, first, rest⟩ := computed
    have h1 := step b x middle List.mem_cons_self first
    have h2 := ih (fun b y b' hy => step b y b' (List.mem_cons_of_mem x hy)) rest
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A body that runs records in each receipt at most the sum of the gas limits of its transactions.

From Hegotá, exclude frame transactions because they have no gas limit field. -/
theorem applyTransactions_cumulativeGasUsed_le_sum {env : BlockEnvironment fork}
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    (regular : fork < .hegota ∨ ∀ tx ∈ transactions, tx.isFrame = false)
    (h : applyTransactions env body transactions = .ok output) :
    ∀ p ∈ output.receipts, p.2.cumulativeGasUsed ≤ (transactions.map (·.gas.toNat)).sum := by
  -- Each transaction adds to the cumulative gas at most its gas limit.
  rw [applyTransactions_unfold] at h
  have hFold := foldlM_le_add_sum_of_mem (·.cumulativeGasUsed)
    (fun x : Transaction × Nat => x.1.gas.toNat) (fun _ x _ mem hStep => by
      obtain ⟨-, hStep⟩ := applyBodyTransaction_regular hStep
        (regular.imp_right fun hall => hall _ (List.fst_mem_of_mem_zipIdx mem))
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

/-- An included frame transaction adds at most the total gas cap of EIP-8037 to the cumulative gas.

The cap holds even when the calldata floor binds. -/
theorem applyFrameTransaction_gasUsed_le {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : FrameTransactions.FrameTransaction}
    {overrides : BodyOverrides}
    (h : applyFrameTransaction (N := Except BlockError) env index before tx overrides =
      .ok after) :
    after.cumulativeGasUsed ≤ before.cumulativeGasUsed + GasCosts.TX_MAX_TOTAL_GAS_LIMIT := by
  obtain ⟨included, out, admitted, ran, -, -, cumulative, -⟩ := applyFrameTransaction_eq_ok h
  have checked := (checkFrameInclusion_ok admitted).1
  -- The static rules keep the maximum gas within the total gas cap.
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, total⟩ :=
    validateFrameTransaction_eq_ok_iff.mp (validateFrameTransaction_of_check checked)
  -- Settlement stays within the maximum gas.
  have used : out.settlement.gasUsed ≤ included.validation.maxGas := by
    rw [checkFrameTransaction_maxGas checked]
    exact Transactions.processFrameTransaction_gasUsed_le ran
  rw [cumulative]
  exact Nat.add_le_add_left (Nat.le_trans used total) _

/-- The gas that an included frame transaction adds to the block, from its frame receipts.

Each frame receipt stays within the execution and state limits of its frame.

It adds the execution gas, the state gas of the receipts and the blob gas of the transaction. -/
theorem applyFrameTransaction_gas_eq_receipts {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : FrameTransactions.FrameTransaction}
    {overrides : BodyOverrides}
    (h : applyFrameTransaction (N := Except BlockError) env index before tx overrides =
      .ok after) :
    ∃ (included : FrameIncluded fork) (payer : Address) (receipts : List FrameReceipt),
      checkFrameInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included ∧
      List.Forall₂ (fun r : FrameReceipt => fun f : FrameTransactions.Frame =>
        r.gasUsed.execution ≤ f.limits.execution.toNat ∧
          r.gasUsed.state ≤ f.limits.state.toNat) receipts tx.frames ∧
      after.receipts = before.receipts ++
        [(.frame,
          .frame included.since after.cumulativeGasUsed payer receipts)] ∧
      -- The execution gas is the intrinsic gas plus the receipts, held to the calldata floor.
      after.gas = before.gas.add
        ⟨max (included.validation.intrinsic.execution +
          (receipts.map (·.gasUsed.execution)).sum) included.validation.intrinsic.calldataFloor,
         (receipts.map (·.gasUsed.state)).sum,
         Transactions.calculateTotalBlobGas (.frame tx)⟩ := by
  obtain ⟨included, out, hi, ho, _, hg, _, hr, _, _⟩ := applyFrameTransaction_eq_ok h
  have he := processFrameTransaction_executionGas (checkFrameInclusion_ok hi).1 rfl ho
  have hs := processFrameTransaction_stateGas ho
  exact ⟨included, out.payer, out.receipts, hi, processFrameTransaction_receipts_le_limits ho, hr,
    by simpa only [he, hs] using hg⟩

/-- A body that runs records in each receipt at most the sum of the weights of its transactions.

A frame transaction weighs the total gas cap of EIP-8037, and any other its gas limit. -/
theorem applyTransactions_cumulativeGasUsed_le_weights {env : BlockEnvironment fork}
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) :
    ∀ p ∈ output.receipts, p.2.cumulativeGasUsed ≤
      (transactions.map fun tx =>
        if tx.isFrame then GasCosts.TX_MAX_TOTAL_GAS_LIMIT else tx.gas.toNat).sum := by
  -- Each transaction adds to the cumulative gas at most its weight.
  rw [applyTransactions_unfold] at h
  have hFold := foldlM_le_add_sum_of_mem (·.cumulativeGasUsed)
    (fun x : Transaction × Nat =>
      if x.1.isFrame then GasCosts.TX_MAX_TOTAL_GAS_LIMIT else x.1.gas.toNat)
    (fun _ x _ _ hStep => by
      rcases applyBodyTransaction_cases hStep with ⟨hRegular, hStep⟩ | ⟨frame, hFrame, -, hStep⟩
      · obtain ⟨txRun, rfl⟩ := applyTransaction_steps hStep
        have hMin :=
          (validateTransaction_ok (checkInclusion_eq_ok_iff.mp txRun.includedOk).2.2.1).2.1
        have hUsed := processTransaction_gasUsed_le_gas hMin txRun.outOk
        -- The gas used after the run grows by the gas used of the run.
        dsimp only [ApplyTransactionRun.result]
        simp only [hRegular, Bool.false_eq_true, ↓reduceIte]
        omega
      · rw [hFrame]
        exact applyFrameTransaction_gasUsed_le hStep) h
  -- The fold pairs each transaction with its index, which the sum ignores.
  have hSum : output.cumulativeGasUsed ≤
      (transactions.map fun tx =>
        if tx.isFrame then GasCosts.TX_MAX_TOTAL_GAS_LIMIT else tx.gas.toNat).sum := by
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
        applyBody chain.config (blockEnvironment chain.config hashes block.header
            none chain.verifiers) block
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

/-- A block that passes its transition, with a gas limit below `2^63`, records its gas in 64 bits.

It holds at every fork, frame transactions included.

Each receipt records at most the execution gas plus the state gas of the body.

Each of the two is at most the gas limit. -/
theorem stateTransition_gas_lt_of_gasLimit {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State.State} (hGas : block.header.gasLimit < 2 ^ 63)
    (h : stateTransition chain block checkSeal = .ok post) :
    -- Each of its transactions has a gas limit below `2^64`.
    (∀ tx ∈ block.transactions, tx.gas.toNat < 2 ^ 64) ∧
      ∃ hashes output, recentHashes chain.recent = .ok hashes ∧
        applyBody chain.config (blockEnvironment chain.config hashes block.header
            none chain.verifiers) block
          ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
        -- Each receipt that its body gives has a cumulative gas below `2^64`.
        ∀ p ∈ output.receipts, p.2.cumulativeGasUsed < 2 ^ 64 := by
  obtain ⟨-, -, hashes, output, roots, hHashes, hApply, -⟩ := stateTransition_eq_ok h
  obtain ⟨state, body, txs, -, -, hTxs, hReceipts⟩ := applyBody_receipts hApply
  -- The body counts each kind of gas against the gas limit of the block.
  obtain ⟨hExecution, hState, -⟩ := applyTransactions_gas_le hTxs
  change txs.gas.execution ≤ block.header.gasLimit at hExecution
  change txs.gas.state ≤ block.header.gasLimit at hState
  refine ⟨fun tx htx => ?_, hashes, output, hHashes, hApply, fun p hp => ?_⟩
  · have hTx := applyTransactions_txGas_le hTxs tx htx
    change tx.gas.toNat ≤ block.header.gasLimit at hTx
    omega
  · rw [hReceipts] at hp
    have hReceipt := applyTransactions_cumulativeGasUsed_le_add hTxs p hp
    omega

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
        applyBody chain.config (blockEnvironment chain.config hashes block.header
            none chain.verifiers) block
          ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
        -- Each receipt of that output has a cumulative gas below `2^64`.
        ∀ p ∈ output.receipts, p.2.cumulativeGasUsed < 2 ^ 64 := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨hashes, hHashes, hApply, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨state, body, txs, -, -, hTxs, hReceipts⟩ := applyBody_receipts hApply
  have hCap := applyTransactions_txGas_le_of_fusaka hFork hTxs
  -- At most 8 MiB of transactions, each weighing at most the total gas cap, sum below `2^64`.
  have hCount := length_transactions_le_of_checkBlock hFork run.checksOk
  have hWeight : ∀ tx ∈ block.transactions,
      (if tx.isFrame then GasCosts.TX_MAX_TOTAL_GAS_LIMIT else tx.gas.toNat) ≤
        GasCosts.TX_MAX_TOTAL_GAS_LIMIT := by
    intro tx htx
    split
    · exact Nat.le_refl _
    · exact hCap tx htx
  have hSum := sum_map_le hWeight
  have hBound : block.transactions.length * GasCosts.TX_MAX_TOTAL_GAS_LIMIT < 2 ^ 64 := by
    have := Nat.mul_le_mul_right GasCosts.TX_MAX_TOTAL_GAS_LIMIT hCount
    simp only [MAX_RLP_BLOCK_SIZE, MAX_BLOCK_SIZE, SAFETY_MARGIN,
      GasCosts.TX_MAX_TOTAL_GAS_LIMIT] at this ⊢
    omega
  simp only [GasCosts.TX_MAX_TOTAL_GAS_LIMIT] at hCap
  refine ⟨fun tx htx => ?_, hashes, run.body.output, hHashes, hApply, fun p hp => ?_⟩
  · have hTx := hCap tx htx
    omega
  · rw [hReceipts] at hp
    have hReceipt := applyTransactions_cumulativeGasUsed_le_weights hTxs p hp
    omega

/-- A block that passes its transition records its gas in 64 bits, at every fork.

It holds for frame transactions too. -/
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
        applyBody chain.config (blockEnvironment chain.config hashes block.header
            none chain.verifiers) block
          ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
        -- Each receipt of that output has a cumulative gas below `2^64`.
        ∀ p ∈ output.receipts, p.2.cumulativeGasUsed < 2 ^ 64 := by
  -- The gas limit rule keeps the gas limit of the block below `2^63`.
  obtain ⟨parent, hLast, hRule⟩ := stateTransition_gasLimit_mul_lt h
  have hBound := hParent parent hLast
  exact stateTransition_gas_lt_of_gasLimit (by omega) h

end EthLib.Execution.Blocks
