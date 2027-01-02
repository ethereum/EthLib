module

public import EthLib.Execution.Blocks.Transition
public import EthLib.Execution.Transactions.Inclusion
public import EthLib.Execution.Transactions.Validity
import EthLib.Execution.Proofs.Blocks.Transition
import EthLib.Execution.Proofs.Transactions.Inclusion
import EthLib.Execution.Proofs.Transactions.Process
import EthLib.Execution.Proofs.Transactions.Validity

/-!
# Proofs: gas floors read from the transaction alone

From Pectra, [EIP-7623][e7623] charges each transaction at least its call data floor.

From Glamsterdam, [EIP-2780][e2780] makes its base least when a transaction calls its own sender.

That least floor needs no sender, and it is a lower bound on the gas of a block and of each receipt.

[e7623]: https://eips.ethereum.org/EIPS/eip-7623#specification
[e2780]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-2780.md#intrinsic-gas-costs
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution
open EthLib.Execution.Evm
open EthLib.Execution.Transactions

variable {fork : Fork}

/-- The call data floor of a transaction as if its recipient sent it.

A creation has no recipient, and its floor is the same for every sender.

It is the floor of the real sender before Glamsterdam, and for a creation or a call to the sender.

It bounds the gas that the transaction uses only from Pectra, where the floor applies. -/
def transactionGasFloor (fork : Fork) (tx : Transaction) : Nat :=
  -- Only the base reads the sender, and a call to the sender has the least base.
  calldataFloor fork (tx.to.getD default) tx

/-- The floor of a transaction is at most its call data floor from any sender. -/
theorem transactionGasFloor_le_calldataFloor (sender : Address) (tx : Transaction) :
    transactionGasFloor fork tx ≤ calldataFloor fork sender tx := by
  have base : baseCost fork (tx.to.getD default) tx ≤ baseCost fork sender tx := by
    rw [baseCost_eq, baseCost_eq]
    split
    · rcases h : tx.to with _ | to <;> simp
    · exact Nat.le_refl _
  unfold transactionGasFloor calldataFloor
  omega

/-- Both the gas used and the execution gas of a run cover the floor of its transaction. -/
private theorem transactionGasFloor_le_charges {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    (pectra : .pectra ≤ fork) (run : processTransaction env block included tx = .ok out) :
    transactionGasFloor fork tx ≤ out.gasUsed ∧
      transactionGasFloor fork tx ≤ out.blockGas.execution := by
  have bound := transactionGasFloor_le_calldataFloor (fork := fork) included.sender tx
  by_cases glam : .glamsterdam ≤ fork
  · obtain ⟨_, _, _, _, -, -, -, -, used, counts⟩ :=
      processTransaction_gasUsed_of_glamsterdam glam run
    rw [used, counts]
    exact ⟨Nat.le_trans bound (Nat.le_max_right _ _), Nat.le_trans bound (Nat.le_max_right _ _)⟩
  · obtain ⟨_, _, _, _, -, -, -, -, used, counts⟩ :=
      processTransaction_gasUsed pectra (Nat.lt_of_not_le glam) run
    rw [counts, used]
    exact ⟨Nat.le_trans bound (Nat.le_max_right _ _), Nat.le_trans bound (Nat.le_max_right _ _)⟩

/-- A reservation fits in the gas left, and its run adds at least its floor to both counters. -/
private theorem applyTransaction_floor_bounds {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction}
    (pectra : .pectra ≤ fork) (step : applyTransaction env index before tx = .ok after) :
    before.gas.execution + executionCapacity fork tx ≤ env.gasLimit ∧
      before.gas.execution + transactionGasFloor fork tx ≤ after.gas.execution ∧
      before.cumulativeGasUsed + transactionGasFloor fork tx ≤ after.cumulativeGasUsed ∧
      after.cumulativeGasUsed ≤ before.cumulativeGasUsed + tx.gas.toNat := by
  obtain ⟨run, rfl⟩ := applyTransaction_steps step
  obtain ⟨checks, -⟩ := checkInclusion_steps run.includedOk
  obtain ⟨charged, execution⟩ := transactionGasFloor_le_charges pectra run.outOk
  have limit := (validateTransaction_ok (checkInclusion_validateTransaction run.includedOk)).2.1
  have cap := processTransaction_gasUsed_le_gas limit run.outOk
  have fits := checks.gasOk
  -- The floor is at least the base, which is at least 12000 by EIP-2780.
  --
  -- So the reservation is positive, and the gas check cannot pass by a truncated subtraction.
  have base := TX_BASE_COST_le_baseCost fork (tx.to.getD default) tx
  have positive : 0 < executionCapacity fork tx := by
    simp only [transactionGasFloor, calldataFloor] at charged
    simp only [executionCapacity, Bool.false_eq_true, ↓reduceIte, GasCosts.TX_MAX_GAS_LIMIT,
      GasCosts.TX_BASE_COST] at base ⊢
    split <;> omega
  exact ⟨by omega, Nat.add_le_add_left execution _, Nat.add_le_add_left charged _,
    Nat.add_le_add_left cap _⟩

/-- Every transaction reservation fits after the preceding floors starting from `start`. -/
private def ReservationsFit (fork : Fork) (limit start : Nat) (txs : List Transaction) : Prop :=
  ∀ i (hi : i < txs.length),
    start + ((txs.map (transactionGasFloor fork)).take i).sum +
      executionCapacity fork txs[i] ≤ limit

/-- Extending a prefix of fitting reservations by one transaction. -/
private theorem reservationsFit_cons {limit start next : Nat} {tx : Transaction}
    {txs : List Transaction}
    (fits : start + executionCapacity fork tx ≤ limit)
    (charge : start + transactionGasFloor fork tx ≤ next)
    (rest : ReservationsFit fork limit next txs) :
    ReservationsFit fork limit start (tx :: txs) := by
  rintro (_ | i) hi
  · simpa using fits
  · have later := rest i (Nat.lt_of_succ_lt_succ hi)
    simp only [List.map_cons, List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
    omega

/-- Each receipt adds between the floor and the gas limit of its transaction to the total. -/
private def ReceiptsWithinFloors (fork : Fork) (start : Nat) (cs : List Nat)
    (txs : List Transaction) : Prop :=
  ∀ i (hi : i < txs.length), ∃ prev curr,
    (start :: cs)[i]? = some prev ∧ cs[i]? = some curr ∧
      prev + transactionGasFloor fork txs[i] ≤ curr ∧
      curr ≤ prev + txs[i].gas.toNat

/-- Extending receipt bounds by one transaction. -/
private theorem receiptsWithinFloors_cons {start next : Nat} {cs : List Nat} {tx : Transaction}
    {txs : List Transaction}
    (charge : start + transactionGasFloor fork tx ≤ next)
    (cap : next ≤ start + tx.gas.toNat)
    (rest : ReceiptsWithinFloors fork next cs txs) :
    ReceiptsWithinFloors fork start (next :: cs) (tx :: txs) := by
  rintro (_ | i) hi
  · exact ⟨start, next, rfl, rfl, charge, cap⟩
  · exact rest i (Nat.lt_of_succ_lt_succ hi)

/-- Accumulate execution gas, reservations and receipt bounds across a transaction fold. -/
private theorem foldlM_floor_facts {env : BlockEnvironment fork} {txs : List Transaction} {n : Nat}
    {before out : BodyOutput fork}
    -- The call data floor applies from Pectra onward.
    (pectra : .pectra ≤ fork)
    -- The fold over the remaining transactions succeeds.
    (run : (txs.zipIdx n).foldlM
      (fun before (tx, index) => applyTransaction env index before tx {}) before = .ok out) :
    -- Execution gas increases by at least the sum of transaction floors.
    before.gas.execution + (txs.map (transactionGasFloor fork)).sum ≤ out.gas.execution ∧
      -- Every transaction reservation fits after the preceding floors.
      ReservationsFit fork env.gasLimit before.gas.execution txs ∧
      -- Each added receipt adds between the floor and the gas limit of its transaction.
      ∃ cs, out.receipts.map (·.2.cumulativeGasUsed) =
        before.receipts.map (·.2.cumulativeGasUsed) ++ cs ∧
        ReceiptsWithinFloors fork before.cumulativeGasUsed cs txs := by
  induction txs generalizing n before with
  | nil =>
    cases run
    refine ⟨Nat.le_refl _, ?_, [], (List.append_nil _).symm, ?_⟩
    · intro i hi; cases hi
    · intro i hi; cases hi
  | cons tx txs ih =>
    rw [List.zipIdx_cons, List.foldlM_cons] at run
    obtain ⟨mid, one, tail⟩ := bind_ok_iff.mp run
    obtain ⟨fits, execution, paid, cap⟩ := applyTransaction_floor_bounds pectra one
    obtain ⟨_, _, added⟩ := applyTransaction_receipts one
    obtain ⟨execRest, fitsRest, cs, counters, billed⟩ := ih tail
    rw [List.map_cons, List.sum_cons]
    refine ⟨by omega, reservationsFit_cons fits execution fitsRest,
      mid.cumulativeGasUsed :: cs, ?_, receiptsWithinFloors_cons paid cap billed⟩
    rw [counters, added, List.map_append, List.append_assoc]
    rfl

/-- From Pectra, a fold that runs covers the floors, fits each reservation and bounds receipts. -/
private theorem applyTransactions_floor_facts {env : BlockEnvironment fork} {body : BodyState}
    {txs : List Transaction} {out : BodyOutput fork}
    -- The fork is Pectra or later.
    (pectra : .pectra ≤ fork)
    -- The block transaction fold succeeds.
    (run : applyTransactions env body txs = .ok out) :
    -- Execution gas covers the sum of the transaction floors.
    (txs.map (transactionGasFloor fork)).sum ≤ out.gas.execution ∧
      -- Each transaction reservation fits after the preceding floors.
      ReservationsFit fork env.gasLimit 0 txs ∧
      -- Every receipt gas increment lies between its floor and gas limit.
      ReceiptsWithinFloors fork 0 (out.receipts.map (·.2.cumulativeGasUsed)) txs := by
  rw [applyTransactions_unfold] at run
  obtain ⟨execution, fits, cs, counters, billed⟩ := foldlM_floor_facts pectra run
  rw [counters]
  simp only [BlockGas.zero, Nat.zero_add] at execution
  exact ⟨execution, fits, billed⟩

/-- From Pectra, the gas used of an accepted block covers the floors of its transactions. -/
theorem stateTransition_sum_transactionGasFloor_le_gasUsed {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State.State}
    -- The call data floor applies from Pectra.
    (pectra : .pectra ≤ fork)
    -- The block passes its state transition.
    (accepted : stateTransition chain block checkSeal = .ok post) :
    -- The header gas used is at least the sum of the transaction floors.
    (block.transactions.map (transactionGasFloor fork)).sum ≤ block.header.gasUsed := by
  obtain ⟨checked, -⟩ := stateTransition_steps accepted
  obtain ⟨_, -, happly, -⟩ := runBody_eq_ok.mp checked.bodyOk
  obtain ⟨body, bodyEq⟩ := applyBody_steps happly
  have gas := (of_outputChecks checked.outputChecksOk).1
  rw [bodyEq] at gas
  change body.txs.gas.gasUsed = block.header.gasUsed at gas
  obtain ⟨execution, -⟩ := applyTransactions_floor_facts pectra body.txsOk
  rw [← gas]
  exact Nat.le_trans execution (Nat.le_max_left _ _)

/-- From Pectra, each reservation in a body that runs fits in the gas limit after earlier floors. -/
theorem runBody_executionCapacity_le {chain : BlockChain} {block : Block fork Transaction}
    {result : BodyResult fork}
    -- The call data floor applies from Pectra.
    (pectra : .pectra ≤ fork)
    -- The body of the block runs to `result`.
    (ran : runBody chain block = .ok result) :
    -- For every transaction, the earlier floors plus its reservation fit in the block gas limit.
    ∀ i (hi : i < block.transactions.length),
      ((block.transactions.map (transactionGasFloor fork)).take i).sum +
        executionCapacity fork block.transactions[i] ≤ block.header.gasLimit := by
  obtain ⟨_, -, happly, -⟩ := runBody_eq_ok.mp ran
  obtain ⟨body, -⟩ := applyBody_steps happly
  obtain ⟨-, fits, -⟩ := applyTransactions_floor_facts pectra body.txsOk
  intro i hi
  have available := fits i hi
  rw [Nat.zero_add] at available
  exact available

/-- From Pectra, each receipt of a body that runs adds between the floor and the gas limit. -/
theorem runBody_cumulativeGasUsed_bounds {chain : BlockChain} {block : Block fork Transaction}
    {result : BodyResult fork}
    -- The call data floor applies from Pectra.
    (pectra : .pectra ≤ fork)
    -- The body of the block runs to `result`.
    (ran : runBody chain block = .ok result) :
    -- Each transaction has a receipt, and a cumulative gas before it, 0 for the first.
    ∀ i (hi : i < block.transactions.length), ∃ prev curr,
      (0 :: result.output.receipts.map (·.2.cumulativeGasUsed))[i]? = some prev ∧
        (result.output.receipts.map (·.2.cumulativeGasUsed))[i]? = some curr ∧
        -- The cumulative gas grows by at least the floor of the transaction.
        prev + transactionGasFloor fork block.transactions[i] ≤ curr ∧
        -- It grows by at most the gas limit of the transaction.
        curr ≤ prev + block.transactions[i].gas.toNat := by
  obtain ⟨_, -, happly, -⟩ := runBody_eq_ok.mp ran
  obtain ⟨body, bodyEq⟩ := applyBody_steps happly
  obtain ⟨-, -, billed⟩ := applyTransactions_floor_facts pectra body.txsOk
  rw [bodyEq]
  exact billed

end EthLib.Execution.Blocks
