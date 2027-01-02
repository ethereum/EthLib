module

public import EthLib.Execution.Blocks.Transition
public import EthLib.Execution.Transactions.Inclusion
public import EthLib.Execution.Transactions.Validity
import EthLib.Execution.Proofs.Blocks.BodyGas
import EthLib.Execution.Proofs.Blocks.Transition
import EthLib.Execution.Proofs.Transactions.Process

/-!
# Pre-execution transaction gas floors from Pectra through Glamsterdam

From Pectra, EIP-7623 bounds gas used from transaction fields alone.

From Glamsterdam, EIP-7976, EIP-7981, EIP-7778, and EIP-8037 bound execution gas too.

Each reservation fits after earlier floors, and each receipt increment meets its floor.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution
open EthLib.Execution.Evm
open EthLib.Execution.Transactions

variable {fork : Fork}

/-- A sender-independent lower bound on the gas a transaction consumes from Pectra onward. -/
def transactionGasFloor (fork : Fork) (tx : Transaction) : Nat :=
  if .glamsterdam ≤ fork then
    (if tx.to.isNone then 24000 else 12000) + 64 * (tx.data.size + accessListBytes tx.accesses)
  else
    21000 + 10 * calldataTokens tx.data

/-- Every transaction floor is at least the fork minimum base gas. -/
private theorem base_le_transactionGasFloor (tx : Transaction) :
    (if .glamsterdam ≤ fork then 12000 else 21000) ≤ transactionGasFloor fork tx := by
  unfold transactionGasFloor
  split
  · split <;> omega
  · omega

/-- The sender-independent floor never exceeds the EIP-7623 call-data floor. -/
private theorem transactionGasFloor_le_calldataFloor (sender : Address) (tx : Transaction) :
    transactionGasFloor fork tx ≤ calldataFloor fork sender tx := by
  change transactionGasFloor fork tx ≤ baseCost fork sender tx +
    (if fork ≥ .glamsterdam then 16 else 10) * floorTokens fork tx.data +
    accessListDataCost fork tx.accesses
  unfold transactionGasFloor
  by_cases glam : .glamsterdam ≤ fork
  · have base : (if tx.to.isNone then 24000 else 12000) ≤ baseCost fork sender tx := by
      rw [baseCost_eq, ite_eq_left glam]
      cases tx.to with
      | none =>
        change 24000 ≤ GasCosts.TX_BASE_COST + GasCosts.CREATE_ACCESS
        decide
      | some target => exact Nat.le_add_right 12000 _
    rw [ite_eq_left glam, accessListDataCost_of_glamsterdam_le glam]
    simp only [floorTokens, GE.ge, glam, ↓reduceIte, GasCosts.TX_DATA_TOKEN_STANDARD]
    omega
  · have early := Nat.lt_of_not_le glam
    rw [ite_eq_right glam, accessListDataCost_of_lt_glamsterdam early,
      baseCost_of_lt_glamsterdam early]
    simp only [floorTokens, GE.ge, glam, ↓reduceIte, GasCosts.TX_BASE, Nat.add_zero,
      Nat.le_refl]

/-- Both charged gas and execution gas cover the transaction floor. -/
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

/-- One transaction step fits its reservation and advances both gas counters by its floor. -/
private theorem step_bounds {env : BlockEnvironment fork} {index : Nat}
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
  have size := base_le_transactionGasFloor (fork := fork) tx
  have positive : 0 < executionCapacity fork tx := by
    simp only [executionCapacity, Bool.false_eq_true, ↓reduceIte, GasCosts.TX_MAX_GAS_LIMIT]
    split at size <;> split <;> omega
  have fits := checks.gasOk
  refine ⟨by omega, Nat.add_le_add_left execution _, Nat.add_le_add_left charged _,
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

/-- Each receipt cumulative gas increment lies between its floor and transaction gas limit. -/
private def ReceiptsWithinFloors (fork : Fork) (start : Nat) (cs : List Nat)
    (txs : List Transaction) : Prop :=
  ∀ i (hi : i < txs.length), ∃ prev curr,
    (start :: cs)[i]? = some prev ∧ cs[i]? = some curr ∧
      prev < curr ∧ prev + transactionGasFloor fork txs[i] ≤ curr ∧
      curr ≤ prev + txs[i].gas.toNat

/-- Extending receipt bounds by one transaction. -/
private theorem receiptsWithinFloors_cons {start next : Nat} {cs : List Nat} {tx : Transaction}
    {txs : List Transaction}
    (charge : start + transactionGasFloor fork tx ≤ next)
    (cap : next ≤ start + tx.gas.toNat)
    (rest : ReceiptsWithinFloors fork next cs txs) :
    ReceiptsWithinFloors fork start (next :: cs) (tx :: txs) := by
  rintro (_ | i) hi
  · have size := base_le_transactionGasFloor (fork := fork) tx
    refine ⟨start, next, rfl, rfl, ?_, charge, cap⟩
    split at size <;> omega
  · exact rest i (Nat.lt_of_succ_lt_succ hi)

/-- Accumulate gas floors, reservations, and receipt bounds across a transaction fold. -/
private theorem scan {env : BlockEnvironment fork}
    {step : BodyOutput fork → Transaction × Nat → Except BlockError (BodyOutput fork)}
    {txs : List Transaction} {n : Nat} {before out : BodyOutput fork}
    -- The call-data floor applies from Pectra onward.
    (pectra : .pectra ≤ fork)
    -- Every transaction runs through the regular transaction handler.
    (regular : ∀ tx ∈ txs, ∀ a k b, step a (tx, k) = .ok b → applyTransaction env k a tx = .ok b)
    -- The fold over the remaining transactions succeeds.
    (run : (txs.zipIdx n).foldlM step before = .ok out) :
    -- Execution gas increases by at least the sum of transaction floors.
    before.gas.execution + (txs.map (transactionGasFloor fork)).sum ≤ out.gas.execution ∧
      -- Cumulative gas used increases by at least the sum of transaction floors.
      before.cumulativeGasUsed + (txs.map (transactionGasFloor fork)).sum ≤
        out.cumulativeGasUsed ∧
      -- Every transaction reservation fits after the preceding floors.
      ReservationsFit fork env.gasLimit before.gas.execution txs ∧
      -- The added receipt gas totals satisfy the per-transaction floor and cap.
      ∃ cs, out.receipts.map (·.2.cumulativeGasUsed) =
        before.receipts.map (·.2.cumulativeGasUsed) ++ cs ∧
        ReceiptsWithinFloors fork before.cumulativeGasUsed cs txs := by
  induction txs generalizing n before with
  | nil =>
    cases run
    refine ⟨Nat.le_refl _, Nat.le_refl _, ?_, [], (List.append_nil _).symm, ?_⟩
    · intro i hi; cases hi
    · intro i hi; cases hi
  | cons tx txs ih =>
    rw [List.zipIdx_cons, List.foldlM_cons] at run
    obtain ⟨mid, one, tail⟩ := bind_ok_iff.mp run
    have applied := regular tx List.mem_cons_self before n mid one
    obtain ⟨fits, execution, paid, cap⟩ := step_bounds pectra applied
    obtain ⟨_, _, added⟩ := applyTransaction_receipts applied
    obtain ⟨execRest, paidRest, fitsRest, cs, counters, billed⟩ :=
      ih (fun x hx => regular x (List.mem_cons_of_mem tx hx)) tail
    rw [List.map_cons, List.sum_cons]
    refine ⟨by omega, by omega, reservationsFit_cons fits execution fitsRest,
      mid.cumulativeGasUsed :: cs, ?_, receiptsWithinFloors_cons paid cap billed⟩
    rw [counters, added, List.map_append, List.append_assoc]
    rfl

/-- Combined gas-floor facts for a successful transaction fold from Pectra through Glamsterdam. -/
private theorem applyTransactions_floor_facts {env : BlockEnvironment fork} {body : BodyState}
    {txs : List Transaction} {out : BodyOutput fork}
    -- The fork lies from Pectra through Glamsterdam.
    (pectra : .pectra ≤ fork) (upto : fork ≤ .glamsterdam)
    -- The block transaction fold succeeds.
    (run : applyTransactions env body txs = .ok out) :
    -- Execution gas covers the sum of the transaction floors.
    (txs.map (transactionGasFloor fork)).sum ≤ out.gas.execution ∧
      -- Cumulative gas used covers the sum of the transaction floors.
      (txs.map (transactionGasFloor fork)).sum ≤ out.cumulativeGasUsed ∧
      -- Each transaction reservation fits after the preceding floors.
      ReservationsFit fork env.gasLimit 0 txs ∧
      -- Every receipt gas increment lies between its floor and gas limit.
      ReceiptsWithinFloors fork 0 (out.receipts.map (·.2.cumulativeGasUsed)) txs := by
  have since := applyTransactions_type_since_le run
  rw [applyTransactions_unfold] at run
  have h := scan (env := env) pectra (run := run) (by
    intro tx mem a k b step
    have early := Nat.le_trans (since tx mem) upto
    have limit := Nat.not_succ_le_self Fork.glamsterdam.ctorIdx
    cases tx <;> solve_by_elim only [step, False.elim, limit, early])
  obtain ⟨execution, paid, fits, cs, counters, billed⟩ := h
  rw [counters]
  simp only [BlockGas.zero, Nat.zero_add] at execution paid
  exact ⟨execution, paid, fits, billed⟩

/-- An accepted block header gas total covers the sum of its transaction gas floors. -/
theorem sum_transactionGasFloor_le_gasUsed {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State.State}
    -- The EIP-7623 floor applies, and the fork is at most Glamsterdam.
    (pectra : .pectra ≤ fork) (upto : fork ≤ .glamsterdam)
    -- The block passes its state transition.
    (accepted : stateTransition chain block checkSeal = .ok post) :
    -- The header gas used is at least the sum of the sender-independent transaction floors.
    (block.transactions.map (transactionGasFloor fork)).sum ≤ block.header.gasUsed := by
  obtain ⟨checked, -⟩ := stateTransition_steps accepted
  obtain ⟨_, -, happly, -⟩ := runBody_eq_ok.mp checked.bodyOk
  obtain ⟨body, bodyEq⟩ := applyBody_steps happly
  have gas := (of_outputChecks checked.outputChecksOk).1
  rw [bodyEq] at gas
  change body.txs.gas.gasUsed = block.header.gasUsed at gas
  obtain ⟨execution, -⟩ := applyTransactions_floor_facts pectra upto body.txsOk
  rw [← gas]
  exact Nat.le_trans execution (Nat.le_max_left _ _)

/-- Each transaction execution reservation fits after all preceding gas floors. -/
theorem stateTransition_executionCapacity_le {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State.State}
    -- The EIP-7623 floor applies, and the fork is at most Glamsterdam.
    (pectra : .pectra ≤ fork) (upto : fork ≤ .glamsterdam)
    -- The block passes its state transition.
    (accepted : stateTransition chain block checkSeal = .ok post) :
    -- For every transaction, the preceding floors plus its reservation fit in the block gas limit.
    ∀ i (hi : i < block.transactions.length),
      ((block.transactions.map (transactionGasFloor fork)).take i).sum +
        executionCapacity fork block.transactions[i] ≤ block.header.gasLimit := by
  obtain ⟨checked, -⟩ := stateTransition_steps accepted
  obtain ⟨_, -, happly, -⟩ := runBody_eq_ok.mp checked.bodyOk
  obtain ⟨body, bodyEq⟩ := applyBody_steps happly
  obtain ⟨-, -, fits, -⟩ := applyTransactions_floor_facts pectra upto body.txsOk
  intro i hi
  have available := fits i hi
  rw [Nat.zero_add] at available
  exact available

/-- Every receipt cumulative gas increment lies between its floor and its transaction gas limit. -/
theorem stateTransition_receipt_gas_bounds {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State.State}
    -- The EIP-7623 floor applies, and the fork is at most Glamsterdam.
    (pectra : .pectra ≤ fork) (upto : fork ≤ .glamsterdam)
    -- The block passes its state transition.
    (accepted : stateTransition chain block checkSeal = .ok post) :
    -- The block body succeeds and produces receipts whose increments satisfy the floor and cap.
    ∃ result, runBody chain block = .ok result ∧
      -- Cumulative gas used covers the sum of the transaction floors.
      (block.transactions.map (transactionGasFloor fork)).sum ≤ result.output.cumulativeGasUsed ∧
      -- Starting from zero, each receipt increment lies between its floor and gas limit.
      ∀ i (hi : i < block.transactions.length), ∃ prev curr,
        (0 :: result.output.receipts.map (·.2.cumulativeGasUsed))[i]? = some prev ∧
          (result.output.receipts.map (·.2.cumulativeGasUsed))[i]? = some curr ∧
          prev < curr ∧
          prev + transactionGasFloor fork block.transactions[i] ≤ curr ∧
          curr ≤ prev + block.transactions[i].gas.toNat := by
  obtain ⟨checked, -⟩ := stateTransition_steps accepted
  obtain ⟨_, -, happly, -⟩ := runBody_eq_ok.mp checked.bodyOk
  obtain ⟨body, bodyEq⟩ := applyBody_steps happly
  obtain ⟨-, paid, -, billed⟩ := applyTransactions_floor_facts pectra upto body.txsOk
  refine ⟨checked.body, checked.bodyOk, ?_⟩
  rw [bodyEq]
  exact ⟨paid, billed⟩

end EthLib.Execution.Blocks
