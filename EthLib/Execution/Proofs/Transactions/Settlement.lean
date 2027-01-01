module

public import EthLib.Base.Proofs.List
public import EthLib.Execution.Proofs.State.Tracker
public import EthLib.Execution.Proofs.Transactions.Validity
public import EthLib.Execution.Transactions.Settlement
import EthLib.Execution.Proofs.State.Frame

/-!
# Proofs: the settlement of the gas of a transaction

The theorems bound the refund, the gas used and the price per gas of a transaction.

They also describe its payments, the gas that a block counts for it, and the purchase of its gas.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base

/-! ## The base fee paid -/

/-- With no rule lifted, a transaction pays at the base fee of its block. -/
@[simp] theorem paidBaseFee_empty {fork : Fork} (env : Evm.BlockEnvironment fork)
    (tx : Transaction) : paidBaseFee env tx = baseFeeOf env := rfl

/-- Without lifted rules, blob gas costs the price of the block. -/
@[simp] theorem paidBlobGasPrice_empty {fork : Fork} (env : Evm.BlockEnvironment fork)
    (tx : Transaction) : paidBlobGasPrice env tx = blobGasPriceOf env := rfl

/-! ## The refund -/

/-- At every fork, the refund amount is the lesser of the cap and the refund counter. -/
theorem gasRefund_eq_min (fork : Fork) (used refundCounter : Nat) :
    gasRefund fork used refundCounter = min (used / maxRefundQuotient fork) refundCounter := by
  unfold gasRefund refundOf
  dsimp only
  split
  · rename_i hZero
    simp [hZero, Refund.amount]
  · split
    · rename_i hBelow
      exact (Nat.min_eq_right (Nat.le_of_lt hBelow)).symm
    · rename_i hNotBelow
      split
      · rename_i hAt
        exact (Nat.min_eq_right (Nat.le_of_eq hAt)).symm
      · exact (Nat.min_eq_left (Nat.le_of_not_gt hNotBelow)).symm

/-- The refund is at most half of the gas used before it. -/
theorem gasRefund_le_half (fork : Fork) (used refundCounter : Nat) :
    gasRefund fork used refundCounter ≤ used / 2 := by
  rw [gasRefund_eq_min]
  unfold maxRefundQuotient
  split
  · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.div_le_div_left (by omega) (by omega))
  · exact Nat.min_le_left _ _

/-- From London, the refund is at most a fifth of the gas used before it. -/
theorem gasRefund_le_fifth {fork : Fork} (hFork : fork ≥ .london) (used refundCounter : Nat) :
    gasRefund fork used refundCounter ≤ used / 5 := by
  simp only [gasRefund_eq_min, maxRefundQuotient, hFork, ↓reduceIte]
  exact Nat.min_le_left _ _

/-- The refund is at most the refund counter. -/
theorem gasRefund_le_counter (fork : Fork) (used refundCounter : Nat) :
    gasRefund fork used refundCounter ≤ refundCounter := by
  rw [gasRefund_eq_min]
  exact Nat.min_le_right _ _

/-- The refund lost to the cap: the refund counter minus the cap, or 0 if the counter fits. -/
theorem sub_gasRefund (fork : Fork) (used refundCounter : Nat) :
    refundCounter - gasRefund fork used refundCounter =
      refundCounter - used / maxRefundQuotient fork := by
  rw [gasRefund_eq_min]
  omega

/-- The whole refund counter is refunded exactly when it fits under the cap. -/
theorem gasRefund_eq_counter_iff (fork : Fork) (used refundCounter : Nat) :
    gasRefund fork used refundCounter = refundCounter ↔
      refundCounter ≤ used / maxRefundQuotient fork := by
  rw [gasRefund_eq_min]
  omega

/-! ## The gas used -/

/-- From Pectra, a transaction uses at least its call data floor. -/
theorem calldataFloor_le_gasUsed {fork : Fork} (hFork : fork ≥ .pectra) (sender : Address)
    (tx : Transaction) (gasLeft refundCounter : Nat) :
    calldataFloor fork sender tx ≤ gasUsed fork sender tx gasLeft refundCounter := by
  simp only [gasUsed, hFork, ↓reduceIte]
  exact Nat.le_max_right _ _

/-- A transaction whose gas limit covers its least gas limit uses at most its gas limit. -/
theorem gasUsed_le_gas {fork : Fork} {sender : Address} {tx : Transaction}
    (hGas : minimumGas fork sender tx ≤ tx.gas.toNat) (gasLeft refundCounter : Nat) :
    gasUsed fork sender tx gasLeft refundCounter ≤ tx.gas.toNat := by
  simp only [gasUsed]
  split
  · rename_i hFork
    have := calldataFloor_le_minimumGas hFork sender tx
    exact Nat.max_le.mpr ⟨by omega, by omega⟩
  · omega

/-- From Pectra, the gas used exceeds the gas limit by the floor minus the limit, or 0.

Before Pectra it never exceeds the limit.

The gas limit check of validity rejects a limit below the floor.

So the gas used of a valid transaction never exceeds its gas limit. -/
theorem gasUsed_sub_gas (fork : Fork) (sender : Address) (tx : Transaction)
    (gasLeft refundCounter : Nat) :
    gasUsed fork sender tx gasLeft refundCounter - tx.gas.toNat =
      if fork ≥ .pectra then calldataFloor fork sender tx - tx.gas.toNat else 0 := by
  simp only [gasUsed]
  split
  · omega
  · omega

/-- The gas used exceeds the gas limit exactly when Pectra applies and the floor exceeds it.

The gas limit check of validity rejects that case. -/
theorem gas_lt_gasUsed_iff (fork : Fork) (sender : Address) (tx : Transaction)
    (gasLeft refundCounter : Nat) :
    tx.gas.toNat < gasUsed fork sender tx gasLeft refundCounter ↔
      fork ≥ .pectra ∧ tx.gas.toNat < calldataFloor fork sender tx := by
  rw [← Nat.sub_pos_iff_lt, gasUsed_sub_gas]
  split
  · rename_i h
    simp only [h, true_and, Nat.sub_pos_iff_lt]
  · rename_i h
    simp only [h, false_and, Nat.lt_irrefl]

/-! ## The price per gas -/

/-- A price per gas from a maximum fee is at most that maximum fee, if it covers the base fee. -/
theorem effectiveGasPrice.feeMarket_le {baseFee maxPriorityFee maxFee : Nat}
    (h : baseFee ≤ maxFee) :
    effectiveGasPrice.feeMarket baseFee maxPriorityFee maxFee ≤ maxFee := by
  unfold effectiveGasPrice.feeMarket
  have := Nat.min_le_right maxPriorityFee (maxFee - baseFee)
  omega

/-- A price per gas from a maximum fee is the base fee plus at most the priority fee. -/
theorem effectiveGasPrice.feeMarket_le_add (baseFee maxPriorityFee maxFee : Nat) :
    effectiveGasPrice.feeMarket baseFee maxPriorityFee maxFee ≤ maxPriorityFee + baseFee := by
  unfold effectiveGasPrice.feeMarket
  have := Nat.min_le_left maxPriorityFee (maxFee - baseFee)
  omega

/-- A price per gas from a maximum fee covers the base fee. -/
theorem effectiveGasPrice.le_feeMarket (baseFee maxPriorityFee maxFee : Nat) :
    baseFee ≤ effectiveGasPrice.feeMarket baseFee maxPriorityFee maxFee := by
  unfold effectiveGasPrice.feeMarket
  omega

/-- The price per gas of a transaction is at most its maximum fee, if that fee covers the base fee.

So a transaction that the block accepts never pays more per gas than it offers. -/
theorem effectiveGasPrice_le_maxFeePerGas {baseFee : Nat} {tx : Transaction}
    (h : baseFee ≤ tx.maxFeePerGas) : effectiveGasPrice baseFee tx ≤ tx.maxFeePerGas := by
  cases tx <;> simp only [effectiveGasPrice, Transaction.maxFeePerGas, Nat.le_refl] at * <;>
    exact effectiveGasPrice.feeMarket_le h

/-- The price per gas of a transaction covers the base fee, if its maximum fee does. -/
theorem le_effectiveGasPrice {baseFee : Nat} {tx : Transaction}
    (h : baseFee ≤ tx.maxFeePerGas) : baseFee ≤ effectiveGasPrice baseFee tx := by
  cases tx <;> simp only [effectiveGasPrice, Transaction.maxFeePerGas] at * <;>
    first | exact h | exact effectiveGasPrice.le_feeMarket _ _ _

/-! ## The payments -/

/-- The wei of the gas limit split exactly into the refund, the priority fee and the burned fee.

The gas limit must cover the least gas limit, and the price per gas must cover the base fee. -/
theorem settlement_conserves {fork : Fork} {sender : Address} {tx : Transaction} {baseFee : Nat}
    (hGas : minimumGas fork sender tx ≤ tx.gas.toNat)
    (hPrice : baseFee ≤ effectiveGasPrice baseFee tx) (gasLeft refundCounter : Nat) :
    let s := settlement fork baseFee sender tx gasLeft refundCounter
    s.senderRefund + s.priorityFee + s.burned = tx.gas.toNat * effectiveGasPrice baseFee tx := by
  have hUsed := gasUsed_le_gas hGas gasLeft refundCounter
  simp only [settlement, priorityFeeOf]
  generalize gasUsed fork sender tx gasLeft refundCounter = used at hUsed
  generalize effectiveGasPrice baseFee tx = price at hPrice
  rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hPrice,
    ← Nat.add_mul, Nat.sub_add_cancel hUsed]

/-- With a base fee of 0, as before London, nothing is burned and the beneficiary gets the price. -/
theorem settlement_zero_baseFee (fork : Fork) (sender : Address) (tx : Transaction)
    (gasLeft refundCounter : Nat) :
    let s := settlement fork 0 sender tx gasLeft refundCounter
    s.burned = 0 ∧ s.priorityFee = s.gasUsed * effectiveGasPrice 0 tx := by
  simp [settlement, priorityFeeOf]

/-- Before London, a block has a base fee of 0. -/
theorem baseFeeOf_of_lt_london {fork : Fork} (hFork : fork < .london)
    (env : Evm.BlockEnvironment fork) : baseFeeOf env = 0 := by
  simp only [baseFeeOf]
  exact dite_eq_right_iff.mpr fun h => absurd h (Nat.not_le.mpr hFork)

/-! ## The beneficiary -/

open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Evm (BlockEnvironment)

/-- A credit of ether fails only for a balance that would overflow at its address. -/
theorem error_creditEther {fork : Fork} {state : TransactionState} {address : Address}
    {amount : Nat} {e : State.StateError} (h : creditEther fork state address amount = .error e) :
    e = .balanceOverflow address := by
  unfold creditEther at h
  split at h
  · exact TransactionState.error_createEther h
  · exact (Except.error.inj h).symm

/-- A successful credit of ether creates the amount, below `2^256`, at its address. -/
theorem creditEther_eq_ok {fork : Fork} {state state' : TransactionState} {address : Address}
    {amount : Nat} (h : creditEther fork state address amount = .ok state') :
    amount < 2 ^ 256 ∧ state.createEther fork address (BitVec.ofNat 256 amount) = .ok state' := by
  unfold creditEther at h
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

/-- The payment of the beneficiary succeeds in one of two ways. -/
theorem payBeneficiary_eq_ok_iff {fork : Fork} {state state' : TransactionState}
    {coinbase : Address} {fee : Nat} :
    -- The payment of the fee to the beneficiary gives `state'` exactly in one of two cases.
    payBeneficiary fork state coinbase fee = .ok state' ↔
      -- Either the fork is Spurious Dragon or later, and before Paris.
      (fork ≥ .spuriousDragon ∧ fork < .paris ∧
          -- The balance of the beneficiary and the fee are both 0.
          (state.getAccount coinbase).balance.toNat + fee = 0 ∧
          -- An empty beneficiary is deleted, and one that is absent or not empty stays as it is.
          state' = if state.accountExistsAndIsEmpty coinbase then state.destroyAccount coinbase
            else state) ∨
        -- Or those conditions on the fork, the balance and the fee do not all hold.
        (¬(fork ≥ .spuriousDragon ∧ fork < .paris ∧
            (state.getAccount coinbase).balance.toNat + fee = 0) ∧
          -- Then the credit of the fee to the beneficiary succeeds with `state'`.
          creditEther fork state coinbase fee = .ok state') := by
  unfold payBeneficiary
  split
  · rename_i hzero
    simp only [Except.ok.injEq, hzero, true_and, not_true_eq_false, false_and, or_false]
    exact eq_comm
  · rename_i hzero
    simp only [hzero, not_false_eq_true, true_and]
    exact ⟨Or.inr, fun h => h.elim (fun ⟨h1, h2, h3, _⟩ => absurd ⟨h1, h2, h3⟩ hzero) id⟩

/-- From Paris, the payment of the beneficiary is a credit of the fee. -/
theorem payBeneficiary_of_paris {fork : Fork} (hfork : .paris ≤ fork) (state : TransactionState)
    (coinbase : Address) (fee : Nat) :
    payBeneficiary fork state coinbase fee = creditEther fork state coinbase fee := by
  unfold payBeneficiary
  exact ite_eq_right_of_eq_false _ _ (eq_false fun h => absurd h.2.1 (Nat.not_lt.mpr hfork))

/-- The settlement of gas succeeds exactly when the refund and the priority fee are paid. -/
theorem settleGas_eq_ok_iff {fork : Fork} {env : BlockEnvironment fork}
    {state state' : TransactionState} {sender : Address} {tx : Transaction}
    {gasLeft refundCounter used : Nat} {lifted : LiftedRules} :
    -- The settlement gives `state'` and the gas used `used` exactly when the facts below hold.
    settleGas env state sender tx gasLeft refundCounter lifted = .ok (state', used) ↔
      -- The amounts `s` are those of the settlement, with the base fee that the transaction pays.
      let s := settlement fork (paidBaseFee env tx lifted) sender tx gasLeft refundCounter
      -- The credit of the refund to the sender succeeds with a state `refunded`.
      ∃ refunded, creditEther fork state sender s.senderRefund = .ok refunded ∧
        -- The payment of the priority fee to the beneficiary then gives `state'`.
        payBeneficiary fork refunded env.coinbase s.priorityFee = .ok state' ∧
        -- The reported gas used is the gas used of the settlement.
        used = s.gasUsed := by
  simp only [settleGas, bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
  exact exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun ⟨_, h, e1, e2⟩ => e1 ▸ e2 ▸ ⟨h, rfl⟩, fun ⟨h, e⟩ => ⟨_, h, rfl, e.symm⟩⟩

/-- Buying gas that succeeds keeps the block state, at every fork and for any lifted rules.

It only raises the nonce of the sender and takes the fee from its balance. -/
theorem blockState_buyGas {fork : Fork} {env : BlockEnvironment fork}
    {state state' : TransactionState} {sender : Address} {tx : Transaction}
    {lifted : LiftedRules} (h : buyGas env state sender tx lifted = .ok state') :
    state'.blockState = state.blockState := by
  unfold buyGas at h
  obtain ⟨bumped, hbumped, h⟩ := bind_ok_iff.mp h
  exact (TransactionState.blockState_modifyState h).trans
    (TransactionState.blockState_incrementNonce hbumped)

/-- The purchase of gas fails only with a short balance of the sender. -/
theorem error_buyGas {fork : Fork} {env : BlockEnvironment fork} {state : TransactionState}
    {sender : Address} {tx : Transaction} {lifted : LiftedRules} {e : State.StateError}
    (h : buyGas env state sender tx lifted = .error e) : e = .insufficientBalance sender := by
  unfold buyGas at h
  obtain ⟨mid, hmid⟩ := TransactionState.incrementNonce_isOk fork state sender
  simp only [hmid, bind, Except.bind] at h
  have h := TransactionState.modifyState_eq_error.mp h
  split at h
  · cases h
  · exact (Except.error.inj h).symm

/-- The settlement of gas fails only for a balance that would overflow. -/
theorem error_settleGas {fork : Fork} {env : BlockEnvironment fork} {state : TransactionState}
    {sender : Address} {tx : Transaction} {gasLeft refund : Nat} {lifted : LiftedRules}
    {e : State.StateError} (h : settleGas env state sender tx gasLeft refund lifted = .error e) :
    ∃ address, e = .balanceOverflow address := by
  unfold settleGas at h
  rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
  · exact ⟨_, error_creditEther h⟩
  rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
  · unfold payBeneficiary at h
    split at h
    · cases h
    · exact ⟨_, error_creditEther h⟩
  · cases h

/-- From Spurious Dragon to Paris, a fee of 0 to an absent beneficiary leaves the state as it is.

So it creates no empty account. -/
theorem payBeneficiary_zero_absent {fork : Fork} (h₁ : fork ≥ .spuriousDragon)
    (h₂ : fork < .paris) {state : TransactionState} {coinbase : Address}
    (hNone : state.getAccountOptional coinbase = none) :
    payBeneficiary fork state coinbase 0 = .ok state := by
  have hBal : (state.getAccount coinbase).balance.toNat + 0 = 0 := by
    simp [TransactionState.getAccount, hNone, State.EMPTY_ACCOUNT]
  have hEmpty : state.accountExistsAndIsEmpty coinbase = false := by
    simp [TransactionState.accountExistsAndIsEmpty, hNone]
  simp only [payBeneficiary, h₁, h₂, hBal, and_self, ↓reduceIte, hEmpty, Bool.false_eq_true]

/-- From Spurious Dragon to Paris, a fee of 0 to an empty beneficiary deletes it.

[EIP-161](https://eips.ethereum.org/EIPS/eip-161#specification) counts such a fee as a touch. -/
theorem payBeneficiary_zero_empty {fork : Fork} (h₁ : fork ≥ .spuriousDragon)
    (h₂ : fork < .paris) {state : TransactionState} {coinbase : Address}
    (hEmpty : state.accountExistsAndIsEmpty coinbase = true) :
    payBeneficiary fork state coinbase 0 = .ok (state.destroyAccount coinbase) ∧
      (state.destroyAccount coinbase).getAccountOptional coinbase = none := by
  have hBal : (state.getAccount coinbase).balance.toNat + 0 = 0 := by
    rw [TransactionState.eq_empty_of_accountExistsAndIsEmpty hEmpty]
    rfl
  refine ⟨?_, TransactionState.getAccountOptional_setAccount_self _ _ _⟩
  simp only [payBeneficiary, h₁, h₂, hBal, and_self, ↓reduceIte, hEmpty]

/-! ## The gas of the run -/

/-- The execution gas and the reservoir split the gas past the intrinsic gas. -/
theorem allocateGas_add (fork : Fork) (tx : Transaction) (intrinsic : Nat)
    (lifted : LiftedRules := {}) :
    (allocateGas fork tx intrinsic lifted).execution +
        (allocateGas fork tx intrinsic lifted).reservoir =
      tx.gas.toNat - intrinsic := by
  unfold allocateGas
  split
  · split <;> simp only <;> omega
  · simp only; omega

/-- Before Glamsterdam, all the gas past the intrinsic gas is execution gas. -/
theorem allocateGas_of_lt {fork : Fork} (hFork : fork < .glamsterdam) (tx : Transaction)
    (intrinsic : Nat) : allocateGas fork tx intrinsic = ⟨tx.gas.toNat - intrinsic, 0⟩ := by
  have : ¬fork ≥ .glamsterdam := Nat.not_le.mpr hFork
  simp only [allocateGas, this, ↓reduceIte]

/-- From Glamsterdam, the execution gas is at most `2^24` minus the intrinsic gas. -/
theorem allocateGas_execution_le {fork : Fork} (hFork : fork ≥ .glamsterdam) (tx : Transaction)
    (intrinsic : Nat) :
    (allocateGas fork tx intrinsic).execution ≤ Evm.GasCosts.TX_MAX_GAS_LIMIT - intrinsic := by
  simp only [allocateGas, hFork, Bool.false_eq_true, ↓reduceIte]
  exact Nat.min_le_left _ _

/-- From Glamsterdam, the reservoir is the gas limit past `2^24`.

The intrinsic gas must be at most `2^24` and at most the gas limit, as the checks ask. -/
theorem allocateGas_reservoir {fork : Fork} (hFork : fork ≥ .glamsterdam) {tx : Transaction}
    {intrinsic : Nat} (hMax : intrinsic ≤ Evm.GasCosts.TX_MAX_GAS_LIMIT)
    (hGas : intrinsic ≤ tx.gas.toNat) :
    (allocateGas fork tx intrinsic).reservoir = tx.gas.toNat - Evm.GasCosts.TX_MAX_GAS_LIMIT := by
  simp only [allocateGas, hFork, Bool.false_eq_true, ↓reduceIte]
  omega

/-! ## The gas of the block -/

/-- Before Glamsterdam, a block counts the gas that the transaction uses, and no state gas. -/
theorem transactionBlockGas_of_lt {fork : Fork} (hFork : fork < .glamsterdam) (sender : Address)
    (tx : Transaction) (gasLeft refundCounter : Nat) (stateGasUsed : Int) :
    transactionBlockGas fork sender tx gasLeft refundCounter stateGasUsed =
      ⟨gasUsed fork sender tx gasLeft refundCounter, 0, calculateTotalBlobGas tx⟩ := by
  have : ¬fork ≥ .glamsterdam := Nat.not_le.mpr hFork
  simp only [transactionBlockGas, this, ↓reduceIte]

/-- From Glamsterdam, a block counts the state gas used, or 0 when it is negative. -/
theorem transactionBlockGas_state {fork : Fork} (hFork : fork ≥ .glamsterdam) (sender : Address)
    (tx : Transaction) (gasLeft refundCounter : Nat) (stateGasUsed : Int) :
    (transactionBlockGas fork sender tx gasLeft refundCounter stateGasUsed).state =
      stateGasUsed.toNat := by
  simp only [transactionBlockGas, hFork, ↓reduceIte]

/-- From Glamsterdam, the execution gas of a transaction in its block is at least its floor. -/
theorem calldataFloor_le_transactionBlockGas {fork : Fork} (hFork : fork ≥ .glamsterdam)
    (sender : Address) (tx : Transaction) (gasLeft refundCounter : Nat) (stateGasUsed : Int) :
    calldataFloor fork sender tx ≤
      (transactionBlockGas fork sender tx gasLeft refundCounter stateGasUsed).execution := by
  simp only [transactionBlockGas, hFork, ↓reduceIte]
  exact Nat.le_max_right _ _

/-- From Glamsterdam, a block counts the gas used before the refund, minus the state gas.

The refund counter does not lower it. -/
theorem sub_le_transactionBlockGas {fork : Fork} (hFork : fork ≥ .glamsterdam)
    (sender : Address) (tx : Transaction) (gasLeft refundCounter : Nat) (stateGasUsed : Int) :
    tx.gas.toNat - gasLeft - stateGasUsed.toNat ≤
      (transactionBlockGas fork sender tx gasLeft refundCounter stateGasUsed).execution := by
  simp only [transactionBlockGas, hFork, ↓reduceIte]
  exact Nat.le_max_left _ _

/-- From Glamsterdam, a block counts at least the gas that the sender pays, minus the state gas. -/
theorem gasUsed_sub_le_transactionBlockGas {fork : Fork} (hFork : fork ≥ .glamsterdam)
    (sender : Address) (tx : Transaction) (gasLeft refundCounter : Nat) (stateGasUsed : Int) :
    gasUsed fork sender tx gasLeft refundCounter - stateGasUsed.toNat ≤
      (transactionBlockGas fork sender tx gasLeft refundCounter stateGasUsed).execution := by
  have hPectra : fork ≥ .pectra := Nat.le_trans (by decide) hFork
  simp only [transactionBlockGas, gasUsed, hFork, hPectra, ↓reduceIte]
  omega

/-- From Glamsterdam, the refund counter changes none of the block counts of a transaction. -/
theorem transactionBlockGas_refundCounter_eq {fork : Fork} (hFork : fork ≥ .glamsterdam)
    (sender : Address) (tx : Transaction) (gasLeft refundCounter refundCounter' : Nat)
    (stateGasUsed : Int) :
    transactionBlockGas fork sender tx gasLeft refundCounter stateGasUsed =
      transactionBlockGas fork sender tx gasLeft refundCounter' stateGasUsed := by
  simp only [transactionBlockGas, hFork, ↓reduceIte]

/-- From Glamsterdam, the execution and state gas of a transaction sum to the larger of two amounts.

The first is the gas used before the refund.

The second is the call data floor plus the state gas, where a negative state gas counts as 0. -/
theorem transactionBlockGas_execution_add_state {fork : Fork} (hFork : fork ≥ .glamsterdam)
    (sender : Address) (tx : Transaction) (gasLeft refundCounter : Nat) (stateGasUsed : Int) :
    (transactionBlockGas fork sender tx gasLeft refundCounter stateGasUsed).execution +
        (transactionBlockGas fork sender tx gasLeft refundCounter stateGasUsed).state =
      max (tx.gas.toNat - gasLeft) (calldataFloor fork sender tx + stateGasUsed.toNat) := by
  simp only [transactionBlockGas, hFork, ↓reduceIte]
  omega

/-- The closed form of the gas by which, from Glamsterdam, the two block counts exceed the paid gas.

It takes the gas used before the refund, the refund granted, the call data floor and the state gas.

Before Glamsterdam the two counts are the paid gas, so the real gap is 0 there.

The counts follow [Integration with EIP-7778][counts] in EIP-8037.

The gas that the sender pays follows [Transaction gas used][paid] there.

[counts]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8037.md#integration-with-eip-7778
[paid]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8037.md#transaction-gas-used -/
def blockGasExcess (used refund floor state : Nat) : Nat :=
  max used (floor + state) - max (used - refund) floor

/-- From Glamsterdam, the two counts together equal the sender's gas plus the excess. -/
theorem transactionBlockGas_eq_gasUsed_add_excess {fork : Fork}
    -- The block counts execution gas before refunds and state gas separately.
    (hFork : .glamsterdam ≤ fork)
    -- The gas left includes the reservoir, and the refund counter is still uncapped.
    (sender : Address) (tx : Transaction) (gasLeft refundCounter : Nat) (stateGasUsed : Int) :
    -- The two counts and the gas used before the refund and the floor.
    let counts := transactionBlockGas fork sender tx gasLeft refundCounter stateGasUsed
    let used := tx.gas.toNat - gasLeft
    -- The sender gets the refund of the fork back, and the floor can mask that refund.
    counts.execution + counts.state = gasUsed fork sender tx gasLeft refundCounter +
      blockGasExcess used (gasRefund fork used refundCounter) (calldataFloor fork sender tx)
        stateGasUsed.toNat := by
  have hLondon : .london ≤ fork := Nat.le_trans (by decide) hFork
  have hPectra : .pectra ≤ fork := Nat.le_trans (by decide) hFork
  dsimp only
  rw [transactionBlockGas_execution_add_state hFork]
  simp only [gasUsed, gasRefund_eq_min, maxRefundQuotient, hLondon, hPectra, ↓reduceIte,
    blockGasExcess]
  omega

/-- With no state gas, as before Glamsterdam, the gas used in the header is the execution gas. -/
theorem BlockGas.gasUsed_of_state_eq_zero {counts : BlockGas} (h : counts.state = 0) :
    counts.gasUsed = counts.execution := by
  simp [BlockGas.gasUsed, h]

/-- The execution gas of some parts of a block together is the sum of theirs. -/
theorem BlockGas.sum_execution (parts : List BlockGas) :
    (BlockGas.sum parts).execution = (parts.map (·.execution)).sum := by
  induction parts with
  | nil => rfl
  | cons p rest ih => simp [BlockGas.sum, BlockGas.add, ← ih]

/-- The state gas of some parts of a block together is the sum of theirs. -/
theorem BlockGas.sum_state (parts : List BlockGas) :
    (BlockGas.sum parts).state = (parts.map (·.state)).sum := by
  induction parts with
  | nil => rfl
  | cons p rest ih => simp [BlockGas.sum, BlockGas.add, ← ih]

/-- The gas used in the header of some parts together is the larger of their two summed counts. -/
theorem BlockGas.gasUsed_sum_eq_max (parts : List BlockGas) :
    (BlockGas.sum parts).gasUsed =
      max (parts.map (·.execution)).sum (parts.map (·.state)).sum := by
  rw [BlockGas.gasUsed, BlockGas.sum_execution, BlockGas.sum_state]

/-- With no state gas in any part, the gas used in the header is the sum of the gas of the parts. -/
theorem BlockGas.gasUsed_sum {parts : List BlockGas} (h : ∀ p ∈ parts, p.state = 0) :
    (BlockGas.sum parts).gasUsed = (parts.map (·.execution)).sum := by
  have hState : (parts.map (·.state)).sum = 0 := by
    simpa [List.sum_eq_zero_iff_forall_eq_nat] using h
  rw [BlockGas.gasUsed_sum_eq_max, hState, Nat.max_zero]

/-- The larger count of one part is its execution gas plus the state gas above it. -/
theorem BlockGas.gasUsed_eq_execution_add (counts : BlockGas) :
    counts.gasUsed = counts.execution + (counts.state - counts.execution) := by
  simp only [BlockGas.gasUsed]
  omega

/-- The larger count of one part is its state gas plus the execution gas above it. -/
theorem BlockGas.gasUsed_eq_state_add (counts : BlockGas) :
    counts.gasUsed = counts.state + (counts.execution - counts.state) := by
  simp only [BlockGas.gasUsed]
  omega

/-- The gas used in the header of some parts is at most the sum of the larger count of each. -/
theorem BlockGas.gasUsed_sum_le_sum_gasUsed (parts : List BlockGas) :
    (BlockGas.sum parts).gasUsed ≤ (parts.map BlockGas.gasUsed).sum := by
  rw [BlockGas.gasUsed_sum_eq_max]
  exact Nat.max_le.mpr ⟨sum_map_le_sum_map fun _ _ => Nat.le_max_left _ _,
    sum_map_le_sum_map fun _ _ => Nat.le_max_right _ _⟩

/-- Adding the larger count of each part overcounts the block by the smaller of two totals.

One total adds the execution gas above the state gas in each part, the other the reverse. -/
theorem BlockGas.sum_gasUsed_eq_gasUsed_sum_add (parts : List BlockGas) :
    (parts.map BlockGas.gasUsed).sum = (BlockGas.sum parts).gasUsed +
      min (parts.map fun p => p.execution - p.state).sum
        (parts.map fun p => p.state - p.execution).sum := by
  have hExecution : (parts.map BlockGas.gasUsed).sum =
      (parts.map (·.execution)).sum + (parts.map fun p => p.state - p.execution).sum := by
    rw [← sum_map_add]
    exact congrArg _ (List.map_congr_left fun p _ => BlockGas.gasUsed_eq_execution_add p)
  have hState : (parts.map BlockGas.gasUsed).sum =
      (parts.map (·.state)).sum + (parts.map fun p => p.execution - p.state).sum := by
    rw [← sum_map_add]
    exact congrArg _ (List.map_congr_left fun p _ => BlockGas.gasUsed_eq_state_add p)
  rw [BlockGas.gasUsed_sum_eq_max]
  omega

/-- The larger counts of the parts add to that of the block iff one count leads in every part.

The leading count is the same in every part, and a tie counts for either. -/
theorem BlockGas.sum_gasUsed_eq_gasUsed_sum_iff (parts : List BlockGas) :
    (parts.map BlockGas.gasUsed).sum = (BlockGas.sum parts).gasUsed ↔
      (∀ p ∈ parts, p.execution ≤ p.state) ∨ (∀ p ∈ parts, p.state ≤ p.execution) := by
  have hExcess := BlockGas.sum_gasUsed_eq_gasUsed_sum_add parts
  have hZero (f : BlockGas → Nat) : (parts.map f).sum = 0 ↔ ∀ p ∈ parts, f p = 0 := by
    simp [List.sum_eq_zero_iff_forall_eq_nat]
  have hExecutionZero := hZero fun p => p.execution - p.state
  have hStateZero := hZero fun p => p.state - p.execution
  simp only [Nat.sub_eq_zero_iff_le] at hExecutionZero hStateZero
  rw [← hExecutionZero, ← hStateZero]
  omega

/-! ## The changes to the state -/

/-- An amount below `2^256` is created as ether at the address. -/
theorem creditEther_of_lt {fork : Fork} {state : TransactionState} {address : Address}
    {amount : Nat} (h : amount < 2 ^ 256) :
    creditEther fork state address amount =
      state.createEther fork address (BitVec.ofNat 256 amount) := by
  simp only [creditEther, h, ↓reduceIte]

/-- Crediting an amount of at least `2^256` fails as an overflow of the balance. -/
theorem creditEther_of_le {fork : Fork} {state : TransactionState} {address : Address}
    {amount : Nat} (h : 2 ^ 256 ≤ amount) :
    creditEther fork state address amount = .error (.balanceOverflow address) := by
  simp only [creditEther, Nat.not_lt.mpr h, ↓reduceIte]

/-- A successful credit adds the amount to the balance of the address, and to no other. -/
theorem creditEther_balance {fork : Fork} {state state' : TransactionState}
    {target : Address} {amount : Nat} (h : creditEther fork state target amount = .ok state')
    (address : Address) :
    amount < 2 ^ 256 ∧ (state'.getAccount address).balance.toNat =
      (state.getAccount address).balance.toNat + (if target = address then amount else 0) := by
  obtain ⟨hlt, hc⟩ := creditEther_eq_ok h
  refine ⟨hlt, ?_⟩
  have := (TransactionState.getAccount_createEther hc address).1
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using this

/-- Settling the gas reports the gas used that the settlement counts. -/
theorem settleGas_gasUsed {fork : Fork} {env : Evm.BlockEnvironment fork}
    {state state' : TransactionState} {sender : Address} {tx : Transaction}
    {gasLeft refundCounter used : Nat}
    (h : settleGas env state sender tx gasLeft refundCounter = .ok (state', used)) :
    used = gasUsed fork sender tx gasLeft refundCounter := by
  obtain ⟨-, -, -, rfl⟩ := settleGas_eq_ok_iff.mp h
  rfl

/-- Buying the gas adds one to the nonce of the sender and takes just the fee from its balance. -/
theorem buyGas_sender {fork : Fork} {env : Evm.BlockEnvironment fork}
    {state state' : TransactionState} {sender : Address} {tx : Transaction} {fee : Nat}
    -- The fee is the gas limit at the effective gas price, plus the blob gas at its price.
    (hfee : fee = tx.gas.toNat * effectiveGasPrice (baseFeeOf env) tx +
      calculateTotalBlobGas tx * blobGasPriceOf env)
    -- The sender buys the gas, which gives `state'`.
    (h : buyGas env state sender tx = .ok state') :
    -- The sender holds the fee before the purchase.
    fee ≤ (state.getAccount sender).balance.toNat ∧
      -- Its balance after the purchase is its balance before, less the fee.
      (state'.getAccount sender).balance.toNat = (state.getAccount sender).balance.toNat - fee ∧
      -- Its nonce goes up by one.
      (state'.getAccount sender).nonce = (state.getAccount sender).nonce + 1 := by
  subst hfee
  unfold buyGas at h
  rw [paidBaseFee_empty, paidBlobGasPrice_empty] at h
  obtain ⟨mid, hmid⟩ := TransactionState.incrementNonce_isOk fork state sender
  simp only [hmid, bind, Except.bind] at h
  obtain ⟨hself, -⟩ := TransactionState.getAccount_incrementNonce hmid
  obtain ⟨account, hf, hread, -⟩ := TransactionState.modifyState_eq_ok h
  rw [hself] at hf
  dsimp only at hf
  split at hf
  · rename_i hle
    cases hf
    refine ⟨hle, ?_, ?_⟩
    · rw [hread]
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (state.getAccount sender).balance.isLt)
    · rw [hread]
  · cases hf

/-- A sender that does not hold the fee cannot buy the gas. -/
theorem buyGas_of_lt {fork : Fork} {env : Evm.BlockEnvironment fork}
    {state : TransactionState} {sender : Address} {tx : Transaction}
    (h : (state.getAccount sender).balance.toNat <
      tx.gas.toNat * effectiveGasPrice (baseFeeOf env) tx +
        calculateTotalBlobGas tx * blobGasPriceOf env) :
    buyGas env state sender tx = .error (.insufficientBalance sender) := by
  unfold buyGas
  rw [paidBaseFee_empty, paidBlobGasPrice_empty]
  obtain ⟨mid, hmid⟩ := TransactionState.incrementNonce_isOk fork state sender
  obtain ⟨hself, -⟩ := TransactionState.getAccount_incrementNonce hmid
  have hbal : (mid.getAccount sender).balance = (state.getAccount sender).balance := by
    rw [hself]
  have hnle : ¬ (tx.gas.toNat * effectiveGasPrice (baseFeeOf env) tx +
      calculateTotalBlobGas tx * blobGasPriceOf env ≤ (mid.getAccount sender).balance.toNat) := by
    rw [hbal]
    exact Nat.not_le.mpr h
  simp only [hmid, bind, Except.bind, TransactionState.modifyState,
    TransactionState.getAccount_recordAccountRead, hnle, ↓reduceIte]

end EthLib.Execution.Transactions
