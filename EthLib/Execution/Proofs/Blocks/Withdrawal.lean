module

public import EthLib.Execution.Proofs.Blocks.WithdrawalCodec
public import EthLib.Execution.Proofs.State.Tracker

/-!
# Proofs: withdrawals

After the withdrawals of a block, each account holds its balance plus the wei withdrawn to it.

Its nonce and its code stay the same.

The withdrawals of a block succeed exactly when no balance would reach `2^256`.

From Paris, a recipient has an account afterwards unless it ends empty.

Every other address keeps its account or its absence.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.State

/-- The wei that a list of withdrawals gives an address: the sum of its amounts, times `10^9`. -/
def withdrawnTo (withdrawals : List Withdrawal) (address : Address) : Nat :=
  ((withdrawals.filter (·.address = address)).map (·.amount.toNat)).sum * GWEI_TO_WEI

/-- The amount of a withdrawal in wei is below `2^256`, since its amount in Gwei is below `2^64`. -/
theorem toNat_withdrawalWei (amount : UInt64) :
    (BitVec.ofNat 256 (amount.toNat * GWEI_TO_WEI)).toNat = amount.toNat * GWEI_TO_WEI := by
  have hlt : amount.toNat * GWEI_TO_WEI < 2 ^ 64 * GWEI_TO_WEI :=
    Nat.mul_lt_mul_of_pos_right amount.toNat_lt (by decide)
  have hle : 2 ^ 64 * GWEI_TO_WEI ≤ 2 ^ 256 := by decide
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hle)]

/-- The wei of a list with one more withdrawal in front. -/
theorem withdrawnTo_cons (w : Withdrawal) (rest : List Withdrawal) (address : Address) :
    withdrawnTo (w :: rest) address =
      (if w.address = address then w.amount.toNat * GWEI_TO_WEI else 0) +
        withdrawnTo rest address := by
  by_cases hsame : w.address = address <;>
    simp [withdrawnTo, hsame, Nat.add_mul]

/-- The wei that the withdrawals give an address is the sum of the wei of each withdrawal. -/
private theorem withdrawnTo_eq_sum (withdrawals : List Withdrawal) (address : Address) :
    withdrawnTo withdrawals address =
      ((withdrawals.filter (·.address = address)).map
        fun w => (BitVec.ofNat 256 (w.amount.toNat * GWEI_TO_WEI)).toNat).sum := by
  induction withdrawals with
  | nil => simp [withdrawnTo]
  | cons w rest ih =>
    rw [withdrawnTo_cons, ih]
    by_cases hsame : w.address = address
    · simp only [hsame, ↓reduceIte, List.filter_cons, decide_true, List.map_cons, List.sum_cons,
        toNat_withdrawalWei]
    · simp [hsame]

/-- After the withdrawals of a block, each account holds its balance plus its withdrawn wei.

Its nonce and its code hash stay the same, and an address with no withdrawal keeps its balance. -/
theorem getAccount_processWithdrawals {fork : Fork} {block block' : BlockState}
    {withdrawals : List Withdrawal} (h : processWithdrawals fork block withdrawals = .ok block')
    (address : Address) :
    ((TransactionState.ofBlock block').getAccount address).balance.toNat =
        ((TransactionState.ofBlock block).getAccount address).balance.toNat +
          withdrawnTo withdrawals address ∧
      ((TransactionState.ofBlock block').getAccount address).nonce =
        ((TransactionState.ofBlock block).getAccount address).nonce ∧
      ((TransactionState.ofBlock block').getAccount address).codeHash =
        ((TransactionState.ofBlock block).getAccount address).codeHash := by
  simp only [processWithdrawals, withdrawalState, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i tx htx
    cases h
    -- The block after the withdrawals reads its accounts as the last step does.
    rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock, withdrawnTo_eq_sum]
    exact TransactionState.getAccount_foldlM_createEther _ _ withdrawals htx address

/-- The withdrawals of a block succeed exactly when each balance stays below `2^256`.

The balance of an address counts every wei that the withdrawals give it. -/
theorem processWithdrawals_isOk_iff {fork : Fork} {block : BlockState}
    {withdrawals : List Withdrawal} :
    (∃ block', processWithdrawals fork block withdrawals = .ok block') ↔
      ∀ address, ((TransactionState.ofBlock block).getAccount address).balance.toNat +
        withdrawnTo withdrawals address < 2 ^ 256 := by
  simp only [withdrawnTo_eq_sum]
  rw [← TransactionState.foldlM_createEther_isOk_iff (fork := fork) (·.address)
    (fun w => BitVec.ofNat 256 (w.amount.toNat * GWEI_TO_WEI)) withdrawals]
  simp only [processWithdrawals, withdrawalState, bind, Except.bind, pure, Except.pure]
  split <;> simp_all

/-- A failure reports an address whose balance with all its withdrawals reaches `2^256`. -/
theorem balanceOverflow_of_processWithdrawals_eq_error {fork : Fork} {block : BlockState}
    {withdrawals : List Withdrawal} {error : StateError}
    (h : processWithdrawals fork block withdrawals = .error error) :
    ∃ address, error = .balanceOverflow address ∧
      2 ^ 256 ≤ ((TransactionState.ofBlock block).getAccount address).balance.toNat +
        withdrawnTo withdrawals address := by
  simp only [processWithdrawals, withdrawalState, bind, Except.bind, pure, Except.pure] at h
  split at h
  · rename_i hfold
    cases h
    simp only [withdrawnTo_eq_sum]
    exact TransactionState.error_foldlM_createEther _ _ withdrawals hfold
  · cases h

/-- When the withdrawals succeed and give an address no wei, it reads the same account afterwards.

A missing account reads as the empty account. -/
theorem getAccount_processWithdrawals_of_withdrawnTo_eq_zero {fork : Fork}
    {block block' : BlockState} {withdrawals : List Withdrawal} {address : Address}
    (h : processWithdrawals fork block withdrawals = .ok block')
    (hzero : withdrawnTo withdrawals address = 0) :
    (TransactionState.ofBlock block').getAccount address =
      (TransactionState.ofBlock block).getAccount address := by
  obtain ⟨hbalance, hnonce, hcode⟩ := getAccount_processWithdrawals h address
  rw [hzero, Nat.add_zero] at hbalance
  cases haccount : (TransactionState.ofBlock block').getAccount address
  cases haccount' : (TransactionState.ofBlock block).getAccount address
  simp only [haccount, haccount'] at hbalance hnonce hcode
  simp only [Account.mk.injEq]
  exact ⟨hnonce, BitVec.eq_of_toNat_eq hbalance, hcode⟩

/-- Successful withdrawals keep the account, or its absence, at every address that none names. -/
theorem getAccountOptional_processWithdrawals_of_not_mem {fork : Fork}
    {block block' : BlockState} {withdrawals : List Withdrawal} {address : Address}
    (h : processWithdrawals fork block withdrawals = .ok block')
    (hnot : address ∉ withdrawals.map (·.address)) :
    (TransactionState.ofBlock block').getAccountOptional address =
      (TransactionState.ofBlock block).getAccountOptional address := by
  simp only [processWithdrawals, withdrawalState, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i tx hfold
    cases h
    rw [TransactionState.getAccountOptional_ofBlock_incorporateTxIntoBlock]
    exact TransactionState.getAccountOptional_foldlM_createEther_of_not_mem _ _ withdrawals hnot
      hfold

/-- Successful withdrawals keep whether an account exists at every address that none names. -/
theorem accountExists_processWithdrawals_of_not_mem {fork : Fork}
    {block block' : BlockState} {withdrawals : List Withdrawal} {address : Address}
    (h : processWithdrawals fork block withdrawals = .ok block')
    (hnot : address ∉ withdrawals.map (·.address)) :
    (TransactionState.ofBlock block').accountExists address =
      (TransactionState.ofBlock block).accountExists address := by
  unfold TransactionState.accountExists
  rw [getAccountOptional_processWithdrawals_of_not_mem h hnot]

/-- From Paris, a recipient has an account afterwards exactly when it was nonempty or gets wei. -/
theorem accountExists_processWithdrawals_iff_of_mem {fork : Fork} (hfork : fork ≥ .paris)
    {block block' : BlockState} {withdrawals : List Withdrawal} {address : Address}
    (h : processWithdrawals fork block withdrawals = .ok block')
    (hmem : address ∈ withdrawals.map (·.address)) :
    (TransactionState.ofBlock block').accountExists address = true ↔
      (TransactionState.ofBlock block).getAccount address ≠ EMPTY_ACCOUNT ∨
        0 < withdrawnTo withdrawals address := by
  -- No empty account is left at the recipient.
  have hpruned : (TransactionState.ofBlock block').accountExistsAndIsEmpty address = false := by
    simp only [processWithdrawals, withdrawalState, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i tx hfold
      cases h
      unfold TransactionState.accountExistsAndIsEmpty
      rw [TransactionState.getAccountOptional_ofBlock_incorporateTxIntoBlock]
      exact TransactionState.accountExistsAndIsEmpty_foldlM_createEther hfork _ _ withdrawals
        hmem hfold
  rw [TransactionState.accountExists_iff_getAccount_ne_empty hpruned]
  by_cases hzero : withdrawnTo withdrawals address = 0
  · rw [getAccount_processWithdrawals_of_withdrawnTo_eq_zero h hzero]
    simp only [hzero, Nat.lt_irrefl, or_false]
  · -- The balance afterwards is positive, so the account is not the empty one.
    refine ⟨fun _ => Or.inr (Nat.pos_of_ne_zero hzero), fun _ hempty => ?_⟩
    have hbalance := (getAccount_processWithdrawals h address).1
    have hzeroBalance : EMPTY_ACCOUNT.balance.toNat = 0 := rfl
    rw [hempty, hzeroBalance] at hbalance
    omega

end EthLib.Execution.Blocks
