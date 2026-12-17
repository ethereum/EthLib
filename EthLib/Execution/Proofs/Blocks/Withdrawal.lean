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

/-- The wei that a list gives an address, split into its first withdrawal and the rest. -/
theorem withdrawnTo_cons (w : Withdrawal) (rest : List Withdrawal) (address : Address) :
    -- Left: the wei that the whole list gives the address.
    withdrawnTo (w :: rest) address =
      -- Right: the amount of the first withdrawal in wei, if it pays this address, else 0.
      (if w.address = address then w.amount.toNat * GWEI_TO_WEI else 0) +
        -- Plus the wei that the rest of the list gives the address.
        withdrawnTo rest address := by
  -- Whether the first withdrawal pays the address decides if its amount joins the sum.
  by_cases hsame : w.address = address <;>
    simp [withdrawnTo, hsame, Nat.add_mul]

/-- The wei that a list gives an address does not depend on the order of the list. -/
theorem withdrawnTo_perm {withdrawals withdrawals' : List Withdrawal}
    -- The two lists hold the same withdrawals, in some order.
    (hperm : withdrawals.Perm withdrawals') (address : Address) :
    -- The address gets the same wei from both lists.
    withdrawnTo withdrawals address = withdrawnTo withdrawals' address := by
  -- A sum over the withdrawals to the address is the same in any order.
  unfold withdrawnTo
  rw [List.Perm.sum_nat ((hperm.filter _).map _)]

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

/-- After successful withdrawals, each account gains its wei and keeps its nonce and code hash. -/
theorem getAccount_processWithdrawals {fork : Fork} {block block' : BlockState}
    {withdrawals : List Withdrawal}
    -- The withdrawals succeed, from the block state `block` to `block'`.
    (h : processWithdrawals fork block withdrawals = .ok block')
    (address : Address) :
    -- The balance afterwards is the balance before plus the wei withdrawn to the address.
    ((TransactionState.ofBlock block').getAccount address).balance.toNat =
        ((TransactionState.ofBlock block).getAccount address).balance.toNat +
          withdrawnTo withdrawals address ∧
      -- The nonce stays the same.
      ((TransactionState.ofBlock block').getAccount address).nonce =
        ((TransactionState.ofBlock block).getAccount address).nonce ∧
      -- The code hash stays the same.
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

/-- The withdrawals of a block succeed exactly when each balance stays below `2^256`. -/
theorem processWithdrawals_isOk_iff {fork : Fork} {block : BlockState}
    {withdrawals : List Withdrawal} :
    -- Left: the withdrawals succeed.
    (∃ block', processWithdrawals fork block withdrawals = .ok block') ↔
      -- Right: at every address, the balance plus all the wei withdrawn to it is below `2^256`.
      ∀ address, ((TransactionState.ofBlock block).getAccount address).balance.toNat +
        withdrawnTo withdrawals address < 2 ^ 256 := by
  simp only [withdrawnTo_eq_sum]
  rw [← TransactionState.foldlM_createEther_isOk_iff (fork := fork) (·.address)
    (fun w => BitVec.ofNat 256 (w.amount.toNat * GWEI_TO_WEI)) withdrawals]
  simp only [processWithdrawals, withdrawalState, bind, Except.bind, pure, Except.pure]
  split <;> simp_all

/-- The withdrawals give a transaction state exactly when each balance stays below `2^256`. -/
theorem withdrawalState_isOk_iff {fork : Fork} {block : BlockState}
    {withdrawals : List Withdrawal} :
    -- Left: the withdrawals succeed, with some state after them.
    (∃ tx, withdrawalState fork block withdrawals = .ok tx) ↔
      -- Right: at every address, the balance plus all the wei withdrawn to it is below `2^256`.
      ∀ address, ((TransactionState.ofBlock block).getAccount address).balance.toNat +
        withdrawnTo withdrawals address < 2 ^ 256 := by
  -- The block state after the withdrawals comes from their state without a further check.
  rw [← processWithdrawals_isOk_iff (fork := fork)]
  simp only [processWithdrawals, bind, Except.bind, pure, Except.pure]
  cases withdrawalState fork block withdrawals <;> simp

/-- A failure reports an address whose balance with all its withdrawals reaches `2^256`. -/
theorem balanceOverflow_of_processWithdrawals_eq_error {fork : Fork} {block : BlockState}
    {withdrawals : List Withdrawal} {error : StateError}
    -- The withdrawals fail with `error`.
    (h : processWithdrawals fork block withdrawals = .error error) :
    -- The error is a balance overflow, and names an address.
    ∃ address, error = .balanceOverflow address ∧
      -- At that address, the balance plus all the wei withdrawn to it reaches `2^256`.
      2 ^ 256 ≤ ((TransactionState.ofBlock block).getAccount address).balance.toNat +
        withdrawnTo withdrawals address := by
  simp only [processWithdrawals, withdrawalState, bind, Except.bind, pure, Except.pure] at h
  split at h
  · rename_i hfold
    cases h
    simp only [withdrawnTo_eq_sum]
    exact TransactionState.error_foldlM_createEther _ _ withdrawals hfold
  · cases h

/-- When the withdrawals succeed, an address that they give no wei reads the same account. -/
theorem getAccount_processWithdrawals_of_withdrawnTo_eq_zero {fork : Fork}
    {block block' : BlockState} {withdrawals : List Withdrawal} {address : Address}
    -- The withdrawals succeed.
    (h : processWithdrawals fork block withdrawals = .ok block')
    -- They give the address 0 wei: no withdrawal names it, or each one that does has amount 0.
    (hzero : withdrawnTo withdrawals address = 0) :
    -- The account read there is the same, where a missing account reads as the empty one.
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
    -- The withdrawals succeed.
    (h : processWithdrawals fork block withdrawals = .ok block')
    -- No withdrawal names the address.
    (hnot : address ∉ withdrawals.map (·.address)) :
    -- The account there, or its absence, is the same afterwards.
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

/-- From Paris, a recipient has an account afterwards exactly when it was nonempty or gets wei. -/
theorem accountExists_processWithdrawals_iff_of_mem {fork : Fork}
    -- From Paris, where EIP-7523 deletes at once an account that a change leaves empty.
    (hfork : fork ≥ .paris)
    {block block' : BlockState} {withdrawals : List Withdrawal} {address : Address}
    -- The withdrawals succeed.
    (h : processWithdrawals fork block withdrawals = .ok block')
    -- Some withdrawal names the address.
    (hmem : address ∈ withdrawals.map (·.address)) :
    -- Left: the address has an account afterwards.
    (TransactionState.ofBlock block').accountExists address = true ↔
      -- Right: its account before was not the empty one,
      (TransactionState.ofBlock block).getAccount address ≠ EMPTY_ACCOUNT ∨
        -- or the withdrawals give it some wei.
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

/-- Whether the withdrawals of a block succeed does not depend on their order. -/
theorem processWithdrawals_isOk_iff_of_perm {fork : Fork} {block : BlockState}
    {withdrawals withdrawals' : List Withdrawal}
    -- The two lists hold the same withdrawals, in some order.
    (hperm : withdrawals.Perm withdrawals') :
    -- Left: the withdrawals succeed in the first order.
    (∃ block', processWithdrawals fork block withdrawals = .ok block') ↔
      -- Right: they succeed in the second order.
      ∃ block', processWithdrawals fork block withdrawals' = .ok block' := by
  -- Success depends only on the wei that each address gets, a sum.
  simp only [processWithdrawals_isOk_iff, withdrawnTo_perm hperm]

/-- Successful withdrawals in two orders give each address the same account, absent read as empty.

The error that a failure reports can depend on the order. -/
theorem getAccount_processWithdrawals_of_perm {fork : Fork} {block block₁ block₂ : BlockState}
    {withdrawals withdrawals' : List Withdrawal}
    -- The two lists hold the same withdrawals, in some order.
    (hperm : withdrawals.Perm withdrawals')
    -- The withdrawals succeed in the first order.
    (h₁ : processWithdrawals fork block withdrawals = .ok block₁)
    -- They succeed in the second order.
    (h₂ : processWithdrawals fork block withdrawals' = .ok block₂) (address : Address) :
    -- The account read at the address is the same after both.
    (TransactionState.ofBlock block₁).getAccount address =
      (TransactionState.ofBlock block₂).getAccount address := by
  -- After each order, the balance gains the same wei, and the nonce and code hash stay.
  obtain ⟨hbalance₁, hnonce₁, hcode₁⟩ := getAccount_processWithdrawals h₁ address
  obtain ⟨hbalance₂, hnonce₂, hcode₂⟩ := getAccount_processWithdrawals h₂ address
  rw [withdrawnTo_perm hperm, ← hbalance₂] at hbalance₁
  -- So the two accounts agree field by field.
  cases haccount₁ : (TransactionState.ofBlock block₁).getAccount address
  cases haccount₂ : (TransactionState.ofBlock block₂).getAccount address
  simp only [haccount₁, haccount₂] at hbalance₁ hnonce₁ hcode₁ hnonce₂ hcode₂
  simp only [Account.mk.injEq]
  exact ⟨hnonce₁.trans hnonce₂.symm, BitVec.eq_of_toNat_eq hbalance₁, hcode₁.trans hcode₂.symm⟩

/-- From Paris, successful withdrawals in two orders leave each address the same account or none. -/
theorem getAccountOptional_processWithdrawals_of_perm {fork : Fork}
    -- From Paris, where EIP-7523 deletes at once an account that a change leaves empty.
    (hfork : fork ≥ .paris)
    {block block₁ block₂ : BlockState} {withdrawals withdrawals' : List Withdrawal}
    -- The two lists hold the same withdrawals, in some order.
    (hperm : withdrawals.Perm withdrawals')
    -- The withdrawals succeed in the first order.
    (h₁ : processWithdrawals fork block withdrawals = .ok block₁)
    -- They succeed in the second order.
    (h₂ : processWithdrawals fork block withdrawals' = .ok block₂) (address : Address) :
    -- The account at the address, or its absence, is the same after both.
    (TransactionState.ofBlock block₁).getAccountOptional address =
      (TransactionState.ofBlock block₂).getAccountOptional address := by
  by_cases hmem : address ∈ withdrawals.map (·.address)
  -- A named address: it exists after both orders or after neither, with the same account.
  · have hmem' : address ∈ withdrawals'.map (·.address) := (hperm.map _).mem_iff.mp hmem
    have hexists₁ := accountExists_processWithdrawals_iff_of_mem hfork h₁ hmem
    have hexists₂ := accountExists_processWithdrawals_iff_of_mem hfork h₂ hmem'
    rw [← withdrawnTo_perm hperm address] at hexists₂
    have hexists := hexists₁.trans hexists₂.symm
    have hget := getAccount_processWithdrawals_of_perm hperm h₁ h₂ address
    unfold TransactionState.accountExists at hexists
    unfold TransactionState.getAccount at hget
    cases ho₁ : (TransactionState.ofBlock block₁).getAccountOptional address <;>
      cases ho₂ : (TransactionState.ofBlock block₂).getAccountOptional address <;>
      simp_all
  -- An address that no withdrawal names keeps its account, or its absence, in both orders.
  · have hnot' : address ∉ withdrawals'.map (·.address) := fun h =>
      hmem ((hperm.map _).mem_iff.mpr h)
    rw [getAccountOptional_processWithdrawals_of_not_mem h₁ hmem,
      getAccountOptional_processWithdrawals_of_not_mem h₂ hnot']

/-- Withdrawals applied in order add their addresses, and no other, to the account reads. -/
private theorem mem_accountReads_foldlM_createEther {fork : Fork} (withdrawals : List Withdrawal)
    {address : Address} :
    ∀ {tx tx' : TransactionState},
      withdrawals.foldlM (fun tx w =>
        tx.createEther fork w.address (BitVec.ofNat 256 (w.amount.toNat * GWEI_TO_WEI))) tx =
          .ok tx' →
      (address ∈ tx'.accountReads ↔
        address ∈ tx.accountReads ∨ address ∈ withdrawals.map (·.address)) := by
  induction withdrawals with
  | nil =>
    intro tx tx' h
    cases h
    simp
  | cons w rest ih =>
    intro tx tx' h
    rw [List.foldlM_cons] at h
    cases hmid : tx.createEther fork w.address
        (BitVec.ofNat 256 (w.amount.toNat * GWEI_TO_WEI)) with
    | error e =>
      rw [hmid] at h
      cases h
    | ok mid =>
      rw [hmid] at h
      -- The credit adds the address of the first withdrawal to the account reads, whatever its wei.
      rw [ih h, (TransactionState.reads_createEther hmid).1]
      simp only [Std.ExtTreeSet.mem_insert, Std.compare_eq_iff_eq, List.map_cons, List.mem_cons,
        eq_comm (a := w.address)]
      rw [or_left_comm, or_assoc]

/-- Successful withdrawals read an account exactly when some withdrawal names it.

The amount does not matter, so a withdrawal of 0 wei reads its recipient too. -/
theorem mem_accountReads_withdrawalState_iff {fork : Fork} {block : BlockState}
    {withdrawals : List Withdrawal} {tx : TransactionState}
    -- The withdrawals succeed, with the state `tx` after them.
    (h : withdrawalState fork block withdrawals = .ok tx) {address : Address} :
    -- Left: the state records a read of the account.
    address ∈ tx.accountReads ↔
      -- Right: some withdrawal of the list names the address.
      address ∈ withdrawals.map (·.address) := by
  rw [mem_accountReads_foldlM_createEther withdrawals h]
  -- The withdrawals start from a state that has read no account.
  simp [TransactionState.ofBlock]

end EthLib.Execution.Blocks
