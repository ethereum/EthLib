module

public import EthLib.Execution.Proofs.Blocks.WithdrawalCodec
public import EthLib.Execution.Proofs.State.Tracker

/-!
# Proofs: withdrawals

After the withdrawals of a block, each account holds its balance plus the wei withdrawn to it.

Its nonce and its code stay the same.

The withdrawals of a block succeed exactly when no balance would reach `2^256`.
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

private theorem balanceOverflow_of_withdrawals_foldlM_eq_error {fork : Fork}
    (withdrawals : List Withdrawal) {error : StateError} :
    ∀ tx : TransactionState, withdrawals.foldlM (fun acc w => acc.createEther fork w.address
      (BitVec.ofNat 256 (w.amount.toNat * GWEI_TO_WEI))) tx = .error error →
      ∃ address, error = .balanceOverflow address ∧
        2 ^ 256 ≤ (tx.getAccount address).balance.toNat + withdrawnTo withdrawals address := by
  induction withdrawals with
  | nil =>
    intro _ h
    cases h
  | cons w rest ih =>
    intro tx h
    rw [List.foldlM_cons] at h
    cases hcredit : tx.createEther fork w.address
        (BitVec.ofNat 256 (w.amount.toNat * GWEI_TO_WEI)) with
    | error creditError =>
      rw [hcredit] at h
      cases h
      refine ⟨w.address, TransactionState.error_createEther hcredit, ?_⟩
      have hbound : 2 ^ 256 ≤ (tx.getAccount w.address).balance.toNat +
          (BitVec.ofNat 256 (w.amount.toNat * GWEI_TO_WEI)).toNat := by
        apply Nat.le_of_not_gt
        intro hfit
        obtain ⟨next, hok⟩ := (TransactionState.createEther_isOk_iff (fork := fork)).mpr hfit
        rw [hcredit] at hok
        cases hok
      rw [toNat_withdrawalWei] at hbound
      rw [withdrawnTo_cons]
      simp only [↓reduceIte]
      omega
    | ok next =>
      rw [hcredit] at h
      obtain ⟨address, herr, hbound⟩ := ih next h
      refine ⟨address, herr, ?_⟩
      have hbalance := (TransactionState.getAccount_createEther hcredit address).1
      rw [toNat_withdrawalWei] at hbalance
      rw [withdrawnTo_cons]
      omega

/-- A failure reports an address whose balance with all its withdrawals reaches `2^256`. -/
theorem balanceOverflow_of_processWithdrawals_eq_error {fork : Fork} {block : BlockState}
    {withdrawals : List Withdrawal} {error : StateError}
    (h : processWithdrawals fork block withdrawals = .error error) :
    ∃ address, error = .balanceOverflow address ∧
      2 ^ 256 ≤ ((TransactionState.ofBlock block).getAccount address).balance.toNat +
        withdrawnTo withdrawals address := by
  simp only [processWithdrawals, withdrawalState, bind, Except.bind, pure, Except.pure] at h
  split at h
  · rename_i creditError hfold
    cases h
    exact balanceOverflow_of_withdrawals_foldlM_eq_error withdrawals _ hfold
  · cases h

/-- The withdrawals fail exactly when some balance with all its withdrawals reaches `2^256`. -/
theorem processWithdrawals_eq_error_iff {fork : Fork} {block : BlockState}
    {withdrawals : List Withdrawal} :
    (∃ error, processWithdrawals fork block withdrawals = .error error) ↔
      ∃ address, 2 ^ 256 ≤ ((TransactionState.ofBlock block).getAccount address).balance.toNat +
        withdrawnTo withdrawals address := by
  constructor
  · rintro ⟨error, herror⟩
    obtain ⟨address, _, hbound⟩ := balanceOverflow_of_processWithdrawals_eq_error herror
    exact ⟨address, hbound⟩
  · rintro ⟨address, hbound⟩
    cases h : processWithdrawals fork block withdrawals with
    | error error => exact ⟨error, rfl⟩
    | ok next =>
      have hfit := (processWithdrawals_isOk_iff.mp ⟨next, h⟩) address
      omega

private theorem accounts_of_withdrawals_foldlM_eq_ok {fork : Fork}
    (withdrawals : List Withdrawal) {next : TransactionState} (address : Address) :
    ∀ tx : TransactionState, withdrawals.foldlM (fun acc w => acc.createEther fork w.address
      (BitVec.ofNat 256 (w.amount.toNat * GWEI_TO_WEI))) tx = .ok next →
      ((.paris ≤ fork) → (∃ w ∈ withdrawals, w.address = address) →
        next.accountExistsAndIsEmpty address = false) ∧
      ((∀ w ∈ withdrawals, w.address ≠ address) →
        next.getAccountOptional address = tx.getAccountOptional address) := by
  induction withdrawals with
  | nil =>
    intro tx h
    cases h
    exact ⟨fun _ ⟨_, hw, _⟩ => (by cases hw), fun _ => rfl⟩
  | cons w rest ih =>
    intro tx h
    rw [List.foldlM_cons] at h
    cases hcredit : tx.createEther fork w.address
        (BitVec.ofNat 256 (w.amount.toNat * GWEI_TO_WEI)) with
    | error creditError =>
      rw [hcredit] at h
      cases h
    | ok mid =>
      rw [hcredit] at h
      obtain ⟨htouched, huntouched⟩ := ih mid h
      refine ⟨?_, fun hnone => ?_⟩
      · rintro hfork ⟨recipient, hmem, haddress⟩
        by_cases hrest : ∃ x ∈ rest, x.address = address
        · exact htouched hfork hrest
        · have hnone : ∀ x ∈ rest, x.address ≠ address :=
            fun x hx heq => hrest ⟨x, hx, heq⟩
          have heq : w.address = address := by
            rcases List.mem_cons.mp hmem with rfl | htail
            · exact haddress
            · exact False.elim (hnone recipient htail haddress)
          subst address
          have hsame : next.accountExistsAndIsEmpty recipient.address =
              mid.accountExistsAndIsEmpty recipient.address := by
            simp only [TransactionState.accountExistsAndIsEmpty, huntouched hnone]
          rw [hsame, ← heq]
          unfold TransactionState.createEther at hcredit
          exact TransactionState.accountExistsAndIsEmpty_modifyState hfork hcredit
      · refine (huntouched (fun x hx => hnone x (List.mem_cons_of_mem w hx))).trans ?_
        exact TransactionState.getAccountOptional_modifyState_of_ne hcredit
          (Ne.symm (hnone w (List.Mem.head rest)))

private theorem account_eq_of_fields {a b : Account} (hbalance : a.balance.toNat = b.balance.toNat)
    (hnonce : a.nonce = b.nonce) (hcode : a.codeHash = b.codeHash) : a = b := by
  cases a
  cases b
  simp only [Account.mk.injEq]
  exact ⟨hnonce, BitVec.eq_of_toNat_eq hbalance, hcode⟩

/-- A successful list with zero total wei for an address preserves its account fields. -/
theorem getAccount_processWithdrawals_of_withdrawnTo_eq_zero {fork : Fork}
    {block block' : BlockState} {withdrawals : List Withdrawal} {address : Address}
    (h : processWithdrawals fork block withdrawals = .ok block')
    (hzero : withdrawnTo withdrawals address = 0) :
    (TransactionState.ofBlock block').getAccount address =
      (TransactionState.ofBlock block).getAccount address := by
  obtain ⟨hbalance, hnonce, hcode⟩ := getAccount_processWithdrawals h address
  rw [hzero, Nat.add_zero] at hbalance
  exact account_eq_of_fields hbalance hnonce hcode

/-- From Paris, a withdrawal recipient exists afterwards exactly when its account is nonempty.

A recipient has a nonempty account if it started with one or received positive wei. -/
theorem accountExists_processWithdrawals_iff_of_mem {fork : Fork} (hfork : .paris ≤ fork)
    {block block' : BlockState} {withdrawals : List Withdrawal} {address : Address}
    (h : processWithdrawals fork block withdrawals = .ok block')
    (htouched : ∃ w ∈ withdrawals, w.address = address) :
    ((TransactionState.ofBlock block').accountExists address = true) ↔
      (TransactionState.ofBlock block).getAccount address ≠ EMPTY_ACCOUNT ∨
        0 < withdrawnTo withdrawals address := by
  have hpruned : (TransactionState.ofBlock block').accountExistsAndIsEmpty address = false := by
    simp only [processWithdrawals, withdrawalState, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i tx hfold
      cases h
      have hread := TransactionState.getAccountOptional_incorporateTxIntoBlock tx address
      change (TransactionState.ofBlock tx.incorporateTxIntoBlock.parent).getAccountOptional
        address = tx.getAccountOptional address at hread
      have hclear :=
        (accounts_of_withdrawals_foldlM_eq_ok withdrawals address _ hfold).1 hfork htouched
      simpa only [TransactionState.accountExistsAndIsEmpty, hread] using hclear
  have hexists : ((TransactionState.ofBlock block').accountExists address = true) ↔
      (TransactionState.ofBlock block').getAccount address ≠ EMPTY_ACCOUNT := by
    let tx := TransactionState.ofBlock block'
    change (tx.accountExists address = true) ↔ tx.getAccount address ≠ EMPTY_ACCOUNT
    unfold TransactionState.accountExists TransactionState.getAccount
    cases hopt : tx.getAccountOptional address with
    | none => simp
    | some account =>
      constructor
      · intro _ heq
        have heq' : account = EMPTY_ACCOUNT := by simpa using heq
        have htrue : tx.accountExistsAndIsEmpty address = true := by
          simp [TransactionState.accountExistsAndIsEmpty, hopt, heq', EMPTY_ACCOUNT]
        change tx.accountExistsAndIsEmpty address = false at hpruned
        rw [htrue] at hpruned
        cases hpruned
      · intro _
        rfl
  rw [hexists]
  by_cases hzero : withdrawnTo withdrawals address = 0
  · rw [getAccount_processWithdrawals_of_withdrawnTo_eq_zero h hzero]
    simp [hzero]
  · have hpos := Nat.pos_of_ne_zero hzero
    refine ⟨fun _ => Or.inr hpos, fun _ hempty => ?_⟩
    have hbalance := (getAccount_processWithdrawals h address).1
    rw [hempty] at hbalance
    change 0 = _ at hbalance
    omega

/-- A successful list preserves the account or its absence at every address it does not name. -/
theorem getAccountOptional_processWithdrawals_of_not_mem {fork : Fork}
    {block block' : BlockState} {withdrawals : List Withdrawal} {address : Address}
    (h : processWithdrawals fork block withdrawals = .ok block')
    (huntouched : ∀ w ∈ withdrawals, w.address ≠ address) :
    (TransactionState.ofBlock block').getAccountOptional address =
      (TransactionState.ofBlock block).getAccountOptional address := by
  simp only [processWithdrawals, withdrawalState, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i tx hfold
    cases h
    change tx.incorporateTxIntoBlock.getAccountOptional address = _
    rw [TransactionState.getAccountOptional_incorporateTxIntoBlock]
    exact (accounts_of_withdrawals_foldlM_eq_ok withdrawals address _ hfold).2 huntouched

/-- From Paris, a withdrawal recipient exists if it had a nonempty account or receives wei.

Every other address keeps its account or its absence. -/
theorem accountExists_processWithdrawals_iff {fork : Fork} (hfork : .paris ≤ fork)
    {block block' : BlockState} {withdrawals : List Withdrawal} {address : Address}
    (h : processWithdrawals fork block withdrawals = .ok block') :
    ((TransactionState.ofBlock block').accountExists address = true) ↔
      ((∃ w ∈ withdrawals, w.address = address) ∧
        ((TransactionState.ofBlock block).getAccount address ≠ EMPTY_ACCOUNT ∨
          0 < withdrawnTo withdrawals address)) ∨
      ((∀ w ∈ withdrawals, w.address ≠ address) ∧
        (TransactionState.ofBlock block).accountExists address = true) := by
  by_cases htouched : ∃ w ∈ withdrawals, w.address = address
  · have huntouched : ¬ (∀ w ∈ withdrawals, w.address ≠ address) := by
      intro hnone
      obtain ⟨w, hw, haddress⟩ := htouched
      exact hnone w hw haddress
    simpa only [htouched, huntouched, true_and, false_and, or_false] using
      accountExists_processWithdrawals_iff_of_mem hfork h htouched
  · have huntouched : ∀ w ∈ withdrawals, w.address ≠ address :=
      fun w hw heq => htouched ⟨w, hw, heq⟩
    simp only [htouched, false_and, false_or]
    have hsame : (TransactionState.ofBlock block').accountExists address =
        (TransactionState.ofBlock block).accountExists address := by
      unfold TransactionState.accountExists
      rw [getAccountOptional_processWithdrawals_of_not_mem h huntouched]
    rw [hsame]
    exact ⟨fun hx => ⟨huntouched, hx⟩, And.right⟩

end EthLib.Execution.Blocks
