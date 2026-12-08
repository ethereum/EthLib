module

public import EthLib.Execution.Evm.Instructions.SetSelfDelegate
public import EthLib.Execution.Proofs.Evm.Instructions.AccountData
public import EthLib.Execution.Proofs.Evm.Instructions.Static
public import EthLib.Base.Proofs.MapM

/-!
# Proofs: `Evm.Instructions.SetSelfDelegate`

This file proves what SETSELFDELEGATE does.

It halts in a static frame, and when the raw code of the current account is no indicator.

Otherwise it pays 9500 gas, and keeps memory and every account.

A nonzero delegate becomes a pending indicator of EIP-7851 for the current account.

A revert puts back the pending indicators of the snapshot.

The write of the pending indicators gives each account its indicator, and clears them.

[EIP-7851][eip7851] adds the instruction at Hegotá.

[eip7851]: https://github.com/ethereum/EIPs/blob/2531ce094ea203db1999382143aa12b081b524e1/EIPS/eip-7851.md#setselfdelegate
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256 toAddressMasked)
open EthLib.Execution.State (TransactionState)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- SETSELFDELEGATE in a static frame halts before it pops its word. -/
theorem setselfdelegateStep_of_isStatic {evm : Evm fork Meter}
    (h : evm.message.isStatic = true) :
    setselfdelegateStep fork evm = .error .writeInStaticContext := by
  unfold setselfdelegateStep
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  rfl

/-- The state that SETSELFDELEGATE leaves once it records `delegate` for the current account. -/
def selfDelegateState (state : TransactionState) (authority delegate : Address) :
    TransactionState :=
  (state.storeCode (ecdsaDisabledIndicator delegate)).setPendingCode authority
    (Cryptography.Hash.Keccak.keccak256 (ecdsaDisabledIndicator delegate))

/-- A SETSELFDELEGATE that does not halt pops a word, pays 9500 gas and finds an indicator.

It then pushes 0 for the zero address, with the state of the charge.

It pushes 1 for any other address, with the indicator of that address recorded as pending. -/
theorem setselfdelegateStep_eq_ok {evm after : Evm fork Meter}
    (h : setselfdelegateStep fork evm = .ok after) :
    evm.message.isStatic = false ∧
      ∃ word popped charged code, popWord evm = .ok (word, popped) ∧
        chargeGas popped OPCODE_SETSELFDELEGATE = .ok charged ∧
        accountCode charged charged.message.currentTarget = .ok code ∧
        isDelegation fork code = true ∧
        ((toAddressMasked word = NULL_ADDRESS ∧
            ∃ pushed, pushWord charged 0 = .ok pushed ∧ after = advance pushed) ∨
         (toAddressMasked word ≠ NULL_ADDRESS ∧
            ∃ pushed, pushWord { charged with state := (selfDelegateState charged.state
              charged.message.currentTarget (toAddressMasked word)) } 1 = .ok pushed ∧
              after = advance pushed)) := by
  unfold setselfdelegateStep at h
  by_cases hs : evm.message.isStatic = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at h
    cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at h
  refine ⟨Bool.eq_false_iff.mpr hs, ?_⟩
  obtain ⟨⟨word, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨code, hc, h⟩ := Base.bind_ok_iff.mp h
  refine ⟨word, e1, e2, code, h1, h2, hc, ?_⟩
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  next hd =>
    refine ⟨by simpa using hd, ?_⟩
    split at h
    · next hz =>
        obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
        cases h
        exact .inl ⟨hz, e3, h3, rfl⟩
    · next hz =>
        obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
        cases h
        exact .inr ⟨hz, e3, h3, rfl⟩

/-- SETSELFDELEGATE keeps memory. -/
theorem memory_setselfdelegateOpStep {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : setselfdelegateOpStep fork op = some step) {evm after : Evm fork Meter}
    (h : step evm = .ok after) : after.memory = evm.memory := by
  cases op <;> simp only [setselfdelegateOpStep, Option.some.injEq, reduceCtorEq] at hstep
  subst hstep
  obtain ⟨-, word, e1, e2, code, h1, h2, -, -, h⟩ := setselfdelegateStep_eq_ok h
  have m2 : e2.memory = evm.memory := (memory_chargeGas h2).trans (popWord_eq_ok h1).2.1
  rcases h with ⟨-, e3, h3, rfl⟩ | ⟨-, e3, h3, rfl⟩
  · exact (memory_pushWord h3).trans m2
  · exact (memory_pushWord h3).trans m2

/-! ## The deferred write -/

/-- The record of an indicator keeps every account: the write waits for the end of the frame. -/
theorem getAccountOptional_selfDelegateState (state : TransactionState)
    (authority delegate address : Address) :
    (selfDelegateState state authority delegate).getAccountOptional address =
      state.getAccountOptional address := by
  dsimp only [selfDelegateState, TransactionState.storeCode]
  split <;> rfl

/-- The record of an indicator keeps the code under every other code hash. -/
theorem getCode_selfDelegateState_of_ne (state : TransactionState)
    (authority delegate : Address) {codeHash : Base.Hash32}
    (hne : codeHash ≠ Cryptography.Hash.Keccak.keccak256 (ecdsaDisabledIndicator delegate)) :
    (selfDelegateState state authority delegate).getCode codeHash = state.getCode codeHash := by
  exact TransactionState.getCode_storeCode_of_ne _ hne

/-- The record of an indicator keeps the indicator under its code hash.

That hash must differ from the hash of the empty code, which no store holds. -/
theorem getCode_selfDelegateState_self (state : TransactionState)
    (authority delegate : Address)
    (hne : Cryptography.Hash.Keccak.keccak256 (ecdsaDisabledIndicator delegate) ≠
      State.EMPTY_CODE_HASH) :
    (selfDelegateState state authority delegate).getCode
      (Cryptography.Hash.Keccak.keccak256 (ecdsaDisabledIndicator delegate)) =
      .ok (ecdsaDisabledIndicator delegate) := by
  exact TransactionState.getCode_storeCode_self _ hne

/-- The record of an indicator makes it the pending code hash of the authority. -/
theorem pendingCode_selfDelegateState (state : TransactionState)
    (authority delegate : Address) :
    (selfDelegateState state authority delegate).pendingCode = state.pendingCode.insert authority
      (Cryptography.Hash.Keccak.keccak256 (ecdsaDisabledIndicator delegate)) := by
  dsimp only [selfDelegateState, TransactionState.storeCode]
  split <;> rfl

/-- A SETSELFDELEGATE that does not halt keeps every account of the state. -/
theorem getAccountOptional_setselfdelegateStep {evm after : Evm fork Meter}
    (h : setselfdelegateStep fork evm = .ok after) (address : Address) :
    after.state.getAccountOptional address = evm.state.getAccountOptional address := by
  obtain ⟨-, word, e1, e2, code, h1, h2, -, -, h⟩ := setselfdelegateStep_eq_ok h
  have s1 : e1.state = evm.state := by
    obtain ⟨⟨y, st⟩, -, h⟩ := Base.bind_ok_iff.mp h1
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  have s2 : e2.state = evm.state := by
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h2
    cases h
    exact s1
  rcases h with ⟨-, e3, h3, rfl⟩ | ⟨-, e3, h3, rfl⟩
  · obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h3
    cases h
    simp only [advance, s2]
  · obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h3
    cases h
    simp only [advance]
    rw [getAccountOptional_selfDelegateState, s2]

/-- A revert puts back the pending indicators of the snapshot, so it drops those recorded since. -/
theorem pendingCode_restoreTxState (tx snapshot : TransactionState) :
    (tx.restoreTxState snapshot).pendingCode = snapshot.pendingCode :=
  rfl

/-! ## The write of the pending indicators -/

/-- Adoptions at other addresses keep the account at an address. -/
private theorem getAccountOptional_foldl_adoptCode_of_not_mem
    (l : List (Base.Address × Base.Hash32)) (t : TransactionState) {address : Base.Address}
    (h : ∀ p ∈ l, p.1 ≠ address) :
    (l.foldl (fun t p => t.adoptCode p.1 p.2) t).getAccountOptional address =
      t.getAccountOptional address := by
  induction l generalizing t with
  | nil => rfl
  | cons p l ih =>
    rw [List.foldl_cons, ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    exact TransactionState.getAccountOptional_adoptCode_of_ne _ _
      (Ne.symm (h p List.mem_cons_self))

/-- From Hegotá, the write gives each account with a pending code hash that hash.

It keeps every other account. -/
theorem getAccountOptional_writePendingCode (tx : TransactionState) (hfork : .hegota ≤ fork)
    (address : Base.Address) :
    (tx.writePendingCode fork).getAccountOptional address =
      match tx.pendingCode[address]? with
      | some codeHash => (tx.getAccountOptional address).map ({ · with codeHash })
      | none => tx.getAccountOptional address := by
  unfold TransactionState.writePendingCode
  rw [ite_eq_right_of_eq_false _ _ (eq_false (Std.not_lt.mpr hfork))]
  change (tx.pendingCode.foldl _ tx).getAccountOptional address = _
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  have distinct := Std.ExtTreeMap.distinct_keys_toList (t := tx.pendingCode)
  split
  · next codeHash hcode =>
      obtain ⟨l₁, l₂, hl⟩ :=
        List.append_of_mem (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hcode)
      rw [hl] at distinct ⊢
      obtain ⟨-, d₂, d₁₂⟩ := List.pairwise_append.mp distinct
      have ne : ∀ p q : Base.Address × Base.Hash32, ¬compare p.1 q.1 = .eq → p.1 ≠ q.1 :=
        fun p q hpq heq => hpq (heq ▸ Std.ReflCmp.compare_self)
      rw [List.foldl_append, List.foldl_cons,
        getAccountOptional_foldl_adoptCode_of_not_mem l₂ _
          (fun q hq => (ne _ _ (List.rel_of_pairwise_cons d₂ hq)).symm),
        TransactionState.getAccountOptional_adoptCode_self,
        getAccountOptional_foldl_adoptCode_of_not_mem l₁ _
          (fun q hq => ne _ _ (d₁₂ q hq _ List.mem_cons_self))]
  · next hcode =>
      refine getAccountOptional_foldl_adoptCode_of_not_mem _ _ (fun p hp heq => ?_)
      rw [← heq, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp] at hcode
      cases hcode

/-- From Hegotá, the write clears every pending code hash. -/
theorem pendingCode_writePendingCode (tx : TransactionState) (hfork : .hegota ≤ fork) :
    (tx.writePendingCode fork).pendingCode = ∅ := by
  unfold TransactionState.writePendingCode
  rw [ite_eq_right_of_eq_false _ _ (eq_false (Std.not_lt.mpr hfork))]

/-! ## Lemmas for the repair -/

/-- The record of an indicator keeps every field of the state but the codes and the pending ones. -/
theorem selfDelegateState_fields (state : TransactionState) (authority delegate : Address) :
    (selfDelegateState state authority delegate).parent = state.parent ∧
      (selfDelegateState state authority delegate).accountWrites = state.accountWrites ∧
      (selfDelegateState state authority delegate).storageWrites = state.storageWrites ∧
      (selfDelegateState state authority delegate).createdAccounts = state.createdAccounts ∧
      (selfDelegateState state authority delegate).storageClears = state.storageClears ∧
      (selfDelegateState state authority delegate).transientStorage = state.transientStorage ∧
      (selfDelegateState state authority delegate).accountReads = state.accountReads ∧
      (selfDelegateState state authority delegate).storageReads = state.storageReads := by
  dsimp only [selfDelegateState, TransactionState.storeCode]
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The record of an indicator keeps the account at every address. -/
theorem getAccount_selfDelegateState (state : TransactionState)
    (authority delegate address : Address) :
    (selfDelegateState state authority delegate).getAccount address = state.getAccount address := by
  unfold TransactionState.getAccount
  rw [getAccountOptional_selfDelegateState]

/-- The record of an indicator stores the indicator, unless its hash is that of the empty code. -/
theorem codeWrites_selfDelegateState (state : TransactionState) (authority delegate : Address) :
    (selfDelegateState state authority delegate).codeWrites =
      (state.storeCode (ecdsaDisabledIndicator delegate)).codeWrites := by
  rfl

/-- The record of an indicator reads every code hash as the state does, or as the indicator. -/
theorem getCode_selfDelegateState (state : TransactionState) (authority delegate : Address)
    (codeHash : Base.Hash32) :
    (selfDelegateState state authority delegate).getCode codeHash = state.getCode codeHash ∨
      codeHash = Cryptography.Hash.Keccak.keccak256 (ecdsaDisabledIndicator delegate) ∧
        codeHash ≠ State.EMPTY_CODE_HASH ∧
        (selfDelegateState state authority delegate).getCode codeHash =
          .ok (ecdsaDisabledIndicator delegate) := by
  by_cases hne : codeHash = Cryptography.Hash.Keccak.keccak256 (ecdsaDisabledIndicator delegate)
  · by_cases he : Cryptography.Hash.Keccak.keccak256 (ecdsaDisabledIndicator delegate) =
        State.EMPTY_CODE_HASH
    · left
      subst hne
      simp only [selfDelegateState, TransactionState.storeCode, he, ↓reduceIte]
      rfl
    · subst hne
      exact .inr ⟨rfl, he, getCode_selfDelegateState_self state authority delegate he⟩
  · exact .inl (getCode_selfDelegateState_of_ne state authority delegate hne)

/-- The record of an indicator changes only the stored codes and the pending code hashes. -/
theorem selfDelegateState_eq (state : TransactionState) (authority delegate : Address) :
    ∃ codes, selfDelegateState state authority delegate =
      { state with
        codeWrites := codes
        pendingCode := state.pendingCode.insert authority
          (Cryptography.Hash.Keccak.keccak256 (ecdsaDisabledIndicator delegate)) } := by
  dsimp only [selfDelegateState, TransactionState.storeCode]
  split
  · exact ⟨state.codeWrites, rfl⟩
  · exact ⟨_, rfl⟩

end EthLib.Execution.Evm
