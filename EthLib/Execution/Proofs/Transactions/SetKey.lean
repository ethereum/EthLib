module

public import EthLib.Execution.Proofs.Evm.Call.MessageCall
public import EthLib.Execution.Proofs.State.CodeAvailability
public import EthLib.Execution.Transactions.FrameProcess

/-!
# Proofs for the set-key operation

A [set-key frame][set] checks both keys and writes the paid words.

Only the first installation writes the indicator.

A failed frame keeps only its reads.

[set]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#set-key-operation
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.FrameTransactions EthLib.Execution.State

variable {fork : Fork} {env : FrameTxEnv} {sender : Address}

/-- The reads of an account key keep every write. -/
theorem KeyCheck.sameWrites (check : KeyCheck) (state : TransactionState) (target : Address) :
    SameWrites (check.record state target) state :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Recording the paid slots is a sequence of individual storage reads. -/
theorem KeyCheck.record_eq (check : KeyCheck) (state : TransactionState) (target : Address) :
    check.record state target =
      check.slots.foldl (fun s key => s.recordStorageRead target key) state := by
  unfold KeyCheck.record
  generalize check.slots = slots
  induction slots generalizing state with
  | nil => rfl
  | cons slot rest ih => exact ih (state.recordStorageRead target slot)

/-- A default operation runs only from Hegotá, on the sender's empty or keyed account. -/
theorem runsDefaultOperation_sender {state : TransactionState} {frame : Frame} {target : Address}
    {precompiles : Address → Option Address} {selector : ByteArray}
    (runs : runsDefaultOperation fork state env frame target precompiles selector = true) :
    .hegota ≤ fork ∧ target = env.tx.sender ∧
      ((state.getAccount env.tx.sender).codeHash = EMPTY_CODE_HASH ∨
        isKeyedAccount fork state env.tx.sender = true) := by
  simp only [runsDefaultOperation, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, and_assoc] at runs
  obtain ⟨active, _, rfl, _, _, _, _, code⟩ := runs
  exact ⟨active, rfl, code⟩

/-- A write of the indicator gives the sender an account for every subsequent word. -/
theorem storeKey_isOk (fork : Fork) (state : TransactionState) (sender : Address)
    (words : List (Bytes32 × U256)) (indicators : IndicatorsNotEmpty) :
    ∃ written, storeKey fork state sender words = .ok written := by
  have write (s : TransactionState) (nonempty : (s.getAccount sender).codeHash ≠ EMPTY_CODE_HASH) :
      ∃ written, writeKeyWords sender s words = .ok written := by
    induction words generalizing s with
    | nil => exact ⟨s, rfl⟩
    | cons item rest ih =>
      obtain ⟨slot, new⟩ := item
      have existsAccount : (s.getAccountOptional sender).isSome = true := by
        apply Option.isSome_iff_ne_none.mpr
        intro h
        apply nonempty
        rw [TransactionState.getAccount, h]
        rfl
      obtain ⟨next, hset⟩ := TransactionState.exists_setStorage
        (tx := s.recordStorageRead sender slot) (address := sender) slot new existsAccount
      rw [writeKeyWords, hset]
      apply ih
      rw [TransactionState.getAccount, TransactionState.getAccountOptional_setStorage hset]
      exact nonempty
  unfold storeKey
  split
  · obtain ⟨next, hcode⟩ := TransactionState.setCode_isOk fork state sender
      (ecdsaDisabledIndicator DEFAULT_ACCOUNT)
    rw [hcode]
    apply write
    rw [(TransactionState.getAccount_setCode hcode).1]
    exact indicators _
  · exact write state (by assumption)

/-- A property closed under these three steps survives every successful commit. -/
theorem storeKey_preserves {P : TransactionState → Prop}
    -- Recording a slot read keeps the property.
    (read : ∀ {s : TransactionState} slot, P s → P (s.recordStorageRead sender slot))
    -- Installing the default indicator keeps the property.
    (code : ∀ {s t : TransactionState}, P s →
      s.setCode fork sender (ecdsaDisabledIndicator DEFAULT_ACCOUNT) = .ok t → P t)
    -- Writing a word after recording its slot keeps the property.
    (word : ∀ {s t : TransactionState} {slot : Bytes32} {value : U256},
      (IndicatorsNotEmpty → (s.getAccount sender).codeHash ≠ EMPTY_CODE_HASH) →
      slot ∈ s.storageReads.getD sender ∅ → P s → s.setStorage sender slot value = .ok t → P t)
    {state written : TransactionState} {words : List (Bytes32 × U256)}
    -- The property holds before the successful commit.
    (valid : P state) (ok : storeKey fork state sender words = .ok written) :
    -- Every paid write preserves it.
    P written := by
  have write (s : TransactionState) (p : P s)
      (nonempty : IndicatorsNotEmpty → (s.getAccount sender).codeHash ≠ EMPTY_CODE_HASH)
      (hw : writeKeyWords sender s words = .ok written) : P written := by
    clear ok
    induction words generalizing s with
    | nil => cases hw; exact p
    | cons item rest ih =>
      obtain ⟨slot, new⟩ := item
      rw [writeKeyWords] at hw
      split at hw
      · cases hw
      · rename_i next hset
        have seen := (TransactionState.mem_storageReads_recordStorageRead
          s sender sender slot slot).mpr (.inl ⟨rfl, rfl⟩)
        apply ih next (word (s := s.recordStorageRead sender slot)
          nonempty seen (read slot p) hset) _ hw
        rw [TransactionState.getAccount, TransactionState.getAccountOptional_setStorage hset]
        exact nonempty
  unfold storeKey at ok
  split at ok
  · split at ok
    · cases ok
    · rename_i next hset
      apply write next (code valid hset) _ ok
      rw [(TransactionState.getAccount_setCode hset).1]
      exact fun indicators => indicators _
  · rename_i nonempty
    exact write state valid (fun _ => nonempty) ok

/-- Reads and writes of the sender's key suffice to prove a property through the whole frame. -/
theorem executeSetKey_preserves {P : TransactionState → Prop}
    -- Recording a slot read keeps the property.
    (read : ∀ {s : TransactionState} slot, P s → P (s.recordStorageRead env.tx.sender slot))
    -- Installing the default indicator keeps the property.
    (code : ∀ {s t : TransactionState}, P s →
      s.setCode fork env.tx.sender (ecdsaDisabledIndicator DEFAULT_ACCOUNT) = .ok t → P t)
    -- Writing a word after recording its slot keeps the property.
    (word : ∀ {s t : TransactionState} {slot : Bytes32} {value : U256},
      (IndicatorsNotEmpty → (s.getAccount env.tx.sender).codeHash ≠ EMPTY_CODE_HASH) →
      slot ∈ s.storageReads.getD env.tx.sender ∅ → P s →
      s.setStorage env.tx.sender slot value = .ok t → P t)
    {index : Nat} {frame : Frame} {run : FrameRun} {gas : Nat} {warm : Std.ExtTreeSet Address}
    -- The property holds at entry.
    (valid : P run.state) :
    -- It holds after success, revert or halt.
    P (executeSetKey fork env index frame run gas warm).run.state := by
  unfold executeSetKey applySetKey
  dsimp only
  have recorded (check : KeyCheck) : P (check.record run.state env.tx.sender) := by
    rw [KeyCheck.record_eq]
    generalize check.slots = slots
    generalize run.state = s at valid ⊢
    induction slots generalizing s with
    | nil => exact valid
    | cons key rest ih => exact ih _ (read key valid)
  split
  · exact recorded _
  · split
    · exact recorded _
    · exact storeKey_preserves read code word (recorded _) (by assumption)

/-- A failed set-key frame retains only the reads, even if a later word ran out of gas. -/
theorem executeSetKey_failure {index : Nat} {frame : Frame} {run : FrameRun}
    {gas : Nat} {warm : Std.ExtTreeSet Address}
    (failed : (executeSetKey fork env index frame run gas warm).receipt.status = .failure) :
    ∃ check : KeyCheck, (executeSetKey fork env index frame run gas warm).run =
      { run with state := check.record run.state env.tx.sender } := by
  let plan := prepareSetKey fork run.state env index frame.data gas frame.limits.state.toNat
    run.st run.journal.warmKeys
  refine ⟨{ result := none, gasLeft := plan.gasLeft, slots := plan.slots }, ?_⟩
  unfold executeSetKey applySetKey at failed ⊢
  dsimp only at failed ⊢
  split
  · rfl
  · rename_i paid words writes
    rw [writes] at failed
    dsimp only at failed
    split
    · rfl
    · rename_i written ok
      rw [ok] at failed
      cases failed

/-- Set-key cannot change who pays for the transaction. -/
theorem executeSetKey_payer (fork : Fork) (env : FrameTxEnv) (index : Nat) (frame : Frame)
    (run : FrameRun) (gas : Nat) (warm : Std.ExtTreeSet Address) :
    (executeSetKey fork env index frame run gas warm).run.st.payer = run.st.payer := by
  unfold executeSetKey applySetKey
  dsimp only
  split
  · rfl
  · split <;> rfl

end EthLib.Execution.Transactions
