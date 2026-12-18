module

public import EthLib.Execution.Evm.Delegation
public import EthLib.Execution.Proofs.State.Frame

/-!
# Proofs: code availability under changes of state

Code is available when lookup succeeds at the code hash of every current account.

The theorems say which changes of state keep the code available.

They cover the current accounts and the accounts before the transaction.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base (Address Bytes32 Fork Hash32 U256)
open EthLib.Execution.State (Account EMPTY_CODE_HASH TransactionState)
open EthLib.Execution.State.TransactionState

open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm (DELEGATION_SIZE ecdsaDisabledIndicator isEcdsaDisabledDelegation)

/-- Whether the state holds the code of every account. -/
def HasCodes (state : TransactionState) : Prop :=
  ∀ address, ∃ code, state.getCode (state.getAccount address).codeHash = .ok code

/-- Whether the state holds the code of every account before the transaction.

It asks this of each account in the block state. -/
def HasPreCodes (state : TransactionState) : Prop :=
  ∀ address, ∃ code, state.getCode (state.getPreStateAccount address).codeHash = .ok code

/-- Keeping every code and keeping or clearing each code hash keeps every current code available. -/
theorem hasCodes_of_getCode {state state' : TransactionState}
    (code : ∀ hash, state'.getCode hash = state.getCode hash)
    (hash : ∀ address, (state'.getAccount address).codeHash = (state.getAccount address).codeHash ∨
      (state'.getAccount address).codeHash = EMPTY_CODE_HASH)
    (available : HasCodes state) : HasCodes state' := by
  intro address
  rw [code]
  rcases hash address with same | empty
  · rw [same]
    exact available address
  · exact ⟨.empty, by simp [getCode, empty]⟩

/-- Keeping the block and every code keeps the code of every pre-transaction account available. -/
theorem hasPreCodes_of_getCode {state state' : TransactionState}
    (code : ∀ hash, state'.getCode hash = state.getCode hash)
    (sameBlockState : state'.blockState = state.blockState) (available : HasPreCodes state) :
    HasPreCodes state' := by
  intro address
  have account : state'.getPreStateAccount address = state.getPreStateAccount address := by
    simp only [getPreStateAccount, getPreStateAccountOptional, sameBlockState]
  rw [account, code]
  exact available address

/-- A wipe of the storage of an address keeps the code of every current account available. -/
theorem hasCodes_destroyStorage {state : TransactionState} (address : Address)
    (available : HasCodes state) : HasCodes (state.destroyStorage address) :=
  hasCodes_of_getCode (state := state) (state' := state.destroyStorage address) (fun _ => rfl)
    (fun _ => .inl rfl) available

/-- A wipe of storage keeps the code of every pre-transaction account available. -/
theorem hasPreCodes_destroyStorage {state : TransactionState} (address : Address)
    (available : HasPreCodes state) : HasPreCodes (state.destroyStorage address) :=
  hasPreCodes_of_getCode (fun _ => rfl) rfl available

/-- A deletion of an account keeps the code of every current account available.

The deleted account reads as the empty account, whose code is empty. -/
theorem hasCodes_destroyAccount {state : TransactionState} (address : Address)
    (available : HasCodes state) : HasCodes (state.destroyAccount address) := by
  refine hasCodes_of_getCode (state := state) (state' := state.destroyAccount address)
    (fun _ => rfl) (fun other => ?_) available
  rw [getAccount_destroyAccount]
  split
  · exact .inr rfl
  · exact .inl rfl

/-- A deletion of an account keeps the code of every pre-transaction account available. -/
theorem hasPreCodes_destroyAccount {state : TransactionState} (address : Address)
    (available : HasPreCodes state) : HasPreCodes (state.destroyAccount address) :=
  hasPreCodes_of_getCode (fun _ => rfl) rfl available

/-- A touch of an account keeps the code of every current account available. -/
theorem hasCodes_touchAccount {state : TransactionState} (address : Address)
    (available : HasCodes state) : HasCodes (state.touchAccount address) := by
  -- A touch keeps every code hash.
  refine hasCodes_of_getCode (getCode_touchAccount state address) (fun other => .inl ?_) available
  by_cases here : other = address
  · rw [here, getAccount_touchAccount_self]
  · rw [getAccount_touchAccount here]

/-- A touch of an account keeps the code of every pre-transaction account available. -/
theorem hasPreCodes_touchAccount {state : TransactionState} (address : Address)
    (available : HasPreCodes state) : HasPreCodes (state.touchAccount address) :=
  hasPreCodes_of_getCode (getCode_touchAccount state address)
    (blockState_touchAccount state address)
    available

/-- A storage write keeps the code of every current account available. -/
theorem hasCodes_setStorage {state state' : TransactionState} {address : Address}
    {key : Bytes32} {value : U256} (h : state.setStorage address key value = .ok state')
    (available : HasCodes state) : HasCodes state' :=
  -- A storage write keeps every code hash.
  hasCodes_of_getCode (getCode_setStorage h)
    (fun _ => .inl (by unfold getAccount; rw [getAccountOptional_setStorage h])) available

/-- A storage write keeps the code of every pre-transaction account available. -/
theorem hasPreCodes_setStorage {state state' : TransactionState} {address : Address}
    {key : Bytes32} {value : U256} (h : state.setStorage address key value = .ok state')
    (available : HasPreCodes state) : HasPreCodes state' :=
  hasPreCodes_of_getCode (getCode_setStorage h) (blockState_setStorage h) available

/-- Writing code preserves successful lookup at every code hash. -/
theorem exists_getCode_setCode {fork : Fork} {state state' : TransactionState}
    {address : Address} {code : ByteArray} (h : state.setCode fork address code = .ok state')
    {hash : Hash32} (available : ∃ old, state.getCode hash = .ok old) :
    ∃ stored, state'.getCode hash = .ok stored := by
  obtain ⟨old, read⟩ := available
  by_cases changed : hash = Cryptography.Hash.Keccak.keccak256 code
  · by_cases empty : hash = EMPTY_CODE_HASH
    · exact ⟨.empty, by simp [getCode, empty]⟩
    · subst changed
      exact ⟨code, getCode_setCode_self h empty⟩
  · exact ⟨old, (getCode_setCode_of_ne h changed).trans read⟩

/-- A change that keeps or clears the code hash keeps the code of every account available. -/
theorem hasCodes_modifyState {fork : Fork} {state state' : TransactionState} {address : Address}
    {f : Account → Except State.StateError Account}
    (h : state.modifyState fork address f = .ok state') (available : HasCodes state)
    (hash : ∀ account, f (state.getAccount address) = .ok account →
      account.codeHash = (state.getAccount address).codeHash ∨
        account.codeHash = EMPTY_CODE_HASH) : HasCodes state' := by
  obtain ⟨account, changed, atAddress, elsewhere⟩ := modifyState_eq_ok h
  intro other
  rw [getCode_modifyState h]
  by_cases here : other = address
  · subst other
    rw [atAddress]
    rcases hash account changed with same | empty
    · rw [same]
      exact available address
    · exact ⟨.empty, by simp [getCode, empty]⟩
  · rw [elsewhere other here]
    exact available other

/-- An account change keeps availability for every pre-transaction account. -/
theorem hasPreCodes_modifyState {fork : Fork} {state state' : TransactionState}
    {address : Address} {f : Account → Except State.StateError Account}
    (h : state.modifyState fork address f = .ok state') (available : HasPreCodes state) :
    HasPreCodes state' := by
  intro other
  have account : state'.getPreStateAccount other = state.getPreStateAccount other := by
    simp only [getPreStateAccount, getPreStateAccountOptional, blockState_modifyState h]
  rw [account, getCode_modifyState h]
  exact available other

/-- An adoption of code keeps every code. -/
theorem getCode_adoptCode (state : TransactionState) (address : Address) (codeHash hash : Hash32) :
    (state.adoptCode address codeHash).getCode hash = state.getCode hash := by
  obtain ⟨h1, -, h3, -⟩ := adoptCode_fields state address codeHash
  simp only [getCode, h1, h3]

/-- An adoption of a code hash whose code the state holds keeps the code of each account. -/
theorem hasCodes_adoptCode {state : TransactionState} {address : Address} {codeHash : Hash32}
    (available : HasCodes state) (held : ∃ code, state.getCode codeHash = .ok code) :
    HasCodes (state.adoptCode address codeHash) := by
  intro other
  rw [getCode_adoptCode]
  by_cases here : other = address
  · subst other
    show ∃ code, state.getCode
      ((state.adoptCode address codeHash).getAccountOptional address |>.getD _).codeHash = .ok code
    rw [getAccountOptional_adoptCode_self]
    cases hacc : state.getAccountOptional address with
    | none => simpa [getAccount, hacc] using available address
    | some account => simpa using held
  · have account :
        (state.adoptCode address codeHash).getAccount other = state.getAccount other := by
      unfold getAccount
      rw [getAccountOptional_adoptCode_of_ne state codeHash here]
    rw [account]
    exact available other

/-- An adoption of code keeps availability for every pre-transaction account. -/
theorem hasPreCodes_adoptCode {state : TransactionState} {address : Address}
    {codeHash : Hash32} (available : HasPreCodes state) :
    HasPreCodes (state.adoptCode address codeHash) :=
  hasPreCodes_of_getCode (getCode_adoptCode state address codeHash)
    (adoptCode_fields state address codeHash).1 available

/-- Each pending code hash names code that the state holds. -/
abbrev PendingCodesHeld (state : TransactionState) : Prop :=
  ∀ (address : Address) (codeHash : Hash32), state.pendingCode[address]? = some codeHash →
    ∃ code, state.getCode codeHash = .ok code

/-- A pending code hash keeps the code of every current account available. -/
theorem hasCodes_setPendingCode {state : TransactionState} (address : Address) (codeHash : Hash32)
    (available : HasCodes state) : HasCodes (state.setPendingCode address codeHash) :=
  available

/-- A pending code hash keeps the code of every pre-transaction account available. -/
theorem hasPreCodes_setPendingCode {state : TransactionState} (address : Address)
    (codeHash : Hash32) (available : HasPreCodes state) :
    HasPreCodes (state.setPendingCode address codeHash) :=
  available

/-- A pending code hash whose code the state holds keeps the pending code hashes held. -/
theorem pendingCodesHeld_setPendingCode {state : TransactionState} {address : Address}
    {codeHash : Hash32} (held : ∃ code, state.getCode codeHash = .ok code)
    (pending : PendingCodesHeld state) :
    PendingCodesHeld (state.setPendingCode address codeHash) := by
  intro other hash h
  have code : (state.setPendingCode address codeHash).getCode = state.getCode := rfl
  rw [code]
  simp only [setPendingCode, Std.ExtTreeMap.getElem?_insert] at h
  split at h
  · cases h
    exact held
  · exact pending other hash h

/-- The write of every pending code hash keeps the code of every account available. -/
theorem hasCodes_writePendingCode {fork : Fork} {state : TransactionState}
    (available : HasCodes state) (pending : PendingCodesHeld state) :
    HasCodes (state.writePendingCode fork) := by
  have := writePendingCode_induction (tx := state) (fork := fork)
    (P := fun t => HasCodes t ∧ ∀ hash, t.getCode hash = state.getCode hash)
    ⟨available, fun _ => rfl⟩
    (fun t address codeHash hp ⟨ht, hc⟩ => ⟨hasCodes_adoptCode ht
      ((hc codeHash).symm ▸ pending address codeHash hp), fun hash => by
        rw [getCode_adoptCode, hc]⟩)
    (fun t ⟨ht, hc⟩ => ⟨ht, hc⟩)
  exact this.1

/-- The write of every pending code hash keeps pre-transaction availability. -/
theorem hasPreCodes_writePendingCode {fork : Fork} {state : TransactionState}
    (available : HasPreCodes state) : HasPreCodes (state.writePendingCode fork) :=
  writePendingCode_induction (P := HasPreCodes) fork available
    (fun _ _ _ _ ht => hasPreCodes_adoptCode ht) (fun _ ht => ht)

/-- A move of ether keeps the code of every current account available. -/
theorem hasCodes_moveEther {fork : Fork} {state state' : TransactionState}
    {sender recipient : Address} {amount : U256}
    (h : state.moveEther fork sender recipient amount = .ok state') (available : HasCodes state) :
    HasCodes state' := by
  unfold moveEther at h
  cases debited : state.modifyState fork sender (Account.debit sender amount) with
  | error e => simp [debited, bind, Except.bind] at h
  | ok mid =>
  simp only [debited, bind, Except.bind] at h
  -- The debit and the credit keep every code hash.
  exact hasCodes_modifyState h
    (hasCodes_modifyState debited available fun _ hf => .inl (by rw [Account.debit_frame hf]))
    fun _ hf => .inl (by rw [Account.credit_frame hf])

/-- A move of ether keeps the code of every pre-transaction account available. -/
theorem hasPreCodes_moveEther {fork : Fork} {state state' : TransactionState}
    {sender recipient : Address} {amount : U256}
    (h : state.moveEther fork sender recipient amount = .ok state')
    (available : HasPreCodes state) : HasPreCodes state' := by
  unfold moveEther at h
  cases debited : state.modifyState fork sender (Account.debit sender amount) with
  | error e => simp [debited, bind, Except.bind] at h
  | ok mid =>
  simp only [debited, bind, Except.bind] at h
  exact hasPreCodes_modifyState h (hasPreCodes_modifyState debited available)

/-- New ether at an address keeps the code of every current account available. -/
theorem hasCodes_createEther {fork : Fork} {state state' : TransactionState} {address : Address}
    {amount : U256} (h : state.createEther fork address amount = .ok state')
    (available : HasCodes state) : HasCodes state' :=
  hasCodes_modifyState h available fun _ hf => .inl (by rw [Account.credit_frame hf])

/-- A new balance keeps the code of every current account available. -/
theorem hasCodes_setAccountBalance {fork : Fork} {state state' : TransactionState}
    {address : Address} {amount : U256}
    (h : state.setAccountBalance fork address amount = .ok state') (available : HasCodes state) :
    HasCodes state' :=
  hasCodes_modifyState h available fun _ hf => .inl (by cases hf; rfl)

/-- A rise of a nonce keeps the code of every current account available. -/
theorem hasCodes_incrementNonce {fork : Fork} {state state' : TransactionState}
    {address : Address} (h : state.incrementNonce fork address = .ok state')
    (available : HasCodes state) : HasCodes state' :=
  hasCodes_modifyState h available fun _ hf => .inl (by cases hf; rfl)

/-- A clear of an account that keeps its balance keeps the code of every current account available.

It wipes the storage and empties the code. -/
theorem hasCodes_clearAccountPreservingBalance {fork : Fork} {state state' : TransactionState}
    {address : Address} (h : state.clearAccountPreservingBalance fork address = .ok state')
    (available : HasCodes state) : HasCodes state' :=
  hasCodes_modifyState h (hasCodes_destroyStorage address available)
    fun _ hf => .inr (by cases hf; rfl)

/-- Writing code keeps the code of every current account available. -/
theorem hasCodes_setCode {fork : Fork} {state state' : TransactionState} {address : Address}
    {code : ByteArray} (h : state.setCode fork address code = .ok state')
    (available : HasCodes state) : HasCodes state' := by
  intro other
  by_cases here : other = address
  -- The code is stored under the hash that the account receives.
  · subst other
    rw [(getAccount_setCode h).1]
    by_cases empty : Cryptography.Hash.Keccak.keccak256 code = EMPTY_CODE_HASH
    · exact ⟨.empty, by simp [getCode, empty]⟩
    · exact ⟨code, getCode_setCode_self h empty⟩
  · have account : state'.getAccount other = state.getAccount other := by
      unfold getAccount
      rw [(getAccount_setCode h).2 other here]
    rw [account]
    exact exists_getCode_setCode h (available other)

/-- Writing code keeps the code of every pre-transaction account available. -/
theorem hasPreCodes_setCode {fork : Fork} {state state' : TransactionState} {address : Address}
    {code : ByteArray} (h : state.setCode fork address code = .ok state')
    (available : HasPreCodes state) : HasPreCodes state' := by
  intro other
  have account : state'.getPreStateAccount other = state.getPreStateAccount other := by
    simp only [getPreStateAccount, getPreStateAccountOptional, blockState_setCode h]
  rw [account]
  exact exists_getCode_setCode h (available other)

/-- Rolling back to a snapshot on the same block state restores the snapshot's code availability. -/
theorem hasCodes_restoreTxState {state snapshot : TransactionState}
    (sameBlockState : state.blockState = snapshot.blockState) (available : HasCodes snapshot) :
    HasCodes (state.restoreTxState snapshot) := by
  intro address
  rw [getCode_restoreTxState sameBlockState]
  simpa only [getAccount, getAccountOptional_restoreTxState sameBlockState] using available address

/-- Rolling back to a snapshot on the same block state restores its pre-transaction availability. -/
theorem hasPreCodes_restoreTxState {state snapshot : TransactionState}
    (sameBlockState : state.blockState = snapshot.blockState) (available : HasPreCodes snapshot) :
    HasPreCodes (state.restoreTxState snapshot) := by
  intro address
  have account : (state.restoreTxState snapshot).getPreStateAccount address =
      snapshot.getPreStateAccount address := by
    simp only [getPreStateAccount, getPreStateAccountOptional, restoreTxState, sameBlockState]
  rw [account, getCode_restoreTxState sameBlockState]
  exact available address

/-- Incorporation keeps the code of every account in the new transaction available. -/
theorem hasCodes_incorporateTxIntoBlock {state : TransactionState} (available : HasCodes state) :
    HasCodes state.incorporateTxIntoBlock := by
  intro address
  have account : state.incorporateTxIntoBlock.getAccount address = state.getAccount address := by
    unfold getAccount
    rw [getAccountOptional_incorporateTxIntoBlock]
  rw [account, getCode_incorporateTxIntoBlock]
  exact available address

/-- If every account has its code, every pre-transaction account has it after incorporation. -/
theorem hasPreCodes_incorporateTxIntoBlock {state : TransactionState}
    (available : HasCodes state) : HasPreCodes state.incorporateTxIntoBlock := by
  intro address
  -- Incorporation starts a transaction whose pre-transaction accounts are the old current ones.
  have account : state.incorporateTxIntoBlock.getPreStateAccount address =
      state.incorporateTxIntoBlock.getAccount address := by
    simp only [incorporateTxIntoBlock, ofBlock, getPreStateAccount, getPreStateAccountOptional,
      getAccount, getAccountOptional, Std.ExtTreeMap.getElem?_empty]
  rw [account]
  exact hasCodes_incorporateTxIntoBlock available address

/-! ## Pending code hashes -/

/-- Each pending code hash is the hash of an indicator of EIP-7851, and names code the state holds.

SETSELFDELEGATE records only such a hash, and stores the indicator under it. -/
def PendingCodesValid (state : TransactionState) : Prop :=
  ∀ (address : Address) (codeHash : Hash32), state.pendingCode[address]? = some codeHash →
    (∃ delegate, codeHash = keccak256 (ecdsaDisabledIndicator delegate)) ∧
      ∃ code, state.getCode codeHash = .ok code

/-- No indicator of EIP-7851 has the Keccak-256 hash of the empty code.

It is an assumption on Keccak-256: it fails only for an explicit collision with the empty code.

From Hegotá, the write of a pending indicator needs it to leave the account some code. -/
def IndicatorsNotEmpty : Prop :=
  ∀ delegate, keccak256 (ecdsaDisabledIndicator delegate) ≠ EMPTY_CODE_HASH

/-- Each code stored under the hash of an indicator of EIP-7851 is such an indicator.

The statements over a transaction assume it before it, and those over a block only before it.

A message keeps it when no frame of its run outputs a code that collides with an indicator.

Where each code is under its own hash, it fails only for an explicit collision of Keccak-256.

It includes the assumption that no indicator has the hash of the empty code. -/
def IndicatorsStored (tx : TransactionState) : Prop :=
  ∀ delegate code, tx.getCode (keccak256 (ecdsaDisabledIndicator delegate)) = .ok code →
    isEcdsaDisabledDelegation code = true

/-- Codes stored as indicators rule out an indicator with the hash of the empty code. -/
theorem IndicatorsStored.notEmpty {tx : TransactionState} (h : IndicatorsStored tx) :
    IndicatorsNotEmpty := by
  intro delegate he
  have := h delegate .empty (by rw [he]; simp [TransactionState.getCode])
  simp [isEcdsaDisabledDelegation, DELEGATION_SIZE] at this

/-- A valid pending code hash is not the hash of the empty code, when no indicator has it. -/
theorem PendingCodesValid.ne_empty {state : TransactionState} (valid : PendingCodesValid state)
    (nonempty : IndicatorsNotEmpty) {address : Address} {codeHash : Hash32}
    (h : state.pendingCode[address]? = some codeHash) : codeHash ≠ EMPTY_CODE_HASH := by
  obtain ⟨⟨delegate, rfl⟩, -⟩ := valid address codeHash h
  exact nonempty delegate

/-- Valid pending code hashes name code that the state holds. -/
theorem PendingCodesValid.held {state : TransactionState} (valid : PendingCodesValid state) :
    PendingCodesHeld state :=
  fun address codeHash h => (valid address codeHash h).2

/-- A state with no pending code hash has valid pending code hashes. -/
theorem pendingCodesValid_of_pendingCode_eq_empty {state : TransactionState}
    (h : state.pendingCode = ∅) : PendingCodesValid state := by
  intro address codeHash hp
  simp [h] at hp

/-- A change that keeps the pending code hashes and every code keeps them valid. -/
theorem pendingCodesValid_of_codes {state state' : TransactionState}
    (pending : state'.pendingCode = state.pendingCode)
    (codes : ∀ codeHash code, state.getCode codeHash = .ok code →
      state'.getCode codeHash = .ok code)
    (valid : PendingCodesValid state) : PendingCodesValid state' := by
  intro address codeHash hp
  rw [pending] at hp
  obtain ⟨indicator, code, read⟩ := valid address codeHash hp
  exact ⟨indicator, code, codes codeHash code read⟩

/-- A pending hash of an indicator of EIP-7851, whose code the state holds, keeps them valid. -/
theorem pendingCodesValid_setPendingCode {state : TransactionState} {address : Address}
    {codeHash : Hash32}
    (indicator : ∃ delegate,
      codeHash = keccak256 (ecdsaDisabledIndicator delegate))
    (held : ∃ code, state.getCode codeHash = .ok code) (valid : PendingCodesValid state) :
    PendingCodesValid (state.setPendingCode address codeHash) := by
  intro other hash h
  have code : (state.setPendingCode address codeHash).getCode = state.getCode := rfl
  rw [code]
  simp only [setPendingCode, Std.ExtTreeMap.getElem?_insert] at h
  split at h
  · cases h
    exact ⟨indicator, held⟩
  · exact valid other hash h

/-- A rollback to a snapshot of the same block brings back its valid pending code hashes. -/
theorem pendingCodesValid_restoreTxState {state snapshot : TransactionState}
    (parent : state.blockState = snapshot.blockState) (valid : PendingCodesValid snapshot) :
    PendingCodesValid (state.restoreTxState snapshot) :=
  pendingCodesValid_of_codes (state := snapshot) rfl
    (fun codeHash _ read => (getCode_restoreTxState parent codeHash).trans read) valid

/-- The write of every pending code hash keeps them valid: from Hegotá, none is left. -/
theorem pendingCodesValid_writePendingCode {fork : Fork} {state : TransactionState}
    (valid : PendingCodesValid state) : PendingCodesValid (state.writePendingCode fork) := by
  by_cases hfork : fork < .hegota
  · rw [writePendingCode_of_lt state hfork]
    exact valid
  · apply pendingCodesValid_of_pendingCode_eq_empty
    simp [writePendingCode, hfork]

/-- Keeping the pending code hashes and some code under each held hash keeps them valid. -/
theorem pendingCodesValid_of_held {state state' : TransactionState}
    (pending : state'.pendingCode = state.pendingCode)
    (held : ∀ codeHash, (∃ code, state.getCode codeHash = .ok code) →
      ∃ code, state'.getCode codeHash = .ok code)
    (valid : PendingCodesValid state) : PendingCodesValid state' := by
  intro address codeHash hp
  rw [pending] at hp
  obtain ⟨indicator, available⟩ := valid address codeHash hp
  exact ⟨indicator, held codeHash available⟩

/-- A change of an account keeps the pending code hashes valid. -/
theorem pendingCodesValid_modifyState {fork : Fork} {state state' : TransactionState}
    {address : Address} {f : Account → Except State.StateError Account}
    (h : state.modifyState fork address f = .ok state') (valid : PendingCodesValid state) :
    PendingCodesValid state' :=
  pendingCodesValid_of_codes (pendingCode_modifyState h)
    (fun codeHash code read => by rw [getCode_modifyState h]; exact read) valid

/-- A storage write keeps the pending code hashes valid. -/
theorem pendingCodesValid_setStorage {state state' : TransactionState} {address : Address}
    {key : Bytes32} {value : U256} (h : state.setStorage address key value = .ok state')
    (valid : PendingCodesValid state) : PendingCodesValid state' := by
  have pending : state'.pendingCode = state.pendingCode := by
    unfold setStorage at h
    split at h
    · cases h
    · cases h
      rfl
  exact pendingCodesValid_of_codes pending
    (fun codeHash _ read => (getCode_setStorage h codeHash).trans read) valid

/-- A move of ether keeps the pending code hashes valid. -/
theorem pendingCodesValid_moveEther {fork : Fork} {state state' : TransactionState}
    {sender recipient : Address} {amount : U256}
    (h : state.moveEther fork sender recipient amount = .ok state')
    (valid : PendingCodesValid state) : PendingCodesValid state' := by
  unfold moveEther at h
  cases debited : state.modifyState fork sender (Account.debit sender amount) with
  | error e => simp [debited, bind, Except.bind] at h
  | ok mid =>
  simp only [debited, bind, Except.bind] at h
  exact pendingCodesValid_modifyState h (pendingCodesValid_modifyState debited valid)

/-- Writing code keeps the pending code hashes valid. -/
theorem pendingCodesValid_setCode {fork : Fork} {state state' : TransactionState}
    {address : Address} {code : ByteArray} (h : state.setCode fork address code = .ok state')
    (valid : PendingCodesValid state) : PendingCodesValid state' := by
  have pending : state'.pendingCode = state.pendingCode := pendingCode_setCode h
  exact pendingCodesValid_of_held pending (fun _ available => exists_getCode_setCode h available)
    valid

/-- Clearing the pending code hash of an account keeps the others valid. -/
theorem pendingCodesValid_clearPendingCode {state : TransactionState} (address : Address)
    (valid : PendingCodesValid state) : PendingCodesValid (state.clearPendingCode address) := by
  intro other codeHash pending
  simp only [TransactionState.clearPendingCode, Std.ExtTreeMap.getElem?_erase] at pending
  split at pending
  · cases pending
  · exact valid other codeHash pending

/-- A touch of an account keeps the pending code hashes valid. -/
theorem pendingCodesValid_touchAccount {state : TransactionState} (address : Address)
    (valid : PendingCodesValid state) : PendingCodesValid (state.touchAccount address) := by
  have pending : (state.touchAccount address).pendingCode = state.pendingCode := by
    unfold touchAccount
    split <;> rfl
  exact pendingCodesValid_of_codes pending
    (fun codeHash _ read => (getCode_touchAccount state address codeHash).trans read) valid

/-- An adoption of code keeps the pending code hashes valid. -/
theorem pendingCodesValid_adoptCode {state : TransactionState} {address : Address}
    {codeHash : Hash32} (valid : PendingCodesValid state) :
    PendingCodesValid (state.adoptCode address codeHash) :=
  pendingCodesValid_of_codes (adoptCode_fields state address codeHash).2.2.2.2.2.2.2.2
    (fun hash _ read => (getCode_adoptCode state address codeHash hash).trans read) valid

end EthLib.Execution.Transactions
