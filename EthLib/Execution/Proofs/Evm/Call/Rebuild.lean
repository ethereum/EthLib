module

public import EthLib.Execution.Proofs.Evm.Call.NonceOrCode
public import EthLib.Execution.Proofs.Evm.Call.Reads
public import EthLib.Execution.Proofs.Evm.Call.StepRules
public import EthLib.Execution.Proofs.State.Frame
public import EthLib.Execution.Proofs.State.Rebuild

/-!
# Proofs: every message from Spurious Dragon keeps the rebuild property

The rebuild property keeps each wipe of storage at an account with no nonce or code in the block.

An account with no nonce or code writes no storage word either.

From Spurious Dragon, every successful call and creation keeps it.

From Spurious Dragon, a created account starts at nonce 1 by [EIP-161][eip161].

No account with nonce 0 has the code hash of a delegation indicator of [EIP-7702][eip7702].

[eip161]: https://eips.ethereum.org/EIPS/eip-161#specification
[eip7702]: https://eips.ethereum.org/EIPS/eip-7702#behavior
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork Hash32 U256)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.State (Account BlockState EMPTY_ACCOUNT EMPTY_CODE_HASH StateError StorageMap
  TransactionState getAccount_eq_empty_of_createEther)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## Delegations and nonces -/

/-- No account with nonce 0 has the code hash of a delegation indicator.

Only a contract created before Spurious Dragon or placed at genesis could break it.

No contract on mainnet started with the byte 0xef in May 2021, by [EIP-3541][eip3541].

[eip3541]: https://eips.ethereum.org/EIPS/eip-3541#rationale -/
def DelegationsHaveNonce (tx : TransactionState) : Prop :=
  -- An authorization sets an indicator and then raises the nonce of its authority.
  --
  -- From Spurious Dragon, a creation raises the nonce of its address before it deposits code.
  ∀ address code, (tx.getAccount address).nonce = 0 →
    -- Accounts without code are left out.
    --
    -- Their hash is the hash of empty code.
    --
    -- Ruling out an indicator with that hash needs a collision.
    (tx.getAccount address).codeHash ≠ EMPTY_CODE_HASH → isValidDelegation code = true →
      keccak256 code ≠ (tx.getAccount address).codeHash

/-- The property passes to a state whose accounts with nonce 0 and code are unchanged. -/
private theorem DelegationsHaveNonce.of_unchanged {tx tx' : TransactionState}
    (h : DelegationsHaveNonce tx)
    (hacc : ∀ address, (tx'.getAccount address).nonce = 0 →
      (tx'.getAccount address).codeHash ≠ EMPTY_CODE_HASH →
      (tx.getAccount address).nonce = 0 ∧
        (tx.getAccount address).codeHash = (tx'.getAccount address).codeHash) :
    DelegationsHaveNonce tx' := by
  intro address code hn hc hv
  obtain ⟨hn', hc'⟩ := hacc address hn hc
  rw [← hc']
  exact h address code hn' (hc' ▸ hc) hv

/-- The property passes to a state with the same accounts. -/
private theorem DelegationsHaveNonce.congr {tx tx' : TransactionState}
    (h : DelegationsHaveNonce tx)
    (hacc : ∀ address, tx'.getAccount address = tx.getAccount address) :
    DelegationsHaveNonce tx' :=
  h.of_unchanged fun address hn _ => ⟨hacc address ▸ hn, by rw [hacc address]⟩

/-- Incorporating a transaction into its block keeps the delegation property. -/
theorem DelegationsHaveNonce.ofBlock_incorporateTxIntoBlock {tx : TransactionState}
    (h : DelegationsHaveNonce tx) :
    DelegationsHaveNonce (.ofBlock tx.incorporateTxIntoBlock.blockState) :=
  h.congr (TransactionState.getAccount_ofBlock_incorporateTxIntoBlock tx)

/-! ## Same writes and the rebuild property -/

/-- What a transaction state on `block` keeps of the rebuild property, even after its deletions. -/
structure RebuildEnd (block : BlockState) (tx : TransactionState) : Prop where
  /-- The state runs on `block`. -/
  blockState : tx.blockState = block
  /-- Each returned code has the Keccak-256 hash under which it is read. -/
  code : ∀ hash code, tx.getCode hash = .ok code → keccak256 code = hash
  /-- An account with no nonce or code, missing ones too, had none in `block`, wrote no storage. -/
  plain : ∀ address, ¬HasNonceOrCode tx address →
    ¬HasNonceOrCode (TransactionState.ofBlock block) address ∧
      ∀ key, tx.storageWrites.slot address key = none
  /-- Every wiped storage is at an account with no nonce or code in `block`. -/
  clears : ∀ address, address ∈ tx.storageClears →
    ¬HasNonceOrCode (TransactionState.ofBlock block) address
  /-- No account with nonce 0 has the code hash of a delegation indicator. -/
  delegations : DelegationsHaveNonce tx

/-- The property of a transaction state on `block` that execution from Spurious Dragon keeps.

It adds to what the end of a transaction keeps a fact on the accounts that it created. -/
structure RebuildState (block : BlockState) (tx : TransactionState) : Prop
    extends RebuildEnd block tx where
  /-- Every account that the transaction created had no nonce or code in the block state. -/
  created : ∀ address, address ∈ tx.createdAccounts →
    ¬HasNonceOrCode (TransactionState.ofBlock block) address

/-- With no write on top of a block state, the rebuild property holds.

Each code read there must have its hash, and no account with nonce 0 a delegation's hash. -/
theorem RebuildState.ofBlock {block : BlockState}
    (code : ∀ hash code, (TransactionState.ofBlock block).getCode hash = .ok code →
      keccak256 code = hash)
    (delegations : DelegationsHaveNonce (.ofBlock block)) :
    RebuildState block (.ofBlock block) where
  blockState := rfl
  code := code
  plain _ hnc := ⟨hnc, fun _ => rfl⟩
  clears _ hmem := absurd hmem Std.ExtTreeSet.not_mem_empty
  created _ hmem := absurd hmem Std.ExtTreeSet.not_mem_empty
  delegations := delegations

/-- Same writes on the same block state keep the rebuild property, if each creation was plain. -/
private theorem RebuildState.of_sameWrites_of_created {block : BlockState}
    {tx tx' : TransactionState} (valid : RebuildState block tx) (h : SameWrites tx' tx)
    (hp : tx'.blockState = tx.blockState)
    (hcreated : ∀ address, address ∈ tx'.createdAccounts →
      ¬HasNonceOrCode (TransactionState.ofBlock block) address) :
    RebuildState block tx' where
  created := hcreated
  delegations := valid.delegations.congr (h.getAccount hp)
  blockState := hp.trans valid.blockState
  code hash code hread := valid.code hash code ((h.getCode hp hash).symm.trans hread)
  clears address hmem := valid.clears address (h.storageClears ▸ hmem)
  plain address hnc := by
    have hnc' : ¬HasNonceOrCode tx address :=
      fun hc => hnc ((HasNonceOrCode.congr (h.getAccount hp address)).mpr hc)
    obtain ⟨hb0, hslot⟩ := valid.plain address hnc'
    refine ⟨hb0, fun key => ?_⟩
    rw [h.storageWrites]
    exact hslot key

/-- Same writes and created accounts on the same block state keep the rebuild property. -/
theorem RebuildState.of_sameWrites {block : BlockState} {tx tx' : TransactionState}
    (valid : RebuildState block tx) (h : SameWrites tx' tx) (hp : tx'.blockState = tx.blockState)
    (hc : tx'.createdAccounts = tx.createdAccounts) : RebuildState block tx' :=
  valid.of_sameWrites_of_created h hp fun address hmem => valid.created address (hc ▸ hmem)

/-- Adding reads keeps the rebuild property. -/
private theorem RebuildState.of_readsMore {block : BlockState} {tx tx' : TransactionState}
    (valid : RebuildState block tx) (h : tx.ReadsMore tx') : RebuildState block tx' := by
  rw [h.rest]
  exact valid.of_sameWrites (SameWrites.withReadsOf _ _) rfl rfl

/-- Restoring a snapshot keeps the rebuild property that both states have. -/
theorem RebuildState.restoreTxState {block : BlockState} {tx snapshot : TransactionState}
    (vsnap : RebuildState block snapshot) (vtx : RebuildState block tx) :
    RebuildState block (tx.restoreTxState snapshot) :=
  vsnap.of_sameWrites_of_created (sameWrites_restoreTxState tx snapshot)
    (vtx.blockState.trans vsnap.blockState.symm) vtx.created

/-- An unwritten storage slot reads its value in the block, if each wipe hid only zero words.

That ties the storage of a call to the storage of the block state at every key not written. -/
theorem RebuildEnd.getStorage_of_slot_eq_none {block : BlockState} {tx : TransactionState}
    (valid : RebuildEnd block tx)
    (hwipe : ∀ address, address ∈ tx.storageClears →
      ∀ key, (TransactionState.ofBlock block).getStorage address key = 0)
    {address : Address} {key : Bytes32} (hslot : tx.storageWrites.slot address key = none) :
    tx.getStorage address key = (TransactionState.ofBlock block).getStorage address key := by
  have hof : ∀ addr k, (TransactionState.ofBlock block).getStorage addr k =
      match block.storageWrites.slot addr k with
      | some value => value
      | none =>
        if addr ∈ block.storageClears then 0 else block.preState.getStorage addr k := by
    intro addr k
    unfold TransactionState.getStorage TransactionState.ofBlock
    dsimp only
    have hempty : (∅ : State.StorageMap).slot addr k = none := rfl
    have hnot : addr ∉ (∅ : Std.ExtTreeSet Address) := Std.ExtTreeSet.not_mem_empty
    simp only [hempty, hnot, ↓reduceIte]
    rfl
  rw [hof address key]
  unfold TransactionState.getStorage
  simp only [hslot, valid.blockState]
  split
  · rename_i hmem
    have h0 := hwipe address hmem key
    rw [hof address key] at h0
    exact h0.symm
  · rfl

/-! ## The block states of a body -/

/-- Each account of `block` with no nonce or code had none in `pre`.

Each word of its storage is zero or its word in `pre`. -/
def PlainKept (pre : State.State) (block : BlockState) : Prop :=
  ∀ address, ¬HasNonceOrCode (.ofBlock block) address →
    ¬HasNonceOrCode (.ofBlock ⟨pre, ∅, ∅, ∅, ∅⟩) address ∧
      ∀ key, (TransactionState.ofBlock block).getStorage address key = 0 ∨
        (TransactionState.ofBlock block).getStorage address key = pre.getStorage address key

/-- A block state on top of `pre` that each call of a body keeps, for the rebuild of the block. -/
structure RebuildReady (pre : State.State) (block : BlockState) : Prop where
  /-- Each code read has its Keccak-256 hash. -/
  code : ∀ hash code, (TransactionState.ofBlock block).getCode hash = .ok code →
    keccak256 code = hash
  /-- No account with nonce 0 has the code hash of a delegation indicator. -/
  delegations : DelegationsHaveNonce (.ofBlock block)
  /-- Each account with no nonce or code kept its storage from `pre`, or lost it to a wipe. -/
  plain : PlainKept pre block

/-- The address had a nonce or code in `pre`, or held no storage there.

A wipe of its storage in a block on `pre` hides no word that the block access list misses. -/
def WipeAllowed (pre : State.State) (address : Address) : Prop :=
  HasNonceOrCode (.ofBlock ⟨pre, ∅, ∅, ∅, ∅⟩) address ∨ ∀ key, pre.getStorage address key = 0

/-- A state is ready for the rebuild of a block on it, if its codes and delegations are. -/
theorem RebuildReady.start {pre : State.State}
    (code : ∀ hash code, (TransactionState.ofBlock ⟨pre, ∅, ∅, ∅, ∅⟩).getCode hash = .ok code →
      keccak256 code = hash)
    (delegations : DelegationsHaveNonce (.ofBlock ⟨pre, ∅, ∅, ∅, ∅⟩)) :
    RebuildReady pre ⟨pre, ∅, ∅, ∅, ∅⟩ := by
  refine ⟨code, delegations, fun address hnc => ⟨hnc, fun key => .inr ?_⟩⟩
  -- With no write and no wipe, each word is the word of `pre`.
  unfold TransactionState.getStorage TransactionState.ofBlock
  dsimp only
  have hempty : (∅ : State.StorageMap).slot address key = none := rfl
  have hnot : address ∉ (∅ : Std.ExtTreeSet Address) := Std.ExtTreeSet.not_mem_empty
  simp only [hempty, hnot, ↓reduceIte]

/-- On a block state that is ready, each wipe of a transaction at an allowed address hid zeros. -/
theorem RebuildEnd.wipes_zero {pre : State.State} {block : BlockState} {tx : TransactionState}
    (valid : RebuildEnd block tx) (kept : PlainKept pre block)
    (hwipes : ∀ address ∈ tx.storageClears, WipeAllowed pre address) :
    ∀ address, address ∈ tx.storageClears →
      ∀ key, (TransactionState.ofBlock block).getStorage address key = 0 := by
  intro address hmem key
  -- The wiped address had no nonce or code in the block, so none in `pre`.
  obtain ⟨hpre, hword⟩ := kept address (valid.clears address hmem)
  rcases hwipes address hmem with hc | hzero
  · exact absurd hc hpre
  · rcases hword key with h0 | hkept
    · exact h0
    · rw [hkept, hzero]

/-- After a transaction state with the rebuild property, the block state stays ready. -/
theorem RebuildEnd.rebuildReady {pre : State.State} {block : BlockState} {tx : TransactionState}
    (valid : RebuildEnd block tx) (ready : RebuildReady pre block) :
    RebuildReady pre tx.incorporateTxIntoBlock.blockState := by
  refine ⟨fun hash code read => ?_, valid.delegations.ofBlock_incorporateTxIntoBlock,
    fun address hnc => ?_⟩
  · change tx.incorporateTxIntoBlock.getCode hash = .ok code at read
    rw [TransactionState.getCode_incorporateTxIntoBlock] at read
    exact valid.code hash code read
  -- An account plain after the transaction was plain in it, in the block and in `pre`.
  have hnc' : ¬HasNonceOrCode tx address := fun hc => hnc ((HasNonceOrCode.congr
    (TransactionState.getAccount_ofBlock_incorporateTxIntoBlock tx address)).mpr hc)
  obtain ⟨hblock, hslot⟩ := valid.plain address hnc'
  obtain ⟨hpre, hword⟩ := ready.plain address hblock
  refine ⟨hpre, fun key => ?_⟩
  change tx.incorporateTxIntoBlock.getStorage address key = 0 ∨
    tx.incorporateTxIntoBlock.getStorage address key = pre.getStorage address key
  rw [TransactionState.getStorage_incorporateTxIntoBlock]
  -- With no write, the word is 0 after a wipe, else the word of the block.
  by_cases hclear : address ∈ tx.storageClears
  · left
    unfold TransactionState.getStorage
    simp only [hslot key, hclear, ↓reduceIte]
  · have hsame : tx.getStorage address key =
        (TransactionState.ofBlock block).getStorage address key := by
      unfold TransactionState.getStorage TransactionState.ofBlock
      have hempty : (∅ : State.StorageMap).slot address key = none := rfl
      have hnot : address ∉ (∅ : Std.ExtTreeSet Address) := Std.ExtTreeSet.not_mem_empty
      simp only [hslot key, hclear, valid.blockState, hempty, hnot, ↓reduceIte]
    rw [hsame]
    exact hword key

/-! ## Transitions of the transaction state -/

/-- An account with a nonce or code is not empty when set. -/
private theorem accountExistsAndIsEmpty_setAccount_of_hasNonceOrCode
    {tx : TransactionState} {address : Address} {account : Account}
    (h : 1 ≤ account.nonce ∨ account.codeHash ≠ EMPTY_CODE_HASH) :
    (tx.setAccount address (some account)).accountExistsAndIsEmpty address = false := by
  rcases h with hn | hc
  · have hne : account.nonce ≠ 0 := by omega
    simp [TransactionState.accountExistsAndIsEmpty,
      TransactionState.getAccountOptional_setAccount_self, hne]
  · exact TransactionState.accountExistsAndIsEmpty_setAccount_of_code hc

/-- A change whose result has a nonce or code records a read, then sets the account. -/
private theorem modifyState_eq_of_hasNonceOrCode {tx tx' : TransactionState} {address : Address}
    {f : Account → Except StateError Account} (h : tx.modifyState fork address f = .ok tx')
    (keeps : ∀ account, f (tx.getAccount address) = .ok account →
      1 ≤ account.nonce ∨ account.codeHash ≠ EMPTY_CODE_HASH) :
    ∃ account, f (tx.getAccount address) = .ok account ∧
      tx' = (tx.recordAccountRead address).setAccount address (some account) := by
  obtain ⟨account, hf, rfl⟩ := TransactionState.modifyState_eq_ok_iff.mp h
  refine ⟨account, hf, ?_⟩
  split
  · rename_i hc
    simp [accountExistsAndIsEmpty_setAccount_of_hasNonceOrCode (keeps account hf)] at hc
  · rfl

/-- Writing storage at an account with a nonce or code keeps the rebuild property. -/
theorem RebuildState.setStorage {block : BlockState} {tx tx' : TransactionState}
    {address : Address} {key : Bytes32} {value : U256}
    (valid : RebuildState block tx) (hnc : HasNonceOrCode tx address)
    (h : tx.setStorage address key value = .ok tx') :
    RebuildState block tx' ∧ KeepsNonceOrCode tx tx' := by
  have hacc : ∀ other, tx'.getAccount other = tx.getAccount other := by
    intro other
    simp only [TransactionState.getAccount, TransactionState.getAccountOptional_setStorage h]
  refine ⟨?_, keepsNonceOrCode_setStorage h⟩
  obtain ⟨-, rfl⟩ := (TransactionState.setStorage_eq_ok_iff ..).1 h
  refine ⟨⟨valid.blockState, valid.code, fun other hnot => ?_, valid.clears,
    valid.delegations.congr hacc⟩, valid.created⟩
  have hnot' : ¬HasNonceOrCode tx other :=
    fun hc => hnot ((HasNonceOrCode.congr (hacc other)).mpr hc)
  have hne : other ≠ address := fun heq => hnot' (heq ▸ hnc)
  obtain ⟨hb0, hslot⟩ := valid.plain other hnot'
  refine ⟨hb0, fun slot => ?_⟩
  simp only [StorageMap.slot, Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq,
    eq_comm (a := address), hne, ↓reduceIte]
  exact hslot slot

/-- Writing transient storage keeps the rebuild property. -/
theorem RebuildState.setTransientStorage {block : BlockState} {tx : TransactionState}
    (valid : RebuildState block tx) (address : Address) (key : Bytes32) (value : U256) :
    RebuildState block (tx.setTransientStorage address key value) ∧
      KeepsNonceOrCode tx (tx.setTransientStorage address key value) :=
  ⟨⟨⟨valid.blockState, valid.code, valid.plain, valid.clears,
      valid.delegations.congr fun _ => rfl⟩, valid.created⟩,
    keepsNonceOrCode_setTransientStorage tx address key value⟩

/-- Touching an account keeps the rebuild property. -/
theorem RebuildState.touchAccount {block : BlockState} {tx : TransactionState}
    (valid : RebuildState block tx) (address : Address) :
    RebuildState block (tx.touchAccount address) ∧
      KeepsNonceOrCode tx (tx.touchAccount address) := by
  have hacc : ∀ other, (tx.touchAccount address).getAccount other = tx.getAccount other := by
    intro other
    by_cases hne : other = address
    · subst hne
      exact TransactionState.getAccount_touchAccount_self tx other
    · exact TransactionState.getAccount_touchAccount hne
  have hclears : (tx.touchAccount address).storageClears = tx.storageClears := by
    unfold TransactionState.touchAccount
    split <;> rfl
  have hwrites : (tx.touchAccount address).storageWrites = tx.storageWrites := by
    unfold TransactionState.touchAccount
    split <;> rfl
  have hcreated : (tx.touchAccount address).createdAccounts = tx.createdAccounts := by
    unfold TransactionState.touchAccount
    split <;> rfl
  refine ⟨⟨⟨(TransactionState.blockState_touchAccount tx address).trans valid.blockState,
      fun hash code hread => valid.code hash code
        ((TransactionState.getCode_touchAccount tx address hash).symm.trans hread),
      fun other hnot => by
        obtain ⟨hb0, hslot⟩ :=
          valid.plain other fun hc => hnot ((HasNonceOrCode.congr (hacc other)).mpr hc)
        exact ⟨hb0, fun key => hwrites ▸ hslot key⟩,
      fun other hmem => valid.clears other (hclears ▸ hmem),
      valid.delegations.congr hacc⟩,
      fun other hmem => valid.created other (hcreated ▸ hmem)⟩,
    keepsNonceOrCode_touchAccount tx address⟩

/-- Raising the nonce of an account keeps the rebuild property. -/
theorem RebuildState.incrementNonce {block : BlockState} {tx tx' : TransactionState}
    {address : Address} (valid : RebuildState block tx)
    (h : tx.incrementNonce fork address = .ok tx') :
    RebuildState block tx' ∧ KeepsNonceOrCode tx tx' ∧ HasNonceOrCode tx' address := by
  obtain ⟨account, hf, htx'⟩ := modifyState_eq_of_hasNonceOrCode h fun acc hacc => by
    cases hacc
    exact .inl (Nat.succ_le_succ (Nat.zero_le _))
  cases hf
  obtain ⟨hself, hother⟩ := TransactionState.getAccount_incrementNonce h
  have hnc_self : HasNonceOrCode tx' address := by
    left
    rw [hself]
    exact Nat.succ_le_succ (Nat.zero_le _)
  refine ⟨?_, keepsNonceOrCode_incrementNonce h, hnc_self⟩
  have hp : tx'.blockState = block :=
    (TransactionState.blockState_incrementNonce h).trans valid.blockState
  have hclears : tx'.storageClears = tx.storageClears := by subst htx'; rfl
  have hwrites : tx'.storageWrites = tx.storageWrites := by subst htx'; rfl
  have hcreated : tx'.createdAccounts = tx.createdAccounts := by subst htx'; rfl
  refine ⟨⟨hp, fun hash code hread => valid.code hash code
      ((TransactionState.getCode_modifyState h) ▸ hread),
    fun other hnot => ?_,
    fun other hmem => valid.clears other (hclears ▸ hmem),
    valid.delegations.of_unchanged fun other hn _ => ?_⟩,
    fun other hmem => valid.created other (hcreated ▸ hmem)⟩
  · have hne : other ≠ address := fun heq => hnot (heq ▸ hnc_self)
    have ho : tx'.getAccount other = tx.getAccount other := by
      simp only [TransactionState.getAccount, hother other hne]
    obtain ⟨hb0, hslot⟩ := valid.plain other fun hc => hnot ((HasNonceOrCode.congr ho).mpr hc)
    exact ⟨hb0, fun key => hwrites ▸ hslot key⟩
  · have hne : other ≠ address := by
      rintro rfl
      rw [hself] at hn
      exact Nat.succ_ne_zero _ hn
    have ho : tx'.getAccount other = tx.getAccount other := by
      simp only [TransactionState.getAccount, hother other hne]
    exact ⟨ho ▸ hn, by rw [ho]⟩

/-- Adding ether to `target` keeps the rebuild property. -/
theorem RebuildState.createEther {block : BlockState} {tx tx' : TransactionState}
    {target : Address} {amount : U256} (valid : RebuildState block tx)
    (h : tx.createEther fork target amount = .ok tx') :
    RebuildState block tx' ∧ KeepsNonceOrCode tx tx' := by
  have hk := keepsNonceOrCode_createEther h
  refine ⟨?_, hk⟩
  have hp : tx'.blockState = block :=
    (TransactionState.blockState_createEther h).trans valid.blockState
  have hempty_of_empty := getAccount_eq_empty_of_createEther h
  refine ⟨⟨hp, fun hash code hread => valid.code hash code
      ((TransactionState.getCode_modifyState h) ▸ hread), ?_, ?_,
    valid.delegations.of_unchanged fun other hn _ => ?_⟩,
    fun other hmem =>
      valid.created other ((TransactionState.createdAccounts_modifyState h) ▸ hmem)⟩
  · intro other hnot
    obtain ⟨hb0, hslot⟩ := valid.plain other fun hc => hnot (hk.2 other hc)
    refine ⟨hb0, fun key => ?_⟩
    obtain ⟨account, -, rfl⟩ := TransactionState.modifyState_eq_ok_iff.mp h
    split
    · by_cases hne : other = target
      · subst hne
        simp [TransactionState.destroyAccount, TransactionState.setAccount,
          TransactionState.destroyStorage, StorageMap.slot]
      · simp only [TransactionState.destroyAccount, TransactionState.setAccount,
          TransactionState.destroyStorage, TransactionState.recordAccountRead,
          StorageMap.slot, Std.ExtTreeMap.getElem?_erase, Std.compare_eq_iff_eq,
          eq_comm (a := target), hne, ↓reduceIte]
        exact hslot key
    · exact hslot key
  · intro other hmem
    obtain ⟨account, hf, hdef⟩ := TransactionState.modifyState_eq_ok_iff.mp h
    rw [hdef] at hmem
    split at hmem
    · rename_i hdel
      -- The deleted target is empty after the change, so it had no nonce or code before.
      have hempty_acc : account = EMPTY_ACCOUNT := by
        have he := TransactionState.eq_empty_of_accountExistsAndIsEmpty
          (Bool.and_eq_true_iff.mp hdel).2
        simpa [TransactionState.getAccount, TransactionState.getAccountOptional_setAccount_self]
          using he
      have htx'_empty : tx'.getAccount target = EMPTY_ACCOUNT := by
        obtain ⟨acc, hf', hself, -⟩ := TransactionState.modifyState_eq_ok h
        rw [hf, Except.ok.injEq] at hf'
        subst hf'
        exact hself.trans hempty_acc
      simp only [TransactionState.destroyAccount, TransactionState.setAccount,
        TransactionState.destroyStorage, TransactionState.recordAccountRead,
        Std.ExtTreeSet.mem_insert, Std.compare_eq_iff_eq] at hmem
      rcases hmem with rfl | hmem
      · exact (valid.plain _ fun hc => hc.ne_empty (hempty_of_empty _ htx'_empty)).1
      · exact valid.clears other hmem
    · exact valid.clears other hmem
  · obtain ⟨-, hn', hc'⟩ := TransactionState.getAccount_createEther h other
    exact ⟨hn' ▸ hn, hc'.symm⟩

/-- Changing an account that keeps a nonce or code keeps the rebuild property. -/
private theorem RebuildState.modifyState_of_hasNonceOrCode {block : BlockState}
    -- The states before and after the change, and the changed address.
    {tx tx' : TransactionState} {address : Address}
    -- The change `f` of the account.
    {f : Account → Except StateError Account}
    -- The state before has the rebuild property.
    (valid : RebuildState block tx)
    -- Changing the account at `address` by `f` succeeds with `tx'`.
    (h : tx.modifyState fork address f = .ok tx')
    -- The change does not lower the nonce of the account.
    (hnonce : ∀ account, f (tx.getAccount address) = .ok account →
      (tx.getAccount address).nonce ≤ account.nonce)
    -- The changed account has a nonce of at least 1 or nonempty code.
    (hkeeps : ∀ account, f (tx.getAccount address) = .ok account →
      1 ≤ account.nonce ∨ account.codeHash ≠ EMPTY_CODE_HASH)
    -- A changed account at nonce 0 keeps its code hash.
    (hcode : ∀ account, f (tx.getAccount address) = .ok account → account.nonce = 0 →
      account.codeHash = (tx.getAccount address).codeHash) :
    -- The state after has the rebuild property.
    RebuildState block tx' := by
  obtain ⟨account, hf, htx'⟩ := modifyState_eq_of_hasNonceOrCode h hkeeps
  obtain ⟨acc', hf', hself, hother⟩ := TransactionState.modifyState_eq_ok h
  rw [hf, Except.ok.injEq] at hf'
  subst hf'
  have hnc_self : HasNonceOrCode tx' address := by
    unfold HasNonceOrCode
    rw [hself]
    exact hkeeps account hf
  have hp : tx'.blockState = block :=
    (TransactionState.blockState_modifyState h).trans valid.blockState
  have hclears : tx'.storageClears = tx.storageClears := by subst htx'; rfl
  have hwrites : tx'.storageWrites = tx.storageWrites := by subst htx'; rfl
  have hcreated : tx'.createdAccounts = tx.createdAccounts := by subst htx'; rfl
  refine ⟨⟨hp, fun hash code hread => valid.code hash code
      ((TransactionState.getCode_modifyState h) ▸ hread),
    fun other hnot => ?_,
    fun other hmem => valid.clears other (hclears ▸ hmem),
    valid.delegations.of_unchanged fun other hn _ => ?_⟩,
    fun other hmem => valid.created other (hcreated ▸ hmem)⟩
  · have hne : other ≠ address := fun heq => hnot (heq ▸ hnc_self)
    obtain ⟨hb0, hslot⟩ :=
      valid.plain other fun hc => hnot ((HasNonceOrCode.congr (hother other hne)).mpr hc)
    exact ⟨hb0, fun key => hwrites ▸ hslot key⟩
  · by_cases hne : other = address
    · subst hne
      rw [hself] at hn ⊢
      exact ⟨Nat.eq_zero_of_le_zero (hn ▸ hnonce account hf), (hcode account hf hn).symm⟩
    · rw [hother other hne] at hn ⊢
      exact ⟨hn, rfl⟩

/-- Setting the balance of an account that has a nonce or code keeps the rebuild property. -/
theorem RebuildState.setAccountBalance {block : BlockState} {tx tx' : TransactionState}
    {address : Address} {amount : U256} (valid : RebuildState block tx)
    (hnc : HasNonceOrCode tx address) (h : tx.setAccountBalance fork address amount = .ok tx') :
    RebuildState block tx' ∧ KeepsNonceOrCode tx tx' := by
  refine ⟨valid.modifyState_of_hasNonceOrCode h
    (fun account hf => by cases hf; exact Nat.le_refl _)
    (fun account hf => by cases hf; exact hnc)
    (fun account hf _ => by cases hf; rfl), keepsNonceOrCode_setAccountBalance h⟩

/-- Moving ether from an account that has a nonce or code keeps the rebuild property. -/
theorem RebuildState.moveEther {block : BlockState} {tx tx' : TransactionState}
    {sender recipient : Address} {amount : U256} (valid : RebuildState block tx)
    (hnc : HasNonceOrCode tx sender) (h : tx.moveEther fork sender recipient amount = .ok tx') :
    RebuildState block tx' ∧ KeepsNonceOrCode tx tx' := by
  refine ⟨?_, keepsNonceOrCode_moveEther h⟩
  obtain ⟨debited, hdeb, hcred⟩ := Base.bind_ok_iff.mp h
  have hdebit : ∀ account, Account.debit sender amount (tx.getAccount sender) = .ok account →
      account.nonce = (tx.getAccount sender).nonce ∧
        account.codeHash = (tx.getAccount sender).codeHash := by
    intro account hf
    rw [Account.debit_frame hf]
    exact ⟨rfl, rfl⟩
  have v1 := valid.modifyState_of_hasNonceOrCode hdeb
    (fun account hf => by rw [(hdebit account hf).1]; exact Nat.le_refl _)
    (fun account hf => by
      obtain ⟨hn, hc⟩ := hdebit account hf
      rw [hn, hc]
      exact hnc)
    (fun account hf _ => (hdebit account hf).2)
  exact (v1.createEther hcred).1

/-- SELFDESTRUCT moving the balance of an account with a nonce or code keeps the property. -/
theorem RebuildState.selfdestructTransfer {block : BlockState} {tx tx' : TransactionState}
    {originator beneficiary : Address} (valid : RebuildState block tx)
    (hnc : HasNonceOrCode tx originator)
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') :
    RebuildState block tx' ∧ KeepsNonceOrCode tx tx' := by
  refine ⟨?_, keepsNonceOrCode_selfdestructTransfer h⟩
  rcases selfdestructTransfer_eq_ok h with
    ⟨-, moved, hm, ⟨-, h⟩ | ⟨-, rfl⟩⟩ | ⟨-, credited, hc, h⟩
  · obtain ⟨v1, k1⟩ := valid.moveEther hnc hm
    exact (v1.setAccountBalance (k1.2 originator hnc) h).1
  · exact (valid.moveEther hnc hm).1
  · obtain ⟨v1, k1⟩ := valid.createEther hc
    exact (v1.setAccountBalance (k1.2 originator hnc) h).1

/-- Wiping the storage of a deployable address and marking it created keeps the rebuild property. -/
private theorem RebuildState.destroyStorage_markAccountCreated {block : BlockState}
    {tx : TransactionState} {address : Address} (valid : RebuildState block tx)
    (hdep : tx.accountDeployable address = true) :
    RebuildState block ((tx.destroyStorage address).markAccountCreated address) := by
  obtain ⟨hn0, hc0⟩ := TransactionState.accountDeployable_eq_true_iff.mp hdep
  -- The wiped and created address has no nonce or code, so it had none in the block.
  have hblock := (valid.plain address (not_hasNonceOrCode_iff.mpr ⟨hn0, hc0⟩)).1
  have hacc : ∀ other,
      ((tx.destroyStorage address).markAccountCreated address).getAccount other =
        tx.getAccount other := fun _ => rfl
  refine ⟨⟨valid.blockState, valid.code, ?_, ?_, valid.delegations.congr hacc⟩, ?_⟩
  · intro other hnot
    obtain ⟨hb0, hslot⟩ := valid.plain other hnot
    refine ⟨hb0, fun key => ?_⟩
    by_cases hne : other = address
    · subst hne
      simp [TransactionState.markAccountCreated, TransactionState.destroyStorage, StorageMap.slot]
    · simp only [TransactionState.markAccountCreated, TransactionState.destroyStorage,
        StorageMap.slot, Std.ExtTreeMap.getElem?_erase, Std.compare_eq_iff_eq,
        eq_comm (a := address), hne, ↓reduceIte]
      exact hslot key
  · intro other hmem
    simp only [TransactionState.markAccountCreated, TransactionState.destroyStorage,
      Std.ExtTreeSet.mem_insert, Std.compare_eq_iff_eq] at hmem
    rcases hmem with rfl | hmem
    · exact hblock
    · exact valid.clears other hmem
  · intro other hmem
    simp only [TransactionState.markAccountCreated, TransactionState.destroyStorage,
      Std.ExtTreeSet.mem_insert, Std.compare_eq_iff_eq] at hmem
    rcases hmem with rfl | hmem
    · exact hblock
    · exact valid.created other hmem

/-- From Spurious Dragon, preparing a creation at a deployable address keeps the rebuild property.

It also raises the nonce of the new address to at least 1. -/
theorem RebuildState.prepareCreation (hfork : .spuriousDragon ≤ fork) {block : BlockState}
    {tx prepared : TransactionState} {address : Address} (valid : RebuildState block tx)
    (hdep : tx.accountDeployable address = true)
    (h : prepareCreation fork tx address = .ok prepared) :
    RebuildState block prepared ∧ KeepsNonceOrCode tx prepared ∧
      1 ≤ (prepared.getAccount address).nonce := by
  have hk := keepsNonceOrCode_prepareCreation h
  have hinc := incrementNonce_eq_of_prepareCreation hfork h
  obtain ⟨v2, -, -⟩ := (valid.destroyStorage_markAccountCreated hdep).incrementNonce hinc
  exact ⟨v2, hk, nonce_prepareCreation hfork h⟩

/-- Setting the code of an account with a positive nonce keeps the rebuild property. -/
theorem RebuildState.setCode {block : BlockState} {tx tx' : TransactionState}
    {address : Address} {code : ByteArray} (valid : RebuildState block tx)
    (hnonce : 1 ≤ (tx.getAccount address).nonce) (h : tx.setCode fork address code = .ok tx') :
    RebuildState block tx' ∧ KeepsNonceOrCode tx tx' := by
  refine ⟨?_, keepsNonceOrCode_setCode hnonce h⟩
  have hcode : ∀ hash bytes, tx'.getCode hash = .ok bytes → keccak256 bytes = hash := by
    intro hash bytes hread
    by_cases heq : hash = keccak256 code
    · subst heq
      by_cases hempty_hash : keccak256 code = EMPTY_CODE_HASH
      · rw [hempty_hash] at hread ⊢
        have hok : tx'.getCode EMPTY_CODE_HASH = .ok .empty := by
          simp [TransactionState.getCode]
        rw [hok, Except.ok.injEq] at hread
        subst hread
        rfl
      · have hself := TransactionState.getCode_setCode_self h hempty_hash
        rw [hself, Except.ok.injEq] at hread
        subst hread
        rfl
    · rw [TransactionState.getCode_setCode_of_ne h heq] at hread
      exact valid.code hash bytes hread
  dsimp only [TransactionState.setCode] at h
  split at h
  · exact valid.modifyState_of_hasNonceOrCode h
      (fun account hf => by cases hf; exact Nat.le_refl _)
      (fun account hf => by cases hf; exact .inl hnonce)
      (fun account hf h0 => by cases hf; exact absurd h0 (Nat.pos_iff_ne_zero.mp hnonce))
  · rename_i hne_hash
    let mid : TransactionState :=
      { tx with codeWrites := tx.codeWrites.insert (keccak256 code) code }
    have hmid : RebuildState block mid :=
      ⟨⟨valid.blockState,
        fun hash bytes hread => by
          rw [← TransactionState.getCode_modifyState h] at hread
          exact hcode hash bytes hread,
        valid.plain, valid.clears, valid.delegations.congr fun _ => rfl⟩,
        valid.created⟩
    exact hmid.modifyState_of_hasNonceOrCode h
      (fun account hf => by cases hf; exact Nat.le_refl _)
      (fun account hf => by cases hf; exact .inl hnonce)
      (fun account hf h0 => by cases hf; exact absurd h0 (Nat.pos_iff_ne_zero.mp hnonce))

/-- Depositing code keeps the rebuild property.

It needs the target of the creation to have a positive nonce. -/
theorem RebuildState.depositCode {block : BlockState} {snapshot : TransactionState}
    {evm after : Evm fork Meter} (vsnap : RebuildState block snapshot)
    (vevm : RebuildState block evm.state) (hk : KeepsNonceOrCode snapshot evm.state)
    (hnonce : 1 ≤ (evm.state.getAccount evm.message.currentTarget).nonce)
    (h : depositCode fork snapshot evm = .ok after) :
    RebuildState block after.state ∧ KeepsNonceOrCode snapshot after.state := by
  refine ⟨?_, keepsNonceOrCode_depositCode hk
    (vevm.blockState.trans vsnap.blockState.symm) hnonce h⟩
  obtain ⟨-, -, hcases⟩ := depositCode_cases h
  rcases hcases with hrest | hsame | hset
  · rw [hrest]
    exact vsnap.restoreTxState vevm
  · rw [hsame]
    exact vevm
  · exact (vevm.setCode hnonce hset).1

/-- Starting the state of a call keeps the rebuild property. -/
theorem RebuildState.startState {block : BlockState} {tx : TransactionState}
    (valid : RebuildState block tx) (message : Message fork) :
    RebuildState block (startState fork message tx) ∧
      KeepsNonceOrCode tx (startState fork message tx) := by
  refine ⟨?_, keepsNonceOrCode_startState message tx⟩
  rcases startState_cases message tx with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
  · exact (valid.touchAccount message.currentTarget).1
  · exact valid

/-- Rolling back on error to a snapshot with the rebuild property keeps the property. -/
theorem RebuildState.rollbackOnError {block : BlockState} {snapshot : TransactionState}
    {ended : Evm fork Meter} (vsnap : RebuildState block snapshot)
    (vended : RebuildState block ended.state) (hk : KeepsNonceOrCode snapshot ended.state) :
    RebuildState block (rollbackOnError snapshot ended).state ∧
      KeepsNonceOrCode snapshot (rollbackOnError snapshot ended).state := by
  refine ⟨?_, keepsNonceOrCode_rollbackOnError hk (vended.blockState.trans vsnap.blockState.symm)⟩
  rcases rollbackOnError_cases snapshot ended with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr]
  · exact vsnap.restoreTxState vended
  · exact vended

/-! ## Steps of an EVM frame -/

/-- A step keeps the rebuild property and a nonce or code at the current target.

It needs the first frame to have both. -/
private def RebuildStep (block : BlockState) (a b : Evm fork Meter) : Prop :=
  RebuildState block a.state ∧ HasNonceOrCode a.state a.message.currentTarget →
    RebuildState block b.state ∧ HasNonceOrCode b.state b.message.currentTarget

/-- Each step rule keeps the rebuild property and a nonce or code at the current target.

It needs the first frame to have both. -/
private theorem frameStepRules_rebuildStep (block : BlockState) :
    FrameStepRules fork (RebuildStep (Meter := Meter) block) where
  trans hab hbc ha := hbc (hab ha)
  static h ha := by
    rw [h.message]
    exact ⟨ha.1.of_readsMore h.tracker, (stepRules_keepsNonceOrCode.static h).2 _ ha.2⟩
  sstore _ _ _ _ h ha := by
    obtain ⟨valid, keeps⟩ := ha.1.setStorage ha.2 h
    exact ⟨valid, keeps.2 _ ha.2⟩
  tstore _ address key value ha := by
    obtain ⟨valid, keeps⟩ := ha.1.setTransientStorage address key value
    exact ⟨valid, keeps.2 _ ha.2⟩
  log _ hs _ hm _ ha := by rw [hs, hm]; exact ha
  incrementNonce _ _ _ h ha := by
    obtain ⟨valid, -, hcur⟩ := ha.1.incrementNonce h
    exact ⟨valid, hcur⟩

/-- SELFDESTRUCT keeps the rebuild property and a nonce or code at the current target. -/
private theorem rebuildStep_selfdestructStep {block : BlockState} {evm after : Evm fork Meter}
    (h : selfdestructStep fork evm = .ok after) : RebuildStep block evm after := by
  refine (frameStepRules_rebuildStep block).selfdestructStep ?_ h
  intro evm after beneficiary refund finished
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps finished
  rintro ⟨valid, hcur⟩
  obtain ⟨vafter, keeps⟩ := valid.selfdestructTransfer hcur run.stateOk
  exact ⟨vafter, keeps.2 _ hcur⟩

/-- A creation that a step sends goes to an address where a contract may be deployed.

That holds in the state of the frame that sends it, once the creator has raised its nonce.

The current account of the step must have a nonce or code.

The creator then has a nonce or code in that state too. -/
theorem accountDeployable_of_create_step {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hnc : HasNonceOrCode evm.state evm.message.currentTarget)
    (h : step fork evm = .ok (.child caller message resume)) (ht : message.target = none) :
    caller.state.accountDeployable message.currentTarget = true ∧
      HasNonceOrCode caller.state message.caller := by
  have hdep : evm.state.accountDeployable message.currentTarget = true :=
    step_eq_child_deployable h ht
  unfold Evm.step Evm.stepWith at h
  dsimp (config := { zeta := false }) only [id] at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · rename_i op hop
      split at h
      · cases hr : ‹Evm fork Meter → Except EvmError (Evm fork Meter)› evm <;>
          simp [hr, Functor.map, Except.map] at h
      · split at h
        · rename_i run hm
          rcases messageInstruction_eq_some hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact absurd ht (callStep_target_ne h)
          · obtain ⟨createRun, launched⟩ := createStepUsing_run h
            have sc := createRun.sameContext
            -- In the context and the launch, the frame after the charge becomes `paid`.
            generalize createRun.paid = paid at sc launched
            unfold launchCreateUsing at launched
            dsimp only at launched
            split at launched
            · obtain ⟨_, _, hc'⟩ := Base.map_ok_iff.mp launched
              cases hc'
            obtain ⟨address, -, launched⟩ := Base.bind_ok_iff.mp launched
            rcases keepReads_eq_ok launched with hr | ⟨_, hc'⟩
            · obtain ⟨e1, h1, hr⟩ := Base.bind_ok_iff.mp hr
              obtain ⟨e2, h2, hr⟩ := Base.bind_ok_iff.mp hr
              obtain ⟨state, hst, hr⟩ := Base.bind_ok_iff.mp hr
              split at hr
              · cases hr
                have hst' := Base.mapError_ok_iff.mp hst
                have sc_all := (chargeStateGas_sameContext h1).trans (chargeGas_sameContext h2)
                have hsw_e2 : SameWrites e2.state evm.state := by
                  rw [sc_all.state]
                  obtain ⟨_, ha⟩ := accessAddress_snd (recordAccountRead
                    { paid with returnData := .empty } paid.message.currentTarget) address
                  exact (SameWrites.recordAccountRead _ address).trans
                    (by
                      rw [ha]
                      exact (SameWrites.recordAccountRead paid.state _).trans
                        ⟨by rw [sc.state], by rw [sc.state], by rw [sc.state], by rw [sc.state],
                          by rw [sc.state]⟩)
                have hp_e2 : e2.state.blockState = evm.state.blockState := by
                  rw [sc_all.state]
                  obtain ⟨_, ha⟩ := accessAddress_snd (recordAccountRead
                    { paid with returnData := .empty } paid.message.currentTarget) address
                  change (recordAccountRead
                    (accessAddress _ address).2 address).state.blockState = _
                  rw [ha]
                  exact sc.state ▸ rfl
                obtain ⟨hself, hother⟩ := TransactionState.getAccount_incrementNonce hst'
                have hnc_caller : HasNonceOrCode state paid.message.currentTarget := by
                  left
                  rw [hself]
                  exact Nat.succ_le_succ (Nat.zero_le _)
                refine ⟨?_, hnc_caller⟩
                have hne : address ≠ evm.message.currentTarget := by
                  intro heq
                  subst heq
                  obtain ⟨hn0, hc0⟩ := TransactionState.accountDeployable_eq_true_iff.mp hdep
                  rcases hnc with hn | hc'
                  · exact absurd (hn0 ▸ hn) (by decide)
                  · exact hc' hc0
                have hne' : address ≠ paid.message.currentTarget := by
                  rwa [sc.message]
                have hacc_eq : state.getAccount address = evm.state.getAccount address := by
                  have ho : state.getAccountOptional address =
                      e2.state.getAccountOptional address := hother address hne'
                  exact (congrArg (Option.getD · EMPTY_ACCOUNT) ho).trans
                    (hsw_e2.getAccount hp_e2 address)
                rw [TransactionState.accountDeployable_congr hacc_eq]
                exact hdep
              · obtain ⟨_, _, hr⟩ := Base.bind_ok_iff.mp hr
                cases hr
            · cases hc'
        · cases h
  · simp only [stopStep, Functor.map, Except.map, Except.ok.injEq] at h
    cases h

/-! ## Messages and creations -/

/-- A frame has the rebuild property, and runs code only at an account with a nonce or code. -/
private def FrameInv (block : BlockState) (evm : Evm fork Meter) : Prop :=
  RebuildState block evm.state ∧
    (evm.code.size ≠ 0 → HasNonceOrCode evm.state evm.message.currentTarget)

/-- What a call keeps: the rebuild property, each nonce or code, and its message. -/
def CallRebuild (block : BlockState) (message : Message fork) (state : TransactionState)
    (_substate : Substate) (_meter : Meter) (ended : Evm fork Meter) : Prop :=
  RebuildState block state →
    (message.code.size ≠ 0 → HasNonceOrCode state message.currentTarget) →
    (¬(message.shouldTransferValue = true ∧ message.value ≠ 0) ∨
      HasNonceOrCode state message.caller) →
    ended.message = message ∧ RebuildState block ended.state ∧ KeepsNonceOrCode state ended.state

/-- What a creation keeps: the rebuild property, and each nonce or code. -/
def CreateRebuild (block : BlockState) (message : Message fork) (state : TransactionState)
    (_substate : Substate) (_meter : Meter) (after : Evm fork Meter) : Prop :=
  RebuildState block state → state.accountDeployable message.currentTarget = true →
    (¬(message.shouldTransferValue = true ∧ message.value ≠ 0) ∨
      HasNonceOrCode state message.caller) →
    RebuildState block after.state ∧ KeepsNonceOrCode state after.state

/-- A frame keeps each nonce or code, the block, the message and the code.

It also keeps the rebuild property, if the first frame has the invariant. -/
private def RebuildFrame (block : BlockState) (a b : Evm fork Meter) : Prop :=
  KeepsNonceOrCodeFrame a b ∧ (FrameInv block a → RebuildState block b.state)

/-- The relation composes, from the first frame to the second and from the second to the third.

The frame between keeps a nonce or code at its current target, so it has the invariant too. -/
private theorem RebuildFrame.trans {block : BlockState} {a b c : Evm fork Meter}
    (hab : RebuildFrame block a b) (hbc : RebuildFrame block b c) : RebuildFrame block a c :=
  ⟨stepRules_keepsNonceOrCodeFrame.trans hab.1 hbc.1, fun ia =>
    hbc.2 ⟨hab.2 ia, fun hs => hab.1.1.1.2 _ (hab.1.2.1.symm ▸ ia.2 (hab.1.2.2 ▸ hs))⟩⟩

/-- A call that keeps each nonce or code and the rebuild property. -/
private abbrev RebuildCall (block : BlockState) (message : Message fork)
    (state : TransactionState) (substate : Substate) (meter : Meter) (ended : Evm fork Meter) :
    Prop :=
  KeepsNonceOrCodeCall message state substate meter ended ∧
    CallRebuild block message state substate meter ended

/-- A creation that keeps each nonce or code and the rebuild property. -/
private abbrev RebuildCreate (block : BlockState) (message : Message fork)
    (state : TransactionState) (substate : Substate) (meter : Meter) (ended : Evm fork Meter) :
    Prop :=
  KeepsNonceOrCodeCreate message state substate meter ended ∧
    CreateRebuild block message state substate meter ended

/-- Each step keeps each nonce or code, and the rebuild property from a frame with the invariant.

A message that the step sends must keep them too. -/
private theorem rebuild_step_child {block : BlockState} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : step fork evm = .ok result) :
    StepResult.Keeps (RebuildFrame block)
      (ChildRelByKind (RebuildCall block) (RebuildCreate block)) evm result := by
  have kstep := keepsNonceOrCodeFrame_step h
  -- A frame with no code stops at once and keeps its state.
  by_cases empty : evm.code.size = 0
  · rw [step_of_size_le (by omega)] at h
    cases h
    exact ⟨kstep, fun ia => ia.1⟩
  -- A frame with code has a nonce or code at its target, so the step rules give the rebuild half.
  have rstep := (frameStepRules_rebuildStep block).step
    (C := fun caller _ child => RebuildStep block caller (incorporateChild fork caller child))
    (fun hc => hc) h
  rcases rstep with ⟨-, after, rfl, hsd⟩ | ⟨-, rstep⟩
  · exact ⟨kstep, fun ia => (rebuildStep_selfdestructStep hsd ⟨ia.1, ia.2 empty⟩).1⟩
  cases result with
  | next after => exact ⟨kstep, fun ia => (rstep ⟨ia.1, ia.2 empty⟩).1⟩
  | child caller message resume =>
    refine ⟨⟨kstep.1, fun ia => (rstep.1 ⟨ia.1, ia.2 empty⟩).1⟩, fun child after resumed hchild =>
      ⟨kstep.2 child after resumed
        (ChildRelByKind.mono (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ h => h.1) hchild),
      fun ia => ?_⟩⟩
    rw [(sameContext_of_step_eq_child h resumed).state, state_incorporateChild]
    -- The caller keeps the nonce or code of the current target.
    have kcaller := kstep.1
    have hcur := ia.2 empty
    obtain ⟨vcaller, hcur_caller⟩ := rstep.1 ⟨ia.1, hcur⟩
    unfold ChildRelByKind ChildRel at hchild
    rcases ht : message.target with _ | target
    · simp only [ht] at hchild
      obtain ⟨hdep, hnc_caller⟩ := accountDeployable_of_create_step hcur h ht
      exact (hchild.2 vcaller hdep (.inr hnc_caller)).1
    · simp only [ht] at hchild
      have hcode : message.code.size ≠ 0 → HasNonceOrCode caller.state message.currentTarget := by
        intro hne
        rcases step_eq_child_staticCode h (by simp [ht]) with heq | hstatic
        · rw [heq]
          exact kcaller.1.1.2 _ hcur
        · exact kcaller.1.1.2 _ (.inr (hstatic hne))
      have hval : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) ∨
          HasNonceOrCode caller.state message.caller := by
        by_cases hv : message.shouldTransferValue = true ∧ message.value ≠ 0
        · rw [step_eq_child_caller h hv.1, ← kcaller.2.1]
          exact .inr hcur_caller
        · exact .inl hv
      exact (hchild.2 vcaller hcode hval).2.1

/-- From Spurious Dragon, by induction on gas, calls and creations keep the rebuild property. -/
theorem processMessage_rebuildState_induction [LawfulGasMeter Meter]
    -- The fork is Spurious Dragon or later.
    (hfork : .spuriousDragon ≤ fork)
    -- The block of the rebuild property, and the gas `n` of the message.
    {block : BlockState} (n : Nat) :
    -- Take a call with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call ends with the frame `ended`.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- Under its conditions, it keeps its message, the rebuild property and each nonce or code.
        CallRebuild block message state substate meter ended.val) ∧
    -- Take a creation with `n` gas, its state and substate, and a meter holding at most that gas.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation ends with the frame `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- Under its conditions, the creation keeps the rebuild property and each nonce or code.
        CreateRebuild block message state substate meter ended.val) := by
  -- Each nonce or code that a step or a message keeps comes from the proof that messages keep them.
  have T := stepRules_keepsNonceOrCodeFrame (fork := fork) (Meter := Meter)
  have both := processMessage_rel_byKind (R := RebuildFrame block) (Inv := fun _ => True)
    (Mcall := RebuildCall block) (Mcreate := RebuildCreate block)
    (fun evm => ⟨T.refl evm, fun ia => ia.1⟩) RebuildFrame.trans (fun _ _ => trivial)
    (fun evm error _ => ⟨T.static (staticStep_exceptionalHalt evm error), fun ia => ia.1⟩)
    (fun _ h => rebuild_step_child h)
    (fun evm _ => ⟨T.sameContext ⟨rfl, rfl, rfl, rfl⟩, fun ia => ia.1⟩)
    (fun h _ => ⟨T.static (staticStep_runPrecompile h), fun ia =>
      ia.1.of_readsMore (staticStep_runPrecompile h).tracker⟩)
    ?_ ?_ n
  · exact ⟨fun message state substate meter held hn ended h =>
      (both.1 message state substate meter held hn ended h).2,
    fun message state substate meter held hn ended h =>
      (both.2 message state substate meter held hn ended h).2⟩
  · intro message state entry substate entrySubstate meter ended hentered hrun
    have hframe := hrun trivial
    -- Each nonce or code that the call keeps comes from its frame.
    have kcall := keepsNonceOrCodeCall_rollbackOnError hentered hframe.1
    refine ⟨kcall, fun vstate hcode hval => ⟨kcall.2, ?_, kcall.1.1⟩⟩
    have kentry := keepsNonceOrCode_entered hentered
    have ventry : RebuildState block entry := by
      obtain ⟨vstart, kstart⟩ := vstate.startState message
      rcases hentered with ⟨_, rfl, _⟩ | ⟨ht, hmove, _⟩
      · exact vstart
      · rcases hval with hno | hcaller
        · exact absurd ht hno
        · exact (vstart.moveEther (kstart.2 _ hcaller) hmove).1
    have vended := hframe.2 ⟨ventry, fun hs => kentry.2 _ (hcode hs)⟩
    exact (vstate.rollbackOnError vended (kentry.trans hframe.1.1.1)).1
  · intro message state prepared substate meter evm after hprep hmcall hdep
    -- Each nonce or code that the creation keeps comes from the call of its init code.
    have kcreate := keepsNonceOrCodeCreate_depositCode hfork hprep hmcall.1 hdep
    refine ⟨kcreate, fun vstate hdeploy hval => ⟨?_, kcreate.1⟩⟩
    obtain ⟨vprep, kprep, hnonce_prep⟩ := vstate.prepareCreation hfork hdeploy hprep
    have hval_prep : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) ∨
        HasNonceOrCode prepared message.caller :=
      hval.imp id (kprep.2 _)
    obtain ⟨hmsg, vevm, kevm⟩ := hmcall.2 vprep (fun _ => .inl hnonce_prep) hval_prep
    have hnonce_evm : 1 ≤ (evm.state.getAccount evm.message.currentTarget).nonce := by
      rw [hmsg]
      exact Nat.le_trans hnonce_prep (kevm.1 message.currentTarget)
    exact (vstate.depositCode vevm (kprep.trans kevm) hnonce_evm hdep).1

/-- From Spurious Dragon, a call keeps the rebuild property. -/
theorem processMessage_rebuildState [LawfulGasMeter Meter]
    -- The fork is Spurious Dragon or later.
    (hfork : .spuriousDragon ≤ fork)
    -- The block of the rebuild property, the message, and the state and substate it is sent from.
    {block : BlockState} {message : Message fork} {state : TransactionState} {substate : Substate}
    -- A meter that holds at most the gas of the message.
    {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas}
    -- The frame that ends the call.
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- The state has the rebuild property.
    (valid : RebuildState block state)
    -- A message with code has a target with a nonce or code.
    (hcode : message.code.size ≠ 0 → HasNonceOrCode state message.currentTarget)
    -- The message moves no value, or its caller has a nonce or code.
    (hval : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) ∨
      HasNonceOrCode state message.caller)
    -- The call ends with the frame `ended`.
    (h : processMessage fork message state substate meter held = .ok ended) :
    -- The ended state has the rebuild property.
    RebuildState block ended.val.state ∧
    -- It lowers no nonce, and keeps a nonce or code wherever there was one.
    KeepsNonceOrCode state ended.val.state :=
  ((processMessage_rebuildState_induction hfork message.gas).1 message state substate meter held
    rfl ended h valid hcode hval).2

/-- From Spurious Dragon, a creation keeps the rebuild property. -/
theorem processCreateMessage_rebuildState [LawfulGasMeter Meter]
    -- The fork is Spurious Dragon or later.
    (hfork : .spuriousDragon ≤ fork)
    -- The block of the rebuild property, the message, and the state and substate it is sent from.
    {block : BlockState} {message : Message fork} {state : TransactionState} {substate : Substate}
    -- A meter that holds at most the gas of the message.
    {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas}
    -- The frame that ends the creation.
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- The state has the rebuild property.
    (valid : RebuildState block state)
    -- The target is deployable: it has nonce 0 and no code.
    (hdeploy : state.accountDeployable message.currentTarget = true)
    -- The message moves no value, or its caller has a nonce or code.
    (hval : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) ∨
      HasNonceOrCode state message.caller)
    -- The creation ends with the frame `ended`.
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    -- The ended state has the rebuild property.
    RebuildState block ended.val.state ∧
    -- It lowers no nonce, and keeps a nonce or code wherever there was one.
    KeepsNonceOrCode state ended.val.state :=
  (processMessage_rebuildState_induction hfork message.gas).2 message state substate meter held
    rfl ended h valid hdeploy hval

end EthLib.Execution.Evm
