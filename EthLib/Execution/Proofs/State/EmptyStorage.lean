module

public import EthLib.Execution.Proofs.State.Wiped

/-!
# Proofs: no empty or absent account holds storage

From Paris, [EIP-7523][eip7523] allows no empty account, so a change that leaves one deletes it.

Its storage goes with it, so the writes of the state keep every empty account free of storage.

[eip7523]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7523.md#specification
-/

@[expose] public section

namespace EthLib.Execution.State.TransactionState

open EthLib.Base

variable {fork : Fork} {tx tx' : TransactionState}

/-- Every word of storage of an empty or absent account is 0. -/
def EmptyAccountsHoldNoStorage (tx : TransactionState) : Prop :=
  ∀ address, EmptyAt address tx → ∀ key, tx.getStorage address key = 0

namespace EmptyAccountsHoldNoStorage

/-- A change that keeps each storage or wipes an empty account keeps empty accounts storage-free. -/
theorem of_keptOrWipedEmpty (empty : tx.EmptyAccountsHoldNoStorage)
    (h : ∀ address, KeptOrWipedEmpty address tx tx') : tx'.EmptyAccountsHoldNoStorage := by
  intro address hempty key
  obtain ⟨hs, he⟩ := h address
  rcases hs with hs | ⟨hs, -⟩
  · rw [hs]
    exact empty address (he hempty) key
  · rw [hs]

/-- A state with the accounts and storage of another keeps its empty accounts free of storage. -/
theorem of_sameOutside (empty : tx.EmptyAccountsHoldNoStorage) (h : SameOutside [] tx tx') :
    tx'.EmptyAccountsHoldNoStorage :=
  empty.of_keptOrWipedEmpty fun _ => .of_sameOutside h List.not_mem_nil

end EmptyAccountsHoldNoStorage

/-- From Paris, a change of one account keeps every empty account free of storage. -/
theorem emptyAccountsHoldNoStorage_modifyState {address : Address}
    {f : Account → Except StateError Account} (hfork : .paris ≤ fork)
    (empty : tx.EmptyAccountsHoldNoStorage)
    (h : tx.modifyState fork address f = .ok tx') : tx'.EmptyAccountsHoldNoStorage := by
  intro other hempty key
  rw [getStorage_modifyState h]
  split
  · rfl
  rename_i hdeleted
  by_cases ho : other = address
  · -- From Paris, the change leaves no empty account at its address, so the account is absent.
    subst ho
    exfalso
    have hx := accountExistsAndIsEmpty_modifyState hfork h
    cases hacc : tx'.getAccountOptional other with
    | none => exact hdeleted ⟨rfl, hacc⟩
    | some account =>
      unfold EmptyAt getAccount at hempty
      unfold accountExistsAndIsEmpty at hx
      rw [hacc] at hempty hx
      simp only [Option.getD_some] at hempty
      simp [hempty.1, hempty.2.1, hempty.2.2] at hx
  · -- Every other account reads as before, so it was empty before the change too.
    exact empty other ((KeptOrWipedEmpty.of_sameOutside (sameOutside_modifyState h)
      (by simpa using ho)).2 hempty) key

/-- From Paris, a move of ether keeps every empty account free of storage. -/
theorem emptyAccountsHoldNoStorage_moveEther {sender recipient : Address} {amount : U256}
    (hfork : .paris ≤ fork) (empty : tx.EmptyAccountsHoldNoStorage)
    (h : tx.moveEther fork sender recipient amount = .ok tx') : tx'.EmptyAccountsHoldNoStorage := by
  unfold TransactionState.moveEther at h
  obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp h
  exact emptyAccountsHoldNoStorage_modifyState hfork
    (emptyAccountsHoldNoStorage_modifyState hfork empty h1) h2

/-- From Paris, a write of code keeps every empty account free of storage. -/
theorem emptyAccountsHoldNoStorage_setCode {address : Address} {code : ByteArray}
    (hfork : .paris ≤ fork) (empty : tx.EmptyAccountsHoldNoStorage)
    (h : tx.setCode fork address code = .ok tx') : tx'.EmptyAccountsHoldNoStorage := by
  dsimp only [TransactionState.setCode, TransactionState.storeCode] at h
  split at h
  · exact emptyAccountsHoldNoStorage_modifyState hfork empty h
  · -- The store of codes holds no account and no storage.
    refine emptyAccountsHoldNoStorage_modifyState hfork ?_ h
    exact fun address => empty address

/-- A record of an account read keeps every empty account free of storage. -/
theorem emptyAccountsHoldNoStorage_recordAccountRead (empty : tx.EmptyAccountsHoldNoStorage)
    (address : Address) : (tx.recordAccountRead address).EmptyAccountsHoldNoStorage :=
  empty

/-- A state with the reads of another keeps every empty account free of storage. -/
theorem emptyAccountsHoldNoStorage_withReadsOf (empty : tx.EmptyAccountsHoldNoStorage)
    (other : TransactionState) : (tx.withReadsOf other).EmptyAccountsHoldNoStorage :=
  empty

/-- A wipe of the storage of an address keeps every empty account free of storage. -/
theorem emptyAccountsHoldNoStorage_destroyStorage (empty : tx.EmptyAccountsHoldNoStorage)
    (address : Address) : (tx.destroyStorage address).EmptyAccountsHoldNoStorage := by
  intro other hempty key
  by_cases ho : other = address
  · subst ho
    exact getStorage_destroyStorage tx other key
  · -- Every other address keeps its account and its storage.
    rw [getStorage_destroyStorage_of_ne tx ho key]
    exact empty other ((KeptOrWipedEmpty.of_sameOutside (sameOutside_destroyStorage tx address)
      (by simpa using ho)).2 hempty) key

/-- A deletion of an account, with its storage, keeps every empty account free of storage. -/
theorem emptyAccountsHoldNoStorage_destroyAccount (empty : tx.EmptyAccountsHoldNoStorage)
    (address : Address) : (tx.destroyAccount address).EmptyAccountsHoldNoStorage := by
  intro other hempty key
  rw [getStorage_destroyAccount]
  split
  · rfl
  · -- Every other address keeps its account and its storage.
    rename_i ho
    exact empty other ((KeptOrWipedEmpty.of_sameOutside (sameOutside_destroyAccount tx address)
      (by simpa using ho)).2 hempty) key

/-- From Paris, a clearing that keeps the balance keeps every empty account free of storage. -/
theorem emptyAccountsHoldNoStorage_clearAccountPreservingBalance {address : Address}
    (hfork : .paris ≤ fork) (empty : tx.EmptyAccountsHoldNoStorage)
    (h : tx.clearAccountPreservingBalance fork address = .ok tx') :
    tx'.EmptyAccountsHoldNoStorage :=
  emptyAccountsHoldNoStorage_modifyState hfork (emptyAccountsHoldNoStorage_destroyStorage empty _) h

/-- The deletion of the touched empty accounts keeps every empty account free of storage. -/
theorem emptyAccountsHoldNoStorage_destroyTouchedEmptyAccounts
    (empty : tx.EmptyAccountsHoldNoStorage) (touched : List Address) :
    (tx.destroyTouchedEmptyAccounts fork touched).EmptyAccountsHoldNoStorage :=
  destroyTouchedEmptyAccounts_invariant EmptyAccountsHoldNoStorage empty
    fun _ hs address _ _ => emptyAccountsHoldNoStorage_destroyAccount hs address

/-- The block state that a transaction joins keeps every empty account free of storage. -/
theorem emptyAccountsHoldNoStorage_ofBlock_incorporateTxIntoBlock
    (empty : tx.EmptyAccountsHoldNoStorage) :
    (ofBlock tx.incorporateTxIntoBlock.blockState).EmptyAccountsHoldNoStorage := by
  intro address hempty key
  unfold EmptyAt at hempty
  rw [getAccount_ofBlock_incorporateTxIntoBlock] at hempty
  -- The block state reads each word of storage as the transaction left it.
  have hread : (ofBlock tx.incorporateTxIntoBlock.blockState).getStorage address key =
      tx.incorporateTxIntoBlock.getStorage address key := rfl
  rw [hread, getStorage_incorporateTxIntoBlock]
  exact empty address hempty key

/-- A rollback to a snapshot of the same block, with no storage at an empty account, has none. -/
theorem emptyAccountsHoldNoStorage_restoreTxState {snapshot : TransactionState}
    (hblockState : tx.blockState = snapshot.blockState)
    (empty : snapshot.EmptyAccountsHoldNoStorage) :
    (tx.restoreTxState snapshot).EmptyAccountsHoldNoStorage := by
  intro address hempty key
  rw [getStorage_restoreTxState hblockState]
  refine empty address ?_ key
  unfold EmptyAt getAccount at hempty ⊢
  rwa [getAccountOptional_restoreTxState hblockState] at hempty

end EthLib.Execution.State.TransactionState
