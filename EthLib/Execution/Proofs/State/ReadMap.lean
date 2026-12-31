module

public import EthLib.Execution.State.Tracker

/-!
# Changes to recorded reads

A change that commutes with recording [reads][bal] also commutes with writes.

Two states that differ only in their reads coincide once each takes the other's reads.

[bal]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7928.md#scope-and-inclusion
-/

@[expose] public section

namespace EthLib.Execution.State

open EthLib.Base

/-- A change to the recorded reads that commutes with recording further reads. -/
structure ReadMap where
  /-- Change the set of addresses read. -/
  accounts : Std.ExtTreeSet Address → Std.ExtTreeSet Address
  /-- Change the set of keys read at each address. -/
  storage : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32) →
    Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)
  /-- An account read inserts one address. -/
  accounts_insert : ∀ t a, accounts (t.insert a) = (accounts t).insert a
  /-- A storage read adds one key and a wipe adds all the keys written at the address. -/
  storage_insert : ∀ t a (keys : List Bytes32),
    storage (t.insert a ((t.getD a ∅).insertMany keys)) =
      (storage t).insert a (((storage t).getD a ∅).insertMany keys)

namespace ReadMap

/-- Leave both sets of reads unchanged. -/
def keep : ReadMap where
  accounts := fun t => t
  storage := fun t => t
  accounts_insert _ _ := rfl
  storage_insert _ _ _ := rfl

variable (r : ReadMap) (s : TransactionState)

/-- Change only the reads of a transaction state. -/
def state : TransactionState :=
  { s with accountReads := r.accounts s.accountReads, storageReads := r.storage s.storageReads }

/-- Recording an account read commutes with the change. -/
theorem recordAccountRead_state (a : Address) :
    (r.state s).recordAccountRead a = r.state (s.recordAccountRead a) := by
  simp only [state, TransactionState.recordAccountRead, accounts_insert]

/-- Recording a storage read commutes with the change. -/
theorem recordStorageRead_state (a : Address) (k : Bytes32) :
    (r.state s).recordStorageRead a k = r.state (s.recordStorageRead a k) := by
  have h := r.storage_insert s.storageReads a [k]
  simp only [Std.ExtTreeSet.insertMany_list_singleton] at h
  simp only [state, TransactionState.recordStorageRead, h]

/-- Wiping storage moves the same written keys to the reads. -/
theorem destroyStorage_state (a : Address) :
    (r.state s).destroyStorage a = r.state (s.destroyStorage a) := by
  simp only [state, TransactionState.destroyStorage, storage_insert]

/-- A storage write commutes with the change, including the account check. -/
theorem setStorage_state (a : Address) (k : Bytes32) (v : U256) :
    (r.state s).setStorage a k v = r.state <$> s.setStorage a k v := by
  simp only [TransactionState.setStorage, recordAccountRead_state, apply_ite (Functor.map _)]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- Changing an account gives the same error or the same write with changed reads. -/
theorem modifyState_state (fork : Fork) (a : Address) (f : Account → Except StateError Account) :
    (r.state s).modifyState fork a f = r.state <$> s.modifyState fork a f := by
  simp only [TransactionState.modifyState, recordAccountRead_state, map_bind]
  refine congrArg (fun k => _ >>= k) (funext fun account => ?_)
  -- An empty account can also lose its storage.
  have set : (r.state (s.recordAccountRead a)).setAccount a (some account) =
      r.state ((s.recordAccountRead a).setAccount a (some account)) := rfl
  simp only [set, TransactionState.destroyAccount, destroyStorage_state, apply_ite (Functor.map _),
    map_pure]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- Transferring ether commutes with changing the recorded reads. -/
theorem moveEther_state (fork : Fork) (sender recipient : Address) (amount : U256) :
    (r.state s).moveEther fork sender recipient amount =
      r.state <$> s.moveEther fork sender recipient amount := by
  simp only [TransactionState.moveEther, modifyState_state, bind_map_left, map_bind]

/-- Crediting an account commutes with changing the reads. -/
theorem createEther_state (fork : Fork) (a : Address) (amount : U256) :
    (r.state s).createEther fork a amount = r.state <$> s.createEther fork a amount :=
  r.modifyState_state s fork a _

/-- Setting an account balance commutes with changing the reads. -/
theorem setAccountBalance_state (fork : Fork) (a : Address) (amount : U256) :
    (r.state s).setAccountBalance fork a amount = r.state <$> s.setAccountBalance fork a amount :=
  r.modifyState_state s fork a _

/-- Incrementing a nonce commutes with changing the reads. -/
theorem incrementNonce_state (fork : Fork) (a : Address) :
    (r.state s).incrementNonce fork a = r.state <$> s.incrementNonce fork a :=
  r.modifyState_state s fork a _

/-- Storing code commutes with changing the reads. -/
theorem storeCode_state (code : ByteArray) :
    (r.state s).storeCode code = r.state (s.storeCode code) := by
  dsimp only [TransactionState.storeCode]
  split <;> rfl

/-- Setting the code of an account commutes with changing the reads. -/
theorem setCode_state (fork : Fork) (a : Address) (code : ByteArray) :
    (r.state s).setCode fork a code = r.state <$> s.setCode fork a code := by
  simp only [TransactionState.setCode, storeCode_state, modifyState_state]

/-- Adopting one pending code hash commutes with changing the reads. -/
theorem adoptCode_state (a : Address) (hash : Hash32) :
    (r.state s).adoptCode a hash = r.state (s.adoptCode a hash) := by
  have account : (r.state s).getAccountOptional a = s.getAccountOptional a := rfl
  simp only [TransactionState.adoptCode, account]
  split
  · split <;> rfl
  · rfl

/-- Adopting all pending code hashes commutes with changing the reads. -/
theorem writePendingCode_state (fork : Fork) :
    (r.state s).writePendingCode fork = r.state (s.writePendingCode fork) := by
  unfold TransactionState.writePendingCode
  split
  · rfl
  · have pending : (r.state s).pendingCode = s.pendingCode := rfl
    simp only [pending, Std.ExtTreeMap.foldl_eq_foldl_toList]
    generalize s.pendingCode.toList = entries
    clear pending
    induction entries generalizing s with
    | nil => rfl
    | cons entry entries ih =>
      simp only [List.foldl_cons, adoptCode_state]
      exact ih _

/-! ## Comparing two states that differ only in their recorded reads -/

/-- Keep all the addresses and take the union of their sets of keys. -/
def unionStorageReads (x y : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) :
    Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32) :=
  (x ∪ y).map fun a _ => x.getD a ∅ ∪ y.getD a ∅

private theorem unionStorageReads_comm (x y : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) :
    unionStorageReads x y = unionStorageReads y x := by
  apply Std.ExtTreeMap.ext_getElem?
  intro a
  simp only [unionStorageReads, Std.ExtTreeMap.getElem?_map, Std.ExtTreeMap.getElem?_union]
  have h : x.getD a ∅ ∪ y.getD a ∅ = y.getD a ∅ ∪ x.getD a ∅ := by
    apply Std.ExtTreeSet.ext_mem
    simp only [Std.ExtTreeSet.mem_union_iff, or_comm, implies_true]
  rw [h]
  cases x[a]? <;> cases y[a]? <;> rfl

/-- Taking the union commutes with recording more keys at one address. -/
theorem unionStorageReads_insert (x y : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32))
    (a : Address) (keys : List Bytes32) :
    unionStorageReads x (y.insert a ((y.getD a ∅).insertMany keys)) =
      (unionStorageReads x y).insert a (((unionStorageReads x y).getD a ∅).insertMany keys) := by
  apply Std.ExtTreeMap.ext_getElem?
  intro b
  simp only [unionStorageReads, Std.ExtTreeMap.getD_eq_getD_getElem?,
    Std.ExtTreeMap.getElem?_map, Std.ExtTreeMap.getElem?_union, Std.ExtTreeMap.getElem?_insert]
  by_cases same : a = b
  · subst b
    -- At the changed address, an absent set of keys counts as empty.
    cases x[a]? <;> cases y[a]? <;>
      simp only [Std.compare_eq_iff_eq, eq_self, ↓reduceIte, Option.or, Option.map,
        Option.getD, Option.some.injEq]
    all_goals
      apply Std.ExtTreeSet.ext_mem
      simp only [Std.ExtTreeSet.mem_union_iff, Std.ExtTreeSet.mem_insertMany_list, or_assoc,
        Std.ExtTreeSet.not_mem_empty, false_or, implies_true]
  · simp only [Std.compare_eq_iff_eq, same, ↓reduceIte]

/-- Add the reads of one transaction state to any record of reads. -/
def addReads (tx : TransactionState) : ReadMap where
  accounts t := tx.accountReads ∪ t
  storage := unionStorageReads tx.storageReads
  accounts_insert t a := by
    apply Std.ExtTreeSet.ext_mem
    intro b
    simp only [Std.ExtTreeSet.mem_union_iff, Std.ExtTreeSet.mem_insert, or_left_comm]
  storage_insert := unionStorageReads_insert tx.storageReads

/-- Two states that differ only in their reads coincide after adding each other's reads. -/
theorem join {s t : TransactionState} (h : t = s.withReadsOf t) :
    (addReads t).state s = (addReads s).state t := by
  have accounts : t.accountReads ∪ s.accountReads = s.accountReads ∪ t.accountReads := by
    apply Std.ExtTreeSet.ext_mem
    simp only [Std.ExtTreeSet.mem_union_iff, or_comm, implies_true]
  -- The second state has the writes of the first and keeps its own reads.
  conv => rhs; arg 2; rw [h]
  simp only [state, addReads, TransactionState.withReadsOf, accounts,
    unionStorageReads_comm t.storageReads s.storageReads]

end ReadMap

end EthLib.Execution.State
