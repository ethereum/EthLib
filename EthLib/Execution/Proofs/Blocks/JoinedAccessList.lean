module

public import EthLib.Execution.Proofs.Blocks.TransitionFromAccessList

/-!
# Joining the records of transactions that run alone

Each transaction records its own reads and changes, and the records are joined in block order.

EIP-7928 gives no algorithm for parallel runs, so this join is a model of what a client may do.

Positions: [EIP-7928, BlockAccessIndex Assignment][index].

Reads and changes: [EIP-7928, Recording Semantics by Change Type][recording].

[index]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7928.md#blockaccessindex-assignment
[recording]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7928.md#recording-semantics-by-change-type
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions

namespace AccessListBuilder

/-- Join the records of one account, keeping reads until the whole list is built. -/
def combineRecord (earlier later : AccountRecord) : AccountRecord :=
  -- Join the changes by position within each slot.
  { storageChanges := earlier.storageChanges ∪ later.storageChanges.map fun key values =>
      earlier.storageChanges.getD key ∅ ∪ values
    storageReads := earlier.storageReads ∪ later.storageReads
    balanceChanges := earlier.balanceChanges ∪ later.balanceChanges
    nonceChanges := earlier.nonceChanges ∪ later.nonceChanges
    codeChanges := earlier.codeChanges ∪ later.codeChanges }

/-- Add the records of an earlier builder to a later one, which keeps its position and state.

The proofs use it only when every change of the earlier builder is at an earlier position. -/
def combine (earlier later : AccessListBuilder) : AccessListBuilder :=
  -- An address with no changes still contributes an entry.
  { later with accounts := earlier.accounts ∪ later.accounts.map fun address record =>
      combineRecord (earlier.accounts.getD address {}) record }

private theorem union_empty {α β : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    (m : Std.ExtTreeMap α β) : m ∪ ∅ = m := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  simp [Std.ExtTreeMap.getElem?_union]

private theorem union_map_empty {α β : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    (m : Std.ExtTreeMap α β) (f : α → β → β) : m ∪ Std.ExtTreeMap.map f ∅ = m := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  simp [Std.ExtTreeMap.getElem?_union]

private theorem combineRecord_empty (r : AccountRecord) : combineRecord r {} = r := by
  have reads : r.storageReads ∪ ∅ = r.storageReads := by
    apply Std.ExtTreeSet.ext_mem
    simp [Std.ExtTreeSet.mem_union_iff]
  simp [combineRecord, union_map_empty, union_empty, reads]

private theorem combine_getD (p b : AccessListBuilder) (a : Address) :
    (p.combine b).accounts.getD a {} =
      combineRecord (p.accounts.getD a {}) (b.accounts.getD a {}) := by
  simp only [combine, Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getElem?_union,
    Std.ExtTreeMap.getElem?_map]
  cases b.accounts[a]? <;> simp [combineRecord_empty]

private theorem combineRecord_getD (r s : AccountRecord) (k : Bytes32) :
    (combineRecord r s).storageChanges.getD k ∅ =
      r.storageChanges.getD k ∅ ∪ s.storageChanges.getD k ∅ := by
  apply Std.ExtTreeMap.ext_getElem?
  intro j
  simp only [combineRecord, Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getElem?_union,
    Std.ExtTreeMap.getElem?_map]
  cases s.storageChanges[k]? <;> simp [Std.ExtTreeMap.getElem?_union]

/-! ## Positions in a prefix

The changes of a prefix are all at positions below a bound.

A slot that loses its last change leaves the map of changes, so no slot holds an empty map. -/

private def KeysBelow {α : Type} (n : Nat) (m : Std.ExtTreeMap BlockAccessIndex α) : Prop :=
  ∀ j : BlockAccessIndex, n ≤ j.toNat → m[j]? = none

private structure RecordBelow (n : Nat) (r : AccountRecord) : Prop where
  balance : KeysBelow n r.balanceChanges
  nonce : KeysBelow n r.nonceChanges
  code : KeysBelow n r.codeChanges
  slot : ∀ k, KeysBelow n (r.storageChanges.getD k ∅)
  present : ∀ (k : Bytes32) (m : Std.ExtTreeMap BlockAccessIndex U256),
    r.storageChanges[k]? = some m → m.isEmpty = false

private def ChangesBelow (n : Nat) (b : AccessListBuilder) : Prop :=
  ∀ a, RecordBelow n (b.accounts.getD a {})

private theorem ChangesBelow.next {n : Nat} {b : AccessListBuilder} (h : ChangesBelow n b) :
    ChangesBelow (n + 1) b := by
  intro a
  have mono {α : Type} {m : Std.ExtTreeMap BlockAccessIndex α} (hm : KeysBelow n m) :
      KeysBelow (n + 1) m := fun j hj => hm j (Nat.le_of_succ_le hj)
  exact ⟨mono (h a).balance, mono (h a).nonce, mono (h a).code,
    fun k => mono ((h a).slot k), (h a).present⟩

private theorem bounded_init (s : BlockState) : ChangesBelow 0 (.init s) := by
  intro a
  constructor <;> simp [init, KeysBelow]

/-- The joined builder is the prefix plus the fresh builder's records at this position. -/
private structure Joined (p : AccessListBuilder) (i : BlockAccessIndex)
    (b c : AccessListBuilder) : Prop where
  index : b.blockAccessIndex = i
  prior : ChangesBelow i.toNat p
  bound : ChangesBelow (i.toNat + 1) c
  eq : c = p.combine b

variable {p b c : AccessListBuilder} {i : BlockAccessIndex}

private theorem Joined.modify (h : Joined p i b c) (a : Address)
    (f : AccountRecord → AccountRecord)
    -- The update commutes with joining records from earlier positions.
    (commute : ∀ r s, RecordBelow i.toNat r → f (combineRecord r s) = combineRecord r (f s))
    -- It keeps all changes within the new bound.
    (keep : ∀ r, RecordBelow (i.toNat + 1) r → RecordBelow (i.toNat + 1) (f r)) :
    -- It therefore gives the same record before or after the join.
    Joined p i (b.modifyRecord a f) (c.modifyRecord a f) := by
  refine ⟨h.index, h.prior, ?_, ?_⟩
  · intro x
    by_cases he : a = x
    · subst x
      simpa [modifyRecord] using keep _ (h.bound a)
    · simpa [modifyRecord, Std.ExtTreeMap.getD_insert, he] using h.bound x
  · rw [h.eq]
    unfold modifyRecord
    rw [combine_getD, commute _ _ (h.prior a)]
    suffices accounts : (p.combine b).accounts.insert a
        (combineRecord (p.accounts.getD a {}) (f (b.accounts.getD a {}))) =
        (p.combine (b.modifyRecord a f)).accounts by
      exact congrArg (fun m => { b with accounts := m }) accounts
    apply Std.ExtTreeMap.ext_getElem?
    intro x
    simp only [combine, modifyRecord, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_union,
      Std.ExtTreeMap.getElem?_map, Std.compare_eq_iff_eq]
    by_cases he : a = x <;> simp [he]

/-! ## Account writes -/

private def setOrErase {α : Type} (i : BlockAccessIndex) (changed : Bool) (v : α)
    (m : Std.ExtTreeMap BlockAccessIndex α) :=
  if changed then m.insert i v else m.erase i

private theorem setOrErase_union {α : Type} {m : Std.ExtTreeMap BlockAccessIndex α}
    (h : KeysBelow i.toNat m) (changed : Bool) (v : α) (t : Std.ExtTreeMap BlockAccessIndex α) :
    setOrErase i changed v (m ∪ t) = m ∪ setOrErase i changed v t := by
  apply Std.ExtTreeMap.ext_getElem?
  intro j
  by_cases e : i = j
  · subst j
    rw [Std.ExtTreeMap.getElem?_union, h i le_rfl]
    cases changed <;> simp [setOrErase]
  · cases changed <;> simp [setOrErase, Std.ExtTreeMap.getElem?_union,
      Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase, e]

private theorem KeysBelow.setOrErase {α : Type} {m : Std.ExtTreeMap BlockAccessIndex α}
    (h : KeysBelow (i.toNat + 1) m) (changed : Bool) (v : α) :
    KeysBelow (i.toNat + 1) (setOrErase i changed v m) := by
  intro j hj
  have ne : i ≠ j := by rintro rfl; exact Nat.lt_irrefl _ hj
  cases changed <;> simp [AccessListBuilder.setOrErase, Std.ExtTreeMap.getElem?_insert,
    Std.ExtTreeMap.getElem?_erase, ne, h j hj]

/-- Once an account has joined the list, each field update acts on its record. -/
private theorem setField_modifyRecord {α : Type} (b : AccessListBuilder) (a : Address)
    (f : AccountRecord → AccountRecord) (changed : Bool) (value : α)
    (field : AccountRecord → Std.ExtTreeMap BlockAccessIndex α)
    (update : AccountRecord → Std.ExtTreeMap BlockAccessIndex α → AccountRecord) :
    (b.modifyRecord a f).setField a changed value field update =
      b.modifyRecord a fun r =>
        update (f r) (setOrErase b.blockAccessIndex changed value (field (f r))) := by
  cases changed <;> simp only [setField, setOrErase, Bool.false_eq_true, ↓reduceIte, modifyRecord,
    modifyExistingRecord, mk.injEq, true_and]
  all_goals
    apply Std.ExtTreeMap.ext_getElem?
    intro x
    by_cases he : a = x <;>
      simp [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_modify, he]

private theorem Joined.account (h : Joined p i b c) (tx : TransactionState)
    (a : Address) (written : Option Account) :
    ExceptRel (Joined p i) (b.recordAccountWrite tx a written)
      (c.recordAccountWrite tx a written) := by
  have start : (c.modifyRecord a id).positionStartAccount a =
      (b.modifyRecord a id).positionStartAccount a := by rw [h.eq]; rfl
  have index : c.blockAccessIndex = i := by rw [h.eq]; exact h.index
  unfold recordAccountWrite
  simp only [start, setField_modifyRecord, index, h.index]
  -- The code lookup depends only on the call and its written account.
  split
  cases tx.getCode (written.getD EMPTY_ACCOUNT).codeHash
  · rfl
  all_goals
    simp only [bind, Except.bind, pure, Except.pure, ExceptRel.ok_ok]
    apply h.modify
    · intro r s hr
      simp only [id, combineRecord, setOrErase_union hr.balance, setOrErase_union hr.nonce,
        setOrErase_union hr.code]
    · intro r hr
      exact ⟨hr.balance.setOrErase _ _, hr.nonce.setOrErase _ _, hr.code.setOrErase _ _, hr.slot,
        hr.present⟩

/-! ## Storage writes -/

/-- A slot survives a cancellation exactly when it has another change. -/
private theorem drop_at (r : AccountRecord) (k : Bytes32) (i : BlockAccessIndex) :
    (dropSlotChange r.storageChanges k i)[k]? =
      let rest := (r.storageChanges.getD k ∅).erase i
      if rest.isEmpty then none else some rest := by
  unfold dropSlotChange
  cases h : r.storageChanges[k]? with
  | none => simp [Std.ExtTreeMap.getD_eq_getD_getElem?, h]
  | some m =>
    simp only [Std.ExtTreeMap.getD_eq_getD_getElem?, h, Option.getD_some]
    split <;> simp

private theorem drop_ne (r : AccountRecord) {k x : Bytes32} (ne : k ≠ x) (i : BlockAccessIndex) :
    (dropSlotChange r.storageChanges k i)[x]? = r.storageChanges[x]? := by
  unfold dropSlotChange
  split
  · rfl
  · dsimp only
    split <;> simp [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase, ne]

private theorem drop_combineRecord (r s : AccountRecord) (hr : RecordBelow i.toNat r)
    (k : Bytes32) :
    dropSlotChange (combineRecord r s).storageChanges k i =
      (combineRecord r { s with
        storageChanges := dropSlotChange s.storageChanges k i }).storageChanges := by
  apply Std.ExtTreeMap.ext_getElem?
  intro x
  by_cases e : k = x
  · subst x
    -- Erasing this position cannot remove a change of the prefix.
    have keep : (r.storageChanges.getD k ∅ ∪ s.storageChanges.getD k ∅).erase i =
        r.storageChanges.getD k ∅ ∪ (s.storageChanges.getD k ∅).erase i :=
      setOrErase_union (hr.slot k) false 0 _
    rw [drop_at, combineRecord_getD, keep]
    simp only [combineRecord, Std.ExtTreeMap.getElem?_union, Std.ExtTreeMap.getElem?_map,
      drop_at, Std.ExtTreeMap.isEmpty_union]
    cases h : r.storageChanges[k]? with
    | none =>
      simp [Std.ExtTreeMap.getD_eq_getD_getElem?, h]
      split <;> simp
    | some m =>
      simp only [Std.ExtTreeMap.getD_eq_getD_getElem?, h, Option.getD_some, hr.present k m h,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i empty
        rw [Std.ExtTreeMap.isEmpty_iff.mp empty]
        congr 1
        apply Std.ExtTreeMap.ext_getElem?
        simp [Std.ExtTreeMap.getElem?_union]
      · rfl
  · rw [drop_ne _ e]
    simp only [combineRecord, Std.ExtTreeMap.getElem?_union, Std.ExtTreeMap.getElem?_map,
      drop_ne _ e]

private theorem Joined.storage (h : Joined p i b c) (a : Address) (k : Bytes32) (v : U256) :
    Joined p i (b.recordStorageWrite a k v) (c.recordStorageWrite a k v) := by
  have start : c.positionStartStorage a k = b.positionStartStorage a k := by rw [h.eq]; rfl
  have index : c.blockAccessIndex = i := by rw [h.eq]; exact h.index
  unfold recordStorageWrite
  rw [start, index, h.index]
  -- A change adds a value at this position.
  split <;> apply h.modify
  · intro r s hr
    have insert := setOrErase_union (hr.slot k) true v (s.storageChanges.getD k ∅)
    simp only [setOrErase, ↓reduceIte] at insert
    rw [combineRecord_getD, insert]
    simp only [combineRecord, AccountRecord.mk.injEq, and_true]
    apply Std.ExtTreeMap.ext_getElem?
    intro x
    simp only [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_union,
      Std.ExtTreeMap.getElem?_map]
    by_cases e : k = x <;> simp [e]
  · intro r hr
    refine ⟨hr.balance, hr.nonce, hr.code, fun x => ?_, fun x m hx => ?_⟩
    · by_cases e : k = x
      · subst x
        simpa [setOrErase] using (hr.slot k).setOrErase true v
      · simpa [Std.ExtTreeMap.getD_insert, e] using hr.slot x
    · by_cases e : k = x
      · subst x
        simp at hx
        subst m
        simp
      · exact hr.present x m (by simpa [Std.ExtTreeMap.getElem?_insert, e] using hx)
  -- An unchanged write adds a read and cancels only a change at this position.
  · intro r s hr
    rw [drop_combineRecord r s hr]
    simp only [combineRecord, AccountRecord.mk.injEq, true_and, and_true]
    apply Std.ExtTreeSet.ext_mem
    simp [Std.ExtTreeSet.mem_union_iff, or_left_comm]
  · intro r hr
    refine ⟨hr.balance, hr.nonce, hr.code, fun x => ?_, fun x m hx => ?_⟩
    · by_cases e : k = x
      · subst x
        rw [Std.ExtTreeMap.getD_eq_getD_getElem?, drop_at]
        dsimp only
        split
        · simp [KeysBelow]
        · exact (hr.slot k).setOrErase false 0
      · rw [dropSlotChange_getD_of_ne _ _ e]
        exact hr.slot x
    · by_cases e : k = x
      · subst x
        rw [drop_at] at hx
        dsimp only at hx
        split at hx
        · contradiction
        · rename_i keep
          cases hx
          exact Bool.eq_false_iff.mpr keep
      · rw [drop_ne _ e] at hx
        exact hr.present x m hx

/-! ## One call and the system calls at the start -/

private theorem Joined.record (h : Joined p i b c) (tx : TransactionState) :
    ExceptRel (Joined p i) (b.recordCall tx) (c.recordCall tx) := by
  unfold recordCall
  simp only [Std.ExtTreeMap.foldlM_eq_foldlM_toList, Std.ExtTreeMap.foldl_eq_foldl_toList,
    Std.ExtTreeSet.foldl_eq_foldl_toList]
  -- Every account read adds its address, even when neither run changes the account.
  have reads := List.foldl_rel (r := Joined p i) (l := tx.accountReads.toList)
    (f := fun d a => d.modifyRecord a id) (g := fun d a => d.modifyRecord a id) h
    (fun a _ _ _ step => step.modify a id (fun _ _ _ => rfl) (fun _ hr => hr))
  refine ExceptRel.bind (r := Joined p i) (ExceptRel.foldlM (fun x _ _ _ step =>
    step.account tx x.1 x.2) (List.foldl_rel (r := Joined p i) reads ?_)) ?_
  · intro x _ d e step
    apply step.modify
    · intro r s _
      simp only [combineRecord, AccountRecord.mk.injEq, true_and, and_true]
      apply Std.ExtTreeSet.ext_mem
      simp [Std.ExtTreeSet.mem_insertMany_list, Std.ExtTreeSet.mem_union_iff, or_assoc]
    · exact fun _ hr => ⟨hr.balance, hr.nonce, hr.code, hr.slot, hr.present⟩
  · intro d e step _ _
    apply ExceptRel.ok_ok.mpr
    exact List.foldl_rel (r := Joined p i) step fun x _ _ _ next =>
      List.foldl_rel (r := Joined p i) next fun y _ _ _ last => last.storage x.1 y.1 y.2

private theorem joined_start (p : AccessListBuilder) (s : BlockState)
    (h : ChangesBelow i.toNat p) :
    Joined p i ((init s).beginBlockAccessIndex i s) (p.beginBlockAccessIndex i s) := by
  refine ⟨rfl, h, h.next, ?_⟩
  simp [combine, beginBlockAccessIndex, init, union_map_empty]

private theorem bounded_start {fork : Fork} {env : BlockEnvironment fork} {parent : Hash32}
    {s : BlockState} {started : BodyState}
    (h : startSystemCalls env parent (.init s) = .ok started) :
    ChangesBelow 1 started.accessListBuilder := by
  -- Both system calls share position 0 and one builder, so the bound holds after each.
  obtain ⟨mid, first, skipFirst, second, skipSecond⟩ := startSystemCalls_eq_ok h
  have step {x y : BodyState} {tx : TransactionState}
      (same : Joined (init s) 0 x.accessListBuilder x.accessListBuilder)
      (ok : x.joinCall tx = .ok y) :
      Joined (init s) 0 y.accessListBuilder y.accessListBuilder := by
    obtain ⟨builder, record, rfl⟩ := BodyState.joinCall_eq_ok ok
    have joined := same.record tx
    rw [record] at joined
    exact joined
  have start : Joined (init s) 0 (init s) (init s) :=
    joined_start _ s (bounded_init s)
  have middle : Joined (init s) 0 mid.accessListBuilder mid.accessListBuilder := by
    by_cases d : .dencun ≤ fork
    · obtain ⟨_, _, ok⟩ := first d
      exact step start ok
    · rw [skipFirst d]
      exact start
  by_cases e : .pectra ≤ fork
  · obtain ⟨_, _, ok⟩ := second e
    exact (step middle ok).bound
  · rw [skipSecond e]
    exact middle.bound

end AccessListBuilder

/-! ## Transactions with separate builders -/

open AccessListBuilder

variable {fork : Fork} {env : BlockEnvironment fork} {pre : State} {bal : BlockAccessList}

private theorem exceptRel_refl {α ε : Type} (x : Except ε α) : ExceptRel Eq x x := by
  cases x <;> rfl

/-- A run with a fresh builder gives the shared output once its records join the prefix. -/
private theorem applyTransaction_combine (env : BlockEnvironment fork) (index : Nat)
    (before : BodyOutput fork) (tx : Transaction)
    -- The position fits in 32 bits.
    (fits : index + 1 < 2 ^ 32)
    -- All changes in the prefix are at earlier positions.
    (earlier : ChangesBelow (index + 1) before.body.accessListBuilder) :
    -- Both runs give the same error or the same output after the join.
    ExceptRel (fun alone together : BodyOutput fork =>
        together = { alone with body := { alone.body with
          accessListBuilder :=
            before.body.accessListBuilder.combine alone.body.accessListBuilder } } ∧
        -- The joined records have no changes past this transaction.
        ChangesBelow (index + 2) together.body.accessListBuilder)
      (applyTransaction env index { before with body := .init before.block } tx)
      (applyTransaction env index before tx) := by
  have bound := UInt32.toNat_ofNat_of_lt' fits
  have step := joined_start (i := UInt32.ofNat (index + 1)) before.body.accessListBuilder
    before.block (by rwa [bound])
  rw [applyTransaction_unfold, applyTransaction_unfold]
  -- The inclusion check sees the same gas, and the two transactions run on the same state.
  refine ExceptRel.bind (exceptRel_refl _) ?_
  rintro included _ rfl _ _
  refine ExceptRel.bind (exceptRel_refl _) ?_
  rintro out _ rfl _ _
  -- Only the builder can differ when the call joins the body.
  unfold BodyState.joinCall
  refine ExceptRel.bind (ExceptRel.mapError _ (ExceptRel.bind (step.record out.state)
    (s := fun x y : BodyState => x.blockState = y.blockState ∧
      Joined before.body.accessListBuilder (UInt32.ofNat (index + 1))
        x.accessListBuilder y.accessListBuilder) fun h _ _ => ⟨rfl, h⟩)) ?_
  rintro one two ⟨states, joined⟩ _ _
  dsimp only
  rw [states]
  have limit := joined.bound
  rw [bound] at limit
  have bodies : two = { one with
      accessListBuilder := before.body.accessListBuilder.combine one.accessListBuilder } := by
    cases one
    cases two
    exact BodyState.mk.injEq _ _ _ _ |>.mpr ⟨states.symm, joined.eq⟩
  split <;> refine ExceptRel.bind (exceptRel_refl _) ?_ <;>
    rintro outcome _ rfl _ _ <;> exact ⟨by rw [bodies], limit⟩

/-- Run each transaction on the claimed list with its own builder, then join the records.

The gas check, receipts, logs and results still follow the order of the block. -/
def applyTransactionsWithSeparateBuilders (env : BlockEnvironment fork) (pre : State)
    (bal : BlockAccessList) (body : BodyState) (transactions : List Transaction) :
    Except BlockError (BodyOutput fork) := do
  let initial : BodyOutput fork :=
    { body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := []
      transactionResults := [] }
  let (output, builders) ← transactions.zipIdx.foldlM
    (fun (before, builders) (tx, index) => do
      -- Each transaction sees the changes at earlier positions and starts with no records.
      let state := applyAccessList pre (bal.upTo (UInt32.ofNat index))
      let fresh := BodyState.init
        { preState := state, accountWrites := ∅, storageWrites := ∅
          codeWrites := ∅, storageClears := ∅ }
      let next ← applyTransaction env index { before with body := fresh } tx
      return (next, next.body.accessListBuilder :: builders))
    (initial, [])
  -- Start from the records of the system calls at position 0, then add each transaction in order.
  let joined := builders.reverse.foldl AccessListBuilder.combine body.accessListBuilder
  return { output with body := { output.body with accessListBuilder := joined } }

/-- Two folds agree when each step commutes with a final computation and keeps an invariant. -/
private theorem fold_zipIdx {α β γ ε : Type}
    -- A final computation from the first accumulator to the second, and an invariant at each index.
    (finish : α → β) (P : Nat → β → Prop)
    -- Both steps take an element and its index.
    (f : α → γ × Nat → Except ε α) (g : β → γ × Nat → Except ε β)
    -- The two steps agree after the computation and keep the invariant at the next index.
    (step : ∀ a x j, j + 1 < 2 ^ 32 → P j (finish a) →
      ExceptRel (fun u v => v = finish u ∧ P (j + 1) v) (f a (x, j)) (g (finish a) (x, j)))
    -- The remaining inputs, the next index and the current accumulator.
    (l : List γ) (i : Nat) (a : α)
    -- All remaining positions fit in 32 bits.
    (fits : i + l.length < 2 ^ 32)
    -- The invariant holds before the first remaining step.
    (start : P i (finish a)) :
    -- The two folds give equal results, including any error.
    (do let out ← (l.zipIdx i).foldlM f a
        return finish out) = (l.zipIdx i).foldlM g (finish a) := by
  induction l generalizing i a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at fits
    have next := step a x i (by omega) start
    rw [List.zipIdx_cons, List.foldlM_cons, List.foldlM_cons]
    cases hf : f a (x, i) <;> cases hg : g (finish a) (x, i) <;>
      simp only [hf, hg, ExceptRel] at next
    · cases next
      rfl
    · obtain ⟨rfl, ok⟩ := next
      exact ih (i + 1) _ (by omega) ok

/-- Separate builders give the same output as the shared builder, including all its records. -/
theorem applyTransactionsWithSeparateBuilders_eq
    -- The state before the system calls, the parent hash, the body after them, the transactions.
    {s : BlockState} {parent : Hash32} {started : BodyState} {transactions : List Transaction}
    -- Every transaction position fits in 32 bits.
    (fits : transactions.length < 2 ^ 32)
    -- The initial records come from the system calls at position 0.
    (start : startSystemCalls env parent (.init s) = .ok started) :
    -- The runs on any claimed list give equal outputs or the same error.
    applyTransactionsWithSeparateBuilders env pre bal started transactions =
      applyTransactionsFromAccessList env pre bal started transactions := by
  let finish (acc : BodyOutput fork × List AccessListBuilder) :=
    { acc.1 with body := { acc.1.body with
      accessListBuilder :=
        acc.2.reverse.foldl AccessListBuilder.combine started.accessListBuilder } }
  unfold applyTransactionsWithSeparateBuilders applyTransactionsFromAccessList
  refine fold_zipIdx finish (fun j out => ChangesBelow (j + 1) out.body.accessListBuilder)
    _ _ ?_ transactions 0 _ (by simpa) (bounded_start start)
  rintro ⟨before, builders⟩ tx j hj bound
  let state := applyAccessList pre (bal.upTo (UInt32.ofNat j))
  let current := finish (before, builders)
  let input := { current with body := { current.body with
    blockState := { preState := state, accountWrites := ∅, storageWrites := ∅
                    codeWrites := ∅, storageClears := ∅ } } }
  have one := applyTransaction_combine env j input tx hj bound
  -- Reversing puts this builder last, so the fold adds it to the prefix.
  change ExceptRel _ (applyTransaction env j { input with body := .init input.block } tx >>= _)
    (applyTransaction env j input tx)
  cases fresh : applyTransaction env j { input with body := .init input.block } tx <;>
    cases shared : applyTransaction env j input tx <;>
    simp only [fresh, shared, ExceptRel] at one
  · cases one
    rfl
  · obtain ⟨eq, ok⟩ := one
    refine ⟨?_, ok⟩
    simpa [finish, List.foldl_append, input, current] using eq

/-- Run with separate builders, and give the steps after the transactions the state of the list. -/
def runTransactionsWithSeparateBuilders (pre : State) (bal : BlockAccessList)
    (transactions : List Transaction) (env : BlockEnvironment fork) (body : BodyState) :
    Except BlockError (BodyOutput fork) := do
  let output ← applyTransactionsWithSeparateBuilders env pre bal body transactions
  -- As with the shared builder, apply the claim through the position of the last transaction.
  let state := applyAccessList pre (bal.upTo (UInt32.ofNat transactions.length))
  return { output with body := { output.body with
    blockState := { preState := state, accountWrites := ∅, storageWrites := ∅
                    codeWrites := ∅, storageClears := ∅ } } }

/-- From Glamsterdam, separate builders give the same block transition as the shared builder. -/
theorem stateTransitionBy_separateBuilders (hFork : .glamsterdam ≤ fork) (chain : BlockChain)
    (block : Block fork Transaction) (checkSeal : Bool) (bal : BlockAccessList)
    -- Every transaction position fits in 32 bits.
    (fits : block.transactions.length < 2 ^ 32) :
    -- The two transitions give the same result or the same error on any claimed list.
    stateTransitionBy hFork chain block checkSeal
        (runTransactionsWithSeparateBuilders chain.state bal block.transactions) =
      stateTransitionBy hFork chain block checkSeal
        (runTransactionsFromAccessList chain.state bal block.transactions) := by
  -- The two runs agree on every output of the system calls at position zero.
  have run (env : BlockEnvironment fork)
      (k : BodyOutput fork → Except BlockError (BodyResult fork)) :
      (do let started ← (startSystemCalls env block.header.parentHash
            (.init { preState := chain.state, accountWrites := ∅, storageWrites := ∅
                     codeWrites := ∅, storageClears := ∅ })).mapError BlockError.aborted
          runTransactionsWithSeparateBuilders chain.state bal block.transactions env started
            >>= k) =
        (do let started ← (startSystemCalls env block.header.parentHash
              (.init { preState := chain.state, accountWrites := ∅, storageWrites := ∅
                       codeWrites := ∅, storageClears := ∅ })).mapError BlockError.aborted
            runTransactionsFromAccessList chain.state bal block.transactions env started
              >>= k) := by
    cases start : startSystemCalls env block.header.parentHash _ with
    | error => rfl
    | ok started =>
      change runTransactionsWithSeparateBuilders _ _ _ env started >>= k =
        runTransactionsFromAccessList _ _ _ env started >>= k
      unfold runTransactionsWithSeparateBuilders runTransactionsFromAccessList
      rw [applyTransactionsWithSeparateBuilders_eq fits start]
  unfold stateTransitionBy
  simp only [run]

end EthLib.Execution.Blocks
