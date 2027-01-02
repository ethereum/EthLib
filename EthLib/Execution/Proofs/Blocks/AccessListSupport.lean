module

public import EthLib.Execution.Proofs.Blocks.AccessListComplete
public import EthLib.Execution.Proofs.Transactions.FrameExecution
import EthLib.Base.Proofs.ExceptRel
import EthLib.Base.Proofs.List

/-!
# Proofs: the accounts and keys named by the block access list

From Glamsterdam, the built list names exactly the accounts and keys that the calls recorded.

This holds for blocks with frame transactions too.

So a block without transactions names its fee recipient only when another call accesses it.

Sources are EIP-7928, [Scope and Inclusion][scope], [Balance][balance] and [Storage][storage].

For frame transactions, sources are EIP-8141, [Set-key][setkey] and [Vouch][vouch].

[storage]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7928.md#storage
[scope]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7928.md#scope-and-inclusion
[balance]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7928.md#balance-balance_changes
[setkey]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#set-key-operation
[vouch]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#vouch-operation
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open Base State Transactions Evm BlockAccessList

variable {fork : Fork}

/-- The state of a call records a read or a write of the account or of one of its storage keys. -/
def AccessesAccount (a : Address) (t : TransactionState) : Prop :=
  ¬CoveredBy (· ≠ a) (fun x _ => x ≠ a) t

/-- A start system call or a request contract call accesses the account, or it gets a withdrawal. -/
def AccessedOutsideTransactions (env : BlockEnvironment fork)
    (block : Block fork Transaction) (s : .shapella ≤ fork)
    (first second : SystemCallOutput) (withdrawn : BodyState) (a : Address) : Prop :=
  AccessesAccount a first.postState ∨
    AccessesAccount a second.postState ∨
    a ∈ (block.withdrawals s).map (·.address) ∨
    ∃ (j : Nat) (hj : j < (requestContracts fork).length) (pre : RequestsOutput),
      ((requestContracts fork).take j).foldlM (readRequest env)
        { body := withdrawn, requestLists := [] } = .ok pre ∧
      ∃ o, checkedSystemCall env pre.body.blockState (requestContracts fork)[j].address
        .empty = .ok o ∧ AccessesAccount a o.postState

/-- A transaction of the body accesses the account, a frame transaction through its own run. -/
def AccessedByTransactions (env : BlockEnvironment fork) (started : BodyState)
    (transactions : List Transaction) (a : Address) : Prop :=
  ∃ (i : Nat) (hi : i < transactions.length) (pre : BodyOutput fork),
    applyTransactions env started (transactions.take i) = .ok pre ∧
    RunCovered env pre transactions[i] (AccessesAccount a)

section Helpers

/-- Key membership in a tree map follows from pair membership in its list of entries. -/
private theorem mem_of_mem_toList {α β : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    {m : Std.ExtTreeMap α β} {a : α} {v : β} (h : (a, v) ∈ m.toList) : a ∈ m :=
  Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr
    (Option.isSome_iff_exists.mpr ⟨v, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp h⟩)

/-- A left fold of steps that preserve one account lookup preserves that lookup across the list. -/
private theorem foldl_accounts_getElem?_eq {α : Type} (a : Address) (xs : List α)
    (f : AccessListBuilder → α → AccessListBuilder) (b : AccessListBuilder)
    (step : ∀ c x, x ∈ xs → (f c x).accounts[a]? = c.accounts[a]?) :
    (xs.foldl f b).accounts[a]? = b.accounts[a]? := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (f b x) (fun c y h => step c y (List.mem_cons_of_mem x h))).trans
      (step b x List.mem_cons_self)

/-- Recording a call that never accesses an account leaves its record in the builder as it was. -/
private theorem recordCall_accounts_getElem?_of_covered {b c : AccessListBuilder}
    {t : TransactionState} {a : Address} (h : b.recordCall t = .ok c)
    (miss : CoveredBy (· ≠ a) (fun x _ => x ≠ a) t) :
    c.accounts[a]? = b.accounts[a]? := by
  unfold AccessListBuilder.recordCall at h
  obtain ⟨d, hd, h⟩ := bind_ok_iff.mp h
  cases h
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList, foldl_accounts_getElem?_eq a]
  · rw [Std.ExtTreeMap.foldlM_eq_foldlM_toList, Std.ExtTreeMap.foldl_eq_foldl_toList,
      Std.ExtTreeSet.foldl_eq_foldl_toList] at hd
    refine foldlM_ok_invariant_of_mem (fun e => e.accounts[a]? = b.accounts[a]?) ?_ ?_ hd
    · rintro e ⟨x, v⟩ e' hx he hs
      exact (AccessListBuilder.recordAccountWrite_ne hs
        (miss.accountWritten x (mem_of_mem_toList hx))).trans he
    · rw [foldl_accounts_getElem?_eq a]
      · apply foldl_accounts_getElem?_eq
        exact fun _ _ hx => AccessListBuilder.modifyRecord_ne _ _
          (miss.accountRead _ (Std.ExtTreeSet.mem_toList.mp hx))
      · rintro e ⟨x, keys⟩ hx
        exact AccessListBuilder.modifyRecord_ne _ _ (miss.storageRead x (mem_of_mem_toList hx))
  · rintro e ⟨x, slots⟩ hx
    rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
    apply foldl_accounts_getElem?_eq
    rintro f ⟨k, v⟩ hk
    have ne := miss.keyWritten x slots k
      (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hx) (mem_of_mem_toList hk)
    unfold AccessListBuilder.recordStorageWrite
    split <;> exact AccessListBuilder.modifyRecord_ne _ _ ne

/-- After a call, the builder holds an account exactly when it held it or the call accessed it. -/
private theorem mem_accounts_recordCall_iff {b c : AccessListBuilder} {t : TransactionState}
    (h : b.recordCall t = .ok c) (a : Address) :
    a ∈ c.accounts ↔ a ∈ b.accounts ∨ AccessesAccount a t := by
  obtain ⟨ext, cov⟩ := AccessListBuilder.recordCall_covers h
  constructor
  · intro ha
    by_cases old : a ∈ b.accounts
    · exact .inl old
    right
    intro miss
    apply old
    rwa [Std.ExtTreeMap.mem_iff_isSome_getElem?, ← recordCall_accounts_getElem?_of_covered h miss,
      ← Std.ExtTreeMap.mem_iff_isSome_getElem?]
  · rintro (old | touched)
    · exact ext.1 a old
    apply Classical.byContradiction
    intro absent
    apply touched
    refine CoveredBy.mono cov (fun _ hx eq => absent (eq ▸ hx)) ?_
    rintro _ _ ⟨r, hr, -⟩ rfl
    exact absent (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_iff_exists.mpr ⟨r, hr⟩))

/-- A call joining the body adds to its builder exactly the accounts that the call accessed. -/
private theorem mem_accounts_joinCall_iff {b c : BodyState} {t : TransactionState}
    (h : b.joinCall t = .ok c) (a : Address) :
    a ∈ c.accessListBuilder.accounts ↔
      a ∈ b.accessListBuilder.accounts ∨ AccessesAccount a t := by
  obtain ⟨_, hb, rfl⟩ := BodyState.joinCall_eq_ok h
  exact mem_accounts_recordCall_iff hb a

/-- The withdrawals access an account exactly when it receives one of them. -/
private theorem accessesAccount_withdrawalState_iff {s : BlockState} {ws : List Withdrawal}
    {t : TransactionState} (h : withdrawalState fork s ws = .ok t) (a : Address) :
    AccessesAccount a t ↔ a ∈ ws.map (·.address) := by
  refine ⟨fun ha => ?_, fun ha miss =>
    miss.accountRead a ((mem_accountReads_withdrawalState_iff h).mpr ha) rfl⟩
  apply Classical.byContradiction
  intro notin
  let P := fun u : TransactionState => a ∉ u.accountReads ∧ a ∉ u.storageReads ∧
    a ∉ u.accountWrites ∧ u.storageWrites[a]? = none
  have ok : P t := by
    refine foldlM_ok_invariant_of_mem P ?_ ?_ h
    · intro u w v mem hu step
      have ne : w.address ≠ a := fun eq => notin (List.mem_map.mpr ⟨w, mem, eq⟩)
      obtain ⟨_, -, rfl⟩ := TransactionState.modifyState_eq_ok_iff.mp step
      split <;> simpa [P, TransactionState.destroyAccount, TransactionState.destroyStorage,
        TransactionState.setAccount, TransactionState.recordAccountRead, Std.ExtTreeMap.mem_insert,
        Std.ExtTreeSet.mem_insert, Std.ExtTreeMap.getElem?_erase, ne, Ne.symm ne] using hu
    · simp [P, TransactionState.ofBlock]
  refine ha ⟨fun _ hx eq => ok.1 (eq ▸ hx), fun _ hx eq => ok.2.1 (eq ▸ hx),
    fun _ hx eq => ok.2.2.1 (eq ▸ hx), ?_, ?_⟩
  · rintro _ keys _ hs _ rfl
    exact ok.2.1 (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_iff_exists.mpr ⟨keys, hs⟩))
  · rintro _ _ _ hs _ rfl
    rw [ok.2.2.2] at hs
    cases hs

/-- If each step adds exactly what one condition picks, a fold adds exactly what some step picks. -/
private theorem foldlM_adds_iff {α β ε : Type} {f : β → α → Except ε β}
    (P : β → Prop) (Q : β → α → Prop) {xs : List α}
    (step : ∀ x y z, y ∈ xs → f x y = .ok z → (P z ↔ P x ∨ Q x y))
    {x z : β} (h : xs.foldlM f x = .ok z) :
    P z ↔ P x ∨ ∃ (i : Nat) (hi : i < xs.length) (b : β),
      (xs.take i).foldlM f x = .ok b ∧ Q b xs[i] := by
  induction xs generalizing x with
  | nil => cases h; simp
  | cons y ys ih =>
    obtain ⟨u, hu, hz⟩ := bind_ok_iff.mp h
    rw [ih (fun x y z mem => step x y z (List.mem_cons_of_mem _ mem)) hz,
      step x y u List.mem_cons_self hu]
    constructor
    · rintro ((p | q) | ⟨i, hi, b, hb, q⟩)
      · exact .inl p
      · exact .inr ⟨0, Nat.zero_lt_succ _, x, rfl, q⟩
      · exact .inr ⟨i + 1, Nat.succ_lt_succ hi, b, bind_ok_iff.mpr ⟨u, hu, hb⟩, q⟩
    · rintro (p | ⟨_ | i, hi, b, hb, q⟩)
      · exact .inl (.inl p)
      · cases hb
        exact .inl (.inr q)
      · rw [List.take_succ_cons, List.foldlM_cons, hu] at hb
        exact .inr ⟨i, Nat.lt_of_succ_lt_succ hi, b, hb, q⟩

/-- After either kind of transaction, a builder property holds iff it held or the run gives it. -/
private theorem adds_applyBodyTransaction_iff
    -- The environment, body outputs, index and transaction.
    {env : BlockEnvironment fork} {x z : BodyOutput fork} {i : Nat} {tx : Transaction}
    -- The transaction enters the body.
    (h : applyBodyTransaction env i x tx = .ok z)
    -- A property of builders and what one call adds to it.
    (P : AccessListBuilder → Prop) (Q : TransactionState → Prop)
    -- Beginning a position keeps the property.
    (begin : ∀ b j s, P (b.beginBlockAccessIndex j s) ↔ P b)
    -- Joining a call adds exactly what that call picks.
    (step : ∀ {b c : BodyState} {t}, b.joinCall t = .ok c →
      (P c.accessListBuilder ↔ P b.accessListBuilder ∨ Q t)) :
    -- The property held before or the run of the transaction adds it.
    P z.body.accessListBuilder ↔ P x.body.accessListBuilder ∨ RunCovered env x tx Q := by
  rcases applyBodyTransaction_cases h with ⟨plain, ran⟩ | ⟨frame, rfl, since, ran⟩
  · obtain ⟨run, rfl⟩ := applyTransaction_steps ran
    refine (step run.bodyOk).trans (or_congr (begin _ _ _) ⟨?_, ?_⟩)
    · intro hq
      refine ⟨fun _ => ⟨_, _, run.includedOk, run.outOk, hq⟩, ?_⟩
      rintro _ rfl
      cases plain
    · intro access
      obtain ⟨_, _, inc, out, hq⟩ := access.1 (.inr plain)
      cases Except.ok.inj (inc.symm.trans run.includedOk)
      cases Except.ok.inj (out.symm.trans run.outOk)
      exact hq
  · obtain ⟨_, _, checked, ran, joined, -⟩ := applyFrameTransaction_eq_ok ran
    refine (step joined).trans (or_congr (begin _ _ _) ⟨?_, ?_⟩)
    · intro hq
      refine ⟨?_, ?_⟩
      · rintro (early | plain)
        · exact False.elim (Nat.not_lt_of_le since early)
        · cases plain
      · rintro _ eq
        cases eq
        exact ⟨_, _, checked, ran, hq⟩
    · intro access
      obtain ⟨_, _, inc, out, hq⟩ := access.2 frame rfl
      cases Except.ok.inj (inc.symm.trans checked)
      cases Except.ok.inj (out.symm.trans ran)
      exact hq

/-- A list of transactions adds to the builder exactly the accounts that their runs accessed. -/
private theorem mem_accounts_applyTransactions_iff {env : BlockEnvironment fork} {b : BodyState}
    {z : BodyOutput fork} {xs : List Transaction} (h : applyTransactions env b xs = .ok z)
    (a : Address) :
    a ∈ z.body.accessListBuilder.accounts ↔
      a ∈ b.accessListBuilder.accounts ∨ AccessedByTransactions env b xs a := by
  rw [applyTransactions_unfold] at h
  have iff := foldlM_adds_iff
    (fun o : BodyOutput fork => a ∈ o.body.accessListBuilder.accounts)
    (fun o (p : Transaction × Nat) => RunCovered env o p.1 (AccessesAccount a))
    (fun _ _ _ _ hs => adds_applyBodyTransaction_iff hs (a ∈ ·.accounts) (AccessesAccount a)
      (fun _ _ _ => Iff.rfl) (fun hj => mem_accounts_joinCall_iff hj a)) h
  simpa only [applyTransactions_unfold, zipIdx_take, List.getElem_zipIdx, List.length_zipIdx,
    AccessedByTransactions] using iff

/-- The requests add what one request contract call adds after the preceding requests. -/
private theorem adds_blockRequests_iff
    -- The environment, body states, deposit contract address, logs and encoded requests.
    {env : BlockEnvironment fork} {b c : BodyState}
    {addr : Address} {logs : List Log} {rs : List ByteArray}
    -- The fork is Pectra or later.
    (p : .pectra ≤ fork)
    -- Reading block requests succeeds with body state `c`.
    (h : blockRequests addr env b logs = .ok { body := c, requestLists := rs })
    -- Membership in a body and access by one call.
    (P : BodyState → Prop) (Q : TransactionState → Prop)
    -- Joining a call adds exactly what that call accessed.
    (step : ∀ {x y : BodyState} {t}, x.joinCall t = .ok y → (P y ↔ P x ∨ Q t)) :
    -- Membership comes from the initial body or a request contract.
    P c ↔ P b ∨
      ∃ (j : Nat) (hj : j < (requestContracts fork).length) (pre : RequestsOutput),
        ((requestContracts fork).take j).foldlM (readRequest env)
          { body := b, requestLists := [] } = .ok pre ∧
        ∃ out, checkedSystemCall env pre.body.blockState
          (requestContracts fork)[j].address .empty = .ok out ∧
        Q out.postState := by
  obtain ⟨_, ⟨b', rs'⟩, -, hr, eq⟩ := (blockRequests_eq_ok h).2 p
  obtain ⟨rfl, -⟩ := RequestsOutput.mk.inj eq
  refine foldlM_adds_iff (fun o : RequestsOutput => P o.body)
    (fun o r => ∃ out, checkedSystemCall env o.body.blockState r.address .empty = .ok out ∧
      Q out.postState) ?_ hr
  intro x y z _ hs
  obtain ⟨out, hc, hj, -⟩ := readRequest_eq_ok hs
  refine (step hj).trans
    (or_congr Iff.rfl ⟨fun ha => ⟨out, hc, ha⟩, ?_⟩)
  rintro ⟨other, he, ha⟩
  cases Except.ok.inj (he.symm.trans hc)
  exact ha

end Helpers

/-- After a call, the list names an account exactly when it did before or the call accessed it. -/
theorem AccessListBuilder.namesAccount_build_recordCall_iff
    -- The builder before and after recording a call.
    {b c : AccessListBuilder}
    -- The transaction state of the recorded call.
    {t : TransactionState}
    -- Recording the call succeeds with `c`.
    (h : b.recordCall t = .ok c)
    -- The address queried in the built list.
    (a : Address) :
    -- The list after names the account exactly when the list before did or the call accessed it.
    c.build.NamesAccount a ↔ b.build.NamesAccount a ∨ AccessesAccount a t := by
  rw [AccessListBuilder.namesAccount_build_iff, AccessListBuilder.namesAccount_build_iff]
  exact mem_accounts_recordCall_iff h a

/-- From Glamsterdam, the list built after a body names exactly the accounts its calls accessed. -/
theorem ApplyBodyRun.namesAccount_build_iff
    -- The chain configuration, block environment, block and starting state.
    {cfg : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState}
    -- The outputs of the two system calls at the start.
    {first second : SystemCallOutput}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- A run of the block body.
    (run : ApplyBodyRun cfg env block start {})
    -- The first system call at the start is the EIP-4788 beacon roots call.
    (hFirst : systemCall env start BEACON_ROOTS_ADDRESS
      ⟨(env.parentBeaconBlockRoot (Nat.le_trans (by decide) hFork)).toArray⟩ = .ok first)
    -- The second system call at the start is the EIP-2935 history storage call.
    (hSecond : systemCall env first.block HISTORY_STORAGE_ADDRESS
      ⟨block.header.parentHash.toArray⟩ = .ok second)
    -- The queried address.
    (a : Address) :
    -- The list names the account exactly when a call of the body accessed it.
    run.result.body.accessListBuilder.build.NamesAccount a ↔
      AccessedOutsideTransactions env block (Nat.le_trans (by decide) hFork) first second
          run.withdrawn a ∨
        AccessedByTransactions env run.started block.transactions a := by
  have d : Fork.dencun ≤ fork := Nat.le_trans (by decide) hFork
  have s : Fork.shapella ≤ fork := Nat.le_trans (by decide) hFork
  have p : Fork.pectra ≤ fork := Nat.le_trans (by decide) hFork
  have paris : Fork.paris ≤ fork := Nat.le_trans (by decide) hFork
  have same := run.transferredOk
  rw [daoTransfer_of_paris_le paris] at same
  have eq := (Except.ok.inj same).symm
  have started := run.startedOk
  rw [eq] at started
  obtain ⟨mid, one, -, two, -⟩ := startSystemCalls_eq_ok started
  obtain ⟨first', hc, hj⟩ := one d
  cases Except.ok.inj (hc.symm.trans hFirst)
  obtain ⟨second', hc', hj'⟩ := two p
  obtain ⟨w, hw, jw⟩ := run.withdrawnOk s
  obtain ⟨_, -, rfl⟩ := BodyState.joinCall_eq_ok hj
  cases Except.ok.inj (hc'.symm.trans hSecond)
  change run.requested.accessListBuilder.build.NamesAccount a ↔ _
  rw [AccessListBuilder.namesAccount_build_iff, adds_blockRequests_iff p run.requestedOk
    (fun b => a ∈ b.accessListBuilder.accounts) (AccessesAccount a)
    (fun h => mem_accounts_joinCall_iff h a),
    mem_accounts_joinCall_iff jw, accessesAccount_withdrawalState_iff hw]
  have batch := mem_accounts_applyTransactions_iff run.txsOk a
  rw [mem_accounts_joinCall_iff hj', mem_accounts_joinCall_iff hj] at batch
  have empty : a ∉ (BodyState.init start).accessListBuilder.accounts := by
    simp [BodyState.init, AccessListBuilder.init]
  rw [or_iff_right empty] at batch
  have base : a ∈ (run.txs.body.beginBlockAccessIndex
      (UInt32.ofNat (block.transactions.length + 1))).accessListBuilder.accounts ↔
      (AccessesAccount a first.postState ∨ AccessesAccount a second.postState) ∨
        AccessedByTransactions env run.started block.transactions a := batch
  rw [base]
  have shuffle (u v w x : Prop) : ((u ∨ v) ∨ w) ∨ x ↔ (u ∨ w ∨ x) ∨ v := by
    rw [or_assoc, or_assoc, or_assoc]
    exact or_congr Iff.rfl or_comm
  exact (shuffle _ _ _ _).trans (or_congr or_assoc Iff.rfl)

/-! ## The storage keys of one call -/

/-- A call's final state records a read or a write of this storage key at this address. -/
def AccessesKey (a : Address) (k : Bytes32) (t : TransactionState) : Prop :=
  (∃ keys, t.storageReads[a]? = some keys ∧ k ∈ keys) ∨
    ∃ slots, t.storageWrites[a]? = some slots ∧ k ∈ slots

namespace AccessListBuilder

variable {a : Address} {k : Bytes32} {b c : AccessListBuilder}

/-- An update that introduces no such key preserves its absence, even for a new account. -/
private theorem not_namesKey_modifyRecord {x : Address} {f : AccountRecord → AccountRecord}
    (miss : ¬b.NamesKey a k) (keep : x = a → ∀ r, (f r).NamesKey k → r.NamesKey k) :
    ¬(b.modifyRecord x f).NamesKey a k := by
  by_cases eq : x = a
  · subst x
    rintro ⟨r, hr, hk⟩
    simp only [modifyRecord, Std.ExtTreeMap.getElem?_insert_self, Option.some.injEq] at hr
    subst r
    have old := keep rfl _ hk
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?] at old
    cases h : b.accounts[a]? with
    | none => simp [h, AccountRecord.NamesKey] at old
    | some r => exact miss ⟨r, h, by simpa [h] using old⟩
  · simpa only [NamesKey, modifyRecord_ne _ _ eq] using miss

/-- Recording an account field cannot introduce a storage key. -/
private theorem not_namesKey_setField {α : Type} {x : Address} {changed : Bool} {value : α}
    {field : AccountRecord → Std.ExtTreeMap BlockAccessIndex α}
    {update : AccountRecord → Std.ExtTreeMap BlockAccessIndex α → AccountRecord}
    (keep : ∀ r m, (update r m).NamesKey k → r.NamesKey k) (miss : ¬b.NamesKey a k) :
    ¬(b.setField x changed value field update).NamesKey a k := by
  unfold setField
  split
  · exact not_namesKey_modifyRecord miss fun _ r => keep r _
  rintro ⟨r, hr, hk⟩
  by_cases eq : x = a
  · subst x
    simp only [modifyExistingRecord, Std.ExtTreeMap.getElem?_modify_self] at hr
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact miss ⟨s, hs, keep s _ hk⟩
  · exact miss ⟨r, by
      simpa [modifyExistingRecord, Std.ExtTreeMap.getElem?_modify, eq] using hr, hk⟩

/-- The balance, nonce and code writes leave an absent storage key absent. -/
private theorem not_namesKey_recordAccountWrite {t : TransactionState} {x : Address}
    {w : Option Account} (h : b.recordAccountWrite t x w = .ok c) (miss : ¬b.NamesKey a k) :
    ¬c.NamesKey a k := by
  unfold recordAccountWrite at h
  dsimp only at h
  split at h
  all_goals
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    refine not_namesKey_setField ?_ ?_
    · exact fun _ _ hk => hk
    refine not_namesKey_setField ?_ ?_
    · exact fun _ _ hk => hk
    refine not_namesKey_setField ?_ ?_
    · exact fun _ _ hk => hk
    exact not_namesKey_modifyRecord miss fun _ _ hk => hk

/-- The four folds of a call preserve the absence of a key that the call did not access. -/
private theorem not_namesKey_recordCall {t : TransactionState}
    (h : b.recordCall t = .ok c) (miss : ¬b.NamesKey a k) (unused : ¬AccessesKey a k t) :
    ¬c.NamesKey a k := by
  unfold recordCall at h
  obtain ⟨d, hd, h⟩ := bind_ok_iff.mp h
  cases h
  let P := fun e : AccessListBuilder => ¬e.NamesKey a k
  rw [Std.ExtTreeMap.foldlM_eq_foldlM_toList, Std.ExtTreeMap.foldl_eq_foldl_toList,
    Std.ExtTreeSet.foldl_eq_foldl_toList] at hd
  have before : P d := by
    refine foldlM_ok_invariant_of_mem P ?_ ?_ hd
    · exact fun _ _ _ _ he hs => not_namesKey_recordAccountWrite hs he
    refine List.foldlRecOn _ _ (motive := P) ?_ ?_
    · exact List.foldlRecOn _ _ (motive := P) miss fun _ he _ _ =>
        not_namesKey_modifyRecord he fun _ _ hk => hk
    · rintro e he ⟨x, keys⟩ hx
      apply not_namesKey_modifyRecord he
      rintro rfl r (hc | hr)
      · exact Or.inl hc
      rcases Std.ExtTreeSet.mem_insertMany_list.mp hr with old | new
      · exact Or.inr old
      exact False.elim (unused (.inl ⟨keys, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hx,
        Std.ExtTreeSet.mem_toList.mp (List.elem_iff.mp new)⟩))
  -- A write of a different key can neither add this key nor move it to the reads.
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  refine List.foldlRecOn _ _ (motive := P) before ?_
  rintro e he ⟨x, slots⟩ hx
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  refine List.foldlRecOn _ _ (motive := P) he ?_
  rintro f hf ⟨key, v⟩ hv
  have ne : x = a → key ≠ k := by
    rintro rfl rfl
    exact unused (.inr ⟨slots, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hx,
      mem_of_mem_toList hv⟩)
  unfold recordStorageWrite
  split
  · apply not_namesKey_modifyRecord hf
    intro eq r hk
    simpa [AccountRecord.NamesKey, Std.ExtTreeMap.getD_insert, ne eq] using hk
  · apply not_namesKey_modifyRecord hf
    intro eq r hk
    simpa [AccountRecord.NamesKey, dropSlotChange_getD_of_ne _ _ (ne eq),
      Std.ExtTreeSet.mem_insert, ne eq, Ne.symm (ne eq)] using hk

/-- A call adds exactly its recorded storage keys to the builder. -/
private theorem namesKey_recordCall_iff {t : TransactionState} (h : b.recordCall t = .ok c)
    (a : Address) (k : Bytes32) :
    c.NamesKey a k ↔ b.NamesKey a k ∨ AccessesKey a k t := by
  obtain ⟨ext, cov⟩ := recordCall_covers h
  constructor
  · intro hk
    exact Classical.byContradiction fun no =>
      not_namesKey_recordCall h (fun old => no (.inl old)) (fun new => no (.inr new)) hk
  · rintro (old | ⟨keys, hr, hk⟩ | ⟨slots, hw, hk⟩)
    · exact ext.2 a k old
    · exact cov.keyRead a keys k hr hk
    · exact cov.keyWritten a slots k hw hk

/-- The new list names a key exactly when the old list did or the call read or wrote it. -/
theorem namesKey_build_recordCall_iff {t : TransactionState} (h : b.recordCall t = .ok c)
    (a : Address) (k : Bytes32) :
    c.build.NamesKey a k ↔ b.build.NamesKey a k ∨ AccessesKey a k t := by
  rw [namesKey_build_iff, namesKey_build_iff]
  exact namesKey_recordCall_iff h a k

end AccessListBuilder

/-! ## Storage keys of a complete body -/

/-- The withdrawals record no storage key. -/
private theorem not_accessesKey_withdrawalState {s : BlockState} {ws : List Withdrawal}
    {t : TransactionState} (h : withdrawalState fork s ws = .ok t) (a : Address) (k : Bytes32) :
    ¬AccessesKey a k t := by
  -- The withdrawals write no storage, and each key set they read stays empty.
  let P := fun u : TransactionState => u.storageWrites = ∅ ∧
    ∀ (x : Address) (ks : Std.ExtTreeSet Bytes32), u.storageReads[x]? = some ks → ks = ∅
  have ok : P t := by
    refine foldlM_ok_invariant_of_mem P ?_ ?_ h
    · rintro u w v - ⟨hw, hr⟩ step
      obtain ⟨_, -, rfl⟩ := TransactionState.modifyState_eq_ok_iff.mp step
      split
      · refine ⟨by simp [TransactionState.destroyAccount, TransactionState.destroyStorage,
          TransactionState.setAccount, TransactionState.recordAccountRead, hw], ?_⟩
        intro x ks hx
        simp only [TransactionState.destroyAccount, TransactionState.destroyStorage,
          TransactionState.setAccount, TransactionState.recordAccountRead, hw] at hx
        rw [Std.ExtTreeMap.getElem?_insert] at hx
        split at hx
        · cases hx
          cases h' : u.storageReads[w.address]? with
          | none => simp [Std.ExtTreeMap.getD_eq_getD_getElem?, h']
          | some r => simp [Std.ExtTreeMap.getD_eq_getD_getElem?, h', hr _ _ h']
        · exact hr x ks hx
      · exact ⟨by simp [TransactionState.setAccount, TransactionState.recordAccountRead, hw],
          fun x ks hx => hr x ks (by simpa [TransactionState.setAccount,
            TransactionState.recordAccountRead] using hx)⟩
    · exact ⟨rfl, by simp [TransactionState.ofBlock]⟩
  rintro (⟨keys, hk, mem⟩ | ⟨slots, hs, -⟩)
  · simp [ok.2 a keys hk] at mem
  · simp [ok.1] at hs

/-- A start call, a transaction or a request call of the body records a read or write of the key. -/
def ApplyBodyRun.AccessedKey {cfg : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState}
    (run : ApplyBodyRun cfg env block start {}) (hf : .glamsterdam ≤ fork)
    (a : Address) (k : Bytes32) : Prop :=
  -- Each system call starts from the state left by the preceding step.
  (∃ first,
    systemCall env start BEACON_ROOTS_ADDRESS
      ⟨(env.parentBeaconBlockRoot (Nat.le_trans (by decide) hf)).toArray⟩ = .ok first ∧
    ∃ second, systemCall env first.block HISTORY_STORAGE_ADDRESS
      ⟨block.header.parentHash.toArray⟩ = .ok second ∧
    (AccessesKey a k first.postState ∨ AccessesKey a k second.postState)) ∨
  -- The prefix fixes the gas and state for the inclusion check and the transaction itself.
  (∃ (i : Nat) (hi : i < block.transactions.length) (pre : BodyOutput fork),
    applyTransactions env run.started (block.transactions.take i) = .ok pre ∧
    RunCovered env pre block.transactions[i] (AccessesKey a k)) ∨
  -- Each request contract sees the writes of the earlier contracts.
  ∃ (j : Nat) (hj : j < (requestContracts fork).length) (pre : RequestsOutput),
    ((requestContracts fork).take j).foldlM (readRequest env)
      { body := run.withdrawn, requestLists := [] } = .ok pre ∧
    ∃ out, checkedSystemCall env pre.body.blockState
      (requestContracts fork)[j].address .empty = .ok out ∧ AccessesKey a k out.postState

/-- A call joining the body adds exactly its recorded keys. -/
private theorem namesKey_joinCall_iff {b c : BodyState} {t : TransactionState}
    (h : b.joinCall t = .ok c) (a : Address) (k : Bytes32) :
    c.accessListBuilder.NamesKey a k ↔ b.accessListBuilder.NamesKey a k ∨ AccessesKey a k t := by
  obtain ⟨_, hb, rfl⟩ := BodyState.joinCall_eq_ok h
  exact AccessListBuilder.namesKey_recordCall_iff hb a k

/-- From Glamsterdam, the built list names exactly the keys recorded by the calls of the body. -/
theorem ApplyBodyRun.namesKey_build_iff
    -- The chain configuration, environment, block and starting state.
    {cfg : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState}
    -- The body runs from its initial state, without overrides.
    (run : ApplyBodyRun cfg env block start {})
    -- The fork commits to a block access list.
    (hf : .glamsterdam ≤ fork)
    -- The address and storage key.
    (a : Address) (k : Bytes32) :
    -- Membership counts both reads and changes, including those of frame transactions.
    run.result.body.accessListBuilder.build.NamesKey a k ↔ run.AccessedKey hf a k := by
  have p : Fork.pectra ≤ fork := Nat.le_trans (by decide) hf
  have same := run.transferredOk
  rw [daoTransfer_of_paris_le (Nat.le_trans (by decide) hf)] at same
  have started := run.startedOk
  rw [← Except.ok.inj same] at started
  obtain ⟨mid, one, -, two, -⟩ := startSystemCalls_eq_ok started
  obtain ⟨first, hc, hj⟩ := one (Nat.le_trans (by decide) hf)
  obtain ⟨second, hc', hj'⟩ := two p
  obtain ⟨w, hw, jw⟩ := run.withdrawnOk (Nat.le_trans (by decide) hf)
  -- The fold supplies the state after exactly the transactions before the witness.
  have txs := run.txsOk
  rw [applyTransactions_unfold] at txs
  have batch := foldlM_adds_iff
    (fun o : BodyOutput fork => o.body.accessListBuilder.NamesKey a k)
    (fun o (item : Transaction × Nat) => RunCovered env o item.1 (AccessesKey a k))
    (fun _ _ _ _ hs => adds_applyBodyTransaction_iff hs (·.NamesKey a k) (AccessesKey a k)
      (fun _ _ _ => Iff.rfl) (fun hj => namesKey_joinCall_iff hj a k)) txs
  simp only [List.length_zipIdx, List.getElem_zipIdx, ← zipIdx_take] at batch
  -- Only the two start calls can supply a key before the first transaction.
  have init : ¬(BodyState.init start).accessListBuilder.NamesKey a k := by
    simp [AccessListBuilder.NamesKey, BodyState.init, AccessListBuilder.init]
  have calls := namesKey_joinCall_iff hj' a k
  rw [namesKey_joinCall_iff hj, or_iff_right init] at calls
  obtain ⟨_, -, rfl⟩ := BodyState.joinCall_eq_ok hj
  change systemCall env start _ _ = .ok first at hc
  change systemCall env first.block _ _ = .ok second at hc'
  change run.requested.accessListBuilder.build.NamesKey a k ↔ _
  rw [AccessListBuilder.namesKey_build_iff, adds_blockRequests_iff p run.requestedOk
    (fun b => b.accessListBuilder.NamesKey a k) (AccessesKey a k)
    (fun h => namesKey_joinCall_iff h a k), namesKey_joinCall_iff jw]
  -- Advancing the position for withdrawals keeps all account records.
  change (run.txs.body.accessListBuilder.NamesKey a k ∨ AccessesKey a k w) ∨ _ ↔ _
  rw [batch, calls, or_iff_left (not_accessesKey_withdrawalState hw a k)]
  simp only [AccessedKey, hc, hc', Except.ok.injEq, exists_eq_left', applyTransactions_unfold,
    zipIdx_take, or_assoc]

/-! ## EIP-8141 proof replacements and the EIP-7928 item count

Each newly recorded [pure callee][pure] costs [one item][items] if its address was absent.

[pure]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#pure-context
[items]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7928.md#block-access-list-size-constraint
-/

namespace AccessListBuilder

-- A read can introduce an empty record, with no change of any field or storage key.
private structure SameRecords (b c : AccessListBuilder) : Prop where
  index : b.blockAccessIndex = c.blockAccessIndex
  start : b.positionStartState = c.positionStartState
  atAddr : ∀ a, b.accounts.getD a {} = c.accounts.getD a {}

namespace SameRecords

variable {b c : AccessListBuilder}

private theorem modify (h : SameRecords b c) (a : Address) (f : AccountRecord → AccountRecord) :
    SameRecords (b.modifyRecord a f) (c.modifyRecord a f) := by
  refine ⟨h.index, h.start, fun x => ?_⟩
  simp only [modifyRecord, Std.ExtTreeMap.getD_insert, h.atAddr]

private theorem read (h : SameRecords b c) (xs : List Address) :
    SameRecords (xs.foldl (fun z a => z.modifyRecord a id) b) c := by
  induction xs generalizing b with
  | nil => exact h
  | cons a xs ih =>
    apply ih
    refine ⟨h.index, h.start, fun x => ?_⟩
    simp only [modifyRecord, Std.ExtTreeMap.getD_insert, Std.compare_eq_iff_eq, id_eq]
    split
    · subst a
      exact h.atAddr x
    · exact h.atAddr x

private theorem field {α : Type} (h : SameRecords b c) (a : Address)
    (changed : Bool) (v : α) (get : AccountRecord → Std.ExtTreeMap BlockAccessIndex α)
    (put : AccountRecord → Std.ExtTreeMap BlockAccessIndex α → AccountRecord)
    (empty : put {} ((get {}).erase b.blockAccessIndex) = {}) :
    SameRecords (b.setField a changed v get put) (c.setField a changed v get put) := by
  unfold setField
  split
  · rw [h.index]
    exact h.modify _ _
  -- Removing a change leaves an absent record and an empty record indistinguishable.
  refine ⟨h.index, h.start, fun x => ?_⟩
  let f := fun r => put r ((get r).erase b.blockAccessIndex)
  have map (r : Option AccountRecord) : (r.map f).getD {} = f (r.getD {}) := by
    cases r
    · exact empty.symm
    · rfl
  simp only [modifyExistingRecord, Std.ExtTreeMap.getD_modify, ← h.index, h.atAddr]
  split
  · exact (map _).trans ((congrArg f (by
      simpa only [Std.ExtTreeMap.getD_eq_getD_getElem?] using h.atAddr a)).trans (map _).symm)
  · rfl

private theorem account (h : SameRecords b c) (a : Address) (w : Option Account)
    (t : TransactionState) (reads : Std.ExtTreeSet Address) :
    ExceptRel SameRecords (b.recordAccountWrite t a w)
      (c.recordAccountWrite { t with accountReads := reads } a w) := by
  unfold recordAccountWrite
  dsimp only
  have start : (b.modifyRecord a id).positionStartAccount a =
      (c.modifyRecord a id).positionStartAccount a := by
    simp only [modifyRecord, positionStartAccount, h.start]
  rw [start]
  -- The code lookup depends on the writes and the block state alone.
  split
  all_goals
    apply ExceptRel.bind_same
    intro code _
    apply ExceptRel.ok_ok.mpr
    -- The code, nonce and balance updates each preserve agreement, even for an erased field.
    apply field
    · apply field
      · apply field (h.modify a id)
        simp
      · simp
    · simp

private theorem slot (h : SameRecords b c) (a : Address) (k : Bytes32) (v : U256) :
    SameRecords (b.recordStorageWrite a k v) (c.recordStorageWrite a k v) := by
  have start : b.positionStartStorage a k = c.positionStartStorage a k := by
    simp only [positionStartStorage, h.start]
  unfold recordStorageWrite
  rw [start, h.index]
  split <;> exact h.modify _ _

private theorem record (b : AccessListBuilder) (t : TransactionState)
    (reads : Std.ExtTreeSet Address) :
    ExceptRel SameRecords (b.recordCall t) (b.recordCall { t with accountReads := reads }) := by
  simp only [recordCall, Std.ExtTreeMap.foldlM_eq_foldlM_toList,
    Std.ExtTreeMap.foldl_eq_foldl_toList, Std.ExtTreeSet.foldl_eq_foldl_toList]
  -- The account writes may fail when looking up code.
  refine ExceptRel.bind (ExceptRel.foldlM (r := SameRecords) ?_ ?_) ?_
  · exact fun x _ _ _ h => h.account x.1 x.2 t reads
  · refine List.foldl_rel ?_ (fun _ _ _ _ h => h.modify _ _)
    -- Each account read creates at most an empty record, on either side.
    have hr := read (b := b) (c := b) ⟨rfl, rfl, fun _ => rfl⟩ reads.toList
    exact read ⟨hr.index.symm, hr.start.symm, fun a => (hr.atAddr a).symm⟩ _
  · intro _ _ h _ _
    -- Each address has its own map of written slots.
    exact List.foldl_rel h fun _ _ _ _ h' => List.foldl_rel h' fun _ _ _ _ h'' =>
      h''.slot _ _ _

end SameRecords

end AccessListBuilder

/-- The permitted precompile addresses still missing from the list, each once. -/
def absentPure (fork : Fork) (bal : BlockAccessList) : List Address :=
  (pureCallees fork).toList.filter fun a => a ∉ bal.map (·.address)

/-- The missing addresses are exactly the permitted precompiles the list does not name. -/
theorem mem_absentPure_iff {a : Address} {bal : BlockAccessList} :
    a ∈ absentPure fork bal ↔ pureCallee fork a = true ∧ ¬bal.NamesAccount a := by
  simp only [absentPure, List.mem_filter, Std.ExtTreeSet.mem_toList, mem_pureCallees_iff,
    decide_eq_true_eq, List.mem_map, NamesAccount]

/-- Each missing precompile contributes at most once. -/
theorem nodup_absentPure (fork : Fork) (bal : BlockAccessList) :
    (absentPure fork bal).Nodup :=
  List.filter_sublist.nodup (Std.ExtTreeSet.distinct_toList.imp Std.ReflCmp.ne_of_cmp_ne_eq)

private theorem empty_entry (x : Address) :
    ({} : AccountRecord).toChanges x =
      { address := x, storageChanges := [], storageReads := [], balanceChanges := [],
        nonceChanges := [], codeChanges := [] } := by
  simp [AccountRecord.toChanges, Std.ExtTreeMap.toList_eq_nil_iff.mpr,
    Std.ExtTreeSet.toList_eq_nil_iff.mpr]

/-- Adding an empty entry for each missing pure callee gives the same entries up to order. -/
def ProofReadBound (fork : Fork) (old new : BlockAccessList) : Prop :=
  (old ++ (absentPure fork old).map (fun a => ({} : AccountRecord).toChanges a)).Perm
    (new ++ (absentPure fork new).map (fun a => ({} : AccountRecord).toChanges a))

namespace ProofReadBound

variable {old new : BlockAccessList}

/-- The same restriction holds when the two executions exchange roles. -/
theorem symm (h : ProofReadBound fork old new) : ProofReadBound fork new old :=
  List.Perm.symm h

/-- Each extra entry is empty and names a pure precompile absent from the first list. -/
theorem entry_of_not_mem (h : ProofReadBound fork old new) {e : AccountChanges}
    (added : e ∈ new) (fresh : e ∉ old) :
    pureCallee fork e.address = true ∧ ¬old.NamesAccount e.address ∧
      e = ({} : AccountRecord).toChanges e.address := by
  have mem := (List.Perm.mem_iff h).mpr (List.mem_append_left _ added)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ((List.mem_append.mp mem).resolve_left fresh)
  exact ⟨(mem_absentPure_iff.mp ha).1, (mem_absentPure_iff.mp ha).2, rfl⟩

/-- Both lists name the same accounts outside the permitted precompiles. -/
theorem accounts (h : ProofReadBound fork old new) (a : Address) (hp : pureCallee fork a = false) :
    old.NamesAccount a ↔ new.NamesAccount a := by
  have transfer {x y} (pair : ProofReadBound fork x y) (listed : y.NamesAccount a) :
      x.NamesAccount a := by
    obtain ⟨e, mem, eq⟩ := listed
    by_cases held : e ∈ x
    · exact ⟨e, held, eq⟩
    have pure := (pair.entry_of_not_mem mem held).1
    rw [eq, hp] at pure
    contradiction
  exact ⟨transfer h.symm, transfer h⟩

/-- The two lists name exactly the same storage keys at every address. -/
theorem keys (h : ProofReadBound fork old new) (a : Address) (k : Bytes32) :
    old.NamesKey a k ↔ new.NamesKey a k := by
  have transfer {x y} (pair : ProofReadBound fork x y) (listed : y.NamesKey a k) :
      x.NamesKey a k := by
    obtain ⟨e, mem, eq, hk⟩ := listed
    by_cases held : e ∈ x
    · exact ⟨e, held, eq, hk⟩
    rw [(pair.entry_of_not_mem mem held).2.2, empty_entry] at hk
    simp at hk
  exact ⟨transfer h.symm, transfer h⟩

/-- Each missing address offsets exactly one item of the difference. -/
theorem itemCount_add_absent (h : ProofReadBound fork old new) :
    old.itemCount + (absentPure fork old).length =
      new.itemCount + (absentPure fork new).length := by
  have total := (List.Perm.map
    (fun e => 1 + e.storageChanges.length + e.storageReads.length) h).sum_nat
  simpa [itemCount, List.map_map, Function.comp_def, empty_entry, List.map_const',
    List.sum_replicate_nat] using total

/-- The count grows by at most one per permitted precompile absent from the first list. -/
theorem itemCount_le (h : ProofReadBound fork old new) :
    new.itemCount ≤ old.itemCount + (absentPure fork old).length := by
  rw [h.itemCount_add_absent]
  exact Nat.le_add_right _ _

/-- One extra precompile access costs one item exactly when the address was absent. -/
theorem itemCount_of_insert (h : ProofReadBound fork old new) (a : Address)
    (change : ∀ x, new.NamesAccount x ↔ old.NamesAccount x ∨ x = a) :
    new.itemCount = old.itemCount + if a ∈ old.map (·.address) then 0 else 1 := by
  -- The new list of absent addresses drops just this address if it was missing.
  have perm : (absentPure fork new).Perm ((absentPure fork old).erase a) := by
    apply (List.perm_ext_iff_of_nodup (nodup_absentPure _ _)
      ((nodup_absentPure _ _).erase _)).mpr
    intro x
    rw [(nodup_absentPure _ _).mem_erase_iff, mem_absentPure_iff, mem_absentPure_iff, change]
    simp only [not_or, and_comm, and_left_comm]
  have eq := h.itemCount_add_absent
  rw [perm.length_eq] at eq
  split
  · rename_i present
    have missing : a ∉ absentPure fork old :=
      fun mem => (mem_absentPure_iff.mp mem).2 (List.mem_map.mp present)
    rw [List.erase_of_not_mem missing] at eq
    omega
  · rename_i absent
    have missing : a ∈ absentPure fork old := by
      refine mem_absentPure_iff.mpr ⟨?_, fun named => absent (List.mem_map.mpr named)⟩
      cases hp : pureCallee fork a
      · exact False.elim (absent (List.mem_map.mpr
          ((h.accounts a hp).mpr ((change a).mpr (.inr rfl)))))
      · rfl
    have positive := List.length_pos_of_mem missing
    rw [List.length_erase_of_mem missing] at eq
    omega

end ProofReadBound

namespace AccessListBuilder

-- The completed domain is the union of the listed addresses and all permitted precompiles.
private theorem mem_with_pure_iff (fork : Fork) (b : AccessListBuilder) (e : AccountChanges) :
    e ∈ b.build ++ (absentPure fork b.build).map (fun a => ({} : AccountRecord).toChanges a) ↔
      (b.build.NamesAccount e.address ∨ pureCallee fork e.address = true) ∧
      (b.accounts.getD e.address {}).toChanges e.address = e := by
  rw [List.mem_append, List.mem_map, namesAccount_build_iff]
  constructor
  · rintro (inList | ⟨a, ha, rfl⟩)
    · obtain ⟨a, r, found, rfl⟩ := mem_build_iff.mp inList
      refine ⟨.inl (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr ?_), ?_⟩
      · exact Option.isSome_iff_exists.mpr ⟨r, found⟩
      · change (b.accounts.getD a {}).toChanges a = _
        rw [Std.ExtTreeMap.getD_eq_getD_getElem?, found]
        rfl
    · rw [mem_absentPure_iff, namesAccount_build_iff] at ha
      refine ⟨.inr ha.1, ?_⟩
      change (b.accounts.getD a {}).toChanges a = _
      rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getElem?_eq_none ha.2]
      rfl
  · rintro ⟨present, eq⟩
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?] at eq
    by_cases ha : e.address ∈ b.accounts
    · obtain ⟨r, found⟩ := Option.isSome_iff_exists.mp
        (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp ha)
      rw [found] at eq
      exact .inl (mem_build_iff.mpr ⟨_, r, found, eq⟩)
    · rw [Std.ExtTreeMap.getElem?_eq_none ha] at eq
      exact .inr ⟨_, mem_absentPure_iff.mpr
        ⟨present.resolve_left ha, mt (namesAccount_build_iff _ _).mp ha⟩, eq⟩

private theorem nodup_with_pure (fork : Fork) (b : AccessListBuilder) :
    (b.build ++ (absentPure fork b.build).map fun a => ({} : AccountRecord).toChanges a).Nodup := by
  apply nodup_of_map AccountChanges.address
  rw [List.map_append, List.map_map]
  change (b.build.map (·.address) ++ (absentPure fork b.build).map id).Nodup
  rw [List.map_id]
  refine List.nodup_append.mpr ⟨nodup_addresses_of_check (check_build_itemCount fork b),
    nodup_absentPure _ _, ?_⟩
  rintro a mem _ missing rfl
  exact (mem_absentPure_iff.mp missing).2 (List.mem_map.mp mem)

-- Varying only the reads of other accounts keeps access to this account unchanged.
private theorem accessesAccount_iff {a : Address} {t : TransactionState}
    {reads : Std.ExtTreeSet Address} (eq : a ∈ t.accountReads ↔ a ∈ reads) :
    AccessesAccount a t ↔ AccessesAccount a { t with accountReads := reads } := by
  apply not_congr
  constructor
  · intro h
    refine ⟨?_, h.storageRead, h.accountWritten, h.keyRead, h.keyWritten⟩
    rintro x hx rfl
    exact h.accountRead x (eq.mpr hx) rfl
  · intro h
    refine ⟨?_, h.storageRead, h.accountWritten, h.keyRead, h.keyWritten⟩
    rintro x hx rfl
    exact h.accountRead x (eq.mp hx) rfl

/-- Calls differing only in reads of permitted precompiles add at most the missing addresses. -/
theorem proofReadBound_recordCall
    -- The starting builder, the two results and the two settled transaction states.
    {b c c' : AccessListBuilder} {t t' : TransactionState}
    -- Both calls join the same builder at the same position.
    (left : b.recordCall t = .ok c) (right : b.recordCall t' = .ok c')
    -- Only recorded account reads may differ.
    (same : t' = { t with accountReads := t'.accountReads })
    -- The permitted precompiles cover every differing read.
    (reads : ∀ a, pureCallee fork a = false → (a ∈ t.accountReads ↔ a ∈ t'.accountReads)) :
    -- Both built lists have the same entries once the missing precompiles are included.
    ProofReadBound fork c.build c'.build := by
  rw [same] at right
  have paired := SameRecords.record b t t'.accountReads
  rw [left, right, ExceptRel.ok_ok] at paired
  apply (List.perm_ext_iff_of_nodup (nodup_with_pure fork c) (nodup_with_pure fork c')).mpr
  intro entry
  rw [mem_with_pure_iff, mem_with_pure_iff, paired.atAddr]
  refine and_congr ?_ Iff.rfl
  cases hp : pureCallee fork entry.address
  · rw [namesAccount_build_recordCall_iff left, namesAccount_build_recordCall_iff right,
      accessesAccount_iff (reads _ hp)]
  · simp

end AccessListBuilder

/-- At one body position, replacing accepted proofs can change only empty precompile entries. -/
theorem applyFrameTransaction_proofReadBound
    -- The same block, position and prefix, followed by the two results.
    {env : BlockEnvironment fork} {index : Nat} {before after other : BodyOutput fork}
    -- The original transaction and the replacement frames.
    {tx : FrameTransactions.FrameTransaction} {frames : List FrameTransactions.Frame}
    -- Each permitted precompile has available code without delegation in the starting state.
    (available : PrecompileCodeAvailable fork (.ofBlock before.block))
    -- The claim and proof length at each position stay fixed.
    (changes : List.Forall₂ ProofReplacement tx.frames frames)
    -- The original transaction passes inclusion, runs and joins the body.
    (left : applyFrameTransaction (N := Except BlockError) env index before tx = .ok after)
    -- The replacement does too, with the same standard precompiles.
    (right : applyFrameTransaction (N := Except BlockError) env index before { tx with frames } =
      .ok other) :
    -- Only previously absent permitted precompiles can add items to the built list.
    ProofReadBound fork after.body.accessListBuilder.build other.body.accessListBuilder.build := by
  obtain ⟨inc, out, checked, run, joined, -⟩ := applyFrameTransaction_eq_ok left
  obtain ⟨inc', out', checked', run', joined', -⟩ := applyFrameTransaction_eq_ok right
  -- Both checks give the same validation, fees and state, including the sender read.
  rw [checkFrameInclusion_of_proofReplacements _ _ _ _ changes, checked] at checked'
  cases checked'
  obtain ⟨storage, accounts⟩ :=
    processFrameTransaction_reads_of_proofReplacements checked available changes run run'
  have effects := processFrameTransaction_effects_of_proofReplacements
    (env := inc.env tx) (frames := frames) changes run run'
  have same : out'.state = { out.state with accountReads := out'.state.accountReads } := by
    have state := congrArg FrameTxOutput.state effects
    simpa only [TransactionState.withReadsOf, ← storage] using state
  -- Both calls record their settled state at the index immediately after the common prefix.
  obtain ⟨_, record, body⟩ := BodyState.joinCall_eq_ok joined
  obtain ⟨_, record', body'⟩ := BodyState.joinCall_eq_ok joined'
  rw [body, body']
  exact AccessListBuilder.proofReadBound_recordCall record record' same accounts

end EthLib.Execution.Blocks
