module

public import EthLib.Execution.Proofs.Blocks.AccessListComplete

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

/-! ## Counting the items of one call

[EIP-7928][size] counts each address and each storage key at that address once.

[size]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7928.md#block-access-list-size-constraint
-/

/-- Pair the address with no key for the account itself and with each key for its storage. -/
private def accountItems (a : Address) (keys : List Bytes32) : List (Address × Option Bytes32) :=
  (a, none) :: keys.map fun k => (a, some k)

/-- Count each key under its address, whether it appears among changes or reads. -/
private def items (bal : BlockAccessList) : List (Address × Option Bytes32) :=
  bal.flatMap fun row => accountItems row.address
    ((row.storageChanges.map (·.slot) ++ row.storageReads).map U256.toBeBytes)

private theorem length_items (bal : BlockAccessList) : (items bal).length = itemCount bal := by
  simp [items, accountItems, List.length_flatMap, itemCount, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm]

private theorem address_of_mem_accountItems {keys : List Bytes32} {i : Address × Option Bytes32}
    (h : i ∈ accountItems a keys) : i.1 = a := by
  rcases List.mem_cons.mp h with rfl | h
  · rfl
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  rfl

private theorem nodup_accountItems (a : Address) {keys : List Bytes32} (h : keys.Nodup) :
    (accountItems a keys).Nodup := by
  refine List.nodup_cons.mpr ⟨by simp, ?_⟩
  exact nodup_map_of_injective (fun _ _ eq => Option.some.inj (congrArg Prod.snd eq)) h

/-- Different accounts have disjoint items, and each account has distinct keys. -/
private theorem nodup_items (b : AccessListBuilder) : (items b.build).Nodup := by
  -- Use the order and uniqueness checks that hold for every builder, at its own list size.
  have ok := check_build_itemCount .glamsterdam b
  refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
  · intro row mem
    apply nodup_accountItems
    apply nodup_map_of_injective (fun _ _ => U256.toBeBytes_inj)
    refine List.Pairwise.of_map (S := (· ≠ ·)) BitVec.toNat
      (fun _ _ ne eq => ne (congrArg _ eq)) ?_
    simpa only [List.Nodup, List.map_append, List.map_map, Function.comp_def] using
      nodup_keys_of_checkAccount (((check_eq_ok_iff _ _ _).mp ok).1 row mem)
  · refine List.Pairwise.of_map (·.address) ?_ (nodup_addresses_of_check ok)
    rintro x y ne i hi j hj rfl
    exact ne ((address_of_mem_accountItems hi).symm.trans (address_of_mem_accountItems hj))

private theorem mem_items_none (bal : BlockAccessList) (a : Address) :
    (a, none) ∈ items bal ↔ bal.NamesAccount a := by
  simp [items, accountItems, BlockAccessList.NamesAccount, eq_comm]

private theorem mem_items_some (bal : BlockAccessList) (a : Address) (k : Bytes32) :
    (a, some k) ∈ items bal ↔ bal.NamesKey a k := by
  have row (x : Address) (slots : List U256) :
      (a, some k) ∈ accountItems x (slots.map U256.toBeBytes) ↔
        x = a ∧ U256.fromBeBytes k ∈ slots := by
    have convert (w : U256) : U256.toBeBytes w = k ↔ w = U256.fromBeBytes k :=
      ⟨fun h => U256.toBeBytes_inj (h.trans (U256.toBeBytes_fromBeBytes k).symm),
        fun h => h ▸ U256.toBeBytes_fromBeBytes k⟩
    simp [accountItems, convert, and_comm]
  simp only [items, List.mem_flatMap, row, List.mem_append, BlockAccessList.NamesKey]

/-- A call that accesses only one account adds at most its address and its listed keys. -/
theorem itemCount_recordCall
    -- Recording the call succeeds.
    {t : TransactionState} {keys : List Bytes32} (h : b.recordCall t = .ok c)
    -- The call accesses just one account.
    (ha : ∀ x, AccessesAccount x t ↔ x = a)
    -- Its storage accesses are exactly the listed keys of that account.
    (hk : ∀ x k, AccessesKey x k t ↔ x = a ∧ k ∈ keys) :
    -- The call keeps all earlier items.
    itemCount b.build ≤ itemCount c.build ∧
    -- The address and each listed key add at most one item each.
    itemCount c.build ≤ itemCount b.build + 1 + keys.length ∧
    -- With no earlier access and no repeated key, they all add one item.
    (¬ b.build.NamesAccount a → keys.Nodup →
      itemCount c.build = itemCount b.build + 1 + keys.length) := by
  -- An earlier write and a later read of the same key still give one item.
  have union (i : Address × Option Bytes32) :
      i ∈ items c.build ↔ i ∈ items b.build ++ accountItems a keys := by
    rcases i with ⟨x, _ | k⟩
    · simp [mem_items_none, namesAccount_build_recordCall_iff h, ha, accountItems]
    · simp [mem_items_some, namesKey_build_recordCall_iff h, hk, accountItems, eq_comm]
      rw [and_comm]
  rw [← length_items, ← length_items]
  -- Counting the concatenation includes each listed key even if it repeats.
  have len : (items b.build ++ accountItems a keys).length =
      (items b.build).length + 1 + keys.length := by
    simp only [List.length_append, accountItems, List.length_cons, List.length_map]
    omega
  rw [← len]
  have upper := (nodup_items c).length_le_of_subset (fun i hi => (union i).mp hi)
  refine ⟨(nodup_items b).length_le_of_subset
    (fun i hi => (union i).mpr (List.mem_append_left _ hi)), upper, ?_⟩
  intro fresh distinct
  -- No old item can have the address of this call.
  have disjoint : (items b.build ++ accountItems a keys).Nodup := by
    refine List.nodup_append.mpr ⟨nodup_items b, nodup_accountItems a distinct, ?_⟩
    rintro i hi j hj rfl
    obtain ⟨row, mem, old⟩ := List.mem_flatMap.mp hi
    exact fresh ⟨row, mem, (address_of_mem_accountItems old).symm.trans
      (address_of_mem_accountItems hj)⟩
  exact Nat.le_antisymm upper (disjoint.length_le_of_subset (fun i hi => (union i).mpr hi))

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

end EthLib.Execution.Blocks
