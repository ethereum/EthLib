module

public import EthLib.Execution.Proofs.Blocks.AccessListComplete

/-!
# Proofs: the block access list names only the accounts that the block accessed

From Glamsterdam, the list built after a body names an account exactly when a call accessed it.

So a block without transactions names its fee recipient only when another call accesses it.

Source: [EIP-7928, Scope and Inclusion][scope]; for the fee recipient, [EIP-7928, Balance][balance].

[scope]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#scope-and-inclusion
[balance]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#balance-balance_changes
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

/-- A transaction of the body accesses the account. -/
def AccessedByTransactions (env : BlockEnvironment fork) (started : BodyState)
    (transactions : List Transaction) (a : Address) : Prop :=
  ∃ (i : Nat) (hi : i < transactions.length) (pre : BodyOutput fork),
    applyTransactions env started (transactions.take i) = .ok pre ∧
    ∃ included out,
      checkInclusion env.chainId env pre.gas (.ofBlock pre.block) transactions[i] = .ok included ∧
      processTransaction env pre.block included transactions[i] = .ok out ∧
      AccessesAccount a out.state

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

/-- A transaction adds to the builder exactly the accounts that its run accessed. -/
private theorem mem_accounts_applyTransaction_iff
    -- The environment, body outputs, index and transaction.
    {env : BlockEnvironment fork} {x z : BodyOutput fork} {i : Nat} {tx : Transaction}
    -- Applying the transaction succeeds with `z`.
    (h : applyTransaction env i x tx = .ok z)
    -- The queried address.
    (a : Address) :
    -- The builder after holds the account exactly when the one before did or the run accessed it.
    a ∈ z.body.accessListBuilder.accounts ↔
      a ∈ x.body.accessListBuilder.accounts ∨
        ∃ included out,
          checkInclusion env.chainId env x.gas (.ofBlock x.block) tx = .ok included ∧
          processTransaction env x.block included tx = .ok out ∧
          AccessesAccount a out.state := by
  obtain ⟨run, rfl⟩ := applyTransaction_steps h
  refine (mem_accounts_joinCall_iff run.bodyOk a).trans (or_congr Iff.rfl ⟨?_, ?_⟩)
  · intro ha
    exact ⟨run.included, run.out, run.includedOk, run.outOk, ha⟩
  · rintro ⟨inc, out, hInc, hOut, ha⟩
    cases Except.ok.inj (hInc.symm.trans run.includedOk)
    cases Except.ok.inj (hOut.symm.trans run.outOk)
    exact ha

/-- A list of transactions adds to the builder exactly the accounts that their runs accessed.

From Hegotá, the list must hold no frame transaction. -/
private theorem mem_accounts_applyTransactions_iff {env : BlockEnvironment fork} {b : BodyState}
    {z : BodyOutput fork} {xs : List Transaction} (h : applyTransactions env b xs = .ok z)
    (regular : fork < .hegota ∨ ∀ tx ∈ xs, tx.isFrame = false) (a : Address) :
    a ∈ z.body.accessListBuilder.accounts ↔
      a ∈ b.accessListBuilder.accounts ∨ AccessedByTransactions env b xs a := by
  rw [applyTransactions_unfold] at h
  have iff := foldlM_adds_iff
    (fun o : BodyOutput fork => a ∈ o.body.accessListBuilder.accounts)
    (fun o (p : Transaction × Nat) =>
      ∃ included out,
        checkInclusion env.chainId env o.gas (.ofBlock o.block) p.1 = .ok included ∧
        processTransaction env o.block included p.1 = .ok out ∧
        AccessesAccount a out.state)
    (fun _ ⟨tx, _⟩ _ mem hs => mem_accounts_applyTransaction_iff (applyBodyTransaction_regular hs
      (regular.imp_right fun plain => plain tx (List.fst_mem_of_mem_zipIdx mem))).2 a) h
  simpa only [applyTransactions_unfold, zipIdx_take, List.getElem_zipIdx, List.length_zipIdx,
    AccessedByTransactions] using iff

/-- The calls to the request contracts add to the builder exactly the accounts they accessed. -/
private theorem mem_accounts_blockRequests_iff
    -- The environment, body states, deposit contract address, logs and encoded requests.
    {env : BlockEnvironment fork} {b c : BodyState}
    {addr : Address} {logs : List Log} {rs : List ByteArray}
    -- The fork is Pectra or later.
    (p : .pectra ≤ fork)
    -- Reading block requests succeeds with body state `c`.
    (h : blockRequests addr env b logs = .ok { body := c, requestLists := rs })
    -- The queried address.
    (a : Address) :
    -- The builder after holds the account exactly when the one before did or a call accessed it.
    a ∈ c.accessListBuilder.accounts ↔ a ∈ b.accessListBuilder.accounts ∨
      ∃ (j : Nat) (hj : j < (requestContracts fork).length) (pre : RequestsOutput),
        ((requestContracts fork).take j).foldlM (readRequest env)
          { body := b, requestLists := [] } = .ok pre ∧
        ∃ out, checkedSystemCall env pre.body.blockState
          (requestContracts fork)[j].address .empty = .ok out ∧
        AccessesAccount a out.postState := by
  obtain ⟨_, ⟨b', rs'⟩, -, hr, eq⟩ := (blockRequests_eq_ok h).2 p
  obtain ⟨rfl, -⟩ := RequestsOutput.mk.inj eq
  refine foldlM_adds_iff (fun o : RequestsOutput => a ∈ o.body.accessListBuilder.accounts)
    (fun o r => ∃ out, checkedSystemCall env o.body.blockState r.address .empty = .ok out ∧
      AccessesAccount a out.postState) ?_ hr
  intro x y z _ hs
  obtain ⟨out, hc, hj, -⟩ := readRequest_eq_ok hs
  refine (mem_accounts_joinCall_iff hj a).trans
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

/-- From Glamsterdam, the list built after a body names exactly the accounts its calls accessed.

From Hegotá, the block must hold no frame transaction. -/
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
    -- The block comes before Hegotá, or holds no frame transaction.
    (regular : fork < .hegota ∨ ∀ tx ∈ block.transactions, tx.isFrame = false)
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
  rw [AccessListBuilder.namesAccount_build_iff, mem_accounts_blockRequests_iff p run.requestedOk,
    mem_accounts_joinCall_iff jw, accessesAccount_withdrawalState_iff hw]
  have batch := mem_accounts_applyTransactions_iff run.txsOk regular a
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

end EthLib.Execution.Blocks
