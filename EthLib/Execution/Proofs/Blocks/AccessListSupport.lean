module

public import EthLib.Execution.Proofs.Blocks.AccessListComplete
public import EthLib.Execution.Proofs.Transactions.NoninterferenceRun
import EthLib.Execution.Proofs.Blocks.SystemCall.Contract

/-!
# Exact account support and minimum length of block access lists

From Glamsterdam, the built block access list names exactly the accounts touched by the block.

Any list naming those accounts is at least as long, and empty blocks exclude untouched coinbases.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open Base State Transactions Evm BlockAccessList

/-- Whether a transaction state read or wrote the address or any of its storage slots. -/
def AccountTouched (a : Address) (t : TransactionState) : Prop :=
  ¬CoveredBy (· ≠ a) (fun x _ => x ≠ a) t

/-- Whether an address was touched outside the transaction list of a Glamsterdam block body. -/
def BlockNonTxTouched {fork : Fork} (env : BlockEnvironment fork)
    (block : Block fork Transaction) (s : .shapella ≤ fork)
    (first second : SystemCallOutput) (withdrawn : BodyState) (a : Address) : Prop :=
  AccountTouched a first.postState ∨
    AccountTouched a second.postState ∨
    a ∈ (block.withdrawals s).map (·.address) ∨
    ∃ (j : Nat) (hj : j < (requestContracts fork).length) (pre : RequestsOutput),
      ((requestContracts fork).take j).foldlM (readRequest env)
        { body := withdrawn, requestLists := [] } = .ok pre ∧
      ∃ o, checkedSystemCall env pre.body.blockState (requestContracts fork)[j].address
        .empty = .ok o ∧ AccountTouched a o.postState

/-- Whether an address was touched by one of the transactions in a block body. -/
def BlockTxTouched {fork : Fork} (env : BlockEnvironment fork) (started : BodyState)
    (transactions : List Transaction) (a : Address) : Prop :=
  ∃ (i : Nat) (hi : i < transactions.length) (pre : BodyOutput fork),
    applyTransactions env started (transactions.take i) = .ok pre ∧
    ∃ included out,
      checkInclusion env.chainId env pre.gas (.ofBlock pre.block) transactions[i] = .ok included ∧
      processTransaction env pre.block included transactions[i] = .ok out ∧
      AccountTouched a out.state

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

/-- Recording a call that never touches an address leaves that address unchanged in the builder. -/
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

/-- Recording a call adds an address to the builder map iff it was present or touched. -/
private theorem mem_accounts_recordCall_iff {b c : AccessListBuilder} {t : TransactionState}
    (h : b.recordCall t = .ok c) (a : Address) :
    a ∈ c.accounts ↔ a ∈ b.accounts ∨ AccountTouched a t := by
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

/-- Joining a call adds an address to the body builder iff it was present or touched. -/
private theorem mem_accounts_joinCall_iff {b c : BodyState} {t : TransactionState}
    (h : b.joinCall t = .ok c) (a : Address) :
    a ∈ c.accessListBuilder.accounts ↔ a ∈ b.accessListBuilder.accounts ∨ AccountTouched a t := by
  obtain ⟨_, hb, rfl⟩ := BodyState.joinCall_eq_ok h
  exact mem_accounts_recordCall_iff hb a

/-- Withdrawals touch an address iff it is a recipient in the withdrawal list. -/
private theorem accountTouched_withdrawalState_iff {s : BlockState} {ws : List Withdrawal}
    {t : TransactionState} (h : withdrawalState fork s ws = .ok t) (a : Address) :
    AccountTouched a t ↔ a ∈ ws.map (·.address) := by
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

/-- Lifting an exact per-step disjunction across a monadic left fold. -/
private theorem foldlM_adds_iff {α β ε : Type} {f : β → α → Except ε β}
    (P : β → Prop) (Q : β → α → Prop)
    (step : ∀ x y z, f x y = .ok z → (P z ↔ P x ∨ Q x y))
    {xs : List α} {x z : β} (h : xs.foldlM f x = .ok z) :
    P z ↔ P x ∨ ∃ (i : Nat) (hi : i < xs.length) (b : β),
      (xs.take i).foldlM f x = .ok b ∧ Q b xs[i] := by
  induction xs generalizing x with
  | nil => cases h; simp
  | cons y ys ih =>
    obtain ⟨u, hu, hz⟩ := bind_ok_iff.mp h
    rw [ih hz, step x y u hu]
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

/-- Applying one transaction adds an address iff it was present or touched by that transaction. -/
private theorem mem_accounts_applyTransaction_iff
    -- The environment, body outputs, index and transaction.
    {env : BlockEnvironment fork} {x z : BodyOutput fork} {i : Nat} {tx : Transaction}
    -- Applying the transaction succeeds with `z`.
    (h : applyTransaction env i x tx = .ok z)
    -- The queried address.
    (a : Address) :
    -- The address lies in the post-transaction builder iff it was present or touched.
    a ∈ z.body.accessListBuilder.accounts ↔
      a ∈ x.body.accessListBuilder.accounts ∨
        ∃ included out,
          checkInclusion env.chainId env x.gas (.ofBlock x.block) tx = .ok included ∧
          processTransaction env x.block included tx = .ok out ∧
          AccountTouched a out.state := by
  obtain ⟨run, rfl⟩ := applyTransaction_steps h
  refine (mem_accounts_joinCall_iff run.bodyOk a).trans (or_congr Iff.rfl ⟨?_, ?_⟩)
  · intro ha
    exact ⟨run.included, run.out, run.includedOk, run.outOk, ha⟩
  · rintro ⟨inc, out, hInc, hOut, ha⟩
    cases Except.ok.inj (hInc.symm.trans run.includedOk)
    cases Except.ok.inj (hOut.symm.trans run.outOk)
    exact ha

/-- Applying a transaction list adds an address iff it was present or touched by some entry. -/
private theorem mem_accounts_applyTransactions_iff {env : BlockEnvironment fork} {b : BodyState}
    {z : BodyOutput fork} {xs : List Transaction} (h : applyTransactions env b xs = .ok z)
    (a : Address) :
    a ∈ z.body.accessListBuilder.accounts ↔
      a ∈ b.accessListBuilder.accounts ∨ BlockTxTouched env b xs a := by
  rw [applyTransactions_unfold] at h
  have iff := foldlM_adds_iff
    (fun o : BodyOutput fork => a ∈ o.body.accessListBuilder.accounts)
    (fun o (p : Transaction × Nat) =>
      ∃ included out,
        checkInclusion env.chainId env o.gas (.ofBlock o.block) p.1 = .ok included ∧
        processTransaction env o.block included p.1 = .ok out ∧
        AccountTouched a out.state)
    (fun _ _ _ hs => mem_accounts_applyTransaction_iff hs a) h
  simpa only [applyTransactions_unfold, zipIdx_take, List.getElem_zipIdx, List.length_zipIdx,
    BlockTxTouched] using iff

/-- Post-transaction system requests add an address iff it was present or touched by a request. -/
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
    -- The address lies in the post-requests builder iff it was present or touched by a request.
    a ∈ c.accessListBuilder.accounts ↔ a ∈ b.accessListBuilder.accounts ∨
      ∃ (j : Nat) (hj : j < (requestContracts fork).length) (pre : RequestsOutput),
        ((requestContracts fork).take j).foldlM (readRequest env)
          { body := b, requestLists := [] } = .ok pre ∧
        ∃ out, checkedSystemCall env pre.body.blockState
          (requestContracts fork)[j].address .empty = .ok out ∧ AccountTouched a out.postState := by
  obtain ⟨_, ⟨b', rs'⟩, -, hr, eq⟩ := (blockRequests_eq_ok h).2 p
  obtain ⟨rfl, -⟩ := RequestsOutput.mk.inj eq
  refine foldlM_adds_iff (fun o : RequestsOutput => a ∈ o.body.accessListBuilder.accounts)
    (fun o r => ∃ out, checkedSystemCall env o.body.blockState r.address .empty = .ok out ∧
      AccountTouched a out.postState) ?_ hr
  intro x y z hs
  obtain ⟨out, hc, hj, -⟩ := readRequest_eq_ok hs
  refine (mem_accounts_joinCall_iff hj a).trans (or_congr Iff.rfl ⟨fun ha => ⟨out, hc, ha⟩, ?_⟩)
  rintro ⟨other, he, ha⟩
  cases Except.ok.inj (he.symm.trans hc)
  exact ha

end Helpers

/-- The built block access list names an address exactly when it lies in the builder map. -/
theorem AccessListBuilder.namesAccount_build_iff
    -- The access list builder.
    (b : AccessListBuilder)
    -- The address queried in the built list.
    (a : Address) :
    -- The built list names the address iff the builder map holds an entry for it.
    b.build.NamesAccount a ↔ a ∈ b.accounts := by
  refine ⟨?_, AccessListBuilder.namesAccount_build⟩
  rintro ⟨row, mem, rfl⟩
  obtain ⟨⟨x, r⟩, h, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp mem)
  exact mem_of_mem_toList h

/-- Any block access list naming every account of a builder has at least as many rows. -/
theorem AccessListBuilder.length_build_le
    -- The access list builder.
    (b : AccessListBuilder)
    -- Any competing block access list.
    (alt : BlockAccessList)
    -- The competing list names every address named by the builder.
    (h : ∀ a, b.build.NamesAccount a → alt.NamesAccount a) :
    -- The built list is no longer than the competing list.
    b.build.length ≤ alt.length := by
  have hc := (checkAddresses_eq_ok_iff _).mp (checkAddresses_build b)
  have hp : ∀ l : List Nat,
      isChain (fun x y => decide (x < y)) l = true → l.Pairwise (· < ·) := by
    intro l
    induction l with
    | nil => intro _; exact .nil
    | cons x xs ih =>
      cases xs with
      | nil => intro _; exact List.pairwise_singleton _ _
      | cons y ys =>
        intro hchain
        simp only [isChain, isChain.go, Bool.and_eq_true, decide_eq_true_eq] at hchain
        have htail := ih hchain.2
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_, htail⟩
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact hchain.1
        · exact Nat.lt_trans hchain.1 ((List.pairwise_cons.mp htail).1 z hmem)
  have nd : (b.build.map (·.address.toNat)).Nodup := (hp _ hc).imp Nat.ne_of_lt
  have sub : b.build.map (·.address.toNat) ⊆ alt.map (·.address.toNat) := by
    intro k hk
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hk
    obtain ⟨entry, he, eq⟩ := h row.address ⟨row, hr, rfl⟩
    exact List.mem_map.mpr ⟨entry, he, congrArg Address.toNat eq⟩
  simpa only [List.length_map] using nd.length_le_of_subset sub

/-- Recording a call adds an address to the built list exactly when the call touched it. -/
theorem AccessListBuilder.namesAccount_build_recordCall_iff
    -- The builder before and after recording a call.
    {b c : AccessListBuilder}
    -- The transaction state of the recorded call.
    {t : TransactionState}
    -- Recording the call succeeds with `c`.
    (h : b.recordCall t = .ok c)
    -- The address queried in the built list.
    (a : Address) :
    -- The updated list names the address iff the prior list named it or the call touched it.
    c.build.NamesAccount a ↔ b.build.NamesAccount a ∨ AccountTouched a t := by
  rw [AccessListBuilder.namesAccount_build_iff, AccessListBuilder.namesAccount_build_iff]
  exact mem_accounts_recordCall_iff h a

/-- From Glamsterdam, a block body's built access list names exactly the touched accounts. -/
theorem applyBody_namesAccount_iff
    -- The chain configuration, block environment, block, starting state and output.
    {fork : Fork} {cfg : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {out : BlockOutput fork}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- Applying the block body succeeds with `out`.
    (h : applyBody cfg env block start = .ok out) :
    -- There exist the body run and start system call outputs witnessing exact support.
    ∃ (run : ApplyBodyRun cfg env block start {}) (d : .dencun ≤ fork) (s : .shapella ≤ fork)
        (first second : SystemCallOutput),
      -- The output is the result of that body run.
      out = run.result ∧
      -- The first start system call is the EIP-4788 beacon-roots call.
      systemCall env start BEACON_ROOTS_ADDRESS
        ⟨(env.parentBeaconBlockRoot d).toArray⟩ = .ok first ∧
      -- The second start system call is the EIP-2935 history-storage call.
      systemCall env first.block HISTORY_STORAGE_ADDRESS
        ⟨block.header.parentHash.toArray⟩ = .ok second ∧
      -- The built list names an address iff a non-transaction phase or a transaction touched it.
      ∀ a, out.body.accessListBuilder.build.NamesAccount a ↔
        BlockNonTxTouched env block s first second run.withdrawn a ∨
          BlockTxTouched env run.started block.transactions a := by
  have d : Fork.dencun ≤ fork := Nat.le_trans (by decide) hFork
  have s : Fork.shapella ≤ fork := Nat.le_trans (by decide) hFork
  have p : Fork.pectra ≤ fork := Nat.le_trans (by decide) hFork
  have paris : Fork.paris ≤ fork := Nat.le_trans (by decide) hFork
  obtain ⟨run, rfl⟩ := applyBody_steps h
  have same := run.transferredOk
  rw [daoTransfer_of_paris_le paris] at same
  have eq := (Except.ok.inj same).symm
  have started := run.startedOk
  rw [eq] at started
  obtain ⟨mid, one, -, two, -⟩ := startSystemCalls_eq_ok started
  obtain ⟨first, hc, hj⟩ := one d
  obtain ⟨second, hc', hj'⟩ := two p
  obtain ⟨w, hw, jw⟩ := run.withdrawnOk s
  obtain ⟨_, -, rfl⟩ := BodyState.joinCall_eq_ok hj
  refine ⟨run, d, s, first, second, rfl, hc, hc', fun a => ?_⟩
  change run.requested.accessListBuilder.build.NamesAccount a ↔ _
  rw [AccessListBuilder.namesAccount_build_iff, mem_accounts_blockRequests_iff p run.requestedOk,
    mem_accounts_joinCall_iff jw, accountTouched_withdrawalState_iff hw]
  have batch := mem_accounts_applyTransactions_iff run.txsOk a
  rw [mem_accounts_joinCall_iff hj', mem_accounts_joinCall_iff hj] at batch
  have empty : a ∉ (BodyState.init start).accessListBuilder.accounts := by
    simp [BodyState.init, AccessListBuilder.init]
  rw [or_iff_right empty] at batch
  have base : a ∈ (run.txs.body.beginBlockAccessIndex
      (UInt32.ofNat (block.transactions.length + 1))).accessListBuilder.accounts ↔
      (AccountTouched a first.postState ∨ AccountTouched a second.postState) ∨
        BlockTxTouched env run.started block.transactions a := batch
  rw [base]
  have shuffle (u v w x : Prop) : ((u ∨ v) ∨ w) ∨ x ↔ (u ∨ w ∨ x) ∨ v := by
    rw [or_assoc, or_assoc, or_assoc]
    exact or_congr Iff.rfl or_comm
  exact (shuffle _ _ _ _).trans (or_congr or_assoc Iff.rfl)

/-- From Glamsterdam, an empty block excludes its beneficiary unless another phase touches it. -/
theorem applyBody_not_namesAccount_coinbase_of_empty
    -- The chain configuration, block environment, block, starting state and output.
    {fork : Fork} {cfg : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {out : BlockOutput fork}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- The block has no transactions.
    (hEmpty : block.transactions = [])
    -- Applying the block body succeeds with `out`.
    (h : applyBody cfg env block start = .ok out) :
    -- There exist the body run and start system call outputs witnessing beneficiary exclusion.
    ∃ (run : ApplyBodyRun cfg env block start {}) (d : .dencun ≤ fork) (s : .shapella ≤ fork)
        (first second : SystemCallOutput),
      -- The output is the result of that body run.
      out = run.result ∧
      -- The first start system call is the EIP-4788 beacon-roots call.
      systemCall env start BEACON_ROOTS_ADDRESS
        ⟨(env.parentBeaconBlockRoot d).toArray⟩ = .ok first ∧
      -- The second start system call is the EIP-2935 history-storage call.
      systemCall env first.block HISTORY_STORAGE_ADDRESS
        ⟨block.header.parentHash.toArray⟩ = .ok second ∧
      -- The beneficiary is absent iff no non-transaction phase touched it.
      (¬out.body.accessListBuilder.build.NamesAccount block.header.coinbase ↔
        ¬BlockNonTxTouched env block s first second run.withdrawn block.header.coinbase) := by
  obtain ⟨run, d, s, first, second, rfl, hc, hc', hIff⟩ := applyBody_namesAccount_iff hFork h
  refine ⟨run, d, s, first, second, rfl, hc, hc', ?_⟩
  have noTx : ¬BlockTxTouched env run.started block.transactions block.header.coinbase := by
    rintro ⟨i, hi, -⟩
    simp [hEmpty] at hi
  rw [hIff, or_iff_left noTx]

end EthLib.Execution.Blocks
