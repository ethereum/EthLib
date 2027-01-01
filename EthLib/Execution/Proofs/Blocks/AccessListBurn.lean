module

public import EthLib.Execution.Proofs.Blocks.Supply
import EthLib.Execution.Proofs.Blocks.AccessListFollow
import EthLib.Execution.Proofs.Blocks.CallsAgree
import Batteries.Data.List.Lemmas
import EthLib.Execution.Proofs.Blocks.CodeRules

/-!
# Proofs: recovering burned fees from EIP-7928 balance changes

From Glamsterdam, the balance changes in the built block access list recover exact burned fees.

Tracking only balance changes drops wipe, delegation, and code-hash side conditions.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Transactions
open EthLib.Execution.Blocks
open EthLib.Execution.State (State EMPTY_ACCOUNT BlockState TransactionState)
open AccessListBuilder

variable {fork : Fork} {env : BlockEnvironment fork} {base : BlockState}

private theorem recorded {b c : AccessListBuilder} {tx : TransactionState}
    -- The builder records this call.
    (h : b.recordCall tx = .ok c) (a : Address) (j : BlockAccessIndex) :
    -- Only an account write can change the entry at the current position.
    (c.balances a)[j]? = match tx.accountWrites[a]? with
      | some w => if j = b.blockAccessIndex then
          let v := (w.getD EMPTY_ACCOUNT).balance
          if (b.positionStartAccount a).balance ≠ v then some v else none
        else (b.balances a)[j]?
      | none => (b.balances a)[j]? := by
  let get := fun d : AccessListBuilder => d.accounts[a]?.bind fun r => r.balanceChanges[j]?
  have lookup (d : AccessListBuilder) : (d.balances a)[j]? = get d := by
    unfold balances get
    cases d.accounts[a]? <;> simp
  rw [lookup, lookup]
  obtain ⟨d, hd, h⟩ := bind_ok_iff.mp h
  cases h
  simp only [Std.ExtTreeMap.foldl_eq_foldl_toList]
  refine Eq.trans (b := get d) ?_ ?_
  · refine List.foldlRecOn _ _ (motive := fun e => get e = get d) rfl fun e he x _ => ?_
    exact List.foldlRecOn _ _ (motive := fun f => get f = get d) he fun f hf y _ =>
      (recordStorageWrite_keep f x.1 a y.1 y.2 AccountRecord.balanceChanges
        (fun _ _ _ => rfl) rfl j).trans hf
  rw [Std.ExtTreeMap.foldlM_eq_foldlM_toList, Std.ExtTreeMap.foldl_eq_foldl_toList,
    Std.ExtTreeSet.foldl_eq_foldl_toList] at hd
  generalize hs : List.foldl _ _ tx.storageReads.toList = s at hd
  let P := fun e : AccessListBuilder => e.blockAccessIndex = b.blockAccessIndex ∧
    e.positionStartState = b.positionStartState
  have reads : P s ∧ get s = get b := by
    subst s
    refine List.foldlRecOn _ _ (motive := fun e => P e ∧ get e = get b) ?_ fun e he x _ =>
      ⟨he.1, (modifyRecord_at_of_get e x.1 a
        (fun r => { r with storageReads := r.storageReads.insertMany x.2.toList })
        AccountRecord.balanceChanges (fun _ => rfl) rfl j).trans he.2⟩
    exact List.foldlRecOn _ _ (motive := fun e => P e ∧ get e = get b) ⟨⟨rfl, rfl⟩, rfl⟩
      fun e he x _ =>
        ⟨he.1, (modifyRecord_id_at e x a AccountRecord.balanceChanges rfl j).trans he.2⟩
  have point := foldlM_ok_pointwise P get Prod.fst a
    (fun x old => if j = b.blockAccessIndex then
      let v := (x.2.getD EMPTY_ACCOUNT).balance
      if (b.positionStartAccount a).balance ≠ v then some v else none
    else old)
    (Std.ExtTreeMap.map_fst_toList_eq_keys (t := tx.accountWrites) ▸ tx.accountWrites.nodup_keys)
    (fun _ _ _ _ he hw => ⟨(recordAccountWrite_position hw).1.trans he.1,
      (recordAccountWrite_position hw).2.trans he.2⟩)
    (fun _ _ _ _ _ hw ne => by simp only [get, recordAccountWrite_ne hw ne])
    (fun ⟨x, w⟩ _ _ _ he hw eq => by
      cases eq
      simp only [get, recordAccountWrite_balance_at hw, positionStartAccount, he.1, he.2]
      rfl)
    reads.1 hd
  rw [← reads.2]
  cases hw : tx.accountWrites[a]? with
  | some w => exact point.2.2 (a, w) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hw) rfl
  | none =>
    refine point.2.1 fun x hx eq => ?_
    rw [← eq, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hx] at hw
    cases hw

private theorem write {m m' : Std.ExtTreeMap BlockAccessIndex U256} {i : BlockAccessIndex}
    {initial start old v : U256} (h : FieldTracks id m i initial start old)
    (step : ∀ j, m'[j]? = if j = i then (if start ≠ v then some v else none) else m[j]?) :
    FieldTracks id m' i initial start v := by
  refine ⟨fun j hj => ?_, ?_, fun eq => by simp [step, eq], fun ne => by simp [step, Ne.symm ne]⟩
  · by_cases eq : j = i
    · exact eq ▸ UInt32.le_refl _
    apply h.le
    simpa only [Std.ExtTreeMap.mem_iff_isSome_getElem?, step, ite_eq_right eq] using hj
  · have past : m'.erase i = m.erase i := Std.ExtTreeMap.ext_getElem? fun j => by
      simp only [Std.ExtTreeMap.getElem?_erase, Std.compare_eq_iff_eq, step, eq_comm (a := i)]
      split <;> rfl
    rw [past, h.before]

private def Follows (base : BlockState) (s : BodyState) (n : Nat) : Prop :=
  s.accessListBuilder.blockAccessIndex.toNat = n ∧ ∀ a,
    FieldTracks id (s.accessListBuilder.balances a) s.accessListBuilder.blockAccessIndex
      ((TransactionState.ofBlock base).getAccount a).balance
      (s.accessListBuilder.positionStartAccount a).balance
      ((TransactionState.ofBlock s.blockState).getAccount a).balance

variable {s t : BodyState} {n : Nat}

private theorem Follows.join {tx : TransactionState} (inv : Follows base s n)
    (parent : tx.blockState = s.blockState) (h : s.joinCall tx = .ok t) : Follows base t n := by
  have acc := BodyState.getAccount_joinCall h
  obtain ⟨b, hb, rfl⟩ := BodyState.joinCall_eq_ok h
  obtain ⟨hi, hs⟩ := recordCall_position hb
  refine ⟨(congrArg UInt32.toNat hi).trans inv.1, fun a => ?_⟩
  simp only [acc, hi, positionStartAccount, hs]
  cases hw : tx.accountWrites[a]? with
  | none =>
    have same : b.balances a = s.accessListBuilder.balances a :=
      Std.ExtTreeMap.ext_getElem? fun j => by rw [recorded hb, hw]
    simpa [same, positionStartAccount, TransactionState.getAccount,
      TransactionState.getAccountOptional, TransactionState.ofBlock, hw, parent] using inv.2 a
  | some w =>
    rw [show tx.getAccount a = w.getD EMPTY_ACCOUNT by
      simp [TransactionState.getAccount, TransactionState.getAccountOptional, hw]]
    apply write (inv.2 a)
    intro j
    rw [recorded hb, hw]

private theorem Follows.advance (inv : Follows base s n) (bound : n + 1 < 2 ^ 32) :
    Follows base (s.beginBlockAccessIndex (UInt32.ofNat (n + 1))) (n + 1) := by
  let i := UInt32.ofNat (n + 1)
  have hi : i.toNat = n + 1 := UInt32.toNat_ofNat_of_lt' bound
  have lt : s.accessListBuilder.blockAccessIndex < i := by
    simp [UInt32.lt_iff_toNat_lt, inv.1, hi]
  refine ⟨hi, fun a => ?_⟩
  let m := s.accessListBuilder.balances a
  have h := inv.2 a
  have empty : m[i]? = none := Std.ExtTreeMap.getElem?_eq_none fun mem =>
    UInt32.not_le.mpr lt (h.le _ mem)
  have erased : m.erase i = m := Std.ExtTreeMap.ext_getElem? fun j => by
    simp only [Std.ExtTreeMap.getElem?_erase, Std.compare_eq_iff_eq, ite_eq_right_iff]
    rintro rfl
    exact empty.symm
  refine ⟨fun j hj => UInt32.le_of_lt (UInt32.lt_of_le_of_lt (h.le j hj) lt), ?_,
    fun _ => empty, fun ne => absurd rfl ne⟩
  exact (congrArg (fun x => lastOr id x _) erased).trans h.lastOr_eq

private theorem transactions (xs : List Transaction)
    {before after : BodyOutput fork} (inv : Follows base before.body n)
    (bound : xs.length + n < 2 ^ 32)
    (h : (xs.zipIdx n).foldlM (fun b (tx, i) => applyTransaction env i b tx) before =
      .ok after) : Follows base after.body (xs.length + n) := by
  induction xs generalizing n before with
  | nil =>
    cases h
    simpa using inv
  | cons tx xs ih =>
    rw [List.length_cons, Nat.succ_add] at bound ⊢
    rw [List.zipIdx_cons, List.foldlM_cons, bind_ok_iff] at h
    obtain ⟨next, step, rest⟩ := h
    refine ih ?_ bound rest
    have start := inv.advance (by omega)
    obtain ⟨r, rfl⟩ := applyTransaction_steps step
    exact start.join (keepsCodeOrigin_processTransaction r.outOk).1 r.bodyOk

private theorem bodyFollows {config : ChainConfig} {block : Block fork Transaction}
    {out : BlockOutput fork} (hf : .glamsterdam ≤ fork)
    (bound : block.transactions.length < 2 ^ 32 - 1)
    (h : applyBody config env block base = .ok out) :
    Follows base out.body (block.transactions.length + 1) := by
  obtain ⟨r, rfl⟩ := applyBody_steps h
  have paris : .paris ≤ fork := Nat.le_trans (by decide) hf
  have started := r.startedOk
  rw [Except.ok.inj (r.transferredOk.symm.trans (daoTransfer_of_paris_le paris))] at started
  -- The two opening calls share position zero.
  obtain ⟨_, first, -, second, -⟩ := startSystemCalls_eq_ok started
  obtain ⟨_, call, join⟩ := first (Nat.le_trans (by decide) hf)
  have init : Follows base (.init base) 0 := ⟨rfl, (Tracks.init base).balance⟩
  have mid := init.join (blockState_systemCall call) join
  obtain ⟨_, call, join⟩ := second (Nat.le_trans (by decide) hf)
  have start := mid.join (blockState_systemCall call) join
  have txs := transactions block.transactions (before := ⟨r.started, .zero, 0, [], [], []⟩)
    start (by omega) r.txsOk
  -- Withdrawals and request calls all compare with the same snapshot after the transactions.
  obtain ⟨tx, hw, join⟩ := r.withdrawnOk (Nat.le_trans (by decide) hf)
  have parent : tx.blockState = r.txs.body.blockState :=
    foldlM_ok_invariant (fun s : TransactionState => s.blockState = r.txs.body.blockState)
      (fun _ _ _ hp hc => (TransactionState.blockState_createEther hc).trans hp) rfl hw
  have withdrawn := (txs.advance (by omega)).join parent join
  obtain ⟨_, read, -, hr, eq⟩ := (blockRequests_eq_ok r.requestedOk).2 (Nat.le_trans (by decide) hf)
  have requests : Follows base r.requested (block.transactions.length + 1) := by
    rw [(RequestsOutput.mk.inj eq).1]
    refine foldlM_ok_invariant (fun x : RequestsOutput => Follows base x.body
      (block.transactions.length + 1)) (fun _ _ _ prev step => ?_) withdrawn hr
    obtain ⟨_, checked, joined, -⟩ := readRequest_eq_ok step
    exact prev.join (blockState_systemCall (checkedSystemCall_ok checked).2.1) joined
  have rewards := r.rewardedOk
  simp only [payRewards_of_paris_le paris] at rewards
  obtain ⟨_, unchanged, eq⟩ := runAsTransaction_eq_ok rewards
  cases unchanged
  refine ⟨requests.1, fun a => ?_⟩
  dsimp only [ApplyBodyRun.result]
  rw [eq, TransactionState.getAccount_ofBlock_incorporateTxIntoBlock]
  exact requests.2 a

private def row (entry : AccountChanges) : Option (Address × Nat) :=
  entry.balanceChanges.getLast?.map fun c => (entry.address, c.balance.toNat)

private theorem distinct (b : AccessListBuilder) :
    ((b.build.filterMap row).map Prod.fst).Nodup := by
  have d : (b.build.map AccountChanges.address).Nodup := by
    unfold build
    apply ((List.mergeSort_perm _ _).map _).nodup_iff.mpr
    rw [List.map_map]
    change (b.accounts.toList.map Prod.fst).Nodup
    exact Std.ExtTreeMap.map_fst_toList_eq_keys (t := b.accounts) ▸ b.accounts.nodup_keys
  rw [List.Nodup, List.pairwise_map, List.pairwise_filterMap]
  refine (List.pairwise_map.mp d).imp fun ne _ hp _ hq => ?_
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hq
  exact ne

private theorem memRow {b : AccessListBuilder} {p : Address × Nat} :
    p ∈ b.build.filterMap row ↔
      ∃ v, (b.balances p.1).toList.getLast? = some v ∧ v.2.toNat = p.2 := by
  have proj (a : Address) (r : AccountRecord) : row (r.toChanges a) =
      r.balanceChanges.toList.getLast?.map (fun v => (a, v.2.toNat)) := by
    simp [row, AccountRecord.toChanges, List.getLast?_map, Function.comp_def]
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hp⟩
    obtain ⟨⟨a, r⟩, hr, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp he)
    rw [proj] at hp
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hp
    refine ⟨v, ?_, rfl⟩
    simp [balances, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hr, hv]
  · rintro ⟨v, hv, eq⟩
    unfold balances at hv
    cases hr : b.accounts[p.1]? with
    | none => simp [hr, Std.ExtTreeMap.toList_eq_nil_iff.mpr rfl] at hv
    | some r =>
      refine ⟨_, toChanges_mem_build hr, ?_⟩
      simp only [hr, Option.map_some, Option.getD_some] at hv
      rw [proj, hv, Option.map_some, eq]

open EthLib.Execution.State.TransactionState
  (balanceOf supply_eq_sum mem_addresses_of_balanceOf_ne_zero)

private theorem cancel {burn create : Nat} (inv : Follows base s n)
    (supply : (TransactionState.ofBlock s.blockState).supply + burn =
      (TransactionState.ofBlock base).supply + create) :
    let rows := s.accessListBuilder.build.filterMap row
    (rows.map Prod.snd).sum + burn =
      (rows.map fun p => (TransactionState.ofBlock base).balanceOf p.1).sum + create := by
  let pre := TransactionState.ofBlock base
  let post := TransactionState.ofBlock s.blockState
  let rows := s.accessListBuilder.build.filterMap row
  let keys := rows.map Prod.fst
  let rest := (pre.addresses ++ post.addresses).eraseDups.filter fun a => decide (a ∉ keys)
  have off (a : Address) (ha : a ∈ rest) : a ∉ keys := of_decide_eq_true (List.mem_filter.mp ha).2
  have d : (keys ++ rest).Nodup := List.nodup_append.mpr
    ⟨distinct _, List.nodup_eraseDups.filter _, fun _ ha b hb eq => off b hb (eq ▸ ha)⟩
  have cover (a : Address) (ha : a ∈ pre.addresses ∨ a ∈ post.addresses) : a ∈ keys ++ rest := by
    by_cases hk : a ∈ keys <;> simp [rest, hk, ha]
  have inside : keys.map post.balanceOf = rows.map Prod.snd := by
    simp only [keys, List.map_map]
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨v, hv, eq⟩ := memRow.mp hp
    change ((TransactionState.ofBlock s.blockState).getAccount p.1).balance.toNat = p.2
    rw [← (inv.2 p.1).lastOr_eq, lastOr, hv]
    exact eq
  have outside : rest.map post.balanceOf = rest.map pre.balanceOf := by
    refine List.map_congr_left fun a ha => ?_
    unfold post balanceOf
    rw [← (inv.2 a).lastOr_eq, lastOr]
    cases hv : (s.accessListBuilder.balances a).toList.getLast? with
    | none => rfl
    | some v =>
      exact absurd (List.mem_map.mpr ⟨(a, v.2.toNat), memRow.mpr ⟨v, hv, rfl⟩, rfl⟩) (off a ha)
  rw [supply_eq_sum d (fun a h => cover a (.inr (mem_addresses_of_balanceOf_ne_zero h))),
    supply_eq_sum d (fun a h => cover a (.inl (mem_addresses_of_balanceOf_ne_zero h))),
    List.map_append, List.map_append, List.sum_append, List.sum_append, inside, outside,
    Nat.add_right_comm _ _ burn, Nat.add_right_comm _ _ create] at supply
  simpa only [keys, List.map_map, Function.comp_def] using Nat.add_right_cancel supply

/-- Recover burned fees from EIP-7928 balance changes and opening row balances. -/
theorem accessList_burnedWei_of_stateTransition {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction}
    {checkSeal : Bool} {post : State}
    -- The fork is Glamsterdam or later.
    (hf : .glamsterdam ≤ fork)
    -- The block passes its state transition to `post`.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- Some recent hashes and body result exist.
    ∃ hashes result,
      -- The recent blocks give those hashes.
      recentHashes chain.recent = .ok hashes ∧
      -- Running the body on the chain gives `result`.
      runBody chain block = .ok result ∧
      -- The post-state of `result` is `post`.
      result.postState = post ∧
      -- The built access list hashes to the header commitment.
      BlockAccessList.hash result.output.body.accessListBuilder.build =
        .ok (block.header.blockAccessListHash hf) ∧
      -- Closing row balances plus burned wei equal opening row balances plus created wei.
      (let rows := result.output.body.accessListBuilder.build.filterMap fun entry =>
         entry.balanceChanges.getLast?.map fun c => (entry.address, c.balance.toNat)
       let env := blockEnvironment chain.config hashes block.header none
       (rows.map Prod.snd).sum + burnedWei env result.output.toBodyOutput =
         (rows.map fun p =>
           ((chain.state.getAccountOptional p.1).getD EMPTY_ACCOUNT).balance.toNat).sum +
         createdWei block) := by
  have bound := length_transactions_lt_of_stateTransition (Nat.le_trans (by decide) hf) h
  obtain ⟨r, rfl⟩ := stateTransition_steps h
  obtain ⟨hashes, hh, body, -⟩ := runBody_eq_ok.mp r.bodyOk
  obtain ⟨_, value, hash⟩ := applyBody_accessListHash body hf
  rw [accessListHash_of_outputChecks hf r.outputChecksOk] at value
  cases value
  refine ⟨hashes, r.body, hh, r.bodyOk, rfl, hash, ?_⟩
  have eq := cancel (bodyFollows hf bound body) (applyBody_supply_of_glamsterdam hf body)
  unfold row at eq
  simpa only [balanceOf, TransactionState.getAccount, TransactionState.getAccountOptional,
    TransactionState.ofBlock, Std.ExtTreeMap.getElem?_empty] using eq

end EthLib.Execution.Blocks

