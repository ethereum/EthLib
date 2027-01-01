module

public import EthLib.Execution.Proofs.Blocks.Supply
public import EthLib.Execution.Proofs.Blocks.AccessListFollow
import EthLib.Execution.Proofs.Blocks.CallsAgree
import Batteries.Data.List.Lemmas

/-!
# Proofs: the balances in the access list of a block

From Glamsterdam, the list that a block commits to gives the balance of each account after it.

Its balance changes, with the balances before, also account for the burned fees of the block.

The sources are these:

- [EIP-7928, Recording Semantics by Change Type][eip7928], for the balance changes.
- [EIP-8246][e8246], for the Glamsterdam supply equality.

[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#recording-semantics-by-change-type
[e8246]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8246.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Transactions
open EthLib.Execution.State (State EMPTY_ACCOUNT BlockState TransactionState)
open AccessListBuilder

variable {fork : Fork} {env : BlockEnvironment fork} {base : BlockState}

/-- The builder of a body is at position `n` and follows each balance from the state `base`. -/
private def BalancesFollow (base : BlockState) (s : BodyState) (n : Nat) : Prop :=
  s.accessListBuilder.blockAccessIndex.toNat = n ∧ ∀ a,
    FieldTracks id (s.accessListBuilder.balances a) s.accessListBuilder.blockAccessIndex
      ((TransactionState.ofBlock base).getAccount a).balance
      (s.accessListBuilder.positionStartAccount a).balance
      ((TransactionState.ofBlock s.blockState).getAccount a).balance

variable {s t : BodyState} {n : Nat}

/-- A call that ran on the block state of a body keeps the builder following each balance. -/
private theorem BalancesFollow.join {tx : TransactionState} (inv : BalancesFollow base s n)
    (parent : tx.blockState = s.blockState) (h : s.joinCall tx = .ok t) :
    BalancesFollow base t n := by
  have acc := BodyState.getAccount_joinCall h
  obtain ⟨b, hb, rfl⟩ := BodyState.joinCall_eq_ok h
  obtain ⟨hi, hs⟩ := recordCall_position hb
  refine ⟨(congrArg UInt32.toNat hi).trans inv.1, fun a => ?_⟩
  have step := recordCall_balances hb a
  simp only [acc, hi, positionStartAccount, hs]
  cases hw : tx.accountWrites[a]? with
  | none =>
    have same : b.balances a = s.accessListBuilder.balances a :=
      Std.ExtTreeMap.ext_getElem? fun j => by rw [step, hw]
    simpa [same, positionStartAccount, TransactionState.getAccount,
      TransactionState.getAccountOptional, TransactionState.ofBlock, hw, parent] using inv.2 a
  | some w =>
    rw [show tx.getAccount a = w.getD EMPTY_ACCOUNT by
      simp [TransactionState.getAccount, TransactionState.getAccountOptional, hw]]
    refine (inv.2 a).write _ (fun j hj => by simp only [step, hw, hj, ↓reduceIte]) ?_
    simp only [step, hw, ↓reduceIte]
    split <;> rfl

/-- The next position keeps the builder following each balance. -/
private theorem BalancesFollow.advance (inv : BalancesFollow base s n)
    (bound : n + 1 < 2 ^ 32) :
    BalancesFollow base (s.beginBlockAccessIndex (UInt32.ofNat (n + 1))) (n + 1) := by
  have hi : (UInt32.ofNat (n + 1)).toNat = n + 1 := UInt32.toNat_ofNat_of_lt' bound
  refine ⟨hi, fun a => (inv.2 a).begin ?_⟩
  show s.accessListBuilder.blockAccessIndex < UInt32.ofNat (n + 1)
  rw [UInt32.lt_iff_toNat_lt, inv.1, hi]
  exact Nat.lt_succ_self n

/-- The transactions keep the builder following each balance, one position each. -/
private theorem balancesFollow_applyTransactions (xs : List Transaction)
    {before after : BodyOutput fork} (inv : BalancesFollow base before.body n)
    (bound : xs.length + n < 2 ^ 32)
    (h : (xs.zipIdx n).foldlM (fun b (tx, i) => applyTransaction env i b tx) before =
      .ok after) : BalancesFollow base after.body (xs.length + n) := by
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

/-- From Glamsterdam, the builder at the end of a body follows each balance from its start. -/
private theorem balancesFollow_applyBody {config : ChainConfig} {block : Block fork Transaction}
    {out : BlockOutput fork} (hf : .glamsterdam ≤ fork)
    (bound : block.transactions.length < 2 ^ 32 - 1)
    (h : applyBody config env block base = .ok out) :
    BalancesFollow base out.body (block.transactions.length + 1) := by
  obtain ⟨r, rfl⟩ := applyBody_steps h
  have paris : .paris ≤ fork := Nat.le_trans (by decide) hf
  have started := r.startedOk
  rw [Except.ok.inj (r.transferredOk.symm.trans (daoTransfer_of_paris_le paris))] at started
  -- The two opening calls share position zero.
  obtain ⟨_, first, -, second, -⟩ := startSystemCalls_eq_ok started
  obtain ⟨_, call, join⟩ := first (Nat.le_trans (by decide) hf)
  have init : BalancesFollow base (.init base) 0 := ⟨rfl, (Tracks.init base).balance⟩
  have mid := init.join (blockState_systemCall call) join
  obtain ⟨_, call, join⟩ := second (Nat.le_trans (by decide) hf)
  have start := mid.join (blockState_systemCall call) join
  have txs := balancesFollow_applyTransactions block.transactions
    (before :=
      { body := r.started
        gas := .zero
        cumulativeGasUsed := 0
        receipts := []
        logs := []
        transactionResults := [] })
    start (by omega) r.txsOk
  -- Withdrawals, request calls and rewards all share the position after the transactions.
  obtain ⟨tx, hw, join⟩ := r.withdrawnOk (Nat.le_trans (by decide) hf)
  have parent : tx.blockState = r.txs.body.blockState :=
    foldlM_ok_invariant (fun s : TransactionState => s.blockState = r.txs.body.blockState)
      (fun _ _ _ hp hc => (TransactionState.blockState_createEther hc).trans hp) rfl hw
  have withdrawn := (txs.advance (by omega)).join parent join
  obtain ⟨_, read, -, hr, eq⟩ :=
    (blockRequests_eq_ok r.requestedOk).2 (Nat.le_trans (by decide) hf)
  have requests : BalancesFollow base r.requested (block.transactions.length + 1) := by
    rw [(RequestsOutput.mk.inj eq).1]
    refine foldlM_ok_invariant (fun x : RequestsOutput => BalancesFollow base x.body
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

/-- The address of an entry and the balance of its last balance change, if it has one. -/
private def lastBalance (entry : AccountChanges) : Option (Address × Nat) :=
  entry.balanceChanges.getLast?.map fun c => (entry.address, c.balance.toNat)

/-- The rows of a built list name each address once. -/
private theorem nodup_lastBalances (b : AccessListBuilder) :
    ((b.build.filterMap lastBalance).map Prod.fst).Nodup := by
  rw [List.Nodup, List.pairwise_map, List.pairwise_filterMap]
  refine (List.pairwise_map.mp b.nodup_map_address_build).imp fun ne _ hp _ hq => ?_
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hq
  exact ne

/-- A row of a built list is the last balance change of an account in the builder. -/
private theorem mem_lastBalances {b : AccessListBuilder} {p : Address × Nat} :
    p ∈ b.build.filterMap lastBalance ↔
      ∃ v, (b.balances p.1).toList.getLast? = some v ∧ v.2.toNat = p.2 := by
  have proj (a : Address) (r : AccountRecord) : lastBalance (r.toChanges a) =
      r.balanceChanges.toList.getLast?.map (fun v => (a, v.2.toNat)) := by
    simp [lastBalance, AccountRecord.toChanges, List.getLast?_map, Function.comp_def]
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

/-- A supply equation on the block states restricts to the accounts with a balance change. -/
private theorem sum_lastBalances {burn create : Nat} (inv : BalancesFollow base s n)
    (supply : (TransactionState.ofBlock s.blockState).supply + burn =
      (TransactionState.ofBlock base).supply + create) :
    let rows := s.accessListBuilder.build.filterMap lastBalance
    (rows.map Prod.snd).sum + burn =
      (rows.map fun p => (TransactionState.ofBlock base).balanceOf p.1).sum + create := by
  let pre := TransactionState.ofBlock base
  let post := TransactionState.ofBlock s.blockState
  let rows := s.accessListBuilder.build.filterMap lastBalance
  let keys := rows.map Prod.fst
  let rest := (pre.addresses ++ post.addresses).eraseDups.filter fun a => decide (a ∉ keys)
  have off (a : Address) (ha : a ∈ rest) : a ∉ keys :=
    of_decide_eq_true (List.mem_filter.mp ha).2
  have d : (keys ++ rest).Nodup := List.nodup_append.mpr
    ⟨nodup_lastBalances _, List.nodup_eraseDups.filter _,
      fun _ ha b hb eq => off b hb (eq ▸ ha)⟩
  have cover (a : Address) (ha : a ∈ pre.addresses ∨ a ∈ post.addresses) :
      a ∈ keys ++ rest := by
    by_cases hk : a ∈ keys <;> simp [rest, hk, ha]
  have inside : keys.map post.balanceOf = rows.map Prod.snd := by
    simp only [keys, List.map_map]
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨v, hv, eq⟩ := mem_lastBalances.mp hp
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
      exact absurd
        (List.mem_map.mpr ⟨(a, v.2.toNat), mem_lastBalances.mpr ⟨v, hv, rfl⟩, rfl⟩) (off a ha)
  rw [supply_eq_sum d (fun a h => cover a (.inr (mem_addresses_of_balanceOf_ne_zero h))),
    supply_eq_sum d (fun a h => cover a (.inl (mem_addresses_of_balanceOf_ne_zero h))),
    List.map_append, List.map_append, List.sum_append, List.sum_append, inside, outside,
    Nat.add_right_comm _ _ burn, Nat.add_right_comm _ _ create] at supply
  simpa only [keys, List.map_map, Function.comp_def] using Nat.add_right_cancel supply

/-- From Glamsterdam, the builder of a block that passes its transition follows each balance. -/
private theorem balancesFollow_stateTransition {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is Glamsterdam or later.
    (hf : .glamsterdam ≤ fork)
    -- The block passes its state transition to `post`.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The transition reads the recent hashes `hashes`, and the body gives `output`.
    ∃ hashes output,
      -- The hashes `hashes` come from the recent blocks of the chain.
      recentHashes chain.recent = .ok hashes ∧
      -- The body runs on the state of the chain, in the environment of the header.
      applyBody chain.config (blockEnvironment chain.config hashes block.header) block
        { preState := chain.state
          accountWrites := ∅
          storageWrites := ∅
          codeWrites := ∅
          storageClears := ∅ } = .ok output ∧
      -- The hash in the header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.accessListBuilder.build =
        .ok (block.header.blockAccessListHash hf) ∧
      -- The state after the block applies the changes of the body.
      post = output.block.applyChanges ∧
      -- The builder after the body follows each balance from the state of the chain.
      BalancesFollow
        { preState := chain.state
          accountWrites := ∅
          storageWrites := ∅
          codeWrites := ∅
          storageClears := ∅ } output.body (block.transactions.length + 1) := by
  have bound := length_transactions_lt_of_stateTransition (Nat.le_trans (by decide) hf) h
  obtain ⟨r, rfl⟩ := stateTransition_steps h
  obtain ⟨hashes, hh, body, -⟩ := runBody_eq_ok.mp r.bodyOk
  obtain ⟨_, value, hash⟩ := applyBody_accessListHash body hf
  rw [accessListHash_of_outputChecks hf r.outputChecksOk] at value
  cases value
  exact ⟨hashes, r.body.output, hh, body, hash, rfl, balancesFollow_applyBody hf bound body⟩

/-- From Glamsterdam, the list that a block commits to gives the balance of each account after it.

The builder follows each balance through every call.

So, unlike the rebuild of the whole state from that list, this assumes nothing of the state or run.
-/
theorem stateTransition_balance_eq_balanceAfter {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is Glamsterdam or later.
    (hf : .glamsterdam ≤ fork)
    -- The block passes its state transition to `post`.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The transition reads the recent hashes `hashes`, and the body gives `output`.
    ∃ hashes output,
      -- The hashes `hashes` come from the recent blocks of the chain.
      recentHashes chain.recent = .ok hashes ∧
      -- The body runs on the state of the chain, in the environment of the header.
      applyBody chain.config (blockEnvironment chain.config hashes block.header) block
        { preState := chain.state
          accountWrites := ∅
          storageWrites := ∅
          codeWrites := ∅
          storageClears := ∅ } = .ok output ∧
      -- The hash in the header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.accessListBuilder.build =
        .ok (block.header.blockAccessListHash hf) ∧
      -- The balance after the block is its last change in the list, or else its balance before.
      ∀ address, ((post.getAccountOptional address).getD EMPTY_ACCOUNT).balance =
        output.body.accessListBuilder.build.balanceAfter address
          ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).balance := by
  obtain ⟨hashes, output, hh, body, hash, rfl, follows⟩ := balancesFollow_stateTransition hf h
  refine ⟨hashes, output, hh, body, hash, fun address => ?_⟩
  -- After the block, each account reads as it does at the start of a transaction.
  rw [BlockState.getAccountOptional_applyChanges]
  exact (follows.2 address).balance_build

/-- From Glamsterdam, the balance changes in the access list of a block account for its burned fees.

Take the accounts with a balance change in the list, at their last change and before the block.

Their last balances plus the burned fees equal their balances before plus the created wei. -/
theorem stateTransition_accessList_burnedWei {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is Glamsterdam or later.
    (hf : .glamsterdam ≤ fork)
    -- The block passes its state transition to `post`.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The transition reads the recent hashes `hashes`, and the body gives `output`.
    ∃ hashes output,
      -- The hashes `hashes` come from the recent blocks of the chain.
      recentHashes chain.recent = .ok hashes ∧
      -- The body runs on the state of the chain, in the environment of the header.
      applyBody chain.config (blockEnvironment chain.config hashes block.header) block
        { preState := chain.state
          accountWrites := ∅
          storageWrites := ∅
          codeWrites := ∅
          storageClears := ∅ } = .ok output ∧
      -- The hash in the header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.accessListBuilder.build =
        .ok (block.header.blockAccessListHash hf) ∧
      -- Each account with a balance change in that list, with the balance of its last change.
      (let rows := output.body.accessListBuilder.build.filterMap fun entry =>
         entry.balanceChanges.getLast?.map fun c => (entry.address, c.balance.toNat)
       -- Those balances plus the burned fees equal their balances before plus the created wei.
       (rows.map Prod.snd).sum +
           burnedWei (blockEnvironment chain.config hashes block.header) output.toBodyOutput =
         (rows.map fun p =>
           ((chain.state.getAccountOptional p.1).getD EMPTY_ACCOUNT).balance.toNat).sum +
         createdWei block) := by
  obtain ⟨hashes, output, hh, body, hash, -, follows⟩ := balancesFollow_stateTransition hf h
  refine ⟨hashes, output, hh, body, hash, ?_⟩
  have eq := sum_lastBalances follows (applyBody_supply_of_glamsterdam hf body)
  unfold lastBalance at eq
  simpa only [balanceOf, TransactionState.getAccount, TransactionState.getAccountOptional,
    TransactionState.ofBlock, Std.ExtTreeMap.getElem?_empty] using eq

end EthLib.Execution.Blocks
