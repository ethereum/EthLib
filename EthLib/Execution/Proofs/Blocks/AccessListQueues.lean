module

public import EthLib.Execution.Proofs.Blocks.AccessListEntries
public import EthLib.Execution.Proofs.Blocks.SystemCall.BuilderBlock
import EthLib.Execution.Proofs.Blocks.AccessListComplete
import EthLib.Execution.Proofs.Blocks.AccessListIndexBounds
import EthLib.Execution.Proofs.Blocks.CallsAgree
import EthLib.Execution.Proofs.Transactions.Refund

/-!
# Proofs: request queue metadata in a Glamsterdam block access list

The [post-execution calls][calls] read the excess, count, head and tail of each queue.

The [storage rule][storage] compares the final word with the word after the transactions.

[calls]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#edge-cases-normative
[storage]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#storage
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Transactions
open RequestQueue SystemContract BuilderQueue
open WithdrawalRequests (WITHDRAWAL_REQUEST)
open ConsolidationRequests (CONSOLIDATION_REQUEST)

/-! ## A change to zero at a contract comes from a write -/

-- A frame with no child cannot wipe the storage of an account with a nonce or code.
private def NoWipe (a : Address) (s t : TransactionState) : Prop :=
  HasNonceOrCode s a → a ∉ s.storageClears → HasNonceOrCode t a ∧ a ∉ t.storageClears

private theorem NoWipe.trans {a : Address} {s t u : TransactionState}
    (h : NoWipe a s t) (h' : NoWipe a t u) : NoWipe a s u := fun hc hn =>
  let ⟨ht, nt⟩ := h hc hn
  h' ht nt

private theorem noWipe_modify {a b : Address} {s t : TransactionState} {fork : Fork}
    {f : State.Account → Except State.StateError State.Account}
    (h : s.modifyState fork b f = .ok t) (keeps : KeepsNonceOrCode s t) : NoWipe a s t := by
  intro hc hn
  have ht := keeps.2 a hc
  refine ⟨ht, ?_⟩
  rcases storage_modifyState h with ⟨_, eq⟩ | ⟨empty, _, eq⟩
  · rwa [eq]
  -- A deletion leaves the empty account, which has neither nonce nor code.
  rw [eq, Std.ExtTreeSet.mem_insert, Std.compare_eq_iff_eq]
  rintro (rfl | hm)
  · obtain ⟨_, hf, ha, _⟩ := TransactionState.modifyState_eq_ok h
    exact ht.ne_empty (ha.trans (Except.ok.inj (hf.symm.trans empty)))
  · exact hn hm

private theorem noWipe_move {a b c : Address} {s t : TransactionState} {fork : Fork} {v : U256}
    (h : s.moveEther fork b c v = .ok t) : NoWipe a s t := by
  obtain ⟨_, hd, hc⟩ := bind_ok_iff.mp h
  exact (noWipe_modify hd (keepsNonceOrCode_modifyState hd fun _ hf => by
    rw [State.Account.debit_frame hf]
    exact ⟨rfl, rfl⟩)).trans (noWipe_modify hc (keepsNonceOrCode_createEther hc))

private theorem stepRules_noWipe {fork : Fork} (a : Address) :
    StepRules fork (fun x y : Evm fork Nat => NoWipe a x.state y.state) where
  trans := NoWipe.trans
  static h := by
    rw [h.tracker.rest]
    exact fun hc hn => ⟨hc, hn⟩
  sstore _ _ _ _ h := by
    unfold TransactionState.setStorage at h
    split at h <;> cases h
    exact fun hc hn => ⟨hc, hn⟩
  tstore _ _ _ _ := fun hc hn => ⟨hc, hn⟩
  log _ hs _ _ _ := by rw [hs]; exact fun hc hn => ⟨hc, hn⟩
  incrementNonce _ _ guard h := noWipe_modify h (keepsNonceOrCode_incrementNonce guard h)
  incorporate h := by rw [state_incorporateChild]; exact h
  selfdestruct _ _ h := by
    obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
    rcases selfdestructTransfer_eq_ok run.stateOk with
      ⟨-, mid, h1, ⟨-, h2⟩ | ⟨-, rfl⟩⟩ | ⟨-, mid, h1, h2⟩
    · exact (noWipe_move h1).trans (noWipe_modify h2 (keepsNonceOrCode_setAccountBalance h2))
    · exact noWipe_move h1
    · exact (noWipe_modify h1 (keepsNonceOrCode_createEther h1)).trans
        (noWipe_modify h2 (keepsNonceOrCode_setAccountBalance h2))

variable {env : BlockEnvironment .glamsterdam}

private theorem ready_code {q : QueueContract} {b : BlockState} (ready : q.Ready b) :
    HasNonceOrCode (.ofBlock b) q.entry.address := by
  right
  intro empty
  have h := ready.installed
  unfold TransactionState.getAccountCode at h
  rw [empty] at h
  simp only [TransactionState.getCode, ↓reduceIte, Except.ok.injEq] at h
  exact q.size_ne_zero (by rw [← h]; rfl)

private theorem noWipe_dequeue {q : QueueContract} {b : BlockState} {budget : Nat}
    -- The code and counters meet the queue's bounds.
    (ready : q.Ready b)
    -- The frame drains the queue with the stated gas budget.
    (deq : q.Dequeues .glamsterdam budget)
    -- The scaled gas cost fits in the gas of a system call.
    (gas : budget * storageGasScale .glamsterdam ≤ SYSTEM_TRANSACTION_GAS)
    -- The block executes that call.
    {out : SystemCallOutput} (ran : systemCall env b q.entry.address .empty = .ok out) :
    -- The call has not wiped the queue's storage.
    q.entry.address ∉ out.postState.storageClears := by
  have spec := systemCall_of_spec (env := env) (data := .empty)
    (Q := fun _ post _ => q.entry.address ∉ post.storageClears)
    (by decide) (fun _ => q.supported) ready.installed q.size_ne_zero q.addedAt
    q.delegatedAddress_eq_none
  suffices ∃ result, systemCall env b q.entry.address .empty = .ok result ∧
      result.error = none ∧ q.entry.address ∉ result.postState.storageClears by
    obtain ⟨result, ok, _, hn⟩ := this
    cases Except.ok.inj (ok.symm.trans ran)
    exact hn
  apply spec
  rintro msg _ ss caller target static _ _ hg acc rfl frame atFrame
  have run := deq msg ((TransactionState.ofBlock b).recordAccountRead q.entry.address) ss
    msg.gas caller static (by rw [target]; exact acc)
    (by rw [target]; exact ready.bounded) (by rw [hg]; exact gas)
  obtain ⟨last, reached, halted, ok, _⟩ := run frame atFrame
  refine ⟨last, reached, halted, ok, ?_⟩
  -- The frame proof consists of ordinary steps, so there is no child creation.
  have kept := reached.invariant
    (R := fun x => HasNonceOrCode x.state q.entry.address ∧
      q.entry.address ∉ x.state.storageClears)
    (fun step h => by
      cases step with
      | next _ hs => exact (stepRules_noWipe q.entry.address).step hs h.1 h.2
      | halt => exact h)
    (by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, eq, _⟩ := atFrame
      rw [eq]
      exact ⟨ready_code ready, Std.ExtTreeSet.not_mem_empty⟩)
  exact kept.2

private theorem unwritten {b : BlockState} {tx : TransactionState} {a : Address} {k : Bytes32}
    (base : tx.blockState = b) (kept : a ∉ tx.storageClears)
    (none : tx.storageWrites.slot a k = .none) :
    tx.getStorage a k = (TransactionState.ofBlock b).getStorage a k := by
  unfold TransactionState.getStorage TransactionState.ofBlock
  have empty : (∅ : State.StorageMap).slot a k = .none := rfl
  have fresh : a ∉ (∅ : Std.ExtTreeSet Address) := Std.ExtTreeSet.not_mem_empty
  simp only [base, none, kept, empty, fresh, ↓reduceIte]

/-! ## The shared post-execution position -/

-- The current position holds the net change since the end of the transactions.
--
-- If a simulation wraps its index, an unchanged word needs a free position.
private structure Tracked (prev : BodyState) (p : BlockAccessIndex) (q : QueueContract)
    (slot : U256) (body : BodyState) : Prop where
  pos : body.accessListBuilder.blockAccessIndex = p
  start : body.accessListBuilder.positionStartState = prev.blockState
  changes : ∀ j,
    let a := q.entry.address
    let k := U256.toBeBytes slot
    let old := q.store prev.blockState slot
    let now := q.store body.blockState slot
    (j = p → old = now → (prev.accessListBuilder.slotChanges a k)[p]? = none) →
    (body.accessListBuilder.slotChanges a k)[j]? =
      if j = p then (if old ≠ now then some now else none)
      else (prev.accessListBuilder.slotChanges a k)[j]?

private theorem Tracked.begin (prev : BodyState) (p : BlockAccessIndex) (q : QueueContract)
    (slot : U256) : Tracked prev p q slot (prev.beginBlockAccessIndex p) := by
  refine ⟨rfl, rfl, ?_⟩
  intro j a k old now fresh
  split
  · rename_i eq
    rw [eq, ite_eq_right (show ¬old ≠ now from not_not_intro rfl)]
    exact fresh eq rfl
  · rfl

variable {prev body next : BodyState} {p : BlockAccessIndex} {q : QueueContract} {slot : U256}

private theorem Tracked.join {tx : TransactionState}
    -- The builder tracks this slot through all previous calls at this position.
    (h : Tracked prev p q slot body)
    -- The call joins the body.
    (joined : body.joinCall tx = .ok next)
    -- Without a write the word stays as it was.
    (keep : tx.storageWrites.slot q.entry.address (U256.toBeBytes slot) = none →
      storageOf tx q.entry.address slot = q.store body.blockState slot) :
    -- The builder still tracks the net change.
    Tracked prev p q slot next := by
  obtain ⟨b, record, rfl⟩ := BodyState.joinCall_eq_ok joined
  obtain ⟨pos, start⟩ := AccessListBuilder.recordCall_position record
  refine ⟨pos.trans h.pos, start.trans h.start, ?_⟩
  intro j
  dsimp only
  have now : q.store tx.incorporateTxIntoBlock.blockState slot =
      storageOf tx q.entry.address slot := TransactionState.getStorage_incorporateTxIntoBlock _ _ _
  rw [now, AccessListBuilder.recordCall_slotChanges record, h.pos]
  cases hw : tx.storageWrites.slot q.entry.address (U256.toBeBytes slot) with
  | none =>
    -- No write leaves the previous result at every index.
    rw [keep hw]
    exact h.changes j
  | some v =>
    have eq : storageOf tx q.entry.address slot = v := by
      simp [storageOf, TransactionState.getStorage, hw]
    -- Even after several calls, the comparison uses the original word.
    rw [eq]
    simp only [AccessListBuilder.positionStartStorage, h.start]
    intro fresh
    split
    · rfl
    · rename_i ne
      simpa only [ite_eq_right ne] using h.changes j (fun same => (ne same).elim)

variable {config : ChainConfig} {block : Block .glamsterdam Transaction}
  {start : BlockState} {overrides : BodyOverrides}

-- A withdrawal can delete an empty account, but a queue with code cannot be empty.
private theorem after_withdrawals (run : ApplyBodyRun config env block start overrides)
    (ready : q.Ready run.withdrawn.blockState) :
    q.store run.withdrawn.blockState = q.store run.txs.body.blockState ∧
    ∀ s, Tracked run.txs.body (UInt32.ofNat (block.transactions.length + 1)) q s run.withdrawn := by
  obtain ⟨tx, credits, joined⟩ := run.withdrawnOk (by decide)
  have account : HasNonceOrCode tx q.entry.address := by
    have hc := ready_code ready
    obtain ⟨_, _, body⟩ := BodyState.joinCall_eq_ok joined
    rw [body] at hc
    exact (HasNonceOrCode.congr
      (TransactionState.getAccount_ofBlock_incorporateTxIntoBlock tx _)).mp hc
  have keep : tx.blockState = run.txs.body.blockState ∧ NoStorageWrite tx ∧
      (HasNonceOrCode tx q.entry.address → q.entry.address ∉ tx.storageClears) := by
    refine foldlM_ok_invariant (fun s : TransactionState =>
      s.blockState = run.txs.body.blockState ∧ NoStorageWrite s ∧
        (HasNonceOrCode s q.entry.address → q.entry.address ∉ s.storageClears))
      (fun s w t h step => ?_) ⟨rfl, noStorageWrite_ofBlock _, fun _ =>
        Std.ExtTreeSet.not_mem_empty⟩ credits
    refine ⟨(TransactionState.blockState_createEther step).trans h.1,
      h.2.1.modifyState step, fun hc => ?_⟩
    obtain ⟨_, hn, hh⟩ := TransactionState.getAccount_createEther step q.entry.address
    have before : HasNonceOrCode s q.entry.address := by
      simpa only [HasNonceOrCode, hn, hh] using hc
    exact (noWipe_modify step (keepsNonceOrCode_createEther step) before (h.2.2 before)).2
  obtain ⟨base, noWrites, kept⟩ := keep
  have same := fun k => unwritten base (kept account) (noWrites q.entry.address k)
  refine ⟨?_, fun s => (Tracked.begin _ _ _ s).join joined (fun _ => same _)⟩
  obtain ⟨_, _, body⟩ := BodyState.joinCall_eq_ok joined
  rw [body]
  exact funext fun s => (TransactionState.getStorage_incorporateTxIntoBlock tx _ _).trans (same _)

private theorem Tracked.other {c : QueueContract} (h : Tracked prev p q slot body)
    (call : c.Joined env body next) (ne : q.entry.address ≠ c.entry.address) :
    Tracked prev p q slot next := by
  obtain ⟨_, _, _, writes, join⟩ := call
  exact h.join join fun _ => writes.2.1 _ _ ne

-- After its own call the queue also has a named key and its final word.
private structure Recorded (prev : BodyState) (p : BlockAccessIndex) (q : QueueContract)
    (slot : U256) (body : BodyState) : Prop extends Tracked prev p q slot body where
  named : body.accessListBuilder.NamesKey q.entry.address (U256.toBeBytes slot)
  store : q.store body.blockState = q.after .empty (q.store prev.blockState)

private theorem Recorded.other {c : QueueContract} (h : Recorded prev p q slot body)
    (call : c.Joined env body next) (ne : q.entry.address ≠ c.entry.address) :
    Recorded prev p q slot next := by
  refine ⟨h.toTracked.other call ne, ?_, (call.keeps q ne).1.trans h.store⟩
  obtain ⟨_, _, _, _, join⟩ := call
  exact (BodyState.joinCall_covers join).1.2 _ _ h.named

private theorem Tracked.dequeue {budget : Nat}
    -- Earlier calls have kept the queue.
    (h : Tracked prev p q slot body) (same : q.store body.blockState = q.store prev.blockState)
    -- The block joins the call of the installed queue.
    (ready : q.Ready body.blockState) (call : q.Joined env body next)
    -- The frame drains the queue with the stated gas budget.
    (deq : q.Dequeues .glamsterdam budget)
    -- The scaled gas cost fits in the gas of a system call.
    (gas : budget * storageGasScale .glamsterdam ≤ SYSTEM_TRANSACTION_GAS)
    -- The call reads the slot.
    (reads : ∀ {out}, systemCall env body.blockState q.entry.address .empty = .ok out →
      U256.toBeBytes slot ∈ out.postState.storageReads.getD q.entry.address ∅) :
    -- The builder names the slot and records its change, if any.
    Recorded prev p q slot next := by
  have store := call.store
  rw [same] at store
  obtain ⟨out, ran, _, _, join⟩ := call
  have kept := noWipe_dequeue ready deq gas ran
  refine ⟨h.join join (fun hw => unwritten (blockState_systemCall ran) kept hw), ?_, store⟩
  have read := reads ran
  cases found : out.postState.storageReads[q.entry.address]? with
  | none => simp [Std.ExtTreeMap.getD_eq_getD_getElem?, found] at read
  | some keys =>
    apply (BodyState.joinCall_covers join).2.keyRead _ _ _ found
    simpa [Std.ExtTreeMap.getD_eq_getD_getElem?, found] using read

/-! ## The entries of the final list -/

/-- The changes to one queue slot, including the net change at the post-execution index. -/
def RequestQueue.QueueContract.metadataChanges (q : QueueContract) (prev : BodyState)
    (p : BlockAccessIndex) (slot : U256) (j : BlockAccessIndex) : Option U256 :=
  let before := q.store prev.blockState
  let after := q.after .empty before
  if j = p then
    if before slot ≠ after slot then some (after slot) else none
  else (prev.accessListBuilder.slotChanges q.entry.address (U256.toBeBytes slot))[j]?

private theorem Recorded.build (h : Recorded prev p q slot body)
    (free : q.store prev.blockState slot = q.after .empty (q.store prev.blockState) slot →
      (prev.accessListBuilder.slotChanges q.entry.address (U256.toBeBytes slot))[p]? = none) :
    body.accessListBuilder.build.RecordsSlot q.entry.address (U256.toBeBytes slot)
      (q.metadataChanges prev p slot) := by
  have changes : (fun j => (body.accessListBuilder.slotChanges q.entry.address
      (U256.toBeBytes slot))[j]?) = q.metadataChanges prev p slot := by
    funext j
    have eq := h.changes j
    rw [h.store] at eq
    exact eq (fun _ => free)
  rw [← changes]
  exact AccessListBuilder.recordsSlot_build h.named

/-- Both queues have their exact metadata entries even if other slots reuse an index. -/
theorem ApplyBodyRun.queueMetadata_of_free
    -- The Glamsterdam body runs to completion.
    (run : ApplyBodyRun config env block start overrides)
    -- After withdrawals the withdrawal queue has its code and bounded counters.
    (w : WITHDRAWAL_REQUEST.Ready run.withdrawn.blockState)
    -- The consolidation queue meets the same conditions.
    (c : CONSOLIDATION_REQUEST.Ready run.withdrawn.blockState)
    -- So does the builder deposit queue.
    (d : Kind.deposit.contract.Ready run.withdrawn.blockState)
    -- So does the builder exit queue.
    (e : Kind.exit.contract.Ready run.withdrawn.blockState)
    -- Select the withdrawal or consolidation queue.
    (q : QueueContract) (which : q = WITHDRAWAL_REQUEST ∨ q = CONSOLIDATION_REQUEST)
    -- The slot holds the excess, count, head or tail.
    (slot : U256) (small : slot < 4)
    -- For an unchanged word, no earlier change occupies the post-execution index.
    (free : q.store run.txs.body.blockState slot =
      q.after .empty (q.store run.txs.body.blockState) slot →
      (run.txs.body.accessListBuilder.slotChanges q.entry.address (U256.toBeBytes slot))[
        UInt32.ofNat (block.transactions.length + 1)]? = none) :
    -- The final list records exactly the net change and all changes at other indices.
    run.result.body.accessListBuilder.build.RecordsSlot q.entry.address (U256.toBeBytes slot)
      (q.metadataChanges run.txs.body (UInt32.ofNat (block.transactions.length + 1)) slot) := by
  obtain ⟨_, _, _, one, two, three, wc, cc, dc, ec⟩ := run.queueCalls w c d e
  rcases which with rfl | rfl
  · obtain ⟨same, track⟩ := after_withdrawals run w
    have recorded := (track slot).dequeue same w wc (WithdrawalRequests.dequeues (by decide))
      (by decide) (fun ran => WithdrawalRequests.systemCall_reads_metadata (by decide)
        w.installed w.bounded ran slot small)
    -- The consolidation, builder deposit and builder exit calls all keep this slot.
    exact (((recorded.other cc (by decide)).other dc (by decide)).other ec (by decide)).build free
  · obtain ⟨same, track⟩ := after_withdrawals run c
    obtain ⟨eq, ready⟩ := wc.keeps CONSOLIDATION_REQUEST (by decide)
    have c1 := ready c
    -- The consolidation call starts after the withdrawal queue has drained.
    have recorded := ((track slot).other wc (by decide)).dequeue (eq.trans same) c1 cc
      (ConsolidationRequests.dequeues (by decide)) (by decide)
      (fun ran => ConsolidationRequests.systemCall_reads_metadata (by decide)
        c1.installed c1.bounded ran slot small)
    exact ((recorded.other dc (by decide)).other ec (by decide)).build free

/-- The final list records each metadata slot of the two validator queues at Glamsterdam. -/
theorem ApplyBodyRun.queueMetadata
    -- The Glamsterdam body runs to completion.
    (run : ApplyBodyRun config env block start overrides)
    -- The post-execution index fits in 32 bits.
    (fits : block.transactions.length < 2 ^ 32 - 1)
    -- After withdrawals the withdrawal queue has its code and bounded counters.
    (w : WITHDRAWAL_REQUEST.Ready run.withdrawn.blockState)
    -- The consolidation queue meets the same conditions.
    (c : CONSOLIDATION_REQUEST.Ready run.withdrawn.blockState)
    -- So does the builder deposit queue.
    (d : Kind.deposit.contract.Ready run.withdrawn.blockState)
    -- So does the builder exit queue.
    (e : Kind.exit.contract.Ready run.withdrawn.blockState)
    -- Select the withdrawal or consolidation queue.
    (q : QueueContract) (which : q = WITHDRAWAL_REQUEST ∨ q = CONSOLIDATION_REQUEST)
    -- The slot holds the excess, count, head or tail.
    (slot : U256) (small : slot < 4) :
    -- The slot is a read exactly when it has no changes at any index.
    run.result.body.accessListBuilder.build.RecordsSlot q.entry.address (U256.toBeBytes slot)
      (q.metadataChanges run.txs.body (UInt32.ofNat (block.transactions.length + 1)) slot) := by
  refine run.queueMetadata_of_free w c d e q which slot small fun _ =>
    run.slotChanges_txs_eq_none _ _ ?_
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  omega

end EthLib.Execution.Blocks
