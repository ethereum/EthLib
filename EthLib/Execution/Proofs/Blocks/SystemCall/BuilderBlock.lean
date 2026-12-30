module

public import EthLib.Execution.Proofs.Blocks.Rewards
public import EthLib.Execution.Proofs.Blocks.SystemCall
public import EthLib.Execution.Proofs.Blocks.SystemCall.BuilderFifo
public import EthLib.Execution.Proofs.Blocks.SystemCall.ConsolidationRequests
public import EthLib.Execution.Proofs.Blocks.SystemCall.WithdrawalRequests
public import EthLib.Execution.Proofs.Blocks.Transition

/-!
# Proofs: both [builder queues][queue] in one Glamsterdam block

The [withdrawal][withdrawal] and [consolidation][consolidation] calls leave both queues intact.

Each builder call adds its nonempty [row][row] and leaves the other queue as it found it.

[queue]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8282.md#system-call
[withdrawal]: https://eips.ethereum.org/EIPS/eip-7002#system-call
[consolidation]: https://eips.ethereum.org/EIPS/eip-7251#system-call
[row]: https://eips.ethereum.org/EIPS/eip-7685#block-header
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Transactions
open EthLib.Execution.State (BlockState TransactionState)
open RequestQueue SystemContract BuilderQueue
open WithdrawalRequests (WITHDRAWAL_REQUEST)
open ConsolidationRequests (CONSOLIDATION_REQUEST)

namespace RequestQueue.QueueContract

/-- The storage of this queue at a block state. -/
def store (c : QueueContract) (b : BlockState) : U256 → U256 :=
  storageOf (.ofBlock b) c.entry.address

/-- The bytes of the oldest records up to the cap, before the type byte is added. -/
def payload (c : QueueContract) (b : BlockState) : ByteArray :=
  dequeued c.maxPerBlock c.record (c.store b)

/-- The block holds the deployed code and the counters meet the bounds of the queue. -/
structure Ready (c : QueueContract) (b : BlockState) : Prop where
  /-- The code at this address is the code of the contract. -/
  installed : (TransactionState.ofBlock b).getAccountCode c.entry.address = .ok c.code
  /-- The head is at most the tail and the sum of the previous excess and count fits. -/
  bounded : Bounded (c.store b)

end RequestQueue.QueueContract

private theorem store_join {body next : BodyState} {tx : TransactionState}
    (join : body.joinCall tx = .ok next) (q : QueueContract) :
    q.store next.blockState = storageOf tx q.entry.address := by
  obtain ⟨_, _, rfl⟩ := BodyState.joinCall_eq_ok join
  exact funext fun slot => TransactionState.getStorage_incorporateTxIntoBlock tx _ _

variable {env : BlockEnvironment .glamsterdam}

/-- A queue call returns its oldest records, writes only the queue's storage, and joins the body. -/
def RequestQueue.QueueContract.Joined (c : QueueContract) (env : BlockEnvironment .glamsterdam)
    (body next : BodyState) : Prop :=
  ∃ out, systemCall env body.blockState c.entry.address .empty = .ok out ∧
    out.returnData = c.payload body.blockState ∧
    WritesStorage c.entry.address (c.after .empty (c.store body.blockState))
      (.ofBlock body.blockState) out.postState ∧
    body.joinCall out.postState = .ok next

/-- The joined queue has the storage that its system call computes. -/
theorem RequestQueue.QueueContract.Joined.store {c : QueueContract} {body next : BodyState}
    (h : c.Joined env body next) :
    c.store next.blockState = c.after .empty (c.store body.blockState) := by
  obtain ⟨_, _, _, writes, join⟩ := h
  exact (store_join join c).trans (funext writes.1)

/-- A queue call preserves every other queue through the join. -/
theorem RequestQueue.QueueContract.Joined.keeps {c : QueueContract} {body next : BodyState}
    -- The body incorporates the call's writes.
    (h : c.Joined env body next)
    -- The other queue has a distinct address.
    (q : QueueContract) (ne : q.entry.address ≠ c.entry.address) :
    -- The queue has the same storage.
    q.store next.blockState = q.store body.blockState ∧
    -- Its code and bounds still hold.
    (q.Ready body.blockState → q.Ready next.blockState) := by
  obtain ⟨out, _, _, writes, join⟩ := h
  have same := (store_join join q).trans (funext fun _ => writes.2.1 _ _ ne)
  refine ⟨same, fun ready => ⟨?_, same.symm ▸ ready.bounded⟩⟩
  obtain ⟨_, _, rfl⟩ := BodyState.joinCall_eq_ok join
  -- The lookup uses both the account's code hash and the code at that hash.
  have account : out.postState.getAccount q.entry.address =
      (TransactionState.ofBlock body.blockState).getAccount q.entry.address := by
    unfold TransactionState.getAccount
    rw [writes.2.2.1]
  unfold TransactionState.getAccountCode
  rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock]
  change out.postState.incorporateTxIntoBlock.getCode
    (out.postState.getAccount q.entry.address).codeHash = _
  rw [TransactionState.getCode_incorporateTxIntoBlock, account, writes.2.2.2]
  exact ready.installed

/-- Identify the checked call with the deployed contract's call on the same state. -/
private theorem read_queue
    -- The block reads the queue after the previous calls.
    (c : QueueContract) {before next : RequestsOutput}
    (read : readRequest env before { requestType := c.type, address := c.entry.address } =
      .ok next)
    -- The deployed code returns the oldest records and writes only its own storage.
    (spec : ∃ out, systemCall env before.body.blockState c.entry.address .empty = .ok out ∧
      out.error = none ∧ out.returnData = c.payload before.body.blockState ∧
      WritesStorage c.entry.address (c.after .empty (c.store before.body.blockState))
        (.ofBlock before.body.blockState) out.postState) :
    -- The row follows all previous rows.
    next.requestLists = before.requestLists ++
      requestList c.type (c.payload before.body.blockState) ∧
    -- The same output supplies the return bytes and the state that joins the body.
    c.Joined env before.body next.body := by
  obtain ⟨out, checked, join, rows⟩ := readRequest_eq_ok read
  obtain ⟨result, ran, _, bytes, writes⟩ := spec
  cases Except.ok.inj ((checkedSystemCall_ok checked).2.1.symm.trans ran)
  rw [bytes] at rows
  exact ⟨rows, out, ran, bytes, writes, join⟩

/-- The block's call gives a run from the storage before the call to the joined storage. -/
private theorem builder_run
    -- The builder queue has its code and its counters fit.
    (k : Kind) {before next : BodyState} (ready : k.contract.Ready before.blockState)
    -- The record slots fit in a word.
    (slots : firstSlot k.width (k.contract.store before.blockState 3).toNat ≤ 2 ^ 256)
    -- One call gives the returned bytes and the writes that join the body.
    (call : k.contract.Joined env before next) :
    -- The run consists of that one drain.
    Run k (k.contract.store before.blockState) [.endBlock]
      [k.contract.payload before.blockState] (k.contract.store next.blockState) := by
  obtain ⟨out, ran, bytes, _, join⟩ := call
  rw [← bytes, store_join join]
  exact .system ⟨by decide, ready.installed, ready.bounded, slots, by decide, ran⟩ (.nil _)

variable {config : ChainConfig} {block : Block .glamsterdam Transaction}
  {start : BlockState} {overrides : BodyOverrides}

/-- After Paris the reward step leaves every queue as the last request call left it. -/
private theorem store_result (run : ApplyBodyRun config env block start overrides)
    (q : QueueContract) :
    q.store run.result.body.blockState = q.store run.requested.blockState := by
  obtain ⟨tx, paid, joined⟩ := runAsTransaction_eq_ok run.rewardedOk
  rw [payRewards_of_paris_le (by decide)] at paid
  cases paid
  change q.store run.rewarded = _
  rw [joined]
  exact funext fun slot => TransactionState.getStorage_incorporateTxIntoBlock _ _ _

/-- The block joins the four queue calls in order and emits their nonempty rows. -/
theorem ApplyBodyRun.queueCalls
    -- The successful Glamsterdam body.
    (run : ApplyBodyRun config env block start overrides)
    -- After withdrawals, the withdrawal contract has its code and bounded counters.
    (withdrawalReady : WITHDRAWAL_REQUEST.Ready run.withdrawn.blockState)
    -- So does the consolidation contract.
    (consolidationReady : CONSOLIDATION_REQUEST.Ready run.withdrawn.blockState)
    -- So does the builder deposit contract.
    (depositReady : Kind.deposit.contract.Ready run.withdrawn.blockState)
    -- So does the builder exit contract.
    (exitReady : Kind.exit.contract.Ready run.withdrawn.blockState) :
    -- All four payloads come from the state after withdrawals.
    let b := run.withdrawn.blockState
    -- The logs give the bytes of the validator deposits.
    ∃ depositData, depositRequests config.depositContractAddress run.txs.logs = .ok depositData ∧
      -- The block emits just the nonempty rows in type order.
      run.requests = requestList .deposit depositData ++
        requestList .withdrawal (WITHDRAWAL_REQUEST.payload b) ++
        requestList .consolidation (CONSOLIDATION_REQUEST.payload b) ++
        requestList .builderDeposit (Kind.deposit.contract.payload b) ++
        requestList .builderExit (Kind.exit.contract.payload b) ∧
      -- Each queue runs on the body left by the preceding call.
      ∃ one two three,
        WITHDRAWAL_REQUEST.Joined env run.withdrawn one ∧
        CONSOLIDATION_REQUEST.Joined env one two ∧
        Kind.deposit.contract.Joined env two three ∧
        Kind.exit.contract.Joined env three run.requested := by
  obtain ⟨depositData, read, parsed, calls, result⟩ :=
    (blockRequests_eq_ok run.requestedOk).2 (by decide)
  -- Break the successful fold at the actual input to each call.
  rw [requestContracts_of_pectra (by decide), ite_eq_left (by decide)] at calls
  simp only [List.foldlM_cons] at calls
  obtain ⟨one, hw, calls⟩ := bind_ok_iff.mp calls
  obtain ⟨two, hc, calls⟩ := bind_ok_iff.mp calls
  obtain ⟨three, hd, calls⟩ := bind_ok_iff.mp calls
  obtain ⟨four, he, last⟩ := bind_ok_iff.mp calls
  have endRead : four = read := Except.ok.inj last
  subst four
  obtain ⟨wr, w⟩ := read_queue WITHDRAWAL_REQUEST hw
    (WithdrawalRequests.systemCall_dequeue (by decide) withdrawalReady.installed
      withdrawalReady.bounded)
  obtain ⟨cs, cr⟩ := w.keeps CONSOLIDATION_REQUEST (by decide)
  obtain ⟨dr, dk⟩ := w.keeps Kind.deposit.contract (by decide)
  obtain ⟨er, ek⟩ := w.keeps Kind.exit.contract (by decide)
  -- The consolidation call sees the original queue and preserves both builder queues.
  have c1 := cr consolidationReady
  obtain ⟨crow, c⟩ := read_queue CONSOLIDATION_REQUEST hc
    (ConsolidationRequests.systemCall_dequeue (by decide) c1.installed c1.bounded)
  obtain ⟨ds, dc⟩ := c.keeps Kind.deposit.contract (by decide)
  obtain ⟨es, ec⟩ := c.keeps Kind.exit.contract (by decide)
  have d2 := dc (dk depositReady)
  have dstore := ds.trans dr
  obtain ⟨drow, d⟩ := read_queue Kind.deposit.contract hd
    (BuilderDeposits.systemCall_dequeue (by decide) d2.installed d2.bounded (by decide))
  -- The deposit call preserves the exit queue.
  obtain ⟨et, ed⟩ := d.keeps Kind.exit.contract (by decide)
  have e3 := ed (ec (ek exitReady))
  have estore := et.trans (es.trans er)
  obtain ⟨erow, e⟩ := read_queue Kind.exit.contract he
    (BuilderExits.systemCall_dequeue (by decide) e3.installed e3.bounded (by decide))
  unfold QueueContract.payload at crow drow erow
  rw [cs] at crow
  rw [dstore] at drow
  rw [estore] at erow
  obtain ⟨body, rows⟩ := RequestsOutput.mk.inj result
  dsimp only at body rows ⊢
  refine ⟨depositData, parsed, ?_, one.body, two.body, three.body, w, c, d, body.symm ▸ e⟩
  rw [rows, erow, drow, crow, wr, List.nil_append]
  simp only [List.append_assoc]
  rfl

/-- One body reads the four queues in order and retains both builder runs' final storage. -/
theorem ApplyBodyRun.builderQueues
    -- The successful Glamsterdam body.
    (run : ApplyBodyRun config env block start overrides)
    -- After withdrawals, the withdrawal contract has its code and bounded counters.
    (withdrawalReady : WITHDRAWAL_REQUEST.Ready run.withdrawn.blockState)
    -- So does the consolidation contract.
    (consolidationReady : CONSOLIDATION_REQUEST.Ready run.withdrawn.blockState)
    -- So does the builder deposit contract.
    (depositReady : Kind.deposit.contract.Ready run.withdrawn.blockState)
    -- So does the builder exit contract.
    (exitReady : Kind.exit.contract.Ready run.withdrawn.blockState)
    -- The slots of all live builder records fit.
    (slots : ∀ k : Kind,
      firstSlot k.width (k.contract.store run.withdrawn.blockState 3).toNat ≤ 2 ^ 256) :
    -- All four payloads come from the state after withdrawals.
    let b := run.withdrawn.blockState
    -- The logs give the bytes of the validator deposits.
    ∃ depositData, depositRequests config.depositContractAddress run.txs.logs = .ok depositData ∧
      -- The block emits just the nonempty rows in type order.
      run.requests = requestList .deposit depositData ++
        requestList .withdrawal (WITHDRAWAL_REQUEST.payload b) ++
        requestList .consolidation (CONSOLIDATION_REQUEST.payload b) ++
        requestList .builderDeposit (Kind.deposit.contract.payload b) ++
        requestList .builderExit (Kind.exit.contract.payload b) ∧
      -- The deposit queue runs from that state to the output of the body.
      Run .deposit (Kind.deposit.contract.store b) [.endBlock] [Kind.deposit.contract.payload b]
        (Kind.deposit.contract.store run.result.body.blockState) ∧
      -- The exit queue runs between the same two states.
      Run .exit (Kind.exit.contract.store b) [.endBlock] [Kind.exit.contract.payload b]
        (Kind.exit.contract.store run.result.body.blockState) := by
  obtain ⟨data, parsed, rows, one, two, three, w, c, deposit, exitCall⟩ :=
    run.queueCalls withdrawalReady consolidationReady depositReady exitReady
  obtain ⟨dr, dk⟩ := w.keeps Kind.deposit.contract (by decide)
  obtain ⟨er, ek⟩ := w.keeps Kind.exit.contract (by decide)
  obtain ⟨ds, dc⟩ := c.keeps Kind.deposit.contract (by decide)
  obtain ⟨es, ec⟩ := c.keeps Kind.exit.contract (by decide)
  obtain ⟨et, ed⟩ := deposit.keeps Kind.exit.contract (by decide)
  have d2 := dc (dk depositReady)
  have dstore := ds.trans dr
  have e3 := ed (ec (ek exitReady))
  have estore := et.trans (es.trans er)
  have saved := (exitCall.keeps Kind.deposit.contract (by decide)).1
  have dep := builder_run .deposit d2 (by rw [dstore]; exact slots .deposit) deposit
  have ex := builder_run .exit e3 (by rw [estore]; exact slots .exit) exitCall
  unfold QueueContract.payload at dep ex
  rw [dstore] at dep
  rw [estore] at ex
  refine ⟨data, parsed, rows, ?_, ?_⟩
  · rw [store_result, saved]
    exact dep
  · rw [store_result]
    exact ex

end EthLib.Execution.Blocks
