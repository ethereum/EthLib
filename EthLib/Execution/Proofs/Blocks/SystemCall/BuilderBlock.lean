module

public import EthLib.Execution.Proofs.Blocks.Rewards
public import EthLib.Execution.Proofs.Blocks.SystemCall
public import EthLib.Execution.Proofs.Blocks.SystemCall.BuilderFifo
public import EthLib.Execution.Proofs.Blocks.SystemCall.ConsolidationRequests
public import EthLib.Execution.Proofs.Blocks.SystemCall.WithdrawalRequests
public import EthLib.Execution.Proofs.Blocks.Transition
import EthLib.Execution.Proofs.Blocks.Requests
import EthLib.Execution.Proofs.Transactions.Inclusion
import Mathlib.Data.List.Induction

/-!
# Proofs: both [builder queues][queue] in one Glamsterdam block

A direct submission can add a record only to its recipient's queue.

[Withdrawal credits][credits] preserve all four queues.

The [withdrawal][withdrawal] and [consolidation][consolidation] calls leave both queues intact.

Each builder call adds its nonempty [row][row] and leaves the other queue as it found it.

[credits]: https://eips.ethereum.org/EIPS/eip-4895#state-transition
[queue]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8282.md#system-call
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

/-- The joined block keeps the code of a queue. -/
private theorem code_joinCall {body next : BodyState} {state : TransactionState}
    (join : body.joinCall state = .ok next) {q : QueueContract}
    (code : state.getAccountCode q.entry.address = .ok q.code) :
    (TransactionState.ofBlock next.blockState).getAccountCode q.entry.address = .ok q.code := by
  obtain ⟨_, _, rfl⟩ := BodyState.joinCall_eq_ok join
  unfold TransactionState.getAccountCode
  rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock]
  change state.incorporateTxIntoBlock.getCode (state.getAccount q.entry.address).codeHash = _
  rw [TransactionState.getCode_incorporateTxIntoBlock]
  exact code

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
  refine ⟨same, fun ready => ⟨code_joinCall join ?_, same.symm ▸ ready.bounded⟩⟩
  -- The lookup uses both the account's code hash and the code at that hash.
  have account : out.postState.getAccount q.entry.address =
      (TransactionState.ofBlock body.blockState).getAccount q.entry.address := by
    unfold TransactionState.getAccount
    rw [writes.2.2.1]
  unfold TransactionState.getAccountCode
  rw [account, writes.2.2.2]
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

namespace BuilderQueue

/-- The type byte and the oldest records up to the cap, or no row when the queue is empty. -/
def Kind.row (k : Kind) (waiting : List (Address × ByteArray)) : List ByteArray :=
  requestList k.contract.type
    (((waiting.take k.contract.maxPerBlock).map (Function.uncurry k.encode)).foldl (· ++ ·) .empty)

/-- The live inputs give exactly the row that the contract contributes. -/
theorem Live.row {k : Kind} {b : BlockState} {waiting : List (Address × ByteArray)}
    (live : Live k (k.contract.store b) waiting) :
    requestList k.contract.type (k.contract.payload b) = k.row waiting := by
  rw [QueueContract.payload, dequeued_eq_take_queuedRecords, live.records, ← List.map_take]
  rfl

/-- The four deployed queues, with the ordered inputs of both builder queues. -/
structure ReadyQueues (b : BlockState) (waiting : Kind → List (Address × ByteArray)) : Prop where
  /-- The withdrawal contract holds its code and its counters fit. -/
  withdrawal : WITHDRAWAL_REQUEST.Ready b
  /-- The consolidation contract meets the same conditions. -/
  consolidation : CONSOLIDATION_REQUEST.Ready b
  /-- Both builder contracts hold their code and their counters fit. -/
  ready : ∀ k : Kind, k.contract.Ready b
  /-- The live record slots of both builder queues fit in storage. -/
  slots : ∀ k : Kind, firstSlot k.width (k.contract.store b 3).toNat ≤ 2 ^ 256
  /-- Each queue encodes its waiting inputs from head to tail. -/
  live : ∀ k : Kind, Live k (k.contract.store b) (waiting k)

/-- Each transaction directly submits a deposit or exit under the bounds of that call.

The count and tail for the bounds come from the preceding transactions alone. -/
def DirectInputs (b : BlockState) (txs : List Transaction) : Prop :=
  ∀ earlier tx rest, txs = earlier ++ tx :: rest →
    ∀ sender, recoverSender .glamsterdam tx = .ok sender →
      ∃ (k : Kind) (steps : Nat), ∀ prior,
        k.submissions (k.contract.store b) earlier = .ok prior →
        DirectInput k prior.store sender tx steps

variable {before : BodyOutput .glamsterdam} {index : Nat} {tx : Transaction}
  {k : Kind} {steps : Nat} {waiting : Kind → List (Address × ByteArray)}

/-- A direct call keeps every other queue ready. -/
private theorem ready_other
    -- The body includes this transaction.
    (run : ApplyTransactionRun env index before tx {})
    -- It submits a deposit or exit directly.
    (call : Direct k env before.block run.included tx steps run.out)
    -- A different queue starts with its code and bounded counters.
    {q : QueueContract} (ready : q.Ready before.block)
    -- Its address differs from the recipient.
    (ne : q.entry.address ≠ k.contract.entry.address) :
    -- That queue remains ready after the transaction joins the block.
    q.Ready run.result.block := by
  obtain ⟨code, slots⟩ := call.keeps q.size_ne_zero ready.installed
  refine ⟨code_joinCall (q := q) run.bodyOk code, ?_⟩
  change Bounded (q.store run.body.blockState)
  rw [store_join run.bodyOk]
  unfold storageOf
  rw [slots ne]
  exact ready.bounded

/-- The two builder contracts have different addresses. -/
private theorem Kind.eq_of_address {k k' : Kind}
    (same : k.contract.entry.address = k'.contract.entry.address) : k = k' := by
  cases k <;> cases k' <;> first | rfl | exact absurd same (by decide)

/-- One included transaction gives the next storage and the live inputs of either queue. -/
private theorem submit_queue
    -- The ordinary block rules include the transaction.
    (run : ApplyTransactionRun env index before tx {})
    -- Inclusion identifies the sender.
    (sender : recoverSender .glamsterdam tx = .ok run.included.sender)
    -- The transaction directly submits a deposit or exit.
    (call : Direct k env before.block run.included tx steps run.out)
    -- Its inputs meet the bounds at the current count and tail.
    (input : DirectInput k (k.contract.store before.block) run.included.sender tx steps)
    -- Track either queue from its initial inputs and the additions so far.
    (q : Kind) (initial added : List (Address × ByteArray))
    -- The contract has its code and bounded counters.
    (ready : q.contract.Ready before.block)
    -- All live slots fit in storage.
    (slots : firstSlot q.width (q.contract.store before.block 3).toNat ≤ 2 ^ 256)
    -- The live inputs end with all earlier additions.
    (live : Live q (q.contract.store before.block) (initial ++ added)) :
    -- The projection agrees with the storage after the body incorporates this transaction.
    ∃ more, q.submit { store := q.contract.store before.block, added } tx =
        .ok { store := q.contract.store run.result.block, added := more } ∧
      -- The code and counters remain ready.
      q.contract.Ready run.result.block ∧
      -- The live record slots still fit.
      firstSlot q.width (q.contract.store run.result.block 3).toNat ≤ 2 ^ 256 ∧
      -- The queue contains the initial inputs followed by exactly the accepted calls.
      Live q (q.contract.store run.result.block) (initial ++ more) := by
  obtain ⟨code, other⟩ := call.keeps q.contract.size_ne_zero ready.installed
  have installed := code_joinCall (q := q.contract) run.bodyOk code
  have joined : q.contract.store run.result.block =
      storageOf run.out.state q.contract.entry.address := store_join run.bodyOk q.contract
  simp only [Kind.submit, sender, bind, Except.bind, pure, Except.pure]
  split
  · rename_i paid
    -- The call's target is this queue's address, so it is the recipient's queue.
    have same : q = k := Kind.eq_of_address (Option.some.inj (paid.1.symm.trans call.target))
    subst q
    obtain ⟨space, count⟩ := input.room paid.2
    obtain ⟨bounded, fits, live'⟩ := call.live paid.2 live ready.bounded.1 space count
    refine ⟨added ++ [(run.included.sender, tx.data)], ?_, ⟨installed, ?_⟩, ?_, ?_⟩
    · rw [joined, (call.accepted paid.2).2]
      rfl
    · rw [joined]
      exact bounded
    · rw [joined]
      exact fits
    · rw [joined, ← List.append_assoc]
      exact live'
  · rename_i skip
    -- Rejection restores this storage, and a call to the other queue never writes it.
    have same : q.contract.store run.result.block = q.contract.store before.block := by
      rw [joined]
      by_cases eq : q = k
      · subst q
        have rejected : k.accepts (k.contract.store before.block) tx.data tx.value = false :=
          Bool.eq_false_iff.mpr fun ok => skip ⟨call.target, ok⟩
        exact (call.rejected rejected).2
      · unfold storageOf
        rw [other fun addr => eq (Kind.eq_of_address addr)]
        rfl
    refine ⟨added, ?_, ⟨installed, ?_⟩, ?_, ?_⟩ <;> rw [same]
    · exact ready.bounded
    · exact slots
    · exact live

/-- The transaction fold computes both builder queues, keeps all four ready and limits logs. -/
private theorem queues_applyTransactions
    -- Start just after the system calls at the beginning of the block.
    {body : BodyState} {txs : List Transaction} {out : BodyOutput .glamsterdam}
    (initial : ReadyQueues body.blockState waiting)
    -- The inputs are direct submissions to the two contracts.
    (inputs : DirectInputs body.blockState txs)
    -- The block includes these transactions in this order.
    (ran : applyTransactions env body txs = .ok out) :
    -- The submissions computed from the signed transactions give both resulting stores.
    ∃ added : Kind → List (Address × ByteArray),
      (∀ k : Kind, k.submissions (k.contract.store body.blockState) txs =
        .ok { store := k.contract.store out.block, added := added k }) ∧
      -- The queues contain exactly the initial inputs followed by these additions.
      ReadyQueues out.block (fun k => waiting k ++ added k) ∧
      -- Each log has either no topics or a single word of data.
      (∀ log ∈ out.logs, log.topics = [] ∨ log.data.size = 32) := by
  induction txs using List.reverseRecOn generalizing out with
  | nil =>
    cases ran
    exact ⟨fun _ => [], fun _ => rfl, by simp only [List.append_nil]; exact initial,
      by simp⟩
  | append_singleton earlier tx ih =>
    rw [applyTransactions_append] at ran
    obtain ⟨before, first, last⟩ := bind_ok_iff.mp ran
    obtain ⟨run, rfl⟩ := applyTransaction_steps last
    have firstInputs : DirectInputs body.blockState earlier := by
      intro pre t rest split
      exact inputs pre t (rest ++ [tx]) (by rw [split, List.append_assoc, List.cons_append])
    obtain ⟨added, projected, queues, logs⟩ := ih firstInputs first
    -- The inclusion check supplies the sender and the intrinsic gas used by this call.
    obtain ⟨_, signed, valid, _⟩ := checkInclusion_eq_ok_iff.mp run.includedOk
    obtain ⟨k, steps, bounds⟩ := inputs earlier tx [] rfl _ signed
    have input := bounds _ (projected k)
    have call : Direct k env before.block run.included tx steps run.out := by
      refine ⟨by decide, input.target, input.auths, (queues.ready k).installed, input.caller,
        input.size, input.fits, ?_, run.outOk⟩
      rw [(validateTransaction_ok valid).1]
      exact input.gas
    have step (q : Kind) := submit_queue run signed call input q (waiting q) (added q)
      (queues.ready q) (queues.slots q) (queues.live q)
    obtain ⟨more, result⟩ := Classical.axiomOfChoice step
    refine ⟨more, ?_, ⟨?_, ?_, fun k => (result k).2.1, fun k => (result k).2.2.1,
      fun k => (result k).2.2.2⟩, ?_⟩
    · intro q
      have prior := projected q
      unfold Kind.submissions at prior ⊢
      rw [List.foldlM_append, prior]
      simp only [List.foldlM_cons, List.foldlM_nil, (result q).1, bind, Except.bind, pure,
        Except.pure]
    · exact ready_other run call queues.withdrawal (by cases k <;> decide)
    · exact ready_other run call queues.consolidation (by cases k <;> decide)
    · intro log mem
      exact (List.mem_append.mp mem).elim (logs log) (call.logs log)

/-- Even a withdrawal to a queue changes neither its code nor its storage. -/
private theorem after_withdrawals
    -- Withdrawals run after the transactions in this body.
    (run : ApplyBodyRun config env block start {})
    -- The queue starts with its deployed code and bounded counters.
    {q : QueueContract} (ready : q.Ready run.txs.block) :
    -- All slots still read as they did before withdrawals.
    q.store run.withdrawn.blockState = q.store run.txs.block ∧
    -- The code and bounds also survive.
    q.Ready run.withdrawn.blockState := by
  obtain ⟨state, paid, joined⟩ := run.withdrawnOk (by decide)
  unfold withdrawalState at paid
  have kept := foldlM_ok_invariant (fun s : TransactionState =>
      s.getAccountCode q.entry.address = .ok q.code ∧
      s.getStorage q.entry.address = (TransactionState.ofBlock run.txs.block).getStorage
        q.entry.address) (by
        intro before w next prior credit
        obtain ⟨code, slots⟩ := contract_createEther q.size_ne_zero prior.1 credit
        exact ⟨code, slots.trans prior.2⟩) ⟨ready.installed, rfl⟩ paid
  have same : q.store run.withdrawn.blockState = q.store run.txs.block := by
    rw [store_join joined]
    unfold storageOf
    rw [kept.2]
    rfl
  exact ⟨same, code_joinCall (q := q) joined kept.1, same.symm ▸ ready.bounded⟩

/-- Neither a transfer log nor an anonymous builder log can supply a [validator deposit][log].

[log]: https://eips.ethereum.org/EIPS/eip-6110#block-validity -/
private theorem no_validator_deposits (run : ApplyBodyRun config env block start {})
    (logs : ∀ log ∈ run.txs.logs, log.topics = [] ∨ log.data.size = 32) :
    depositRequests config.depositContractAddress run.txs.logs = .ok .empty := by
  obtain ⟨data, _, parsed, _⟩ := (blockRequests_eq_ok run.requestedOk).2 (by decide)
  have empty : run.txs.logs.filter (isDepositLog config.depositContractAddress) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro log mem
    obtain ⟨inLogs, isDeposit⟩ := List.mem_filter.mp mem
    rcases logs log inLogs with anonymous | word
    · simp [isDepositLog, anonymous] at isDeposit
    · obtain ⟨_, read⟩ := (depositRequests_isOk_iff _ _).mp ⟨data, parsed⟩ log inLogs isDeposit
      have length := ((depositRequestOfEvent_eq_ok_iff _ _).mp read).1
      exact absurd (word.symm.trans length) (by decide)
  unfold depositRequests
  rw [empty]
  rfl

end BuilderQueue

/-- The signed transactions determine both builder queues and exclude validator deposits. -/
theorem ApplyBodyRun.builderSubmissions
    -- The successful body uses ordinary inclusion and transaction processing.
    (run : ApplyBodyRun config env block start {})
    -- All four queues are ready before transactions, with both lists of live inputs.
    {waiting : Kind → List (Address × ByteArray)}
    (initial : ReadyQueues run.started.blockState waiting)
    -- Every transaction directly submits a deposit or exit within its bounds.
    (inputs : DirectInputs run.started.blockState block.transactions) :
    -- Compute the additions and the resulting storage from the signed transactions.
    ∃ added : Kind → List (Address × ByteArray),
      (∀ k : Kind, k.submissions (k.contract.store run.started.blockState) block.transactions =
        .ok { store := k.contract.store run.withdrawn.blockState, added := added k }) ∧
      -- Withdrawals leave the initial inputs followed by all and only these additions.
      ReadyQueues run.withdrawn.blockState (fun k => waiting k ++ added k) ∧
      -- The logs contain no validator deposits.
      depositRequests config.depositContractAddress run.txs.logs = .ok .empty := by
  obtain ⟨added, projected, queues, logs⟩ := queues_applyTransactions initial inputs run.txsOk
  have same (k : Kind) := after_withdrawals run (queues.ready k)
  refine ⟨added, ?_, ⟨(after_withdrawals run queues.withdrawal).2,
    (after_withdrawals run queues.consolidation).2, fun k => (same k).2, ?_, ?_⟩,
    no_validator_deposits run logs⟩
  · intro k
    rw [(same k).1]
    exact projected k
  · intro k
    rw [(same k).1]
    exact queues.slots k
  · intro k
    rw [(same k).1]
    exact queues.live k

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
  rw [requestContracts_of_pectra (by decide), ite_eq_left (by decide), ite_eq_right (by decide),
    List.append_nil] at calls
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
