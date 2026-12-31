module

public import EthLib.Execution.Proofs.Blocks.SystemCall.BuilderDeposits
public import EthLib.Execution.Proofs.Blocks.SystemCall.BuilderExits
public import EthLib.Execution.Proofs.Blocks.SystemCall.ConsolidationRequests
public import EthLib.Execution.Proofs.Blocks.SystemCall.PqRegistrationFifo
public import EthLib.Execution.Proofs.Blocks.SystemCall.WithdrawalRequests
public import EthLib.Execution.Proofs.Blocks.Transition
import EthLib.Execution.Proofs.Blocks.Rewards
import EthLib.Execution.Proofs.Blocks.SystemCall.PqRegistrations
import EthLib.Execution.Proofs.Blocks.SystemCall

/-!
# Both EIP-8483 queues in a Hegotá block

The [validator call][v] follows the four earlier queues and the [builder call][b] comes last.

Each adds its nonempty [request list][row] and keeps the other queue's storage.

[v]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#system-call
[b]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#builder-pq-registration-request-contract
[row]: https://eips.ethereum.org/EIPS/eip-7685#block-header
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Transactions
open EthLib.Execution.State (BlockState TransactionState)
open RequestQueue SystemContract
open WithdrawalRequests (WITHDRAWAL_REQUEST)
open ConsolidationRequests (CONSOLIDATION_REQUEST)
open BuilderDeposits (BUILDER_DEPOSIT_REQUEST)
open BuilderExits (BUILDER_EXIT_REQUEST)

namespace PqRegistrations

/-- The four earlier queue contracts hold their code and bounded counters in this state. -/
def EarlierQueuesReady (b : BlockState) : Prop :=
  ∀ q ∈ [WITHDRAWAL_REQUEST, CONSOLIDATION_REQUEST, BUILDER_DEPOSIT_REQUEST, BUILDER_EXIT_REQUEST],
    (TransactionState.ofBlock b).getAccountCode q.entry.address = .ok q.code ∧
    Bounded (storageOf (.ofBlock b) q.entry.address)

/-- The rows before the registrations, from the deposit logs and the four earlier queues. -/
def earlierRows (b : BlockState) (deposits : ByteArray) : List ByteArray :=
  let row := fun q : QueueContract =>
    requestList q.type (dequeued q.maxPerBlock q.record (storageOf (.ofBlock b) q.entry.address))
  requestList .deposit deposits ++ row WITHDRAWAL_REQUEST ++ row CONSOLIDATION_REQUEST ++
    row BUILDER_DEPOSIT_REQUEST ++ row BUILDER_EXIT_REQUEST

/-- The contract holds its code, its head is at or before its tail and its record slots fit. -/
def Registration.Ready (r : Registration) (b : BlockState) : Prop :=
  let read := storageOf (.ofBlock b) r.address
  (TransactionState.ofBlock b).getAccountCode r.address = .ok r.code ∧
    (read 2).toNat ≤ (read 3).toNat ∧ 4 + r.recordSlots * (read 3).toNat ≤ 2 ^ 256

/-- The live records of the registration queue in the block state, oldest first. -/
def Registration.records (r : Registration) (b : BlockState) : List ByteArray :=
  queuedRecords r (storageOf (.ofBlock b) r.address)

variable {env : BlockEnvironment .hegota}

/-- Two block states have the same code and storage at one address. -/
private def SameCodeAndStorage (b now : BlockState) (a : Address) : Prop :=
  (TransactionState.ofBlock now).getAccountCode a = (TransactionState.ofBlock b).getAccountCode a ∧
  storageOf (.ofBlock now) a = storageOf (.ofBlock b) a

/-- A successful read adds its nonempty row, takes the new storage and keeps other contracts. -/
private theorem read_dequeue
    {before next : RequestsOutput} {c : RequestContract}
    -- The body reads one contract.
    (read : readRequest env before c = .ok next)
    {bytes : ByteArray} {store : U256 → U256}
    -- Its code returns these bytes and writes only its own storage.
    (call : ∃ out, systemCall env before.body.blockState c.address .empty = .ok out ∧
      out.error = none ∧ out.returnData = bytes ∧
      WritesStorage c.address store (.ofBlock before.body.blockState) out.postState) :
    -- The nonempty row follows the previous rows.
    next.requestLists = before.requestLists ++ requestList c.requestType bytes ∧
    -- The returned storage joins the block.
    storageOf (.ofBlock next.body.blockState) c.address = store ∧
    -- Every other contract keeps its code and storage.
    ∀ a, a ≠ c.address → SameCodeAndStorage before.body.blockState next.body.blockState a := by
  obtain ⟨out, checked, join, rows⟩ := readRequest_eq_ok read
  obtain ⟨result, ran, _, data, writes⟩ := call
  cases Except.ok.inj ((checkedSystemCall_ok checked).2.1.symm.trans ran)
  rw [data] at rows
  have slots (a : Address) :
      storageOf (.ofBlock next.body.blockState) a = storageOf out.postState a := by
    obtain ⟨_, _, eq⟩ := BodyState.joinCall_eq_ok join
    rw [eq]
    exact funext fun _ => TransactionState.getStorage_incorporateTxIntoBlock _ _ _
  refine ⟨rows, (slots _).trans (funext writes.1), fun a ne => ⟨?_, ?_⟩⟩
  · obtain ⟨_, _, eq⟩ := BodyState.joinCall_eq_ok join
    rw [eq]
    have account : out.postState.getAccount a =
        (TransactionState.ofBlock before.body.blockState).getAccount a := by
      unfold TransactionState.getAccount
      rw [writes.2.2.1]
    unfold TransactionState.getAccountCode
    rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock, account]
    exact (TransactionState.getCode_incorporateTxIntoBlock _ _).trans (writes.2.2.2 _)
  · exact (slots a).trans (funext fun _ => writes.2.1 _ _ ne)

/-- Agreement at one address passes through successive calls. -/
private theorem SameCodeAndStorage.trans {a : Address} {x y z : BlockState}
    (h : SameCodeAndStorage y z a) (g : SameCodeAndStorage x y a) :
    SameCodeAndStorage x z a :=
  ⟨h.1.trans g.1, h.2.trans g.2⟩

/-- The same bounds and code apply when earlier calls kept this contract intact. -/
private theorem SameCodeAndStorage.ready {b now : BlockState} {q : QueueContract}
    (kept : SameCodeAndStorage b now q.entry.address)
    (ready : (TransactionState.ofBlock b).getAccountCode q.entry.address = .ok q.code ∧
      Bounded (storageOf (.ofBlock b) q.entry.address)) :
    (TransactionState.ofBlock now).getAccountCode q.entry.address = .ok q.code ∧
      Bounded (storageOf (.ofBlock now) q.entry.address) :=
  ⟨kept.1.trans ready.1, kept.2.symm ▸ ready.2⟩

end PqRegistrations

open PqRegistrations

variable {config : ChainConfig} {env : BlockEnvironment .hegota}
  {block : Block .hegota Transaction} {start : BlockState} {overrides : BodyOverrides}

/-- One Hegotá body emits the oldest records of both queues and keeps the rest. -/
theorem ApplyBodyRun.pqRegistrationQueues
    -- The successful block body.
    (run : ApplyBodyRun config env block start overrides)
    -- The first four request contracts have their code and bounded counters after withdrawals.
    (earlierReady : EarlierQueuesReady run.withdrawn.blockState)
    -- The validator queue has its code and its record slots fit.
    (validatorReady : validator.Ready run.withdrawn.blockState)
    -- The builder queue meets the same conditions.
    (builderReady : builder.Ready run.withdrawn.blockState) :
    -- Both queues start in the state after withdrawals.
    let b := run.withdrawn.blockState
    -- The deposit data comes from the logs of this body.
    ∃ data, depositRequests config.depositContractAddress run.txs.logs = .ok data ∧
      -- Only nonempty lists appear, in type order.
      run.requests = earlierRows b data ++
        requestList .validatorPqRegistration (((validator.records b).take
          MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_BLOCK).foldl (· ++ ·) .empty) ++
        requestList .builderPqRegistration (((builder.records b).take
          MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_BLOCK).foldl (· ++ ·) .empty) ∧
      -- The output state keeps the validator records past the cap.
      validator.records run.result.body.blockState =
        (validator.records b).drop MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_BLOCK ∧
      -- It also keeps the builder records past their own cap.
      builder.records run.result.body.blockState =
        (builder.records b).drop MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_BLOCK := by
  intro b
  obtain ⟨data, output, parsed, calls, result⟩ :=
    (blockRequests_eq_ok run.requestedOk).2 (by decide)
  rw [requestContracts_of_pectra (by decide), ite_eq_left (by decide),
    ite_eq_left (by decide)] at calls
  simp only [List.cons_append, List.nil_append, List.foldlM_cons] at calls
  obtain ⟨one, hw, calls⟩ := bind_ok_iff.mp calls
  obtain ⟨two, hc, calls⟩ := bind_ok_iff.mp calls
  obtain ⟨three, hd, calls⟩ := bind_ok_iff.mp calls
  obtain ⟨four, he, calls⟩ := bind_ok_iff.mp calls
  obtain ⟨five, hv, calls⟩ := bind_ok_iff.mp calls
  obtain ⟨six, hb, done⟩ := bind_ok_iff.mp calls
  have eq : six = output := Except.ok.inj done
  subst six
  -- After each call, carry the untouched contracts forward from the state after withdrawals.
  have w := earlierReady WITHDRAWAL_REQUEST (by simp)
  obtain ⟨wr, _, keep1⟩ := read_dequeue hw
    (WithdrawalRequests.systemCall_dequeue (by decide) w.1 w.2)
  have cs : SameCodeAndStorage b one.body.blockState CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS :=
    keep1 _ (by decide)
  have c := cs.ready (q := CONSOLIDATION_REQUEST) (earlierReady _ (by simp))
  obtain ⟨cr, _, keep2⟩ := read_dequeue hc
    (ConsolidationRequests.systemCall_dequeue (by decide) c.1 c.2)
  have ds : SameCodeAndStorage b two.body.blockState BUILDER_DEPOSIT_CONTRACT_ADDRESS :=
    (keep2 _ (by decide)).trans (keep1 _ (by decide))
  have d := ds.ready (q := BUILDER_DEPOSIT_REQUEST) (earlierReady _ (by simp))
  obtain ⟨dr, _, keep3⟩ := read_dequeue hd
    (BuilderDeposits.systemCall_dequeue (by decide) d.1 d.2 (by decide))
  have es : SameCodeAndStorage b three.body.blockState BUILDER_EXIT_CONTRACT_ADDRESS :=
    (keep3 _ (by decide)).trans ((keep2 _ (by decide)).trans (keep1 _ (by decide)))
  have e := es.ready (q := BUILDER_EXIT_REQUEST) (earlierReady _ (by simp))
  obtain ⟨er, _, keep4⟩ := read_dequeue he
    (BuilderExits.systemCall_dequeue (by decide) e.1 e.2 (by decide))
  have kept (r : Registration) (kind : r = validator ∨ r = builder) :
      SameCodeAndStorage b four.body.blockState r.address := by
    rcases kind with rfl | rfl <;>
      exact (keep4 _ (by decide)).trans ((keep3 _ (by decide)).trans
        ((keep2 _ (by decide)).trans (keep1 _ (by decide))))
  have vs : SameCodeAndStorage b four.body.blockState
      VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS :=
    kept validator (.inl rfl)
  have bs := kept builder (.inr rfl)
  -- The builder call reads the original builder queue and keeps the drained validator queue.
  obtain ⟨vr, vw, keep5⟩ := read_dequeue hv
    (systemCall_dequeue_validator (by decide) (vs.1.trans validatorReady.1)
      (vs.2.symm ▸ validatorReady.2.1) (by decide))
  have bs' : SameCodeAndStorage b five.body.blockState
      BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS :=
    (keep5 _ (by decide)).trans bs
  obtain ⟨br, bw, keep6⟩ := read_dequeue hb
    (systemCall_dequeue_builder (by decide) (bs'.1.trans builderReady.1)
      (bs'.2.symm ▸ builderReady.2.1) (by decide))
  obtain ⟨body, rows⟩ := RequestsOutput.mk.inj result
  -- The reward step after the calls pays nothing at Hegotá.
  have final (a : Address) : storageOf (.ofBlock run.result.body.blockState) a =
      storageOf (.ofBlock output.body.blockState) a := by
    obtain ⟨tx, paid, joined⟩ := runAsTransaction_eq_ok run.rewardedOk
    rw [payRewards_of_paris_le (by decide)] at paid
    cases paid
    change storageOf (.ofBlock run.rewarded) a = _
    rw [joined, body]
    exact funext fun _ => TransactionState.getStorage_incorporateTxIntoBlock _ _ _
  refine ⟨data, parsed, ?_, ?_, ?_⟩
  · rw [rows, br, vr, er, dr, cr, wr, List.nil_append, cs.2, ds.2, es.2, vs.2, bs'.2]
    unfold Registration.records
    rw [← dequeued_eq_take_queuedRecords, ← dequeued_eq_take_queuedRecords]
    simp only [earlierRows, List.append_assoc]
    rfl
  · unfold Registration.records
    rw [final, (keep6 validator.address (by decide)).2,
      show validator.address = VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS from rfl,
      vw, vs.2]
    exact (queuedRecords_afterSystemCall (.inl rfl) _ validatorReady.2.1
      validatorReady.2.2).1
  · unfold Registration.records
    rw [final, show builder.address = BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS from rfl,
      bw, bs'.2]
    exact (queuedRecords_afterSystemCall (.inr rfl) _ builderReady.2.1 builderReady.2.2).1

end EthLib.Execution.Blocks
