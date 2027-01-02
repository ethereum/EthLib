module

public import EthLib.Execution.Proofs.Blocks.AccessListSupport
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

/-- The registration contract holds its code and its queue head is at or before its tail. -/
def Registration.Ready (r : Registration) (b : BlockState) : Prop :=
  (TransactionState.ofBlock b).getAccountCode r.address = .ok r.code ∧
    (storageOf (.ofBlock b) r.address 2).toNat ≤ (storageOf (.ofBlock b) r.address 3).toNat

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

/-! ## The increase in the size of the block access list

[EIP-8483][size] counts the keys of both calls against the same allowance.

[size]: https://github.com/ethereum/EIPs/blob/d2bd6d427490825147734314238257fd69b8e35e/EIPS/eip-8483.md#block-access-list-size
-/

/-- A key counts if it occurs in either map, including a read followed by a write. -/
private theorem accessesKey_iff (t : TransactionState) (x : Address) (k : Bytes32) :
    AccessesKey x k t ↔ k ∈ t.storageReads.getD x ∅ ∨ k ∈ t.storageWrites.getD x ∅ := by
  simp only [AccessesKey, Std.ExtTreeMap.getD_eq_getD_getElem?]
  cases t.storageReads[x]? <;> cases t.storageWrites[x]? <;> simp

/-- A queue call starts with a read of its target and no access to storage. -/
private theorem queue_accesses {a : Address} {b : BlockState} {t : TransactionState}
    {ks : List U256}
    -- The call adds the inhibitor and the other slots at its target.
    (h : AddsKeys a (0 :: ks) ((TransactionState.ofBlock b).recordAccountRead a) t) :
    -- The target is the only account that the call accesses.
    (∀ x, AccessesAccount x t ↔ x = a) ∧
    -- The target has exactly the listed keys.
    ∀ x k, AccessesKey x k t ↔ x = a ∧ k ∈ (0 :: ks).map U256.toBeBytes := by
  have keys (x : Address) (k : Bytes32) :
      AccessesKey x k t ↔ x = a ∧ k ∈ (0 :: ks).map U256.toBeBytes := by
    rw [accessesKey_iff, h.keys]
    simp [TransactionState.recordAccountRead, TransactionState.ofBlock]
  refine ⟨fun x => ⟨fun hx => ?_, ?_⟩, keys⟩
  · apply Decidable.byContradiction
    intro ne
    apply hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro y hy
      have e : y = a := by
        simpa [TransactionState.mem_accountReads_recordAccountRead, TransactionState.ofBlock]
          using h.accounts y hy
      exact e.symm ▸ Ne.symm ne
    · intro y hy
      have e : y = a := by
        simpa [TransactionState.recordAccountRead, TransactionState.ofBlock] using h.reads y hy
      exact e.symm ▸ Ne.symm ne
    · intro y hy
      simp [h.writes, TransactionState.recordAccountRead, TransactionState.ofBlock] at hy
    · intro y slots k hs hk
      exact ((keys y k).mp (.inl ⟨slots, hs, hk⟩)).1.symm ▸ Ne.symm ne
    · intro y slots k hs hk
      exact ((keys y k).mp (.inr ⟨slots, hs, hk⟩)).1.symm ▸ Ne.symm ne
  · rintro rfl covered
    -- Even an unchanged inhibitor must appear as a read.
    rcases (keys x (U256.toBeBytes 0)).mpr ⟨rfl, by simp⟩ with ⟨s, hs, hk⟩ | ⟨s, hs, hk⟩
    · exact covered.keyRead _ _ _ hs hk rfl
    · exact covered.keyWritten _ _ _ hs hk rfl

/-- Record slots are distinct from each other and the metadata when their indices fit. -/
private theorem nodup_dequeueSlots (w : Nat) (r : U256 → U256)
    (fit : 4 + w * ((r 2).toNat + numDequeued 1024 r) ≤ 2 ^ 256) :
    ((dequeueSlots w r).map U256.toBeBytes).Nodup := by
  apply nodup_map_of_injective (fun _ _ => U256.toBeBytes_inj)
  rw [Nat.mul_add] at fit
  have slot (i : Nat) (hi : i ∈ List.range (w * numDequeued 1024 r)) :
      (BitVec.ofNat 256 (4 + w * (r 2).toNat + i)).toNat = 4 + w * (r 2).toNat + i := by
    rw [List.mem_range] at hi
    exact Nat.mod_eq_of_lt (by omega)
  have low (x : U256) (hx : x.toNat < 4) : x ∉ loopSlots w (r 2) (numDequeued 1024 r) := by
    intro mem
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
    rw [slot i hi] at hx
    omega
  simp only [dequeueSlots, List.nodup_cons, List.mem_cons, low 0 (by decide), low 2 (by decide),
    low 3 (by decide), show (0 : U256) ≠ 2 by decide, show (0 : U256) ≠ 3 by decide,
    show (2 : U256) ≠ 3 by decide, or_self, not_false_eq_true, true_and]
  apply List.pairwise_map.mpr
  refine List.pairwise_lt_range.imp_of_mem ?_
  intro i j hi hj lt eq
  have := congrArg BitVec.toNat eq
  rw [slot i hi, slot j hj] at this
  omega

open BlockAccessList (itemCount)

/-- Recording a dequeue adds at most its address, three metadata slots and the record slots. -/
private theorem read_dequeue_items
    -- The two results, contract, record width and storage.
    {before next : RequestsOutput} {c : RequestContract} {w : Nat} {r : U256 → U256}
    -- The read succeeds.
    (read : readRequest env before c = .ok next)
    -- The output of the system call.
    {out : SystemCallOutput}
    -- The call returns that output.
    (ran : systemCall env before.body.blockState c.address .empty = .ok out)
    -- Its state records the slots of the dequeue at its target.
    (access : AddsKeys c.address (dequeueSlots w r)
      ((TransactionState.ofBlock before.body.blockState).recordAccountRead c.address)
      out.postState) :
    -- Compare the two lists built at the same position.
    let old := before.body.accessListBuilder.build
    let new := next.body.accessListBuilder.build
    -- Every earlier item remains.
    itemCount old ≤ itemCount new ∧
    -- Earlier accesses can reduce the increase.
    itemCount new ≤ itemCount old + 4 + w * numDequeued 1024 r ∧
    -- Fresh, distinct items all count.
    (¬ old.NamesAccount c.address → 4 + w * ((r 2).toNat + numDequeued 1024 r) ≤ 2 ^ 256 →
      itemCount new = itemCount old + 4 + w * numDequeued 1024 r) ∧
    -- Only the address of this contract can join the list.
    ∀ x, new.NamesAccount x ↔ old.NamesAccount x ∨ x = c.address := by
  obtain ⟨result, checked, joined, _⟩ := readRequest_eq_ok read
  have same : result = out := Except.ok.inj ((checkedSystemCall_ok checked).2.1.symm.trans ran)
  subst result
  obtain ⟨after, recorded, eq⟩ := BodyState.joinCall_eq_ok joined
  have recd : before.body.accessListBuilder.recordCall out.postState =
      .ok next.body.accessListBuilder := by rw [eq]; exact recorded
  obtain ⟨account, keys⟩ := queue_accesses access
  obtain ⟨le, upper, fresh⟩ := AccessListBuilder.itemCount_recordCall
    (keys := (dequeueSlots w r).map U256.toBeBytes) recd account keys
  have len : ((dequeueSlots w r).map U256.toBeBytes).length = w * numDequeued 1024 r + 3 := by
    simp [dequeueSlots, loopSlots]
  dsimp only
  rw [len] at upper
  refine ⟨le, by omega, fun absent fit => ?_, fun x => ?_⟩
  · rw [fresh absent (nodup_dequeueSlots w r fit), len]
    omega
  · rw [AccessListBuilder.namesAccount_build_recordCall_iff recd, account]

/-- The two registration reads add at most 9,224 items before the block checks its list. -/
theorem itemCount_readRegistrations
    -- The results before, between and after the calls.
    {before mid next : RequestsOutput}
    -- Read the validator queue first.
    (hv : readRequest env before
      { requestType := .validatorPqRegistration, address := validator.address } = .ok mid)
    -- Read the builder queue from that result.
    (hb : readRequest env mid
      { requestType := .builderPqRegistration, address := builder.address } = .ok next)
    -- The validator contract has its installed code and ordered counters.
    (validatorReady : validator.Ready before.body.blockState)
    -- The builder contract meets the same conditions before the first call.
    (builderReady : builder.Ready before.body.blockState) :
    -- Count only the records taken from each initial queue.
    let rv := storageOf (.ofBlock before.body.blockState) validator.address
    let rb := storageOf (.ofBlock before.body.blockState) builder.address
    let v := numDequeued MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_BLOCK rv
    let b := numDequeued MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_BLOCK rb
    -- Compare the built lists on either side of these two calls.
    let old := before.body.accessListBuilder.build
    let new := next.body.accessListBuilder.build
    -- The calls keep earlier items.
    itemCount old ≤ itemCount new ∧
    -- Each account adds at most four items besides the slots of its records.
    itemCount new - itemCount old ≤ 8 + 5 * v + 4 * b ∧
    -- Each queue gives at most 1,024 records.
    8 + 5 * v + 4 * b ≤ 9224 ∧
    -- Suppose neither address occurs in the earlier list.
    (¬ old.NamesAccount validator.address → ¬ old.NamesAccount builder.address →
      -- The slots of the records taken from each queue fit without wraparound.
      4 + 5 * ((rv 2).toNat + v) ≤ 2 ^ 256 → 4 + 4 * ((rb 2).toNat + b) ≤ 2 ^ 256 →
      -- Every item then counts once.
      itemCount new - itemCount old = 8 + 5 * v + 4 * b) := by
  intro rv rb v b old new
  obtain ⟨vo, vc, ve, vd, vw, vk⟩ := systemCall_dequeue_validator_accesses
    (env := env) (data := .empty) (block := before.body.blockState)
    (by decide) validatorReady.1 validatorReady.2 (by decide)
  obtain ⟨_, _, keep⟩ := read_dequeue hv ⟨vo, vc, ve, vd, vw⟩
  -- The validator call preserves the code and counters used for the second read.
  have diff : builder.address ≠ validator.address := by decide
  have same := keep builder.address diff
  have ready : builder.Ready mid.body.blockState :=
    ⟨same.1.trans builderReady.1, same.2.symm ▸ builderReady.2⟩
  obtain ⟨bo, bc, _, _, _, bk⟩ := systemCall_dequeue_builder_accesses
    (env := env) (data := .empty) (block := mid.body.blockState)
    (by decide) ready.1 ready.2 (by decide)
  have slots : storageOf (.ofBlock mid.body.blockState)
      BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = rb := same.2
  rw [slots] at bk
  obtain ⟨vle, vhi, veq, names⟩ := read_dequeue_items (w := 5) (r := rv) hv vc vk
  obtain ⟨ble, bhi, beq, _⟩ := read_dequeue_items (w := 4) (r := rb) hb bc bk
  have vmax : v ≤ 1024 := Nat.min_le_right _ _
  have bmax : b ≤ 1024 := Nat.min_le_right _ _
  change itemCount mid.body.accessListBuilder.build ≤ itemCount old + 4 + 5 * v at vhi
  change itemCount new ≤ itemCount mid.body.accessListBuilder.build + 4 + 4 * b at bhi
  refine ⟨Nat.le_trans vle ble, by omega, by omega, ?_⟩
  intro va ba vf bf
  -- The first call cannot introduce the other address.
  have absent : ¬ mid.body.accessListBuilder.build.NamesAccount builder.address :=
    fun h => ((names _).mp h).elim ba diff
  have ev : itemCount mid.body.accessListBuilder.build = itemCount old + 4 + 5 * v := veq va vf
  have eb : itemCount new = itemCount mid.body.accessListBuilder.build + 4 + 4 * b :=
    beq absent bf
  omega

end PqRegistrations

open PqRegistrations

variable {config : ChainConfig} {env : BlockEnvironment .hegota}
  {block : Block .hegota Transaction} {start : BlockState} {overrides : BodyOverrides}

/-- One Hegotá body adds the oldest records of both queues and the storage that each call leaves. -/
theorem ApplyBodyRun.pqRegistrationQueues
    -- The successful block body.
    (run : ApplyBodyRun config env block start overrides)
    -- The first four request contracts have their code and bounded counters after withdrawals.
    (earlierReady : EarlierQueuesReady run.withdrawn.blockState)
    -- The validator contract holds its code and its queue head is at or before its tail.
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
      -- The output state holds the validator storage after its own call.
      storageOf (.ofBlock run.result.body.blockState) validator.address =
        PqRegistrations.afterSystemCall MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_BLOCK .empty
          (storageOf (.ofBlock b) validator.address) ∧
      -- It holds the builder storage after the builder call.
      storageOf (.ofBlock run.result.body.blockState) builder.address =
        PqRegistrations.afterSystemCall MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_BLOCK .empty
          (storageOf (.ofBlock b) builder.address) := by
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
  -- The validator call reads the validator queue as it was after withdrawals.
  obtain ⟨vr, vw, keep5⟩ := read_dequeue hv
    (systemCall_dequeue_validator (by decide) (vs.1.trans validatorReady.1)
      (vs.2.symm ▸ validatorReady.2) (by decide))
  -- The builder call reads the original builder queue and keeps the drained validator queue.
  have bs' : SameCodeAndStorage b five.body.blockState
      BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS :=
    (keep5 _ (by decide)).trans bs
  obtain ⟨br, bw, keep6⟩ := read_dequeue hb
    (systemCall_dequeue_builder (by decide) (bs'.1.trans builderReady.1)
      (bs'.2.symm ▸ builderReady.2) (by decide))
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
  · rw [final, (keep6 validator.address (by decide)).2,
      show validator.address = VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS from rfl,
      vw, vs.2]
  · rw [final, show builder.address = BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS from rfl,
      bw, bs'.2]

end EthLib.Execution.Blocks
