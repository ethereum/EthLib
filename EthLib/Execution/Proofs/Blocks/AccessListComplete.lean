module

public import EthLib.Execution.Proofs.Blocks.AccessListCoverage
public import EthLib.Execution.Proofs.Blocks.SystemCall
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Blocks.Withdrawal
import EthLib.Execution.Proofs.Blocks.CallsAgree
import EthLib.Execution.Proofs.Transactions.Inclusion
import EthLib.Execution.Proofs.Transactions.NoninterferenceRun

/-!
# Proofs: the block access list covers every call of the body

The body of a block runs system calls, transactions, withdrawals and calls to request contracts.

The builder at the end of the body covers every one of them.

That is, it records each account that one of them read or wrote.

It also names each storage key that one of them read or wrote, as a change or as a read.

The DAO transfer and the block rewards write the state without a call.

The builder leaves them out.

Both run only before Paris, before any block commits to a list.

Source: [EIP-7928, Scope and Inclusion][eip7928].

It asks the list to hold every account that the block accessed, system contracts included.

[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#scope-and-inclusion
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState State)
open EthLib.Execution.Transactions
open AccessListBuilder (Covers Extends)

variable {fork : Fork}

/-! ## One step of the body -/

/-- A call that joins the body extends the builder, and the builder then covers the call. -/
theorem BodyState.joinCall_covers {body body' : BodyState} {tx : State.TransactionState}
    (h : body.joinCall tx = .ok body') :
    -- The state of a call records what it read and wrote.
    --
    -- Coverage is relative to that record.
    body.accessListBuilder.Extends body'.accessListBuilder ∧ body'.accessListBuilder.Covers tx := by
  obtain ⟨b, hb, rfl⟩ := BodyState.joinCall_eq_ok h
  exact AccessListBuilder.recordCall_covers hb

/-- A transaction that enters the body extends the builder, which then covers its run. -/
theorem applyTransaction_covers {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction}
    -- The transaction enters the body after `before` and gives `after`.
    (h : applyTransaction env index before tx = .ok after) :
    -- It passes its checks of inclusion, and its run gives `out`.
    ∃ included out,
      checkInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included ∧
      processTransaction env before.block included tx = .ok out ∧
      -- The builder after it extends the builder before it, and covers the run.
      before.body.accessListBuilder.Extends after.body.accessListBuilder ∧
        after.body.accessListBuilder.Covers out.state := by
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps h
  obtain ⟨hExt, hCovers⟩ := BodyState.joinCall_covers txRun.bodyOk
  exact ⟨txRun.included, txRun.out, txRun.includedOk, txRun.outOk, hExt, hCovers⟩

/-- A frame transaction that enters the body extends the builder, which then covers its run. -/
theorem applyFrameTransaction_covers {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : FrameTransactions.FrameTransaction}
    -- The frame transaction enters the body after `before` and gives `after`.
    (h : applyFrameTransaction (N := Except BlockError) env index before tx = .ok after) :
    -- It passes its checks of inclusion, and its run gives `out`.
    ∃ included out,
      checkFrameInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included ∧
      processFrameTransaction fork env included.validation (included.env tx) included.fees
        (baseFeeOf env) (blobGasPriceOf env) included.state = .ok out ∧
      -- The builder after it extends the builder before it, and covers the run.
      before.body.accessListBuilder.Extends after.body.accessListBuilder ∧
        after.body.accessListBuilder.Covers out.state := by
  obtain ⟨included, out, hIncluded, hOut, hJoin, -⟩ := applyFrameTransaction_eq_ok h
  obtain ⟨hExt, hCovers⟩ := BodyState.joinCall_covers hJoin
  exact ⟨included, out, hIncluded, hOut, hExt, hCovers⟩

/-- A transaction of either kind that enters the body extends the builder. -/
theorem applyBodyTransaction_extends {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction}
    (h : applyBodyTransaction env index before tx = .ok after) :
    before.body.accessListBuilder.Extends after.body.accessListBuilder := by
  obtain ⟨_, hJoin⟩ := applyBodyTransaction_join h
  exact (BodyState.joinCall_covers hJoin).1

/-- The end state of a transaction that enters the body after `before` has the property `C`.

A transaction other than a frame transaction runs through its checks and its run.

A frame transaction runs through its own checks and run.

Before Hegotá, every transaction that enters the body is of the first kind. -/
def RunCovered (env : BlockEnvironment fork) (before : BodyOutput fork) (tx : Transaction)
    (C : State.TransactionState → Prop) : Prop :=
  ((fork < .hegota ∨ tx.isFrame = false) → ∃ included out,
    checkInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included ∧
    processTransaction env before.block included tx = .ok out ∧ C out.state) ∧
  ∀ frame, tx = .frame frame → ∃ included out,
    checkFrameInclusion env.chainId env before.gas (.ofBlock before.block) frame =
      .ok included ∧
    processFrameTransaction fork env included.validation (included.env frame) included.fees
      (baseFeeOf env) (blobGasPriceOf env) included.state = .ok out ∧
    C out.state

/-- A transaction that enters the body is covered by the builder after it. -/
theorem applyBodyTransaction_runCovered {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction}
    (h : applyBodyTransaction env index before tx = .ok after) :
    RunCovered env before tx after.body.accessListBuilder.Covers := by
  refine ⟨fun regular => ?_, fun frame hframe => ?_⟩
  · obtain ⟨-, hRun⟩ := applyBodyTransaction_regular h regular
    obtain ⟨included, out, hIncluded, hOut, -, hCovers⟩ := applyTransaction_covers hRun
    exact ⟨included, out, hIncluded, hOut, hCovers⟩
  · subst hframe
    rcases applyBodyTransaction_cases h with ⟨hf, -⟩ | ⟨frame', heq, -, hRun⟩
    · cases hf
    · cases heq
      obtain ⟨included, out, hIncluded, hOut, -, hCovers⟩ := applyFrameTransaction_covers hRun
      exact ⟨included, out, hIncluded, hOut, hCovers⟩

/-- A weaker property of the end state holds when a stronger one does. -/
theorem RunCovered.mono {env : BlockEnvironment fork} {before : BodyOutput fork}
    {tx : Transaction} {C C' : State.TransactionState → Prop}
    (h : RunCovered env before tx C) (imp : ∀ s, C s → C' s) :
    RunCovered env before tx C' := by
  refine ⟨fun regular => ?_, fun frame hframe => ?_⟩
  · obtain ⟨included, out, hIncluded, hOut, hCovers⟩ := h.1 regular
    exact ⟨included, out, hIncluded, hOut, imp _ hCovers⟩
  · obtain ⟨included, out, hIncluded, hOut, hCovers⟩ := h.2 frame hframe
    exact ⟨included, out, hIncluded, hOut, imp _ hCovers⟩

/-! ## The transactions -/

/-- The transactions of a body extend the builder. -/
theorem applyTransactions_extends {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) :
    body.accessListBuilder.Extends output.body.accessListBuilder :=
  (applyTransactions_steps
    (fun a b : BodyOutput fork => a.body.accessListBuilder.Extends b.body.accessListBuilder)
    (fun _ => Extends.refl _) (fun h h' => h.trans h')
    (fun hStep => applyBodyTransaction_extends hStep) h).1

/-- The builder at the end of the transactions covers the run of each of them.

The transaction at index `i` of the list, from 0, runs after the transactions before it.

That holds for frame transactions too. -/
theorem applyTransactions_covers {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork}
    -- The transactions run in order from `body` and give `output`.
    (h : applyTransactions env body transactions = .ok output) :
    -- The builder at the end keeps every record of the builder of `body`.
    body.accessListBuilder.Extends output.body.accessListBuilder ∧
      -- Each index `i` of the list, from 0, has an output `before` and a run `out`, as follows.
      ∀ i (hi : i < transactions.length), ∃ before,
        -- The transactions before index `i` run from `body` and give `before`.
        applyTransactions env body (transactions.take i) = .ok before ∧
        RunCovered env before transactions[i]
        -- The builder at the end covers the final state of that run.
        output.body.accessListBuilder.Covers := by
  obtain ⟨hExt, hSteps⟩ := applyTransactions_steps
    (fun a b : BodyOutput fork => a.body.accessListBuilder.Extends b.body.accessListBuilder)
    (fun _ => Extends.refl _) (fun h h' => h.trans h')
    (fun hStep => applyBodyTransaction_extends hStep) h
  refine ⟨hExt, fun i hi => ?_⟩
  obtain ⟨before, next, hBefore, hNext, hEnd⟩ := hSteps i hi
  exact ⟨before, hBefore, (applyBodyTransaction_runCovered hNext).mono fun _ h => h.mono hEnd⟩

/-! ## The system calls -/

/-- The system calls at the start of a block extend the builder, which then covers each call. -/
theorem startSystemCalls_covers
    -- The environment, the parent hash, and the body before and after the calls.
    {env : BlockEnvironment fork} {parentHash : Hash32}
    {body body' : BodyState}
    -- The system calls at the start run from `body` and give `body'`.
    (h : startSystemCalls env parentHash body = .ok body') :
    -- The builder of `body'` keeps every record of the builder of `body`.
    body.accessListBuilder.Extends body'.accessListBuilder ∧
      -- From Dencun, there are a call `out` and a body `mid`, as follows.
      ∀ hDencun : .dencun ≤ fork, ∃ out mid,
        -- The beacon roots call with the parent beacon root runs on the block state of `body`.
        systemCall env body.blockState BEACON_ROOTS_ADDRESS
          ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ = .ok out ∧
        -- That call joins `body` and gives `mid`.
        body.joinCall out.postState = .ok mid ∧
        -- The builder of `body'` covers the final state of that call.
        body'.accessListBuilder.Covers out.postState ∧
        -- From Pectra, there is a call `out'`, as follows.
        (.pectra ≤ fork → ∃ out',
          -- The history storage call with the parent hash runs on the block state of `mid`.
          systemCall env mid.blockState HISTORY_STORAGE_ADDRESS ⟨parentHash.toArray⟩ = .ok out' ∧
          -- The builder of `body'` covers the final state of that call.
          body'.accessListBuilder.Covers out'.postState) := by
  obtain ⟨mid, hFirst, hNoFirst, hSecond, hNoSecond⟩ := startSystemCalls_eq_ok h
  -- The second call, from the body after the first.
  have second : mid.accessListBuilder.Extends body'.accessListBuilder ∧
      (.pectra ≤ fork → ∃ out',
        systemCall env mid.blockState HISTORY_STORAGE_ADDRESS ⟨parentHash.toArray⟩ = .ok out' ∧
        body'.accessListBuilder.Covers out'.postState) := by
    by_cases hPectra : .pectra ≤ fork
    · obtain ⟨out', hOut', hJoin⟩ := hSecond hPectra
      obtain ⟨hExt, hCovers⟩ := BodyState.joinCall_covers hJoin
      exact ⟨hExt, fun _ => ⟨out', hOut', hCovers⟩⟩
    · rw [hNoSecond hPectra]
      exact ⟨Extends.refl _, fun h => absurd h hPectra⟩
  by_cases hDencun : .dencun ≤ fork
  · obtain ⟨out, hOut, hJoin⟩ := hFirst hDencun
    obtain ⟨hExt, hCovers⟩ := BodyState.joinCall_covers hJoin
    exact ⟨hExt.trans second.1, fun _ => ⟨out, mid, hOut, hJoin, hCovers.mono second.1, second.2⟩⟩
  · obtain rfl := hNoFirst hDencun
    exact ⟨second.1, fun h => absurd h hDencun⟩

/-- The call to one request contract extends the builder, which then covers the call. -/
theorem readRequest_covers {env : BlockEnvironment fork}
    {state state' : RequestsOutput} {contract : RequestContract}
    (h : readRequest env state contract = .ok state') :
    state.body.accessListBuilder.Extends state'.body.accessListBuilder ∧ ∃ out,
      checkedSystemCall env state.body.blockState contract.address .empty = .ok out ∧
      state'.body.accessListBuilder.Covers out.postState := by
  obtain ⟨out, hOut, hJoin, -⟩ := readRequest_eq_ok h
  obtain ⟨hExt, hCovers⟩ := BodyState.joinCall_covers hJoin
  exact ⟨hExt, out, hOut, hCovers⟩

/-- Reading the requests extends the builder, which then covers each call to a contract.

From Pectra, the contract at index `j` runs on the body after the calls before it. -/
theorem readRequests_covers {env : BlockEnvironment fork} {body body' : BodyState}
    {requests : List ByteArray}
    -- Reading the requests from `body` gives `body'` and `requests`.
    (h : readRequests env body = .ok { body := body', requestLists := requests }) :
    -- The builder of `body'` extends that of `body`.
    body.accessListBuilder.Extends body'.accessListBuilder ∧
      -- From Pectra, for the contract at each index `j`:
      (.pectra ≤ fork → ∀ j (hj : j < (requestContracts fork).length), ∃ mid out,
        -- the calls to the contracts before it give `mid`,
        ((requestContracts fork).take j).foldlM (readRequest env) { body, requestLists := [] } =
          .ok mid ∧
        -- its checked call on the body of `mid` gives `out`,
        checkedSystemCall env mid.body.blockState (requestContracts fork)[j].address .empty =
          .ok out ∧
        -- and the builder of `body'` covers the state after that call.
        body'.accessListBuilder.Covers out.postState) := by
  by_cases hPectra : .pectra ≤ fork
  · rw [readRequests_of_pectra hPectra] at h
    obtain ⟨hExt, hSteps⟩ := foldlM_ok_steps
      (fun a b : RequestsOutput => a.body.accessListBuilder.Extends b.body.accessListBuilder)
      (fun _ => Extends.refl _) (fun h h' => h.trans h')
      (fun _ _ _ hStep => (readRequest_covers hStep).1) h
    refine ⟨hExt, fun _ j hj => ?_⟩
    obtain ⟨mid, next, hMid, hNext, hEnd⟩ := hSteps j hj
    obtain ⟨-, out, hOut, hCovers⟩ := readRequest_covers hNext
    exact ⟨mid, out, hMid, hOut, hCovers.mono hEnd⟩
  · rw [readRequests_of_lt_pectra (Nat.lt_of_not_le hPectra)] at h
    cases h
    exact ⟨Extends.refl _, fun h => absurd h hPectra⟩

/-- The requests of a block extend the builder, which then covers each call to a contract. -/
theorem blockRequests_covers
    -- The deposit contract, the environment, the bodies, the logs and the requests.
    {depositContract : Address} {env : BlockEnvironment fork}
    {body body' : BodyState} {logs : List Log} {requests : List ByteArray}
    -- The requests of the block are read from `body` and give `body'` and `requests`.
    (h : blockRequests depositContract env body logs =
      .ok { body := body', requestLists := requests }) :
    -- The builder of `body'` keeps every record of the builder of `body`.
    body.accessListBuilder.Extends body'.accessListBuilder ∧
      -- From Pectra, each index `j` of the request contracts has `mid` and `out`, as follows.
      (.pectra ≤ fork → ∀ j (hj : j < (requestContracts fork).length), ∃ mid out,
        -- The contracts before index `j` are read in order from `body` and give `mid`.
        ((requestContracts fork).take j).foldlM (readRequest env)
          { body, requestLists := [] } = .ok mid ∧
        -- The checked call to contract `j`, with no data, runs on the block state of `mid`.
        checkedSystemCall env mid.body.blockState (requestContracts fork)[j].address .empty =
          .ok out ∧
        -- The builder of `body'` covers the final state of that call.
        body'.accessListBuilder.Covers out.postState) := by
  obtain ⟨hNoPectra, hPectra⟩ := blockRequests_eq_ok h
  by_cases hp : .pectra ≤ fork
  · obtain ⟨_, ⟨readBody, readLists⟩, -, hRead, hResult⟩ := hPectra hp
    obtain ⟨rfl, -⟩ := RequestsOutput.mk.inj hResult
    exact readRequests_covers ((readRequests_of_pectra hp).trans hRead)
  · obtain ⟨rfl, -⟩ := RequestsOutput.mk.inj (hNoPectra hp)
    exact ⟨Extends.refl _, fun h => absurd h hp⟩

/-! ## The body -/

/-- The builder at the end of a body covers every call of the body. -/
theorem applyBody_covers
    -- The chain configuration, the environment, the block, the start state and the output.
    {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    -- The body of `block` runs on `start` and gives `output`.
    (h : applyBody config env block start = .ok output) :
    -- There are a state, a body, a transaction output and a body after the withdrawals.
    ∃ state body txOutput withdrawn,
      -- The DAO transfer gives `state`; from Paris it leaves the state as it was.
      daoTransfer config fork block.header.number start = .ok state ∧
      -- The system calls at the start run on the block state after the DAO transfer.
      startSystemCalls env block.header.parentHash (.init state) = .ok body ∧
      (BodyState.init state).accessListBuilder.Extends output.body.accessListBuilder ∧
      -- From Dencun, the beacon roots call runs on `state`, as follows.
      (∀ hDencun : .dencun ≤ fork, ∃ out mid,
        systemCall env state BEACON_ROOTS_ADDRESS
          ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ = .ok out ∧
        (BodyState.init state).joinCall out.postState = .ok mid ∧
        output.body.accessListBuilder.Covers out.postState ∧
        -- From Pectra, there is a call `out'`, as follows.
        (.pectra ≤ fork → ∃ out',
          systemCall env mid.blockState HISTORY_STORAGE_ADDRESS
            ⟨block.header.parentHash.toArray⟩ = .ok out' ∧
          output.body.accessListBuilder.Covers out'.postState)) ∧
      -- The transactions then run.
      applyTransactions env body block.transactions = .ok txOutput ∧
      -- The builder after them keeps every record to the end.
      txOutput.body.accessListBuilder.Extends output.body.accessListBuilder ∧
      -- From Shapella, the withdrawals then join as one state `tx`, as follows.
      (∀ hShapella : .shapella ≤ fork, ∃ tx,
        -- The withdrawals of the block run on the block state after the transactions.
        withdrawalState fork txOutput.body.blockState (block.withdrawals hShapella) = .ok tx ∧
        -- They join at the position after the transactions, which gives `withdrawn`.
        (txOutput.body.beginBlockAccessIndex
          (UInt32.ofNat (block.transactions.length + 1))).joinCall tx = .ok withdrawn ∧
        -- The builder of the output covers the state of the withdrawals.
        output.body.accessListBuilder.Covers tx) ∧
      -- Before Shapella, `withdrawn` is the body after the transactions, at the next position.
      (¬.shapella ≤ fork → withdrawn = txOutput.body.beginBlockAccessIndex
        (UInt32.ofNat (block.transactions.length + 1))) ∧
      -- From Pectra, each index `j` of the request contracts has `mid` and `out`, as follows.
      (.pectra ≤ fork → ∀ j (hj : j < (requestContracts fork).length), ∃ mid out,
        -- The contracts before index `j` are read in order from `withdrawn` and give `mid`.
        ((requestContracts fork).take j).foldlM (readRequest env)
          { body := withdrawn, requestLists := [] } = .ok mid ∧
        -- The checked call to contract `j`, with no data, runs on the block state of `mid`.
        checkedSystemCall env mid.body.blockState (requestContracts fork)[j].address .empty =
          .ok out ∧
        -- The builder of the output covers the final state of that call.
        output.body.accessListBuilder.Covers out.postState) := by
  obtain ⟨run, rfl⟩ := applyBody_steps h
  -- The requests extend the builder after the withdrawals to the builder of the output.
  obtain ⟨hReqExt, hReqCovers⟩ := blockRequests_covers run.requestedOk
  -- The withdrawals extend the builder after the transactions, and their state is covered.
  have hWExt : run.txs.body.accessListBuilder.Extends run.withdrawn.accessListBuilder := by
    by_cases hShapella : .shapella ≤ fork
    · obtain ⟨tx, -, hJoin⟩ := run.withdrawnOk hShapella
      exact (BodyState.joinCall_covers hJoin).1
    · rw [run.withdrawnBefore hShapella]
      exact Extends.refl _
  have hTxExt := hWExt.trans hReqExt
  obtain ⟨hStartExt, hStart⟩ := startSystemCalls_covers run.startedOk
  have hBodyExt := (applyTransactions_extends run.txsOk).trans hTxExt
  refine ⟨run.transferred, run.started, run.txs, run.withdrawn, run.transferredOk, run.startedOk,
    hStartExt.trans hBodyExt, fun hDencun => ?_, run.txsOk, hTxExt, fun hS => ?_,
    run.withdrawnBefore, hReqCovers⟩
  · obtain ⟨out, mid, hOut, hMid, hCovers, hSecond⟩ := hStart hDencun
    refine ⟨out, mid, hOut, hMid, hCovers.mono hBodyExt, fun hPectra => ?_⟩
    obtain ⟨out', hOut', hCovers'⟩ := hSecond hPectra
    exact ⟨out', hOut', hCovers'.mono hBodyExt⟩
  · obtain ⟨tx, hTxState, hJoin⟩ := run.withdrawnOk hS
    exact ⟨tx, hTxState, hJoin, (BodyState.joinCall_covers hJoin).2.mono hReqExt⟩

/-- The builder at the end of a body covers the run of each of its transactions. -/
theorem applyBody_covers_transaction {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    -- The body of `block` runs on `start` and gives `output`.
    (h : applyBody config env block start = .ok output) :
    -- There are a state after the DAO transfer and a body after the system calls.
    ∃ state body,
      -- The DAO transfer gives `state`.
      daoTransfer config fork block.header.number start = .ok state ∧
      -- The system calls at the start run on `state` and give `body`.
      startSystemCalls env block.header.parentHash (.init state) = .ok body ∧
      -- Each index `i` of the transactions, from 0, has `before` and a run `out`, as follows.
      ∀ i (hi : i < block.transactions.length), ∃ before,
        -- The transactions before index `i` run from `body` and give `before`.
        applyTransactions env body (block.transactions.take i) = .ok before ∧
        RunCovered env before
          block.transactions[i]
        -- The builder of the output covers the final state of that run.
        output.body.accessListBuilder.Covers := by
  obtain ⟨state, body, txOutput, -, hState, hBody, -, -, hTx, hExt, -⟩ := applyBody_covers h
  refine ⟨state, body, hState, hBody, fun i hi => ?_⟩
  obtain ⟨before, hBefore, hCovers⟩ := (applyTransactions_covers hTx).2 i hi
  exact ⟨before, hBefore, hCovers.mono fun _ h => h.mono hExt⟩

/-- From Shapella, the list that the builder builds after a body names each withdrawal recipient.

A recipient is the address of a withdrawal of the block, of any amount. -/
theorem applyBody_namesAccount_withdrawals {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (hShapella : .shapella ≤ fork) (h : applyBody config env block start = .ok output) :
    ∀ w ∈ block.withdrawals hShapella,
      output.body.accessListBuilder.build.NamesAccount w.address := by
  obtain ⟨_, _, _, _, -, -, -, -, -, -, hWithdrawn, -⟩ := applyBody_covers h
  obtain ⟨tx, hTx, -, hCovers⟩ := hWithdrawn hShapella
  -- The withdrawals read the account of each recipient, and the list covers every read account.
  exact fun w hw => hCovers.build.accountRead _
    ((mem_accountReads_withdrawalState_iff hTx).mpr (List.mem_map_of_mem hw))

/-- The list that the builder builds after a body names each system contract that the block calls.

Each contract joins at its own fork, so before Dencun there is none. -/
theorem applyBody_namesAccount_systemContracts {config : ChainConfig}
    {env : BlockEnvironment fork} {block : Block fork Transaction} {start : BlockState}
    {output : BlockOutput fork} (h : applyBody config env block start = .ok output) :
    ∀ contract ∈ systemContracts fork,
      output.body.accessListBuilder.build.NamesAccount contract.address := by
  obtain ⟨_, _, _, _, -, -, -, hStart, -, -, -, -, hRequests⟩ := applyBody_covers h
  intro contract hContract
  cases hKind : contract.kind with
  | beforeTransactions =>
    -- At its start, the block calls the beacon roots and then the history storage contract.
    have hFirst : contract ∈
        [BEACON_ROOTS_CONTRACT, HISTORY_STORAGE_CONTRACT].filter (·.since ≤ fork) := by
      rw [← systemContracts_beforeTransactions]
      exact List.mem_filter.mpr ⟨hContract, by simp [hKind]⟩
    simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq] at hFirst
    obtain ⟨rfl | rfl, hSince⟩ := hFirst
    · obtain ⟨out, _, hOut, -, hCovers, -⟩ := hStart hSince
      -- A system call that succeeds reads its contract, and the list covers every read account.
      exact hCovers.build.accountRead _ (mem_accountReads_systemCall hOut)
    · obtain ⟨_, _, -, -, -, hSecond⟩ := hStart (Nat.le_trans (by decide) hSince)
      obtain ⟨out, hOut, hCovers⟩ := hSecond hSince
      exact hCovers.build.accountRead _ (mem_accountReads_systemCall hOut)
  | requests requestType =>
    -- The block reads the requests of the contract, with the type of its kind.
    have hRequest :
        ({ requestType, address := contract.address } : RequestContract) ∈ requestContracts fork :=
      List.mem_filterMap.mpr ⟨contract, hContract, by simp [SystemContract.requestContract?, hKind]⟩
    -- Before Pectra the block reads no request.
    have hPectra : .pectra ≤ fork := Nat.le_of_not_lt fun hLt => by
      rw [requestContracts_of_lt_pectra hLt] at hRequest
      cases hRequest
    obtain ⟨j, hj, hEntry⟩ := List.mem_iff_getElem.mp hRequest
    -- The block reads the requests of the contract with a checked call, after the withdrawals.
    obtain ⟨_, out, -, hCall, hCovers⟩ := hRequests hPectra j hj
    rw [hEntry] at hCall
    exact hCovers.build.accountRead _
      (mem_accountReads_systemCall (checkedSystemCall_ok hCall).2.1)

/-- The list that the builder builds after a body names the sender of each transaction.

The sender is the address that the signature of the transaction recovers. -/
theorem applyBody_namesAccount_senders {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (h : applyBody config env block start = .ok output) :
    -- A frame transaction names its sender, with no signature to recover.
    ∀ tx ∈ block.transactions, tx.isFrame = false → ∃ sender,
      recoverSender fork tx = .ok sender ∧
        output.body.accessListBuilder.build.NamesAccount sender := by
  obtain ⟨_, _, -, -, hRuns⟩ := applyBody_covers_transaction h
  intro tx hTx hRegular
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hTx
  obtain ⟨_, -, hRun, -⟩ := hRuns i hi
  obtain ⟨included, out, hIncluded, hOut, hCovers⟩ := hRun (.inr hRegular)
  -- The check of inclusion recovers the sender, and the run of the transaction reads it.
  exact ⟨included.sender, (checkInclusion_eq_ok_iff.mp hIncluded).2.1,
    hCovers.build.accountRead _ (sender_mem_processTransaction hOut)⟩

/-- The list that the builder builds after a body names the beneficiary of the block.

It holds before Spurious Dragon and from Paris.

The body must have a transaction that is no frame transaction.

That transaction pays the beneficiary its priority fee, even 0 wei. -/
theorem applyBody_namesAccount_coinbase {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (hFork : fork < .spuriousDragon ∨ .paris ≤ fork)
    (hTransactions : ∃ tx ∈ block.transactions, tx.isFrame = false)
    (h : applyBody config env block start = .ok output) :
    output.body.accessListBuilder.build.NamesAccount env.coinbase := by
  obtain ⟨_, _, -, -, hRuns⟩ := applyBody_covers_transaction h
  -- The first transaction runs, and its run reads the beneficiary.
  obtain ⟨tx, hTx, hRegular⟩ := hTransactions
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hTx
  obtain ⟨_, -, hRun, -⟩ := hRuns i hi
  obtain ⟨_, out, -, hOut, hCovers⟩ := hRun (.inr hRegular)
  exact hCovers.build.accountRead _ (coinbase_mem_processTransaction hFork hOut)

/-- From Glamsterdam, a block that passes the transition commits to the list its builder built. -/
theorem stateTransition_accessList {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} (hFork : .glamsterdam ≤ fork)
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The transition reads the recent hashes `hashes`, and the body gives `output`.
    ∃ hashes output,
      -- The hashes `hashes` come from the recent blocks of the chain.
      recentHashes chain.recent = .ok hashes ∧
      -- The body runs on the state of the chain, in the environment of the header.
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          none chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The hash in its header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.accessListBuilder.build =
        .ok (block.header.blockAccessListHash hFork) := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨hashes, hHashes, hOutput, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨value, hValue, hHash⟩ := applyBody_accessListHash hOutput hFork
  rw [accessListHash_of_outputChecks hFork run.outputChecksOk] at hValue
  cases hValue
  -- With the coverage of the body, that list holds what each call touched.
  exact ⟨hashes, run.body.output, hHashes, hOutput, hHash⟩


/-- From Glamsterdam, a block that passes the transition commits to a list that covers its body.

Its transactions are covered, frame transactions included. -/
theorem stateTransition_accessList_covers {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} (hFork : .glamsterdam ≤ fork)
    (h : stateTransition chain block checkSeal = .ok post) :
    -- There are recent hashes, an environment, an output and the bodies of each stage.
    ∃ hashes env output body txOutput withdrawn,
      -- The hashes `hashes` come from the recent blocks of the chain.
      recentHashes chain.recent = .ok hashes ∧
      env = blockEnvironment chain.config hashes block.header none chain.verifiers ∧
      applyBody chain.config env block ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The hash in its header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.accessListBuilder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- The body starts from the state after the parent.
      (∃ out mid out',
        systemCall env ⟨chain.state, ∅, ∅, ∅, ∅⟩ BEACON_ROOTS_ADDRESS
          ⟨(block.header.parentBeaconBlockRoot (Nat.le_trans (by decide) hFork)).toArray⟩ =
          .ok out ∧
        (BodyState.init ⟨chain.state, ∅, ∅, ∅, ∅⟩).joinCall out.postState = .ok mid ∧
        systemCall env mid.blockState HISTORY_STORAGE_ADDRESS ⟨block.header.parentHash.toArray⟩ =
          .ok out' ∧
        -- The list covers the beacon roots call.
        output.body.accessListBuilder.build.Covers out.postState ∧
        -- The list covers the history storage call after it.
        output.body.accessListBuilder.build.Covers out'.postState) ∧
      -- The system calls at the start run on the state of the chain and give `body`.
      startSystemCalls env block.header.parentHash (.init ⟨chain.state, ∅, ∅, ∅, ∅⟩) = .ok body ∧
      -- The transactions then run from `body` and give `txOutput`.
      applyTransactions env body block.transactions = .ok txOutput ∧
      -- It covers the run of each transaction, from the body after the transactions before it.
      --
      -- That holds for frame transactions too.
      (∀ i (hi : i < block.transactions.length), ∃ before,
        -- The transactions before index `i` run from `body` and give `before`.
        applyTransactions env body (block.transactions.take i) = .ok before ∧
        RunCovered env before
          block.transactions[i]
        -- The list covers the final state of that run.
        output.body.accessListBuilder.build.Covers) ∧
      -- It covers the withdrawals, which join as one state `tx`.
      (∃ tx,
        -- The withdrawals of the block run on the block state after the transactions.
        withdrawalState fork txOutput.body.blockState
          (block.withdrawals (Nat.le_trans (by decide) hFork)) = .ok tx ∧
        -- They join at the position after the transactions, which gives `withdrawn`.
        (txOutput.body.beginBlockAccessIndex
          (UInt32.ofNat (block.transactions.length + 1))).joinCall tx = .ok withdrawn ∧
        -- The list covers the state of the withdrawals.
        output.body.accessListBuilder.build.Covers tx) ∧
      -- It then covers each call to a request contract, at each index `j`.
      ∀ j (hj : j < (requestContracts fork).length), ∃ mid out,
        -- The contracts before index `j` are read in order from `withdrawn` and give `mid`.
        ((requestContracts fork).take j).foldlM (readRequest env)
          { body := withdrawn, requestLists := [] } = .ok mid ∧
        -- The checked call to contract `j`, with no data, runs on the block state of `mid`.
        checkedSystemCall env mid.body.blockState (requestContracts fork)[j].address .empty =
          .ok out ∧
        -- The list covers the final state of that call.
        output.body.accessListBuilder.build.Covers out.postState := by
  obtain ⟨hashes, output, hHashes, hOutput, hHash⟩ := stateTransition_accessList hFork h
  have hShapella : Fork.shapella ≤ fork := Nat.le_trans (by decide) hFork
  have hDencun : Fork.dencun ≤ fork := Nat.le_trans (by decide) hFork
  have hPectra : Fork.pectra ≤ fork := Nat.le_trans (by decide) hFork
  obtain ⟨state, body, txOutput, withdrawn, hState, hBody, -, hStart, hTx, hExt, hWithdrawn, -,
    hRequests⟩ := applyBody_covers hOutput
  -- The DAO transfer runs only before Paris, so the body starts from the state after the parent.
  rw [daoTransfer_of_paris_le (Nat.le_trans (by decide) hFork)] at hState
  cases hState
  obtain ⟨out, mid, hOut, hMid, hCovers, hSecond⟩ := hStart hDencun
  obtain ⟨out', hOut', hCovers'⟩ := hSecond hPectra
  obtain ⟨tx, hTxState, hJoin, hCoversTx⟩ := hWithdrawn hShapella
  -- The list of a builder that covers a call covers that call too.
  refine ⟨hashes, _, output, body, txOutput, withdrawn, hHashes, rfl, hOutput, hHash,
    ⟨out, mid, out', hOut, hMid, hOut', hCovers.build, hCovers'.build⟩, hBody, hTx,
    fun i hi => ?_, ⟨tx, hTxState, hJoin, hCoversTx.build⟩, fun j hj => ?_⟩
  · obtain ⟨before, hBefore, hCoversRun⟩ := (applyTransactions_covers hTx).2 i hi
    exact ⟨before, hBefore, hCoversRun.mono fun _ h => (h.mono hExt).build⟩
  · obtain ⟨mid, out, hMid, hCall, hCoversCall⟩ := hRequests hPectra j hj
    exact ⟨mid, out, hMid, hCall, hCoversCall.build⟩

/-- From Glamsterdam, a block that passes the transition commits to a list naming each recipient. -/
theorem stateTransition_accessList_namesAccount_withdrawals
    -- The chain, the block, the seal flag and the post state.
    {chain : BlockChain} {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- The block passes the transition.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The transition reads the recent hashes `hashes`, and the body gives `output`.
    ∃ hashes output,
      -- The hashes `hashes` come from the recent blocks of the chain.
      recentHashes chain.recent = .ok hashes ∧
      -- The body runs on the state of the chain, in the environment of the header.
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          none chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The hash in its header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.accessListBuilder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- That list has an entry for the address of each withdrawal of the block, of any amount.
      ∀ w ∈ block.withdrawals (Nat.le_trans (by decide) hFork),
        output.body.accessListBuilder.build.NamesAccount w.address := by
  obtain ⟨hashes, output, hHashes, hOutput, hHash⟩ := stateTransition_accessList hFork h
  exact ⟨hashes, output, hHashes, hOutput, hHash, applyBody_namesAccount_withdrawals _ hOutput⟩

/-- From Glamsterdam, a block that passes commits to a list naming each of its system contracts. -/
theorem stateTransition_accessList_namesAccount_systemContracts {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- The block passes the transition.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The transition reads the recent hashes `hashes`, and the body gives `output`.
    ∃ hashes output,
      -- The hashes `hashes` come from the recent blocks of the chain.
      recentHashes chain.recent = .ok hashes ∧
      -- The body runs on the state of the chain, in the environment of the header.
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          none chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The hash in its header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.accessListBuilder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- That list has an entry for each system contract that the block calls.
      ∀ contract ∈ systemContracts fork,
        output.body.accessListBuilder.build.NamesAccount contract.address := by
  obtain ⟨hashes, output, hHashes, hOutput, hHash⟩ := stateTransition_accessList hFork h
  exact ⟨hashes, output, hHashes, hOutput, hHash, applyBody_namesAccount_systemContracts hOutput⟩

/-- From Glamsterdam, a block that passes the transition commits to a list naming each sender. -/
theorem stateTransition_accessList_namesAccount_senders {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- The block passes the transition.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The transition reads the recent hashes `hashes`, and the body gives `output`.
    ∃ hashes output,
      -- The hashes `hashes` come from the recent blocks of the chain.
      recentHashes chain.recent = .ok hashes ∧
      -- The body runs on the state of the chain, in the environment of the header.
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          none chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The hash in its header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.accessListBuilder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- Each transaction has a sender, as follows.
      ∀ tx ∈ block.transactions, tx.isFrame = false → ∃ sender,
        -- The signature of the transaction recovers the address `sender`.
        recoverSender fork tx = .ok sender ∧
        -- That list has an entry for `sender`.
        output.body.accessListBuilder.build.NamesAccount sender := by
  obtain ⟨hashes, output, hHashes, hOutput, hHash⟩ := stateTransition_accessList hFork h
  exact ⟨hashes, output, hHashes, hOutput, hHash, applyBody_namesAccount_senders hOutput⟩

/-- From Glamsterdam, a block that passes commits to a list naming its beneficiary. -/
theorem stateTransition_accessList_namesAccount_coinbase {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- The block has a transaction that is no frame transaction.
    --
    -- It pays the beneficiary its priority fee, even 0 wei.
    (hTransactions : ∃ tx ∈ block.transactions, tx.isFrame = false)
    -- The block passes the transition.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The transition reads the recent hashes `hashes`, and the body gives `output`.
    ∃ hashes output,
      -- The hashes `hashes` come from the recent blocks of the chain.
      recentHashes chain.recent = .ok hashes ∧
      -- The body runs on the state of the chain, in the environment of the header.
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          none chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The hash in its header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.accessListBuilder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- That list has an entry for the beneficiary of the block.
      output.body.accessListBuilder.build.NamesAccount block.header.coinbase := by
  obtain ⟨hashes, output, hHashes, hOutput, hHash⟩ := stateTransition_accessList hFork h
  exact ⟨hashes, output, hHashes, hOutput, hHash,
    applyBody_namesAccount_coinbase (.inr (Nat.le_trans (by decide) hFork)) hTransactions hOutput⟩

end EthLib.Execution.Blocks
