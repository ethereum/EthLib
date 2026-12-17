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
theorem BodyState.join_covers {body body' : BodyState} {tx : State.TransactionState}
    (h : body.join tx = .ok body') :
    -- The state of a call records what it read and wrote.
    --
    -- Coverage is relative to that record.
    body.builder.Extends body'.builder ∧ body'.builder.Covers tx := by
  obtain ⟨b, hb, rfl⟩ := BodyState.join_eq_ok h
  exact AccessListBuilder.recordTransaction_covers hb

/-- A transaction that enters the body extends the builder, which then covers its run. -/
theorem applyTransaction_covers {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction}
    (h : applyTransaction env index before tx = .ok after) :
    ∃ included out,
      checkInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included ∧
      processTransaction env before.block included tx = .ok out ∧
      before.body.builder.Extends after.body.builder ∧ after.body.builder.Covers out.state := by
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps h
  obtain ⟨hExt, hCovers⟩ := BodyState.join_covers txRun.bodyOk
  exact ⟨txRun.included, txRun.out, txRun.includedOk, txRun.outOk, hExt, hCovers⟩

/-! ## The transactions -/

/-- The builder at the end of the transactions covers the run of each of them.

The transaction at index `i` of the list, from 0, runs after the transactions before it. -/
theorem applyTransactions_covers {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) :
    body.builder.Extends output.body.builder ∧
      ∀ i (hi : i < transactions.length), ∃ before included out,
        applyTransactions env body (transactions.take i) = .ok before ∧
        checkInclusion env.chainId env before.gas (.ofBlock before.block) transactions[i] =
          .ok included ∧
        processTransaction env before.block included transactions[i] = .ok out ∧
        output.body.builder.Covers out.state := by
  obtain ⟨hExt, hSteps⟩ := applyTransactions_steps
    (fun a b : BodyOutput fork => a.body.builder.Extends b.body.builder)
    (fun _ => Extends.refl _) (fun h h' => h.trans h')
    (fun hStep => by obtain ⟨-, -, -, -, hExt, -⟩ := applyTransaction_covers hStep; exact hExt) h
  refine ⟨hExt, fun i hi => ?_⟩
  obtain ⟨before, next, hBefore, hNext, hEnd⟩ := hSteps i hi
  obtain ⟨included, out, hIncluded, hOut, -, hCovers⟩ := applyTransaction_covers hNext
  exact ⟨before, included, out, hBefore, hIncluded, hOut, hCovers.mono hEnd⟩

/-! ## The system calls -/

/-- The system calls at the start of a block extend the builder, which then covers each call.

From Dencun, the beacon roots contract runs on the block state that the body starts from.

From Pectra, the history storage contract then runs on the block state after it. -/
theorem startSystemCalls_covers {env : BlockEnvironment fork} {parentHash : Hash32}
    {body body' : BodyState} (h : startSystemCalls env parentHash body = .ok body') :
    body.builder.Extends body'.builder ∧
      ∀ hDencun : .dencun ≤ fork, ∃ out mid,
        systemCall env body.block BEACON_ROOTS_ADDRESS
          ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ = .ok out ∧
        body.join out.state = .ok mid ∧ body'.builder.Covers out.state ∧
        (.pectra ≤ fork → ∃ out',
          systemCall env mid.block HISTORY_STORAGE_ADDRESS ⟨parentHash.toArray⟩ = .ok out' ∧
          body'.builder.Covers out'.state) := by
  obtain ⟨mid, hFirst, hNoFirst, hSecond, hNoSecond⟩ := startSystemCalls_eq_ok h
  -- The second call, from the body after the first.
  have second : mid.builder.Extends body'.builder ∧
      (.pectra ≤ fork → ∃ out',
        systemCall env mid.block HISTORY_STORAGE_ADDRESS ⟨parentHash.toArray⟩ = .ok out' ∧
        body'.builder.Covers out'.state) := by
    by_cases hPectra : .pectra ≤ fork
    · obtain ⟨out', hOut', hJoin⟩ := hSecond hPectra
      obtain ⟨hExt, hCovers⟩ := BodyState.join_covers hJoin
      exact ⟨hExt, fun _ => ⟨out', hOut', hCovers⟩⟩
    · rw [hNoSecond hPectra]
      exact ⟨Extends.refl _, fun h => absurd h hPectra⟩
  by_cases hDencun : .dencun ≤ fork
  · obtain ⟨out, hOut, hJoin⟩ := hFirst hDencun
    obtain ⟨hExt, hCovers⟩ := BodyState.join_covers hJoin
    exact ⟨hExt.trans second.1, fun _ => ⟨out, mid, hOut, hJoin, hCovers.mono second.1, second.2⟩⟩
  · obtain rfl := hNoFirst hDencun
    exact ⟨second.1, fun h => absurd h hDencun⟩

/-- The call to one request contract extends the builder, which then covers the call. -/
theorem readRequest_covers {env : BlockEnvironment fork}
    {state state' : BodyState × List ByteArray} {contract : UInt8 × Address}
    (h : readRequest env state contract = .ok state') :
    state.1.builder.Extends state'.1.builder ∧ ∃ out,
      checkedSystemCall env state.1.block contract.2 .empty = .ok out ∧
      state'.1.builder.Covers out.state := by
  obtain ⟨out, hOut, hJoin, -⟩ := readRequest_eq_ok h
  obtain ⟨hExt, hCovers⟩ := BodyState.join_covers hJoin
  exact ⟨hExt, out, hOut, hCovers⟩

/-- Reading the requests extends the builder, which then covers each call to a contract.

From Pectra, the contract at index `j` runs on the body after the calls before it. -/
theorem readRequests_covers {env : BlockEnvironment fork} {body body' : BodyState}
    {requests : List ByteArray} (h : readRequests env body = .ok (body', requests)) :
    body.builder.Extends body'.builder ∧
      (.pectra ≤ fork → ∀ j (hj : j < (requestContracts fork).length), ∃ mid out,
        ((requestContracts fork).take j).foldlM (readRequest env) (body, []) = .ok mid ∧
        checkedSystemCall env mid.1.block (requestContracts fork)[j].2 .empty = .ok out ∧
        body'.builder.Covers out.state) := by
  by_cases hPectra : .pectra ≤ fork
  · rw [readRequests_of_pectra hPectra] at h
    obtain ⟨hExt, hSteps⟩ := foldlM_ok_steps
      (fun a b : BodyState × List ByteArray => a.1.builder.Extends b.1.builder)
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
theorem blockRequests_covers {depositContract : Address} {env : BlockEnvironment fork}
    {body body' : BodyState} {logs : List Log} {requests : List ByteArray}
    (h : blockRequests depositContract env body logs = .ok (body', requests)) :
    body.builder.Extends body'.builder ∧
      (.pectra ≤ fork → ∀ j (hj : j < (requestContracts fork).length), ∃ mid out,
        ((requestContracts fork).take j).foldlM (readRequest env) (body, []) = .ok mid ∧
        checkedSystemCall env mid.1.block (requestContracts fork)[j].2 .empty = .ok out ∧
        body'.builder.Covers out.state) := by
  obtain ⟨hNoPectra, hPectra⟩ := blockRequests_eq_ok h
  by_cases hp : .pectra ≤ fork
  · obtain ⟨_, ⟨mid, read⟩, -, hRead, hResult⟩ := hPectra hp
    obtain ⟨rfl, -⟩ := Prod.mk.inj hResult
    exact readRequests_covers ((readRequests_of_pectra hp).trans hRead)
  · obtain ⟨rfl, -⟩ := Prod.mk.inj (hNoPectra hp)
    exact ⟨Extends.refl _, fun h => absurd h hp⟩

/-! ## The body -/

/-- The builder at the end of a body covers every call of the body. -/
theorem applyBody_covers {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (h : applyBody config env block start = .ok output) :
    ∃ state body txOutput withdrawn,
      -- From Paris the DAO transfer leaves the state as it was.
      daoTransfer config fork block.header.number start = .ok state ∧
      -- The system calls at the start run on the block state after the DAO transfer.
      startSystemCalls env block.header.parentHash (.init state) = .ok body ∧
      (BodyState.init state).builder.Extends output.body.builder ∧
      (∀ hDencun : .dencun ≤ fork, ∃ out mid,
        systemCall env state BEACON_ROOTS_ADDRESS
          ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ = .ok out ∧
        (BodyState.init state).join out.state = .ok mid ∧ output.body.builder.Covers out.state ∧
        (.pectra ≤ fork → ∃ out',
          systemCall env mid.block HISTORY_STORAGE_ADDRESS
            ⟨block.header.parentHash.toArray⟩ = .ok out' ∧
          output.body.builder.Covers out'.state)) ∧
      -- The transactions then run.
      applyTransactions env body block.transactions = .ok txOutput ∧
      -- The builder after them keeps every record to the end.
      txOutput.body.builder.Extends output.body.builder ∧
      -- From Shapella, the withdrawals then join as one state.
      --
      -- They join at the position after the transactions.
      (∀ hShapella : .shapella ≤ fork, ∃ tx,
        withdrawalState fork txOutput.body.block (block.withdrawals hShapella) = .ok tx ∧
        (txOutput.body.beginIndex (block.transactions.length + 1)).join tx = .ok withdrawn ∧
        output.body.builder.Covers tx) ∧
      (¬.shapella ≤ fork → withdrawn = txOutput.body.beginIndex (block.transactions.length + 1)) ∧
      -- From Pectra, each request contract is then called, from the body after the withdrawals.
      (.pectra ≤ fork → ∀ j (hj : j < (requestContracts fork).length), ∃ mid out,
        ((requestContracts fork).take j).foldlM (readRequest env) (withdrawn, []) = .ok mid ∧
        checkedSystemCall env mid.1.block (requestContracts fork)[j].2 .empty = .ok out ∧
        output.body.builder.Covers out.state) := by
  obtain ⟨run, rfl⟩ := applyBody_steps h
  -- The requests extend the builder after the withdrawals to the builder of the output.
  obtain ⟨hReqExt, hReqCovers⟩ := blockRequests_covers run.requestedOk
  -- The withdrawals extend the builder after the transactions, and their state is covered.
  have hWExt : run.txs.body.builder.Extends run.withdrawn.builder := by
    by_cases hShapella : .shapella ≤ fork
    · obtain ⟨tx, -, hJoin⟩ := run.withdrawnOk hShapella
      exact (BodyState.join_covers hJoin).1
    · rw [run.withdrawnBefore hShapella]
      exact Extends.refl _
  have hTxExt := hWExt.trans hReqExt
  obtain ⟨hStartExt, hStart⟩ := startSystemCalls_covers run.startedOk
  have hBodyExt := (applyTransactions_covers run.txsOk).1.trans hTxExt
  refine ⟨run.transferred, run.started, run.txs, run.withdrawn, run.transferredOk, run.startedOk,
    hStartExt.trans hBodyExt, fun hDencun => ?_, run.txsOk, hTxExt, fun hS => ?_,
    run.withdrawnBefore, hReqCovers⟩
  · obtain ⟨out, mid, hOut, hMid, hCovers, hSecond⟩ := hStart hDencun
    refine ⟨out, mid, hOut, hMid, hCovers.mono hBodyExt, fun hPectra => ?_⟩
    obtain ⟨out', hOut', hCovers'⟩ := hSecond hPectra
    exact ⟨out', hOut', hCovers'.mono hBodyExt⟩
  · obtain ⟨tx, hTxState, hJoin⟩ := run.withdrawnOk hS
    exact ⟨tx, hTxState, hJoin, (BodyState.join_covers hJoin).2.mono hReqExt⟩

/-- The builder at the end of a body covers the run of each of its transactions.

The transaction at index `i` of the list, from 0, runs after the transactions before it. -/
theorem applyBody_covers_transaction {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (h : applyBody config env block start = .ok output) :
    ∃ state body,
      daoTransfer config fork block.header.number start = .ok state ∧
      startSystemCalls env block.header.parentHash (.init state) = .ok body ∧
      ∀ i (hi : i < block.transactions.length), ∃ before included out,
        applyTransactions env body (block.transactions.take i) = .ok before ∧
        checkInclusion env.chainId env before.gas (.ofBlock before.block)
          block.transactions[i] = .ok included ∧
        processTransaction env before.block included block.transactions[i] = .ok out ∧
        output.body.builder.Covers out.state := by
  obtain ⟨state, body, txOutput, -, hState, hBody, -, -, hTx, hExt, -⟩ := applyBody_covers h
  refine ⟨state, body, hState, hBody, fun i hi => ?_⟩
  obtain ⟨before, included, out, hBefore, hIncluded, hOut, hCovers⟩ :=
    (applyTransactions_covers hTx).2 i hi
  exact ⟨before, included, out, hBefore, hIncluded, hOut, hCovers.mono hExt⟩

/-- From Shapella, the list that the builder builds after a body names each withdrawal recipient.

A recipient is the address of a withdrawal of the block, of any amount. -/
theorem applyBody_namesAccount_withdrawals {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (hShapella : .shapella ≤ fork) (h : applyBody config env block start = .ok output) :
    ∀ w ∈ block.withdrawals hShapella, output.body.builder.build.NamesAccount w.address := by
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
    ∀ contract ∈ systemContracts fork, output.body.builder.build.NamesAccount contract.address := by
  obtain ⟨_, _, _, _, -, -, -, hStart, -, -, -, -, hRequests⟩ := applyBody_covers h
  intro contract hContract
  cases hKind : contract.kind with
  | start =>
    -- At its start, the block calls the beacon roots and then the history storage contract.
    have hFirst : contract ∈
        [BEACON_ROOTS_CONTRACT, HISTORY_STORAGE_CONTRACT].filter (·.since ≤ fork) := by
      rw [← systemContracts_start]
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
  | requests type =>
    -- The block reads the requests of the contract, with the type of its kind.
    have hRequest : (type, contract.address) ∈ requestContracts fork :=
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
    ∀ tx ∈ block.transactions, ∃ sender,
      recoverSender fork tx = .ok sender ∧ output.body.builder.build.NamesAccount sender := by
  obtain ⟨_, _, -, -, hRuns⟩ := applyBody_covers_transaction h
  intro tx hTx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hTx
  obtain ⟨_, included, out, -, hIncluded, hOut, hCovers⟩ := hRuns i hi
  -- The check of inclusion recovers the sender, and the run of the transaction reads it.
  exact ⟨included.sender, (checkInclusion_eq_ok_iff.mp hIncluded).2.1,
    hCovers.build.accountRead _ (mem_accountReads_processTransaction hOut)⟩

/-- The list that the builder builds after a body names the beneficiary of the block.

It holds before Spurious Dragon and from Paris, for a body with a transaction.

That transaction pays the beneficiary its priority fee, even 0 wei. -/
theorem applyBody_namesAccount_coinbase {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (hFork : fork < .spuriousDragon ∨ .paris ≤ fork) (hTransactions : block.transactions ≠ [])
    (h : applyBody config env block start = .ok output) :
    output.body.builder.build.NamesAccount env.coinbase := by
  obtain ⟨_, _, -, -, hRuns⟩ := applyBody_covers_transaction h
  -- The first transaction runs, and its run reads the beneficiary.
  obtain ⟨_, _, out, -, -, hOut, hCovers⟩ := hRuns 0 (List.length_pos_iff.mpr hTransactions)
  exact hCovers.build.accountRead _ (coinbase_mem_processTransaction hFork hOut)

/-! ## The list of the block -/

/-- From Glamsterdam, a block that passes the transition commits to the list that its builder built.

The hash in its header is the hash of the list that the builder built after the body.

With the coverage of the body, that list holds what each call touched.

From Hegota the transition is not yet specified, so this holds from Glamsterdam up to Hegota. -/
theorem stateTransition_accessList {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} (hFork : .glamsterdam ≤ fork)
    (h : stateTransition chain block checkSeal = .ok post) :
    ∃ hashes output,
      recentHashes chain.recent = .ok hashes ∧
      applyBody chain.config (blockEnvironment chain.config hashes block.header) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      BlockAccessList.hash output.body.builder.build =
        .ok (block.header.blockAccessListHash hFork) := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨hashes, hHashes, hOutput, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨value, hValue, hHash⟩ := applyBody_accessListHash hOutput hFork
  rw [accessListHash_of_outputChecks hFork run.outputChecksOk] at hValue
  cases hValue
  exact ⟨hashes, run.body.output, hHashes, hOutput, hHash⟩

/-- From Glamsterdam, a block that passes the transition commits to a list that covers its body.

From Hegota the transition is not yet specified, so this holds from Glamsterdam up to Hegota. -/
theorem stateTransition_accessList_covers {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} (hFork : .glamsterdam ≤ fork)
    (h : stateTransition chain block checkSeal = .ok post) :
    ∃ hashes env output body txOutput withdrawn,
      recentHashes chain.recent = .ok hashes ∧
      env = blockEnvironment chain.config hashes block.header ∧
      applyBody chain.config env block ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The hash in its header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.builder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- The body starts from the state after the parent.
      (∃ out mid out',
        systemCall env ⟨chain.state, ∅, ∅, ∅, ∅⟩ BEACON_ROOTS_ADDRESS
          ⟨(block.header.parentBeaconBlockRoot (Nat.le_trans (by decide) hFork)).toArray⟩ =
          .ok out ∧
        (BodyState.init ⟨chain.state, ∅, ∅, ∅, ∅⟩).join out.state = .ok mid ∧
        systemCall env mid.block HISTORY_STORAGE_ADDRESS ⟨block.header.parentHash.toArray⟩ =
          .ok out' ∧
        -- The list covers the beacon roots call there, and the history storage call after it.
        output.body.builder.build.Covers out.state ∧
        output.body.builder.build.Covers out'.state) ∧
      startSystemCalls env block.header.parentHash (.init ⟨chain.state, ∅, ∅, ∅, ∅⟩) = .ok body ∧
      applyTransactions env body block.transactions = .ok txOutput ∧
      -- It covers the run of each transaction, from the body after the transactions before it.
      (∀ i (hi : i < block.transactions.length), ∃ before included out,
        applyTransactions env body (block.transactions.take i) = .ok before ∧
        checkInclusion env.chainId env before.gas (.ofBlock before.block)
          block.transactions[i] = .ok included ∧
        processTransaction env before.block included block.transactions[i] = .ok out ∧
        output.body.builder.build.Covers out.state) ∧
      -- It covers the withdrawals.
      (∃ tx,
        withdrawalState fork txOutput.body.block
          (block.withdrawals (Nat.le_trans (by decide) hFork)) = .ok tx ∧
        (txOutput.body.beginIndex (block.transactions.length + 1)).join tx = .ok withdrawn ∧
        output.body.builder.build.Covers tx) ∧
      -- It then covers each call to a request contract.
      ∀ j (hj : j < (requestContracts fork).length), ∃ mid out,
        ((requestContracts fork).take j).foldlM (readRequest env) (withdrawn, []) = .ok mid ∧
        checkedSystemCall env mid.1.block (requestContracts fork)[j].2 .empty = .ok out ∧
        output.body.builder.build.Covers out.state := by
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
  · obtain ⟨before, included, out, hBefore, hIncluded, hRun, hCoversRun⟩ :=
      (applyTransactions_covers hTx).2 i hi
    exact ⟨before, included, out, hBefore, hIncluded, hRun, (hCoversRun.mono hExt).build⟩
  · obtain ⟨mid, out, hMid, hCall, hCoversCall⟩ := hRequests hPectra j hj
    exact ⟨mid, out, hMid, hCall, hCoversCall.build⟩

/-- From Glamsterdam, a block that passes the transition commits to a list naming each recipient.

A recipient is the address of a withdrawal of the block, of any amount.

From Hegotá the transition is not yet specified, so this holds from Glamsterdam up to Hegotá. -/
theorem stateTransition_accessList_namesAccount_withdrawals {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State} (hFork : .glamsterdam ≤ fork)
    (h : stateTransition chain block checkSeal = .ok post) :
    ∃ hashes output,
      recentHashes chain.recent = .ok hashes ∧
      applyBody chain.config (blockEnvironment chain.config hashes block.header) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The hash in its header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.builder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- That list has an entry for the recipient of each withdrawal.
      ∀ w ∈ block.withdrawals (Nat.le_trans (by decide) hFork),
        output.body.builder.build.NamesAccount w.address := by
  obtain ⟨hashes, output, hHashes, hOutput, hHash⟩ := stateTransition_accessList hFork h
  exact ⟨hashes, output, hHashes, hOutput, hHash, applyBody_namesAccount_withdrawals _ hOutput⟩

/-- From Glamsterdam, a block that passes commits to a list naming each of its system contracts. -/
theorem stateTransition_accessList_namesAccount_systemContracts {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- The block passes the transition, so the fork is before Hegotá, where the transition fails.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The transition reads the recent hashes `hashes`, and the body gives `output`.
    ∃ hashes output,
      -- The recent hashes of the chain.
      recentHashes chain.recent = .ok hashes ∧
      -- The body runs on the state of the chain, in the environment of the header.
      applyBody chain.config (blockEnvironment chain.config hashes block.header) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The hash in its header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.builder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- That list has an entry for each system contract that the block calls.
      ∀ contract ∈ systemContracts fork,
        output.body.builder.build.NamesAccount contract.address := by
  obtain ⟨hashes, output, hHashes, hOutput, hHash⟩ := stateTransition_accessList hFork h
  exact ⟨hashes, output, hHashes, hOutput, hHash, applyBody_namesAccount_systemContracts hOutput⟩

/-- From Glamsterdam, a block that passes the transition commits to a list naming each sender. -/
theorem stateTransition_accessList_namesAccount_senders {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- The block passes the transition, so the fork is before Hegotá, where the transition fails.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The transition reads the recent hashes `hashes`, and the body gives `output`.
    ∃ hashes output,
      -- The recent hashes of the chain.
      recentHashes chain.recent = .ok hashes ∧
      -- The body runs on the state of the chain, in the environment of the header.
      applyBody chain.config (blockEnvironment chain.config hashes block.header) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The hash in its header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.builder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- Each transaction has a sender, as follows.
      ∀ tx ∈ block.transactions, ∃ sender,
        -- The signature of the transaction recovers the address `sender`.
        recoverSender fork tx = .ok sender ∧
        -- That list has an entry for `sender`.
        output.body.builder.build.NamesAccount sender := by
  obtain ⟨hashes, output, hHashes, hOutput, hHash⟩ := stateTransition_accessList hFork h
  exact ⟨hashes, output, hHashes, hOutput, hHash, applyBody_namesAccount_senders hOutput⟩

/-- From Glamsterdam, a block that passes commits to a list naming its beneficiary. -/
theorem stateTransition_accessList_namesAccount_coinbase {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- The block has a transaction, which pays the beneficiary its priority fee, even 0 wei.
    (hTransactions : block.transactions ≠ [])
    -- The block passes the transition, so the fork is before Hegotá, where the transition fails.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The transition reads the recent hashes `hashes`, and the body gives `output`.
    ∃ hashes output,
      -- The recent hashes of the chain.
      recentHashes chain.recent = .ok hashes ∧
      -- The body runs on the state of the chain, in the environment of the header.
      applyBody chain.config (blockEnvironment chain.config hashes block.header) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The hash in its header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.builder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- That list has an entry for the fee recipient of the block.
      output.body.builder.build.NamesAccount block.header.coinbase := by
  obtain ⟨hashes, output, hHashes, hOutput, hHash⟩ := stateTransition_accessList hFork h
  exact ⟨hashes, output, hHashes, hOutput, hHash,
    applyBody_namesAccount_coinbase (.inr (Nat.le_trans (by decide) hFork)) hTransactions hOutput⟩

end EthLib.Execution.Blocks
