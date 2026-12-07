module

public import EthLib.Execution.Proofs.Blocks.AccessListCoverage
public import EthLib.Execution.Proofs.Blocks.SystemCall
public import EthLib.Execution.Proofs.Blocks.Transition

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
  obtain ⟨included, out, hIncluded, hOut, -, -, hJoin⟩ := applyTransaction_eq_ok h
  obtain ⟨hExt, hCovers⟩ := BodyState.join_covers hJoin
  exact ⟨included, out, hIncluded, hOut, hExt, hCovers⟩

/-- A frame transaction that enters the body extends the builder, which then covers its run. -/
theorem applyFrameTransaction_covers {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : FrameTransactions.FrameTransaction}
    (h : applyFrameTransaction (N := Except BlockError) env index before tx = .ok after) :
    ∃ included out,
      checkFrameInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included ∧
      processFrameTransaction fork env included.validation (included.env tx) included.fees
        (baseFeeOf env) (blobGasPriceOf env) included.state = .ok out ∧
      before.body.builder.Extends after.body.builder ∧ after.body.builder.Covers out.state := by
  obtain ⟨included, out, hIncluded, hOut, hJoin, -⟩ := applyFrameTransaction_eq_ok h
  obtain ⟨hExt, hCovers⟩ := BodyState.join_covers hJoin
  exact ⟨included, out, hIncluded, hOut, hExt, hCovers⟩

/-- A transaction of either kind that enters the body extends the builder. -/
theorem applyBodyTransaction_extends {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction}
    (h : applyBodyTransaction env index before tx = .ok after) :
    before.body.builder.Extends after.body.builder := by
  obtain ⟨_, hJoin⟩ := applyBodyTransaction_join h
  exact (BodyState.join_covers hJoin).1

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
    RunCovered env before tx after.body.builder.Covers := by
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
    body.builder.Extends output.body.builder :=
  (applyTransactions_steps
    (fun a b : BodyOutput fork => a.body.builder.Extends b.body.builder)
    (fun _ => Extends.refl _) (fun h h' => h.trans h')
    (fun hStep => applyBodyTransaction_extends hStep) h).1

/-- The builder at the end of the transactions covers the run of each of them.

The transaction at index `i` of the list, from 0, runs after the transactions before it.

That holds for frame transactions too. -/
theorem applyTransactions_covers {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork}
    (h : applyTransactions env body transactions = .ok output) :
    body.builder.Extends output.body.builder ∧
      ∀ i (hi : i < transactions.length), ∃ before,
        applyTransactions env body (transactions.take i) = .ok before ∧
        RunCovered env before transactions[i] output.body.builder.Covers := by
  obtain ⟨hExt, hSteps⟩ := applyTransactions_steps
    (fun a b : BodyOutput fork => a.body.builder.Extends b.body.builder)
    (fun _ => Extends.refl _) (fun h h' => h.trans h')
    (fun hStep => applyBodyTransaction_extends hStep) h
  refine ⟨hExt, fun i hi => ?_⟩
  obtain ⟨before, next, hBefore, hNext, hEnd⟩ := hSteps i hi
  exact ⟨before, hBefore, (applyBodyTransaction_runCovered hNext).mono fun _ h => h.mono hEnd⟩

/-! ## The system calls -/

/-- The system calls at the start of a block extend the builder, which then covers each call.

First come the nonces of EIP-8253, which the builder covers when the block lists accounts.

From Dencun, the beacon roots contract runs on the block state after them.

From Pectra, the history storage contract then runs on the block state after it. -/
theorem startSystemCalls_covers {env : BlockEnvironment fork} {parentHash : Hash32}
    {body0 body' : BodyState} (h : startSystemCalls env parentHash body0 = .ok body') :
    body0.builder.Extends body'.builder ∧ ∃ body, bumpBody env body0 = .ok body ∧
      (env.zeroNonceAccounts.isEmpty = false → ∃ tx,
        bumpNonces fork body0.block env.zeroNonceAccounts = .ok tx ∧ body0.join tx = .ok body ∧
        body'.builder.Covers tx) ∧
      ∀ hDencun : .dencun ≤ fork, ∃ out mid,
        systemCall env body.block body.created BEACON_ROOTS_ADDRESS
          ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ = .ok out ∧
        body.join out.state = .ok mid ∧ body'.builder.Covers out.state ∧
        (.pectra ≤ fork → ∃ out',
          systemCall env mid.block mid.created HISTORY_STORAGE_ADDRESS
            ⟨parentHash.toArray⟩ = .ok out' ∧
          body'.builder.Covers out'.state) := by
  obtain ⟨body, mid, hBump, hFirst, hNoFirst, hSecond, hNoSecond⟩ := startSystemCalls_eq_ok h
  -- The second call, from the body after the first.
  have second : mid.builder.Extends body'.builder ∧
      (.pectra ≤ fork → ∃ out',
        systemCall env mid.block mid.created HISTORY_STORAGE_ADDRESS
          ⟨parentHash.toArray⟩ = .ok out' ∧
        body'.builder.Covers out'.state) := by
    by_cases hPectra : .pectra ≤ fork
    · obtain ⟨out', hOut', hJoin⟩ := hSecond hPectra
      obtain ⟨hExt, hCovers⟩ := BodyState.join_covers hJoin
      exact ⟨hExt, fun _ => ⟨out', hOut', hCovers⟩⟩
    · rw [hNoSecond hPectra]
      exact ⟨Extends.refl _, fun h => absurd h hPectra⟩
  -- The first call, from the body after the nonces.
  have first : body.builder.Extends body'.builder ∧
      ∀ hDencun : .dencun ≤ fork, ∃ out mid,
        systemCall env body.block body.created BEACON_ROOTS_ADDRESS
          ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ = .ok out ∧
        body.join out.state = .ok mid ∧ body'.builder.Covers out.state ∧
        (.pectra ≤ fork → ∃ out',
          systemCall env mid.block mid.created HISTORY_STORAGE_ADDRESS
            ⟨parentHash.toArray⟩ = .ok out' ∧
          body'.builder.Covers out'.state) := by
    by_cases hDencun : .dencun ≤ fork
    · obtain ⟨out, hOut, hJoin⟩ := hFirst hDencun
      obtain ⟨hExt, hCovers⟩ := BodyState.join_covers hJoin
      exact ⟨hExt.trans second.1,
        fun _ => ⟨out, mid, hOut, hJoin, hCovers.mono second.1, second.2⟩⟩
    · obtain rfl := hNoFirst hDencun
      exact ⟨second.1, fun h => absurd h hDencun⟩
  -- The nonces, which join the body as a call of their own when the block lists accounts.
  by_cases hl : env.zeroNonceAccounts.isEmpty = true
  · have hb := bumpBody_of_isEmpty (body := body0) hl
    rw [hb] at hBump
    cases hBump
    exact ⟨first.1, body0, hb, fun hl' => absurd hl (by simp [hl']), first.2⟩
  · have hb : bumpBody env body0 =
        (bumpNonces fork body0.block env.zeroNonceAccounts >>= body0.join) := by
      simp only [bumpBody, hl, Bool.false_eq_true, ↓reduceIte]
    rw [hb] at hBump
    obtain ⟨tx, htx, hJoin⟩ := bind_ok_iff.mp hBump
    obtain ⟨hExt, hCovers⟩ := BodyState.join_covers hJoin
    refine ⟨hExt.trans first.1, body, ?_, fun _ => ⟨tx, htx, hJoin, hCovers.mono first.1⟩, first.2⟩
    rw [hb, htx]
    exact hJoin

/-- The call to one request contract extends the builder, which then covers the call. -/
theorem readRequest_covers {env : BlockEnvironment fork}
    {state state' : BodyState × List ByteArray} {contract : UInt8 × Address}
    (h : readRequest env state contract = .ok state') :
    state.1.builder.Extends state'.1.builder ∧ ∃ out,
      checkedSystemCall env state.1.block state.1.created contract.2 .empty = .ok out ∧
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
        checkedSystemCall env mid.1.block mid.1.created
          (requestContracts fork)[j].2 .empty = .ok out ∧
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
        checkedSystemCall env mid.1.block mid.1.created
          (requestContracts fork)[j].2 .empty = .ok out ∧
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
      -- The nonces of EIP-8253 come first, then the two calls.
      (∃ bumped, bumpBody env (.init state) = .ok bumped ∧
        (env.zeroNonceAccounts.isEmpty = false → ∃ tx,
          bumpNonces fork state env.zeroNonceAccounts = .ok tx ∧
          (BodyState.init state).join tx = .ok bumped ∧ output.body.builder.Covers tx) ∧
        ∀ hDencun : .dencun ≤ fork, ∃ out mid,
          systemCall env bumped.block bumped.created BEACON_ROOTS_ADDRESS
            ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ = .ok out ∧
          bumped.join out.state = .ok mid ∧ output.body.builder.Covers out.state ∧
          (.pectra ≤ fork → ∃ out',
            systemCall env mid.block mid.created HISTORY_STORAGE_ADDRESS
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
        checkedSystemCall env mid.1.block mid.1.created
          (requestContracts fork)[j].2 .empty = .ok out ∧
        output.body.builder.Covers out.state) := by
  obtain ⟨state, body, txOutput, withdrawn, requested, hState, hBody, hTx, hW, hNotW, hRequests,
    -, hBuilder, -⟩ := applyBody_eq_ok h
  obtain ⟨hReqExt, hReqCovers⟩ := blockRequests_covers hRequests
  rw [← hBuilder] at hReqExt hReqCovers
  -- The withdrawals extend the builder after the transactions, and their state is covered.
  have hWExt : txOutput.body.builder.Extends withdrawn.builder := by
    by_cases hShapella : .shapella ≤ fork
    · obtain ⟨tx, -, hJoin⟩ := hW hShapella
      exact (BodyState.join_covers hJoin).1
    · rw [hNotW hShapella]
      exact Extends.refl _
  have hTxExt := hWExt.trans hReqExt
  obtain ⟨hStartExt, bumped, hBump, hBumpCovers, hStart⟩ := startSystemCalls_covers hBody
  have hBodyExt := (applyTransactions_extends hTx).trans hTxExt
  refine ⟨state, body, txOutput, withdrawn, hState, hBody, hStartExt.trans hBodyExt,
    ⟨bumped, hBump, fun hl => ?_, fun hDencun => ?_⟩, hTx, hTxExt, fun hS => ?_, hNotW,
    hReqCovers⟩
  · obtain ⟨tx, htx, hJoin, hCovers⟩ := hBumpCovers hl
    exact ⟨tx, htx, hJoin, hCovers.mono hBodyExt⟩
  · obtain ⟨out, mid, hOut, hMid, hCovers, hSecond⟩ := hStart hDencun
    refine ⟨out, mid, hOut, hMid, hCovers.mono hBodyExt, fun hPectra => ?_⟩
    obtain ⟨out', hOut', hCovers'⟩ := hSecond hPectra
    exact ⟨out', hOut', hCovers'.mono hBodyExt⟩
  · obtain ⟨tx, hTxState, hJoin⟩ := hW hS
    exact ⟨tx, hTxState, hJoin, (BodyState.join_covers hJoin).2.mono hReqExt⟩

/-- The builder at the end of a body covers the run of each of its transactions.

The transaction at index `i` of the list, from 0, runs after the transactions before it.

That holds for frame transactions too. -/
theorem applyBody_covers_transaction {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (h : applyBody config env block start = .ok output) :
    ∃ state body,
      daoTransfer config fork block.header.number start = .ok state ∧
      startSystemCalls env block.header.parentHash (.init state) = .ok body ∧
      ∀ i (hi : i < block.transactions.length), ∃ before,
        applyTransactions env body (block.transactions.take i) = .ok before ∧
        RunCovered env before block.transactions[i] output.body.builder.Covers := by
  obtain ⟨state, body, txOutput, -, hState, hBody, -, -, hTx, hExt, -⟩ := applyBody_covers h
  refine ⟨state, body, hState, hBody, fun i hi => ?_⟩
  obtain ⟨before, hBefore, hCovers⟩ := (applyTransactions_covers hTx).2 i hi
  exact ⟨before, hBefore, hCovers.mono fun _ h => h.mono hExt⟩

/-! ## The list of the block -/

/-- From Glamsterdam, a block that passes the transition commits to the list that its builder built.

The hash in its header is the hash of the list that the builder built after the body.

With the coverage of the body, that list holds what each call touched. -/
theorem stateTransition_accessList {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} (hFork : .glamsterdam ≤ fork)
    (h : stateTransition chain block checkSeal = .ok post) :
    ∃ hashes output,
      recentHashes chain.recent = .ok hashes ∧
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          chain.parentFork) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      BlockAccessList.hash output.body.builder.build =
        .ok (block.header.blockAccessListHash hFork) := by
  obtain ⟨-, -, hashes, output, _, hHashes, hOutput, -, hChecks, -⟩ := stateTransition_eq_ok h
  obtain ⟨value, hValue, hHash⟩ := applyBody_accessListHash hOutput hFork
  rw [accessListHash_of_outputChecks hFork hChecks] at hValue
  cases hValue
  exact ⟨hashes, output, hHashes, hOutput, hHash⟩

/-- From Glamsterdam, a block that passes the transition commits to a list that covers its body.

Its transactions are covered, frame transactions included. -/
theorem stateTransition_accessList_covers {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} (hFork : .glamsterdam ≤ fork)
    (h : stateTransition chain block checkSeal = .ok post) :
    ∃ hashes env output body txOutput withdrawn,
      recentHashes chain.recent = .ok hashes ∧
      env = blockEnvironment chain.config hashes block.header chain.parentFork ∧
      applyBody chain.config env block ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The hash in its header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.builder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- The body starts from the state after the parent, with the nonces of EIP-8253 first.
      (∃ bumped out mid out',
        bumpBody env (.init ⟨chain.state, ∅, ∅, ∅, ∅⟩) = .ok bumped ∧
        -- The list covers the nonces, when the block lists accounts.
        (env.zeroNonceAccounts.isEmpty = false → ∃ tx,
          bumpNonces fork ⟨chain.state, ∅, ∅, ∅, ∅⟩ env.zeroNonceAccounts = .ok tx ∧
          (BodyState.init ⟨chain.state, ∅, ∅, ∅, ∅⟩).join tx = .ok bumped ∧
          output.body.builder.build.Covers tx) ∧
        systemCall env bumped.block bumped.created BEACON_ROOTS_ADDRESS
          ⟨(block.header.parentBeaconBlockRoot (Nat.le_trans (by decide) hFork)).toArray⟩ =
          .ok out ∧
        bumped.join out.state = .ok mid ∧
        systemCall env mid.block mid.created HISTORY_STORAGE_ADDRESS
          ⟨block.header.parentHash.toArray⟩ =
          .ok out' ∧
        -- The list covers the beacon roots call there, and the history storage call after it.
        output.body.builder.build.Covers out.state ∧
        output.body.builder.build.Covers out'.state) ∧
      startSystemCalls env block.header.parentHash (.init ⟨chain.state, ∅, ∅, ∅, ∅⟩) = .ok body ∧
      applyTransactions env body block.transactions = .ok txOutput ∧
      -- It covers the run of each transaction, from the body after the transactions before it.
      --
      -- That holds for frame transactions too.
      (∀ i (hi : i < block.transactions.length), ∃ before,
        applyTransactions env body (block.transactions.take i) = .ok before ∧
        RunCovered env before block.transactions[i] output.body.builder.build.Covers) ∧
      -- It covers the withdrawals.
      (∃ tx,
        withdrawalState fork txOutput.body.block
          (block.withdrawals (Nat.le_trans (by decide) hFork)) = .ok tx ∧
        (txOutput.body.beginIndex (block.transactions.length + 1)).join tx = .ok withdrawn ∧
        output.body.builder.build.Covers tx) ∧
      -- It then covers each call to a request contract.
      ∀ j (hj : j < (requestContracts fork).length), ∃ mid out,
        ((requestContracts fork).take j).foldlM (readRequest env) (withdrawn, []) = .ok mid ∧
        checkedSystemCall env mid.1.block mid.1.created
          (requestContracts fork)[j].2 .empty = .ok out ∧
        output.body.builder.build.Covers out.state := by
  obtain ⟨hashes, output, hHashes, hOutput, hHash⟩ := stateTransition_accessList hFork h
  have hShapella : Fork.shapella ≤ fork := Nat.le_trans (by decide) hFork
  have hDencun : Fork.dencun ≤ fork := Nat.le_trans (by decide) hFork
  have hPectra : Fork.pectra ≤ fork := Nat.le_trans (by decide) hFork
  obtain ⟨state, body, txOutput, withdrawn, hState, hBody, -, ⟨bumped, hBump, hBumpCovers, hStart⟩,
    hTx, hExt, hWithdrawn, -, hRequests⟩ := applyBody_covers hOutput
  -- The DAO transfer runs only before Paris, so the body starts from the state after the parent.
  rw [daoTransfer_of_paris_le (Nat.le_trans (by decide) hFork)] at hState
  cases hState
  obtain ⟨out, mid, hOut, hMid, hCovers, hSecond⟩ := hStart hDencun
  obtain ⟨out', hOut', hCovers'⟩ := hSecond hPectra
  obtain ⟨tx, hTxState, hJoin, hCoversTx⟩ := hWithdrawn hShapella
  -- The list of a builder that covers a call covers that call too.
  refine ⟨hashes, _, output, body, txOutput, withdrawn, hHashes, rfl, hOutput, hHash,
    ⟨bumped, out, mid, out', hBump, fun hl => ?_, hOut, hMid, hOut', hCovers.build,
      hCovers'.build⟩, hBody, hTx, fun i hi => ?_, ⟨tx, hTxState, hJoin, hCoversTx.build⟩,
    fun j hj => ?_⟩
  · obtain ⟨tx, htx, hJoin, hCovers⟩ := hBumpCovers hl
    exact ⟨tx, htx, hJoin, hCovers.build⟩
  · obtain ⟨before, hBefore, hCoversRun⟩ := (applyTransactions_covers hTx).2 i hi
    exact ⟨before, hBefore, hCoversRun.mono fun _ h => (h.mono hExt).build⟩
  · obtain ⟨mid, out, hMid, hCall, hCoversCall⟩ := hRequests hPectra j hj
    exact ⟨mid, out, hMid, hCall, hCoversCall.build⟩

end EthLib.Execution.Blocks
