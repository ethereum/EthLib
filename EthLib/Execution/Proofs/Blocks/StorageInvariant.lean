module

public import EthLib.Execution.Proofs.Blocks.Reaches
public import EthLib.Execution.Proofs.Blocks.SystemCall
public import EthLib.Execution.Proofs.Transactions.StorageInvariant
public import EthLib.Execution.Proofs.Blocks.Unfold

/-!
# Proofs: an invariant of the storage of a contract holds in every state that a chain reaches

Take an account that holds a given code, and an invariant of its storage.

From Cancun, if each call that runs that code there keeps the invariant, every block keeps it.

So the invariant holds in every state that a chain reaches through such blocks.

No system call and no transaction may output or set another code with the hash of the given code.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState State TransactionState)
open EthLib.Execution.State.TransactionState
open EthLib.Execution.Transactions

variable {fork : Fork} {address : Address} {code : ByteArray} {Inv : (Bytes32 → U256) → Prop}

/-- A state that reads as a state with the account and the invariant at `address` has them too. -/
theorem goodAt_of_readsAs {tx S : TransactionState}
    (h : GoodAt address code Inv S) (reads : TransactionState.ReadsAs tx S) :
    GoodAt address code Inv tx :=
  h.of_keepsAt (.of_eq (by simp only [getAccount, (reads.1 address List.not_mem_nil).1])
    reads.2 (funext (reads.1 address List.not_mem_nil).2.1))

/-! ## The steps of a block outside its messages -/

/-- A state that joins its block keeps the account and the invariant at `address`. -/
theorem goodAt_incorporate {tx : TransactionState} (h : GoodAt address code Inv tx) :
    GoodAt address code Inv (.ofBlock tx.incorporateTxIntoBlock.blockState) := by
  have hacc : (TransactionState.ofBlock tx.incorporateTxIntoBlock.blockState).getAccount address =
      tx.getAccount address := by
    simp only [getAccount]
    exact congrArg (fun o => Option.getD o State.EMPTY_ACCOUNT)
      (getAccountOptional_incorporateTxIntoBlock tx address)
  obtain ⟨⟨hhash, hcode⟩, hinv⟩ := h
  refine ⟨⟨by rw [hacc]; exact hhash, (getCode_incorporateTxIntoBlock tx _).trans hcode⟩, ?_⟩
  rw [show (TransactionState.ofBlock tx.incorporateTxIntoBlock.blockState).getStorage address =
    tx.getStorage address from funext (getStorage_incorporateTxIntoBlock tx address)]
  exact hinv

/-- A state that joins a body keeps the account and the invariant at `address`. -/
theorem goodAt_joinCall {body body' : BodyState} {tx : TransactionState}
    (h : GoodAt address code Inv tx) (hj : body.joinCall tx = .ok body') :
    GoodAt address code Inv (.ofBlock body'.blockState) := by
  unfold BodyState.joinCall at hj
  obtain ⟨builder, -, hj⟩ := bind_ok_iff.mp hj
  cases hj
  exact goodAt_incorporate h

/-- A step on a block, run as a transaction of its own, keeps the account at `address`.

The step must keep the account that holds `code`. -/
theorem goodAt_runAsTransaction {block block' : BlockState}
    {step : TransactionState → Except State.StateError TransactionState}
    (keeps : ∀ tx tx', step tx = .ok tx' → KeepsAt address code tx tx')
    (h : runAsTransaction block step = .ok block')
    (good : GoodAt address code Inv (.ofBlock block)) :
    GoodAt address code Inv (.ofBlock block') := by
  obtain ⟨tx, htx, rfl⟩ := runAsTransaction_eq_ok h
  exact goodAt_incorporate (good.of_keepsAt (keeps _ _ htx))

/-- New ether at each of a list of addresses keeps the account that holds `code`. -/
theorem keepsAt_foldlM_createEther (hyp : CodeHyp code) {β : Type} (f : β → Address)
    (g : β → U256) : ∀ {l : List β} {tx tx' : TransactionState},
      l.foldlM (fun tx b => tx.createEther fork (f b) (g b)) tx = .ok tx' →
      KeepsAt address code tx tx' :=
  fun {_ _ _} => foldlM_ok_rel (KeepsAt address code) KeepsAt.refl KeepsAt.trans
    (fun _ _ _ h => keepsAt_createEther hyp h)

/-- The rewards of a block keep the account that holds `code`. -/
theorem keepsAt_payRewards (hyp : CodeHyp code) {tx tx' : TransactionState} {coinbase : Address}
    {number : Nat} {ommers : List (Address × Nat)}
    (h : payRewards fork tx coinbase number ommers = .ok tx') :
    KeepsAt address code tx tx' := by
  unfold payRewards at h
  split at h
  · cases h
    exact .refl _
  · obtain ⟨mid, hmid, h⟩ := bind_ok_iff.mp h
    exact (keepsAt_createEther hyp hmid).trans (keepsAt_foldlM_createEther hyp _ _ h)

/-- The DAO transfer keeps the account that holds `code`. -/
theorem keepsAt_applyDaoFork (hyp : CodeHyp code) {tx tx' : TransactionState}
    (h : applyDaoFork fork tx = .ok tx') : KeepsAt address code tx tx' := by
  unfold applyDaoFork at h
  exact foldlM_ok_rel (KeepsAt address code) KeepsAt.refl KeepsAt.trans
    (fun _ _ _ hstep => keepsAt_moveEther hyp hstep) h

/-! ## The messages of a block -/

variable (code) in
/-- A system call outputs or sets no code that collides with `code`.

It runs with the gas meter of its fork. -/
def SystemCallApart (env : BlockEnvironment fork) (block : BlockState) (target : Address)
    (data : ByteArray) : Prop :=
  (fork < .glamsterdam → CallApart (Meter := Nat) code env.chainId.toNat
    (systemMessage env target data) (.ofBlock block) (systemSubstate env target) [] ∅) ∧
  (.glamsterdam ≤ fork → CallApart (Meter := StateGasMeter) code env.chainId.toNat
    (systemMessage env target data) (.ofBlock block) (systemSubstate env target) [] ∅)

/-- A system call keeps the invariant and the account at `address`.

Each call that runs `code` at `address` must keep them, with the gas meter of the fork.

The call must output or set no code that collides with `code`. -/
theorem goodAt_systemCall (hyp : CodeHyp code)
    (frames : fork < .glamsterdam → FramesKeepCode address code fork Nat Inv)
    (framesState : .glamsterdam ≤ fork → FramesKeepCode address code fork StateGasMeter Inv)
    {env : BlockEnvironment fork} {block : BlockState} {target : Address} {data : ByteArray}
    {out : SystemCallOutput} (h : systemCall env block target data = .ok out)
    (apart : SystemCallApart code env block target data)
    (good : GoodAt address code Inv (.ofBlock block)) : GoodAt address code Inv out.postState := by
  -- The message of the call runs at its target.
  have recipient : ∀ to, (systemMessage env target data).target = some to →
      to = (systemMessage env target data).currentTarget := fun _ hto => (Option.some.inj hto).symm
  -- It is a call, so it creates nothing.
  have creates : (systemMessage env target data).target = none →
      (systemMessage env target data).codeAddress = none := fun hnone => by
    simp [systemMessage] at hnone
  -- A system call starts from the block, where no account is created yet.
  have fresh : address ∉ (TransactionState.ofBlock block).createdAccounts := by
    simp [TransactionState.ofBlock]
  rw [systemCall_unfold] at h
  dsimp only at h
  split at h
  · rename_i hglam
    obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact (goodAt_processMessageCall hyp (framesState hglam) recipient creates hcall
      (apart.2 hglam) good fresh).1
  · rename_i hglam
    obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact (goodAt_processMessageCall hyp (frames (Nat.lt_of_not_le hglam)) recipient creates hcall
      (apart.1 (Nat.lt_of_not_le hglam)) good fresh).1

/-- Each storage word equals the value given by the function. -/
def StorageMatches (read : U256 → U256) (storage : Bytes32 → U256) : Prop :=
  ∀ s, storage (U256.toBeBytes s) = read s

/-! ## Frame conditions with the gas meter of the fork

[EIP-8037][gas] gives each system message a separate reservoir for 16 new slots.

[gas]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#system-contracts-and-system-transactions
-/

section

variable (P : (Meter : Type) → [GasMeter Meter] → Evm fork Meter → Prop)

/-- Every frame of the system message meets the condition under the meter of the fork. -/
def SystemCallAll (env : BlockEnvironment fork) (b : BlockState) (target : Address)
    (data : ByteArray) : Prop :=
  withForkMeter fork fun Meter =>
    CallAll (P Meter) env.chainId.toNat (systemMessage env target data) (.ofBlock b)
      (systemSubstate env target) [] ∅

/-- Every frame of the transaction meets the condition under the meter of the fork. -/
def TransactionAllAtFork (env : BlockEnvironment fork) (b : BlockState) (included : Included)
    (t : Transaction) (out : TransactionOutput) : Prop :=
  withForkMeter fork fun Meter => TransactionAll Meter (P Meter) env b included t out

variable {P}
  -- The code names no delegate and its hash differs from the empty code hash.
  (hyp : CodeHyp code)
  -- Before Glamsterdam, each frame that meets the condition preserves the invariant.
  (frames : fork < .glamsterdam →
    FramesKeepCodeOn address code fork Nat Inv (fun e => ¬Collides code e.output ∧ P Nat e))
  -- From Glamsterdam, so does each frame under the state gas meter.
  (framesState : .glamsterdam ≤ fork →
    FramesKeepCodeOn address code fork StateGasMeter Inv
      (fun e => ¬Collides code e.output ∧ P StateGasMeter e))

include hyp frames framesState

/-- A system call whose frames meet a condition keeps the invariant. -/
theorem goodAt_systemCall_of_all
    -- The block state, target, input and output.
    {env : BlockEnvironment fork} {b : BlockState} {target : Address} {data : ByteArray}
    {out : SystemCallOutput}
    -- The system call returns this output.
    (h : systemCall env b target data = .ok out)
    -- No frame produces a code that collides.
    (apart : SystemCallApart code env b target data)
    -- Every frame meets the condition, under the meter of the fork.
    (only : SystemCallAll P env b target data)
    -- The account holds the code and meets the invariant.
    (good : GoodAt address code Inv (.ofBlock b)) :
    -- Both facts still hold after the call.
    GoodAt address code Inv out.postState := by
  unfold SystemCallAll withForkMeter at only
  rw [systemCall_unfold] at h
  dsimp only at h
  split at h
  · rename_i late
    rw [ite_eq_left late] at only
    obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    refine (goodAt_processMessageCall_of_all hyp (framesState late) (fun _ he => he.1)
      (fun _ ht => (Option.some.inj ht).symm) (by simp [systemMessage]) hcall
      (apart.2 late).1 ?_ good (by simp [TransactionState.ofBlock])).1
    exact fun first hf e hr => ⟨(apart.2 late).2 first hf e hr, only first hf e hr⟩
  · rename_i early
    rw [ite_eq_right early] at only
    have counter := Nat.lt_of_not_le early
    obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    refine (goodAt_processMessageCall_of_all hyp (frames counter) (fun _ he => he.1)
      (fun _ ht => (Option.some.inj ht).symm) (by simp [systemMessage]) hcall
      (apart.1 counter).1 ?_ good (by simp [TransactionState.ofBlock])).1
    exact fun first hf e hr => ⟨(apart.1 counter).2 first hf e hr, only first hf e hr⟩

/-- From Dencun, a transaction whose frames meet a condition keeps the invariant. -/
theorem goodAt_processTransaction_of_all
    -- From Dencun, the transaction deletes only accounts it created.
    (active : .dencun ≤ fork)
    -- The block state, inclusion, transaction and output.
    {env : BlockEnvironment fork} {b : BlockState} {included : Included} {t : Transaction}
    {out : TransactionOutput}
    -- The transaction gives this output.
    (h : processTransaction env b included t = .ok out)
    -- No authorization or frame produces a code that collides.
    (apart : TransactionApart code env b included t out)
    -- Every frame meets the condition, under the meter of the fork.
    (only : TransactionAllAtFork P env b included t out)
    -- The account holds the code and meets the invariant.
    (good : GoodAt address code Inv (.ofBlock b)) :
    -- Both facts still hold after the transaction.
    GoodAt address code Inv out.state := by
  unfold TransactionAllAtFork withForkMeter at only
  by_cases late : .glamsterdam ≤ fork
  · rw [ite_eq_left late] at only
    rw [processTransaction_of_glamsterdam late] at h
    refine goodAt_runTransaction_of_all hyp (framesState late) (fun _ he => he.1)
      active h (apart.2 late).1 ?_ good
    intro _ _ _ _ _ run first hf e hr
    exact ⟨(apart.2 late).2 run first hf e hr, only run first hf e hr⟩
  · rw [ite_eq_right late] at only
    have counter := Nat.lt_of_not_le late
    rw [processTransaction_of_lt_glamsterdam counter] at h
    refine goodAt_runTransaction_of_all hyp (frames counter) (fun _ he => he.1)
      active h (apart.1 counter).1 ?_ good
    intro _ _ _ _ _ run first hf e hr
    exact ⟨(apart.1 counter).2 run first hf e hr, only run first hf e hr⟩

end

/-- Predicates on the calls and transactions of a body, each where the body runs it.

The history call has its own predicate because it writes the parent hash. -/
def BodyChecks (config : ChainConfig) (env : BlockEnvironment fork)
    (block : Block fork Transaction) (start : BlockState)
    (other history : BlockState → Address → ByteArray → Prop)
    (transaction : BlockState → Included → Transaction → TransactionOutput → Prop) : Prop :=
  ∀ state, daoTransfer config fork block.header.number start = .ok state →
    -- From Dencun, the call to the beacon roots contract.
    (∀ hDencun : .dencun ≤ fork, other state BEACON_ROOTS_ADDRESS
      ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩) ∧
    -- From Pectra, the call to the history storage contract, from the body after the first call.
    (∀ mid : BodyState, (∀ hDencun : .dencun ≤ fork, ∃ out,
        systemCall env state BEACON_ROOTS_ADDRESS ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ =
          .ok out ∧ (BodyState.init state).joinCall out.postState = .ok mid) →
      (¬.dencun ≤ fork → mid = .init state) → .pectra ≤ fork →
      history mid.blockState HISTORY_STORAGE_ADDRESS
        ⟨block.header.parentHash.toArray⟩) ∧
    ∀ body, startSystemCalls env block.header.parentHash (.init state) = .ok body →
      -- Each transaction, from the body before it.
      (∀ before item, FoldVisits (fun before (tx, index) => applyTransaction env index before tx)
          { body := body, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := [],
            transactionResults := [] } block.transactions.zipIdx before item →
        ∀ included out,
          checkInclusion env.chainId env before.gas (.ofBlock before.block) item.1 =
            .ok included →
          processTransaction env before.block included item.1 = .ok out →
          transaction before.block included item.1 out) ∧
      -- From Pectra, each call to a request contract, from the body before it.
      ∀ txs withdrawn, applyTransactions env body block.transactions = .ok txs →
        (∀ hShapella : .shapella ≤ fork, ∃ tx,
          withdrawalState fork txs.body.blockState (block.withdrawals hShapella) = .ok tx ∧
          (txs.body.beginBlockAccessIndex
            (UInt32.ofNat (block.transactions.length + 1))).joinCall tx = .ok withdrawn) →
        (¬.shapella ≤ fork → withdrawn = txs.body.beginBlockAccessIndex
          (UInt32.ofNat (block.transactions.length + 1))) →
        .pectra ≤ fork → ∀ before contract,
          FoldVisits (readRequest env) { body := withdrawn, requestLists := [] }
            (requestContracts fork) before contract →
          other before.body.blockState contract.address .empty

variable (code) in
/-- Every system call and transaction of a body outputs or sets no code that collides with `code`.

Each of them runs from the block state where the body runs it. -/
def BodyApart (config : ChainConfig) (env : BlockEnvironment fork)
    (block : Block fork Transaction) (start : BlockState) : Prop :=
  BodyChecks config env block start (SystemCallApart code env) (SystemCallApart code env)
    (TransactionApart code env)

variable (code) in
/-- Every system call and transaction of a block outputs or sets no code that collides with `code`.

Each of them runs where the block, on top of `chain`, runs it. -/
def BlockApart (chain : BlockChain) (block : Block fork Transaction) : Prop :=
  ∀ hashes, recentHashes chain.recent = .ok hashes →
    BodyApart code chain.config (blockEnvironment chain.config hashes block.header) block
      ⟨chain.state, ∅, ∅, ∅, ∅⟩

/-! ## A block -/

/-- An invariant established by the opening calls holds before each transaction of the body. -/
theorem ApplyBodyRun.goodAt_before_transaction
    -- The body runs without overrides.
    {config : ChainConfig} {env : BlockEnvironment fork} {block : Block fork Transaction}
    {start : BlockState} (run : ApplyBodyRun config env block start {})
    -- The body produces no code that collides with the code.
    (apart : BodyApart code config env block start)
    -- Additional conditions at the calls and transactions of this body.
    {other history : BlockState → Address → ByteArray → Prop}
    {tx : BlockState → Included → Transaction → TransactionOutput → Prop}
    (checks : BodyChecks config env block start other history tx)
    -- Each transaction under these conditions keeps the invariant.
    (transaction : ∀ {b included t out}, processTransaction env b included t = .ok out →
      TransactionApart code env b included t out → tx b included t out →
      GoodAt address code Inv (.ofBlock b) → GoodAt address code Inv out.state)
    -- The invariant holds after the opening calls.
    (h₁ : GoodAt address code Inv (.ofBlock run.started.blockState))
    -- The fold of the transactions reaches `before` just before the transaction `item`.
    {before : BodyOutput fork} {item : Transaction × Nat}
    (visits : FoldVisits (fun before (tx, index) => applyTransaction env index before tx)
      { body := run.started, gas := .zero, cumulativeGasUsed := 0, receipts := [], logs := [],
        transactionResults := [] } block.transactions.zipIdx before item) :
    -- The invariant holds in the block state before that transaction.
    GoodAt address code Inv (.ofBlock before.body.blockState) := by
  obtain ⟨hTxApart, -⟩ := (apart run.transferred run.transferredOk).2.2 run.started run.startedOk
  obtain ⟨hTx, -⟩ := (checks run.transferred run.transferredOk).2.2 run.started run.startedOk
  refine invariant_of_foldVisits (fun b : BodyOutput fork => GoodAt address code Inv
    (.ofBlock b.body.blockState)) (fun b item' after inner hb hstep => ?_) h₁ visits
  obtain ⟨t, index⟩ := item'
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps hstep
  exact goodAt_joinCall (transaction txRun.outOk
    (hTxApart b (t, index) inner txRun.included txRun.out txRun.includedOk txRun.outOk)
    (hTx b (t, index) inner txRun.included txRun.out txRun.includedOk txRun.outOk)
    hb) txRun.bodyOk

/-- An invariant set by the opening calls holds after the withdrawals if transactions keep it. -/
theorem ApplyBodyRun.goodAt_withdrawn
    -- The body runs without overrides.
    {config : ChainConfig} {env : BlockEnvironment fork} {block : Block fork Transaction}
    {start : BlockState} (run : ApplyBodyRun config env block start {})
    -- The code names no delegate and has a different hash from empty code.
    (hyp : CodeHyp code)
    -- The body produces no code that collides with it.
    (apart : BodyApart code config env block start)
    -- Additional conditions at the calls and transactions of this body.
    {other history : BlockState → Address → ByteArray → Prop}
    {tx : BlockState → Included → Transaction → TransactionOutput → Prop}
    (checks : BodyChecks config env block start other history tx)
    -- Each transaction under these conditions keeps the invariant.
    (transaction : ∀ {b included t out}, processTransaction env b included t = .ok out →
      TransactionApart code env b included t out → tx b included t out →
      GoodAt address code Inv (.ofBlock b) → GoodAt address code Inv out.state)
    -- The invariant holds after the opening calls.
    (h₁ : GoodAt address code Inv (.ofBlock run.started.blockState)) :
    -- It holds after the withdrawals.
    GoodAt address code Inv (.ofBlock run.withdrawn.blockState) := by
  let P : BlockState → Prop := fun b => GoodAt address code Inv (.ofBlock b)
  obtain ⟨hTxApart, -⟩ := (apart run.transferred run.transferredOk).2.2 run.started run.startedOk
  obtain ⟨hTx, -⟩ := (checks run.transferred run.transferredOk).2.2 run.started run.startedOk
  -- The transactions.
  have h₂ : P run.txs.body.blockState := by
    have hTxs' := run.txsOk
    rw [applyTransactions_unfold] at hTxs'
    refine foldlM_ok_invariant_of_visits (fun before : BodyOutput fork => P before.body.blockState)
      (fun before item after visits hb hstep => ?_) h₁ hTxs'
    obtain ⟨tx, index⟩ := item
    obtain ⟨txRun, rfl⟩ := applyTransaction_steps hstep
    exact goodAt_joinCall (transaction txRun.outOk
      (hTxApart before (tx, index) visits txRun.included txRun.out txRun.includedOk txRun.outOk)
      (hTx before (tx, index) visits txRun.included txRun.out txRun.includedOk txRun.outOk)
      hb) txRun.bodyOk
  -- The withdrawals.
  by_cases hShapella : .shapella ≤ fork
  · obtain ⟨tx, hTx, hJoin⟩ := run.withdrawnOk hShapella
    exact goodAt_joinCall (h₂.of_keepsAt (keepsAt_foldlM_createEther hyp _ _ hTx)) hJoin
  · rw [run.withdrawnBefore hShapella]
    exact h₂

/-- An invariant established by the opening calls persists if transactions and requests keep it. -/
theorem ApplyBodyRun.goodAt_of_started
    -- The body runs without overrides.
    {config : ChainConfig} {env : BlockEnvironment fork} {block : Block fork Transaction}
    {start : BlockState} (run : ApplyBodyRun config env block start {})
    -- The code names no delegate and has a different hash from empty code.
    (hyp : CodeHyp code)
    -- The body produces no code that collides with it.
    (apart : BodyApart code config env block start)
    -- Additional conditions at the calls and transactions of this body.
    {other history : BlockState → Address → ByteArray → Prop}
    {tx : BlockState → Included → Transaction → TransactionOutput → Prop}
    (checks : BodyChecks config env block start other history tx)
    -- Each request call under these conditions keeps the invariant.
    (call : ∀ {b target data out}, GoodAt address code Inv (.ofBlock b) →
      systemCall env b target data = .ok out → SystemCallApart code env b target data →
      other b target data → GoodAt address code Inv out.postState)
    -- Each transaction under these conditions keeps it too.
    (transaction : ∀ {b included t out}, processTransaction env b included t = .ok out →
      TransactionApart code env b included t out → tx b included t out →
      GoodAt address code Inv (.ofBlock b) → GoodAt address code Inv out.state)
    -- The invariant holds after the opening calls.
    (h₁ : GoodAt address code Inv (.ofBlock run.started.blockState)) :
    -- It holds at the end of the body.
    GoodAt address code Inv (.ofBlock run.rewarded) := by
  let P : BlockState → Prop := fun b => GoodAt address code Inv (.ofBlock b)
  obtain ⟨-, hRequestApart⟩ :=
    (apart run.transferred run.transferredOk).2.2 run.started run.startedOk
  obtain ⟨-, hRequest⟩ :=
    (checks run.transferred run.transferredOk).2.2 run.started run.startedOk
  have h₃ : P run.withdrawn.blockState := run.goodAt_withdrawn hyp apart checks transaction h₁
  -- The requests.
  have h₄ : P run.requested.blockState := by
    obtain ⟨hNoPectra, hPectra⟩ := blockRequests_eq_ok run.requestedOk
    by_cases hp : .pectra ≤ fork
    · obtain ⟨_, read, -, hRead, hResult⟩ := hPectra hp
      rw [(RequestsOutput.mk.inj hResult).1]
      refine foldlM_ok_invariant_of_visits (fun s : RequestsOutput => P s.body.blockState)
        (fun s contract s' visits hs hstep => ?_) h₃ hRead
      obtain ⟨out, hOut, hJoin, -⟩ := readRequest_eq_ok hstep
      exact goodAt_joinCall (call hs (checkedSystemCall_ok hOut).2.1
        (hRequestApart run.txs run.withdrawn run.txsOk run.withdrawnOk run.withdrawnBefore hp s
          contract visits)
        (hRequest run.txs run.withdrawn run.txsOk run.withdrawnOk run.withdrawnBefore hp s
          contract visits)) hJoin
    · rw [(RequestsOutput.mk.inj (hNoPectra hp)).1]
      exact h₃
  -- The rewards.
  exact goodAt_runAsTransaction (fun _ _ => keepsAt_payRewards hyp) run.rewardedOk h₄

/-- Applying the changes of a block preserves the code and its storage invariant. -/
theorem goodAt_applyChanges {b : BlockState} (good : GoodAt address code Inv (.ofBlock b)) :
    GoodAt address code Inv (.ofBlock
      { preState := b.applyChanges, accountWrites := ∅,
        storageWrites := ∅, codeWrites := ∅, storageClears := ∅ }) := by
  obtain ⟨⟨hhash, hcode⟩, hinv⟩ := good
  have hacc := State.BlockState.getAccount_applyChanges b address
  refine ⟨⟨by rw [hacc]; exact hhash, ?_⟩, ?_⟩
  · have e : (TransactionState.ofBlock ⟨b.applyChanges, ∅, ∅, ∅, ∅⟩).getCode
        (Cryptography.Hash.Keccak.keccak256 code) =
          b.applyChanges.getCode (Cryptography.Hash.Keccak.keccak256 code) := by
      simp only [TransactionState.getCode, TransactionState.ofBlock]
      split
      · rename_i empty
        simp [State.getCode, empty]
      · rfl
    rw [e]
    exact (State.BlockState.getCode_applyChanges _ _).trans hcode
  · have hs : (TransactionState.ofBlock ⟨b.applyChanges, ∅, ∅, ∅, ∅⟩).getStorage
        address = (TransactionState.ofBlock b).getStorage address := by
      funext key
      refine Eq.trans ?_ (State.BlockState.getStorage_applyChanges _ _ _)
      simp [TransactionState.getStorage, TransactionState.ofBlock, State.StorageMap.slot]
    rw [hs]
    exact hinv

/-- The body of a block keeps the invariant and the account at `address`, call by call.

Each system call and each transaction that meets its condition must keep them.

No system call and no transaction of the body may output or set a code that collides with `code`. -/
theorem goodAt_applyBody_of_checks
    -- The hash of `code` is not that of the empty code, and `code` names no delegate.
    (hyp : CodeHyp code)
    -- The body runs to the output `output`.
    {config : ChainConfig} {env : BlockEnvironment fork} {block : Block fork Transaction}
    {start : BlockState} {output : BlockOutput fork}
    (h : applyBody config env block start = .ok output)
    -- The body produces no code that collides with the code.
    (apart : BodyApart code config env block start)
    -- Additional conditions at the calls and transactions of this body.
    {other history : BlockState → Address → ByteArray → Prop}
    {tx : BlockState → Included → Transaction → TransactionOutput → Prop}
    (checks : BodyChecks config env block start other history tx)
    -- Each system call other than the history call keeps the invariant under its condition.
    (call : ∀ {b target data out}, GoodAt address code Inv (.ofBlock b) →
      systemCall env b target data = .ok out → SystemCallApart code env b target data →
      other b target data → GoodAt address code Inv out.postState)
    -- So does the history call.
    (historyCall : ∀ {b target data out}, GoodAt address code Inv (.ofBlock b) →
      systemCall env b target data = .ok out → SystemCallApart code env b target data →
      history b target data → GoodAt address code Inv out.postState)
    -- Each transaction keeps it under its condition.
    (transaction : ∀ {b included t out}, processTransaction env b included t = .ok out →
      TransactionApart code env b included t out → tx b included t out →
      GoodAt address code Inv (.ofBlock b) → GoodAt address code Inv out.state)
    -- The invariant holds at the start of the body.
    (good : GoodAt address code Inv (.ofBlock start)) :
    -- It holds at the end of the body.
    GoodAt address code Inv (.ofBlock output.block) := by
  let P : BlockState → Prop := fun b => GoodAt address code Inv (.ofBlock b)
  obtain ⟨run, rfl⟩ := applyBody_steps h
  obtain ⟨hBeacon, hHistory, -⟩ := apart run.transferred run.transferredOk
  obtain ⟨cBeacon, cHistory, -⟩ := checks run.transferred run.transferredOk
  -- The DAO transfer.
  have h₀ : P run.transferred := by
    have hState := run.transferredOk
    unfold daoTransfer at hState
    split at hState
    · exact goodAt_runAsTransaction (fun _ _ => keepsAt_applyDaoFork hyp) hState good
    · -- With no transfer the block state is the one at the start.
      rw [← (Except.ok.inj hState : start = run.transferred)]
      exact good
  -- The system calls at the start.
  have h₁ : P run.started.blockState := by
    obtain ⟨mid, hFirst, hNoFirst, hSecond, hNoSecond⟩ := startSystemCalls_eq_ok run.startedOk
    have hmid : P mid.blockState := by
      by_cases hDencun : .dencun ≤ fork
      · obtain ⟨out, hOut, hJoin⟩ := hFirst hDencun
        exact goodAt_joinCall (call h₀ hOut (hBeacon hDencun) (cBeacon hDencun)) hJoin
      · rw [hNoFirst hDencun]
        exact h₀
    by_cases hPectra : .pectra ≤ fork
    · obtain ⟨out, hOut, hJoin⟩ := hSecond hPectra
      exact goodAt_joinCall (historyCall hmid hOut (hHistory mid hFirst hNoFirst hPectra)
        (cHistory mid hFirst hNoFirst hPectra)) hJoin
    · rw [hNoSecond hPectra]
      exact hmid
  exact run.goodAt_of_started hyp apart checks call transaction h₁

section Block

variable (hyp : CodeHyp code) (hfork : .dencun ≤ fork)
  (frames : fork < .glamsterdam → FramesKeepCode address code fork Nat Inv)
  (framesState : .glamsterdam ≤ fork → FramesKeepCode address code fork StateGasMeter Inv)
include hyp hfork frames framesState

/-- From Cancun, the body of a block keeps the invariant and the account at `address`.

Each call that runs `code` at `address` must keep them, with the gas meter of the fork.

No system call and no transaction of the body may output or set a code that collides with `code`. -/
theorem goodAt_applyBody {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (h : applyBody config env block start = .ok output)
    (apart : BodyApart code config env block start)
    (good : GoodAt address code Inv (.ofBlock start)) :
    GoodAt address code Inv (.ofBlock output.block) :=
  goodAt_applyBody_of_checks hyp h apart apart
    (fun hb hout hapart _ => goodAt_systemCall hyp frames framesState hout hapart hb)
    (fun hb hout hapart _ => goodAt_systemCall hyp frames framesState hout hapart hb)
    (fun htx ha _ => goodAt_processTransaction hyp hfork frames framesState htx ha) good

/-- From Cancun, a block that passes its transition keeps the invariant and the account.

Each call that runs `code` at `address` must keep them, with the gas meter of the fork.

No system call and no transaction of the block may output or set a code that collides. -/
theorem goodAt_stateTransition {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} (h : stateTransition chain block checkSeal = .ok post)
    (apart : BlockApart code chain block)
    (good : GoodAt address code Inv (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩)) :
    GoodAt address code Inv (.ofBlock ⟨post, ∅, ∅, ∅, ∅⟩) := by
  obtain ⟨run, rfl⟩ := stateTransition_steps h
  obtain ⟨hashes, hhashes, hbody, -⟩ := runBody_eq_ok.mp run.bodyOk
  -- The state after the block is the state that the output of its body gives.
  dsimp only [StateTransitionRun.result, BodyResult.postState]
  -- Name the output of the body, as the rest of the proof reads it.
  generalize run.body.output = output at hbody ⊢
  exact goodAt_applyChanges
    (goodAt_applyBody hyp hfork frames framesState hbody (apart hashes hhashes) good)

end Block

/-! ## Every state that a chain reaches -/

/-- An invariant of the storage of a contract holds in every state that a chain reaches. -/
theorem BlockChain.Reaches.goodAt
    -- The hash of `code` is not that of the empty code, and `code` names no delegate.
    (hyp : CodeHyp code)
    {allowed : BlockChain → (fork : Fork) → Block fork Transaction → Prop}
    -- Each block that the chain takes runs at a fork from Cancun on.
    (hforks : ∀ chain fork block, allowed chain fork block → .dencun ≤ fork)
    -- Before Glamsterdam, each call that runs `code` at `address` keeps the invariant.
    (frames : ∀ chain fork block, allowed chain fork block → fork < .glamsterdam →
      FramesKeepCode address code fork Nat Inv)
    -- From Glamsterdam, with the meter of state gas, each such call keeps the invariant too.
    (framesState : ∀ chain fork block, allowed chain fork block → .glamsterdam ≤ fork →
      FramesKeepCode address code fork StateGasMeter Inv)
    -- No system call and no transaction of the block stores a code that collides with `code`.
    (apart : ∀ chain fork block, allowed chain fork block → BlockApart code chain block)
    {chain chain' : BlockChain}
    -- The chain `chain` reaches `chain'` by blocks that `allowed` admits.
    (reaches : chain.Reaches allowed chain')
    -- Where the chain starts, the account at `address` holds `code` and its storage meets `Inv`.
    (start : GoodAt address code Inv (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩)) :
    -- In the state of `chain'`, the account at `address` holds `code` and its storage meets `Inv`.
    GoodAt address code Inv (.ofBlock ⟨chain'.state, ∅, ∅, ∅, ∅⟩) :=
  reaches.invariant (P := fun state => GoodAt address code Inv (.ofBlock ⟨state, ∅, ∅, ∅, ∅⟩))
    (fun hallowed transition good => goodAt_stateTransition hyp (hforks _ _ _ hallowed)
      (frames _ _ _ hallowed) (framesState _ _ _ hallowed) transition (apart _ _ _ hallowed) good)
    start

end EthLib.Execution.Blocks
