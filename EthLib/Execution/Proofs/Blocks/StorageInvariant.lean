module

public import EthLib.Execution.Proofs.Blocks.Reaches
public import EthLib.Execution.Proofs.Blocks.SystemCall
public import EthLib.Execution.Proofs.Transactions.FrameStorageInvariant
public import EthLib.Execution.Proofs.Transactions.StorageInvariant
public import EthLib.Execution.Proofs.Blocks.Unfold
import EthLib.Execution.Proofs.Transactions.FrameInclusion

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

The call must output or set no code that collides with `code`.

From Hegotá, no indicator of EIP-7851 may collide with `code`. -/
theorem goodAt_systemCall
    -- The hash of `code` is not that of the empty code, and `code` names no delegate.
    (hyp : CodeHyp code)
    -- From Hegotá, no delegation indicator collides with `code`.
    (indicators : .hegota ≤ fork → IndicatorsApartFrom code)
    -- Before Glamsterdam, each call that runs `code` at `address` keeps `Inv` and the code.
    (frames : fork < .glamsterdam → FramesKeepCode address code fork Nat Inv)
    -- From Glamsterdam, each such call keeps them too, with the meter of state gas.
    (framesState : .glamsterdam ≤ fork → FramesKeepCode address code fork StateGasMeter Inv)
    {env : BlockEnvironment fork} {block : BlockState} {target : Address} {data : ByteArray}
    -- The system call to `target` runs from the block state `block` and gives `out`.
    {out : SystemCallOutput} (h : systemCall env block target data = .ok out)
    -- The call outputs or sets no code that collides with `code`.
    (apart : SystemCallApart code env block target data)
    -- Before the call, the storage of `address` meets `Inv` and the account holds `code`.
    (good : GoodAt address code Inv (.ofBlock block)) :
    -- After the call, they still hold.
    GoodAt address code Inv out.postState := by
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
    exact (goodAt_processMessageCall hyp indicators (framesState hglam) recipient
      creates hcall (apart.2 hglam) good fresh rfl).1
  · rename_i hglam
    obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact (goodAt_processMessageCall hyp indicators (frames (Nat.lt_of_not_le hglam))
      recipient creates hcall (apart.1 (Nat.lt_of_not_le hglam)) good fresh rfl).1

variable (code) in
/-- Every system call and transaction of a body outputs or sets no code that collides with `code`.

Each of them runs from the block state where the body runs it. -/
def BodyApart (config : ChainConfig) (env : BlockEnvironment fork)
    (block : Block fork Transaction) (start : BlockState) : Prop :=
  ∀ state, daoTransfer config fork block.header.number start = .ok state →
    -- From Dencun, the call to the beacon roots contract.
    (∀ hDencun : .dencun ≤ fork, SystemCallApart code env state BEACON_ROOTS_ADDRESS
      ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩) ∧
    -- From Pectra, the call to the history storage contract, from the body after the first call.
    (∀ mid : BodyState, (∀ hDencun : .dencun ≤ fork, ∃ out,
        systemCall env state BEACON_ROOTS_ADDRESS ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ =
          .ok out ∧ (BodyState.init state).joinCall out.postState = .ok mid) →
      (¬.dencun ≤ fork → mid = .init state) → .pectra ≤ fork →
      SystemCallApart code env mid.blockState HISTORY_STORAGE_ADDRESS
        ⟨block.header.parentHash.toArray⟩) ∧
    ∀ body, startSystemCalls env block.header.parentHash (.init state) = .ok body →
      -- Each transaction, from the body before it.
      (∀ before item,
        FoldVisits (fun before (tx, index) => applyBodyTransaction env index before tx)
          ⟨body, .zero, 0, [], [], []⟩ block.transactions.zipIdx before item →
        ∀ included out,
          checkInclusion env.chainId env before.gas (.ofBlock before.block) item.1 =
            .ok included →
          processTransaction env before.block included item.1 = .ok out →
          TransactionApart code env before.block included item.1 out) ∧
      -- From Hegotá, each frame transaction, from the body before it.
      (∀ before item,
        FoldVisits (fun before (tx, index) => applyBodyTransaction env index before tx)
          ⟨body, .zero, 0, [], [], []⟩ block.transactions.zipIdx before item →
        ∀ frame, item.1 = .frame frame → ∀ included,
          checkFrameInclusion env.chainId env before.gas (.ofBlock before.block) frame =
            .ok included →
          FrameTransactionApart code env (included.env frame) included.fees.gasPrice some
            included.state) ∧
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
          SystemCallApart code env before.body.blockState contract.address .empty

variable (code) in
/-- Every system call and transaction of a block outputs or sets no code that collides with `code`.

Each of them runs where the block, on top of `chain`, runs it. -/
def BlockApart (chain : BlockChain) (block : Block fork Transaction) : Prop :=
  ∀ hashes, recentHashes chain.recent = .ok hashes →
    BodyApart code chain.config (blockEnvironment chain.config hashes block.header
        none chain.verifiers) block
      ⟨chain.state, ∅, ∅, ∅, ∅⟩

/-! ## A block -/

section Block

variable (hyp : CodeHyp code) (hfork : .dencun ≤ fork)
  (frames : fork < .glamsterdam → FramesKeepCode address code fork Nat Inv)
  (framesState : .glamsterdam ≤ fork → FramesKeepCode address code fork StateGasMeter Inv)
  (indicators : .hegota ≤ fork → IndicatorsApartFrom code)
include hyp hfork frames framesState indicators

/-- From Cancun, the body of a block keeps the invariant and the account at `address`.

Each call that runs `code` at `address` must keep them, with the gas meter of the fork.

From Hegotá, the calls of the frames of a frame transaction must keep them too.

Those calls use the gas meter of frames.

No system call and no transaction of the body may output or set a code that collides with `code`.

From Hegotá, no indicator of EIP-7851 may collide with `code`. -/
theorem goodAt_applyBody {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    -- Take a block that holds a frame transaction, from Hegotá.
    --
    -- Each call of a frame of EIP-8141 that runs `code` at `address` keeps the invariant.
    --
    -- It uses the gas meter of frames.
    (framesFrame : .hegota ≤ fork → (∃ frame, .frame frame ∈ block.transactions) →
      FramesKeepCode address code fork FrameGasMeter Inv)
    (h : applyBody config env block start = .ok output)
    (apart : BodyApart code config env block start)
    (good : GoodAt address code Inv (.ofBlock start)) :
    GoodAt address code Inv (.ofBlock output.block) := by
  let P : BlockState → Prop := fun b => GoodAt address code Inv (.ofBlock b)
  have call : ∀ {b : BlockState} {target : Address} {data : ByteArray} {out : SystemCallOutput},
      P b → systemCall env b target data = .ok out → SystemCallApart code env b target data →
        GoodAt address code Inv out.postState :=
    fun hb hout hapart => goodAt_systemCall hyp indicators frames framesState hout hapart hb
  obtain ⟨run, rfl⟩ := applyBody_steps h
  obtain ⟨mid, hFirst, hNoFirst, hSecond, hNoSecond⟩ := startSystemCalls_eq_ok run.startedOk
  obtain ⟨hBeacon, hHistory, hRest⟩ := apart run.transferred run.transferredOk
  obtain ⟨hTxApart, hFrameApart, hRequestApart⟩ := hRest run.started run.startedOk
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
    have hmid : P mid.blockState := by
      by_cases hDencun : .dencun ≤ fork
      · obtain ⟨out, hOut, hJoin⟩ := hFirst hDencun
        exact goodAt_joinCall (call h₀ hOut (hBeacon hDencun)) hJoin
      · rw [hNoFirst hDencun]
        exact h₀
    by_cases hPectra : .pectra ≤ fork
    · obtain ⟨out, hOut, hJoin⟩ := hSecond hPectra
      exact goodAt_joinCall (call hmid hOut (hHistory mid hFirst hNoFirst hPectra)) hJoin
    · rw [hNoSecond hPectra]
      exact hmid
  -- The transactions.
  have h₂ : P run.txs.body.blockState := by
    have hTxs := run.txsOk
    rw [applyTransactions_unfold] at hTxs
    refine foldlM_ok_invariant_of_visits (fun before : BodyOutput fork => P before.body.blockState)
      (fun before item after visits hb hstep => ?_) h₁ hTxs
    obtain ⟨tx, index⟩ := item
    rcases applyBodyTransaction_cases hstep with ⟨-, hstep⟩ | ⟨frame, rfl, hf, hstep⟩
    · obtain ⟨txRun, rfl⟩ := applyTransaction_steps hstep
      exact goodAt_joinCall (goodAt_processTransaction hyp indicators hfork frames framesState
        txRun.outOk (hTxApart before (tx, index) visits txRun.included txRun.out
          txRun.includedOk txRun.outOk) hb) txRun.bodyOk
    · -- A frame transaction runs from the state that its checks read.
      obtain ⟨included, out, hi, ho, hJoin, -⟩ := applyFrameTransaction_eq_ok hstep
      obtain ⟨hw, hp⟩ := checkFrameInclusion_sameWrites hi
      have hmem : Transaction.frame frame ∈ block.transactions := by
        obtain ⟨pre, post, hsplit, -⟩ := visits
        refine List.fst_mem_of_mem_zipIdx (k := 0) (x := (Transaction.frame frame, index)) ?_
        rw [hsplit]
        exact List.mem_append_right _ List.mem_cons_self
      -- A frame transaction starts with no created account.
      have fresh : address ∉ included.state.createdAccounts := by
        rw [Transactions.checkFrameInclusion_createdAccounts hi]
        simp [TransactionState.ofBlock]
      exact goodAt_joinCall (processFrameTransaction_goodAt hyp indicators
        (framesFrame hf ⟨frame, hmem⟩)
        (hFrameApart before (Transaction.frame frame, index) visits frame rfl included hi)
        (hb.of_keepsAt (KeepsAt.of_sameWrites hw hp)) fresh
        (by rw [Transactions.checkFrameInclusion_pendingCode hi]; rfl) ho) hJoin
  -- The withdrawals.
  have h₃ : P run.withdrawn.blockState := by
    by_cases hShapella : .shapella ≤ fork
    · obtain ⟨tx, hTx, hJoin⟩ := run.withdrawnOk hShapella
      exact goodAt_joinCall (h₂.of_keepsAt (keepsAt_foldlM_createEther hyp _ _ hTx)) hJoin
    · rw [run.withdrawnBefore hShapella]
      exact h₂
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
          contract visits)) hJoin
    · rw [(RequestsOutput.mk.inj (hNoPectra hp)).1]
      exact h₃
  -- The rewards.
  exact goodAt_runAsTransaction (fun _ _ => keepsAt_payRewards hyp) run.rewardedOk h₄

/-- From Cancun, a block that passes its transition keeps the invariant and the account.

Each call that runs `code` at `address` must keep them, with the gas meter of the fork.

From Hegotá, the calls of the frames of a frame transaction must keep them too.

Those calls use the gas meter of frames.

No system call and no transaction of the block may output or set a code that collides.

From Hegotá, no indicator of EIP-7851 may collide with `code`. -/
theorem goodAt_stateTransition {chain : BlockChain} {block : Block fork Transaction}
    -- Take a block that holds a frame transaction, from Hegotá.
    --
    -- Each call of a frame of EIP-8141 that runs `code` at `address` keeps the invariant.
    --
    -- It uses the gas meter of frames.
    (framesFrame : .hegota ≤ fork → (∃ frame, .frame frame ∈ block.transactions) →
      FramesKeepCode address code fork FrameGasMeter Inv)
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
  obtain ⟨⟨hhash, hcode⟩, hinv⟩ :=
    goodAt_applyBody hyp hfork frames framesState indicators framesFrame hbody
      (apart hashes hhashes) good
  have hacc := State.BlockState.getAccount_applyChanges output.block address
  refine ⟨⟨by rw [hacc]; exact hhash, ?_⟩, ?_⟩
  · have e : (TransactionState.ofBlock ⟨output.block.applyChanges, ∅, ∅, ∅, ∅⟩).getCode
        (Cryptography.Hash.Keccak.keccak256 code) =
          output.block.applyChanges.getCode (Cryptography.Hash.Keccak.keccak256 code) := by
      simp only [TransactionState.getCode, TransactionState.ofBlock]
      split
      · rename_i empty
        simp [State.getCode, empty]
      · rfl
    rw [e]
    exact (State.BlockState.getCode_applyChanges _ _).trans hcode
  · have hs : (TransactionState.ofBlock ⟨output.block.applyChanges, ∅, ∅, ∅, ∅⟩).getStorage
        address = (TransactionState.ofBlock output.block).getStorage address := by
      funext key
      refine Eq.trans ?_ (State.BlockState.getStorage_applyChanges _ _ _)
      simp [TransactionState.getStorage, TransactionState.ofBlock, State.StorageMap.slot]
    rw [hs]
    exact hinv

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
    -- From Hegotá, so does each call of a frame of EIP-8141, with the gas meter of frames.
    --
    -- This holds when the block holds a frame transaction.
    (framesFrame : ∀ chain fork block, allowed chain fork block → .hegota ≤ fork →
      (∃ frame, .frame frame ∈ block.transactions) →
      FramesKeepCode address code fork FrameGasMeter Inv)
    -- No system call and no transaction of the block stores a code that collides with `code`.
    (apart : ∀ chain fork block, allowed chain fork block → BlockApart code chain block)
    -- From Hegotá, no indicator of EIP-7851 collides with `code`.
    (indicators : ∀ chain fork block, allowed chain fork block → .hegota ≤ fork →
      IndicatorsApartFrom code)
    {chain chain' : BlockChain} (reaches : chain.Reaches allowed chain')
    (start : GoodAt address code Inv (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩)) :
    -- In the state of `chain'`, the account at `address` holds `code` and its storage meets `Inv`.
    GoodAt address code Inv (.ofBlock ⟨chain'.state, ∅, ∅, ∅, ∅⟩) :=
  reaches.invariant (P := fun state => GoodAt address code Inv (.ofBlock ⟨state, ∅, ∅, ∅, ∅⟩))
    (fun hallowed transition good => goodAt_stateTransition hyp (hforks _ _ _ hallowed)
      (frames _ _ _ hallowed) (framesState _ _ _ hallowed) (indicators _ _ _ hallowed)
      (framesFrame _ _ _ hallowed) transition (apart _ _ _ hallowed) good)
    start

end EthLib.Execution.Blocks
