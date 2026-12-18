module

public import EthLib.Execution.Proofs.Blocks.AccessListRebuild
public import EthLib.Execution.Proofs.Blocks.Replay
public import EthLib.Execution.Proofs.Transactions.FrameNoncesFit
public import EthLib.Execution.Proofs.Transactions.NoncesFit
public import EthLib.Execution.Proofs.Blocks.Unfold

/-!
# Proofs: the state transition keeps every nonce at most `2^64 - 1`

EIP-2681 limits every nonce to `2^64 - 1`.

A block that passes its transition on a state within the bound leaves a state within it.

From Glamsterdam, the block access list holds each nonce in 64 bits.

The bound then makes the nonces that the list rebuilds equal to the nonces after the block.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState EMPTY_ACCOUNT State TransactionState)
open EthLib.Execution.Transactions

variable {fork : Fork}

/-- Joining a state within the bound gives a body within the bound. -/
theorem BodyState.noncesFit_joinCall {body body' : BodyState} {tx : TransactionState}
    (h : body.joinCall tx = .ok body') (hfit : tx.NoncesFit) : body'.blockState.NoncesFit := by
  intro address
  rw [BodyState.getAccount_joinCall h]
  exact hfit address

/-- A transaction that enters the body keeps every nonce within the bound. -/
theorem applyTransaction_noncesFit {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction} (hfit : before.block.NoncesFit)
    (h : applyTransaction env index before tx = .ok after) :
    after.block.NoncesFit := by
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps h
  exact BodyState.noncesFit_joinCall txRun.bodyOk
    (noncesFit_processTransaction hfit txRun.includedOk txRun.outOk)

/-- A frame transaction that enters the body keeps every nonce within the bound. -/
theorem applyFrameTransaction_noncesFit {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : FrameTransactions.FrameTransaction}
    (hfit : before.block.NoncesFit)
    (h : applyFrameTransaction (N := Except BlockError) env index before tx = .ok after) :
    after.block.NoncesFit := by
  obtain ⟨included, out, hcheck, hout, hjoin, -⟩ := applyFrameTransaction_eq_ok h
  exact BodyState.noncesFit_joinCall hjoin (processFrameTransaction_noncesFit hfit hcheck hout)

/-- A transaction of a body that enters it keeps every nonce within the bound. -/
theorem applyBodyTransaction_noncesFit {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction} (hfit : before.block.NoncesFit)
    (h : applyBodyTransaction env index before tx = .ok after) :
    after.block.NoncesFit := by
  rcases applyBodyTransaction_cases h with ⟨-, h⟩ | ⟨_, rfl, -, h⟩
  · exact applyTransaction_noncesFit hfit h
  · exact applyFrameTransaction_noncesFit hfit h

/-- The transactions of a block keep every nonce within the bound. -/
theorem applyTransactions_noncesFit {env : BlockEnvironment fork} {body : BodyState}
    {transactions : List Transaction} {output : BodyOutput fork} (hfit : body.blockState.NoncesFit)
    (h : applyTransactions env body transactions = .ok output) :
    output.block.NoncesFit :=
  applyTransactions_invariant (fun b : BodyOutput fork => b.block.NoncesFit)
    (fun _ fit h => applyBodyTransaction_noncesFit fit h) hfit h

/-- A system call keeps every nonce within the bound, at every fork. -/
theorem systemCall_noncesFit {env : BlockEnvironment fork} {block : BlockState}
    {target : Address} {data : ByteArray} {out : SystemCallOutput} (hfit : block.NoncesFit)
    (h : systemCall env block target data = .ok out) : out.postState.NoncesFit := by
  simp only [systemCall_unfold] at h
  split at h <;>
  · obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact noncesFit_processMessageCall hfit hcall

/-- A system call that joins the body keeps every nonce within the bound. -/
private theorem joinCall_systemCall_noncesFit {env : BlockEnvironment fork} {body body' : BodyState}
    {target : Address} {data : ByteArray} {out : SystemCallOutput}
      (hfit : body.blockState.NoncesFit)
    (hcall : systemCall env body.blockState target data = .ok out)
    (hjoin : body.joinCall out.postState = .ok body') : body'.blockState.NoncesFit :=
  BodyState.noncesFit_joinCall hjoin (systemCall_noncesFit hfit hcall)

/-- From Pectra, the request contracts keep every nonce within the bound. -/
private theorem readRequests_noncesFit {env : BlockEnvironment fork} {body : BodyState}
    {result : RequestsOutput} (hfit : body.blockState.NoncesFit)
    (h : readRequests env body = .ok result) : result.body.blockState.NoncesFit := by
  by_cases hp : .pectra ≤ fork
  · rw [readRequests_of_pectra hp] at h
    refine foldlM_ok_invariant (fun st : RequestsOutput => st.body.blockState.NoncesFit)
      ?_ hfit h
    intro st c st' fit hstep
    obtain ⟨out, hout, hjoin, -⟩ := readRequest_eq_ok hstep
    exact joinCall_systemCall_noncesFit fit (checkedSystemCall_ok hout).2.1 hjoin
  · rw [readRequests_of_lt_pectra (Nat.lt_of_not_le hp)] at h
    cases h
    exact hfit

/-- The system calls at the start of a block keep every nonce within the bound. -/
theorem startSystemCalls_noncesFit {env : BlockEnvironment fork} {parentHash : Hash32}
    {body body' : BodyState} (hfit : body.blockState.NoncesFit)
    (h : startSystemCalls env parentHash body = .ok body') :
    body'.blockState.NoncesFit := by
  obtain ⟨mid, hFirst, hNoFirst, hSecond, hNoSecond⟩ := startSystemCalls_eq_ok h
  have first : mid.blockState.NoncesFit := by
    by_cases hd : .dencun ≤ fork
    · obtain ⟨out, hout, hjoin⟩ := hFirst hd
      exact joinCall_systemCall_noncesFit hfit hout hjoin
    · rw [hNoFirst hd]
      exact hfit
  by_cases hp : .pectra ≤ fork
  · obtain ⟨out, hout, hjoin⟩ := hSecond hp
    exact joinCall_systemCall_noncesFit first hout hjoin
  · rw [hNoSecond hp]
    exact first

/-- The requests of a block keep every nonce within the bound. -/
theorem blockRequests_noncesFit {depositContract : Address} {env : BlockEnvironment fork}
    {body : BodyState} {logs : List Log} {result : RequestsOutput}
    (hfit : body.blockState.NoncesFit)
      (h : blockRequests depositContract env body logs = .ok result) :
    result.body.blockState.NoncesFit := by
  obtain ⟨hNoPectra, hPectra⟩ := blockRequests_eq_ok h
  by_cases hp : .pectra ≤ fork
  · obtain ⟨_, read, -, hread, rfl⟩ := hPectra hp
    exact readRequests_noncesFit (result := read) hfit ((readRequests_of_pectra hp).trans hread)
  · rw [hNoPectra hp]
    exact hfit

/-- A step that changes no nonce of a block within the bound keeps it within the bound. -/
private theorem runAsTransaction_noncesFit {block block' : BlockState}
    {step : TransactionState → Except State.StateError TransactionState}
    (keeps : ∀ tx, step (.ofBlock block) = .ok tx → ∀ address,
      (tx.getAccount address).nonce = ((TransactionState.ofBlock block).getAccount address).nonce)
    (hfit : block.NoncesFit) (h : runAsTransaction block step = .ok block') : block'.NoncesFit := by
  unfold runAsTransaction at h
  obtain ⟨tx, htx, h⟩ := bind_ok_iff.mp h
  cases h
  intro address
  rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock,
    keeps tx (mapError_ok_iff.mp htx) address]
  exact hfit address

/-- The DAO transfer keeps every nonce within the bound. -/
theorem daoTransfer_noncesFit {config : ChainConfig} {number : Nat}
    {start state : BlockState} (hfit : start.NoncesFit)
    (h : daoTransfer config fork number start = .ok state) : state.NoncesFit := by
  unfold daoTransfer at h
  split at h
  · exact runAsTransaction_noncesFit
      (fun _ hdao address => (applyDaoFork_nonce_codeHash hdao address).1) hfit h
  · cases h
    exact hfit

/-- The body of a block keeps every nonce within the bound. -/
theorem applyBody_noncesFit {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (hfit : start.NoncesFit) (h : applyBody config env block start = .ok output) :
    output.block.NoncesFit := by
  obtain ⟨run, rfl⟩ := applyBody_steps h
  -- The DAO transfer changes only balances.
  --
  -- Each system call and each transaction keeps the bound.
  have fitTxs := applyTransactions_noncesFit
    (startSystemCalls_noncesFit (daoTransfer_noncesFit hfit run.transferredOk) run.startedOk)
    run.txsOk
  -- The withdrawals change only balances.
  have fitWithdrawn : run.withdrawn.blockState.NoncesFit := by
    by_cases hShapella : .shapella ≤ fork
    · obtain ⟨_, htx, hj⟩ := run.withdrawnOk hShapella
      intro address
      rw [BodyState.getAccount_joinCall hj,
        (TransactionState.getAccount_foldlM_createEther _ _ _ htx address).2.1]
      exact fitTxs address
    · rw [run.withdrawnBefore hShapella]
      exact fitTxs
  -- The rewards change only balances.
  exact runAsTransaction_noncesFit (fun _ hp address => (payRewards_nonce_codeHash hp address).1)
    (blockRequests_noncesFit (result := ⟨run.requested, _⟩) fitWithdrawn run.requestedOk)
    run.rewardedOk

/-- A block that passes its transition keeps every nonce within the bound.

Every nonce of the state before the block must be within the bound. -/
theorem stateTransition_noncesFit {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} (hfit : chain.state.NoncesFit)
    (h : stateTransition chain block checkSeal = .ok post) :
    post.NoncesFit := by
  obtain ⟨env, output, hbody, hread⟩ := stateTransition_body h
  have fit := applyBody_noncesFit ((State.BlockState.noncesFit_ofState_iff _).mpr hfit) hbody
  refine (State.BlockState.noncesFit_ofState_iff post).mp fun address => ?_
  rw [hread]
  exact fit address

/-- A nonce of a state within the bound keeps its value through 64 bits. -/
private theorem toNat_ofNat_nonce {state : State} (hfit : state.NoncesFit) (address : Address) :
    ((state.getAccountOptional address).getD EMPTY_ACCOUNT).nonce =
      (UInt64.ofNat ((state.getAccountOptional address).getD EMPTY_ACCOUNT).nonce).toNat := by
  have hle : ((state.getAccountOptional address).getD EMPTY_ACCOUNT).nonce ≤ MAX_NONCE := by
    cases hacc : state.getAccountOptional address with
    | none => exact Nat.zero_le _
    | some account => exact hfit address account hacc
  rw [UInt64.toNat_ofNat']
  unfold MAX_NONCE at hle
  omega

/-- From Glamsterdam, the list that a block commits to gives each nonce after the block. -/
theorem stateTransition_rebuild_nonce {chain : BlockChain} {block : Block fork Transaction}
    -- The seal flag, the state after, and the two properties of the rebuild of the state.
    {checkSeal : Bool} {post : State} {P : BlockState → Prop} {W : Address → Prop}
    {T : BlockState → Transaction → Prop}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- The calls keep the property, and the builder follows each call whose wipes `W` allows.
    (hkeep : ∀ hashes, recentHashes chain.recent = .ok hashes →
      KeepsFollowable (blockEnvironment chain.config hashes block.header none
          chain.verifiers) P W T)
    (htx : ∀ hashes, recentHashes chain.recent = .ok hashes →
      TransactionsMeet (blockEnvironment chain.config hashes block.header none
          chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ T)
    -- The state before the block has that property.
    (hstart : P ⟨chain.state, ∅, ∅, ∅, ∅⟩)
    -- `W` holds at each address whose storage the body wipes.
    (hwipes : ∀ hashes output, recentHashes chain.recent = .ok hashes →
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          none chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output →
      ∀ address ∈ output.block.storageClears, W address)
    -- The state before the block holds every nonce at most `2^64 - 1`.
    (hfit : chain.state.NoncesFit)
    -- The block passes its transition, with the state `post` after it.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- There are hashes of recent blocks and an output of the body.
    ∃ hashes output,
      -- The chain gives those hashes of its recent blocks.
      recentHashes chain.recent = .ok hashes ∧
      -- The body runs from the state before the block, with an output.
      applyBody chain.config (blockEnvironment chain.config hashes block.header
          none chain.verifiers) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The hash in the header is the hash of the list that the builder built after the body.
      BlockAccessList.hash output.body.accessListBuilder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- Each nonce after the block is its last change in that list, or else its nonce before.
      ∀ address,
        -- The list holds a nonce in 64 bits, which loses nothing for nonces at most `2^64 - 1`.
        ((post.getAccountOptional address).getD EMPTY_ACCOUNT).nonce =
          UInt64.toNat (output.body.accessListBuilder.build.nonceAfter address
            (UInt64.ofNat ((chain.state.getAccountOptional address).getD EMPTY_ACCOUNT).nonce)) :=
  let ⟨hashes, output, hHashes, hOutput, hHash, hall⟩ :=
    stateTransition_rebuild hFork hkeep htx hstart hwipes h
  ⟨hashes, output, hHashes, hOutput, hHash, fun address =>
    (toNat_ofNat_nonce (stateTransition_noncesFit hfit h) address).trans
      (congrArg UInt64.toNat (hall address).2.1)⟩

/-! ## The nonces that the builder records -/

/-- Every nonce that the builder records, at any account and position, is within the bound. -/
private def RecordedFit (b : AccessListBuilder) : Prop :=
  ∀ (address : Address) (blockAccessIndex : BlockAccessIndex) (nonce : Nat),
    (b.accounts[address]?.bind
      fun r : AccountRecord => r.nonceChanges[blockAccessIndex]?) = some nonce →
      nonce ≤ MAX_NONCE

/-- A change of a record that keeps its nonces keeps every recorded nonce within the bound. -/
private theorem RecordedFit.modifyRecord {b : AccessListBuilder} (hb : RecordedFit b)
    (address : Address)
    (f : AccountRecord → AccountRecord) (hget : ∀ r, (f r).nonceChanges = r.nonceChanges) :
    RecordedFit (b.modifyRecord address f) := by
  refine fun other blockAccessIndex nonce h => ?_
  rw [AccessListBuilder.modifyRecord_at_of_get b address other f (·.nonceChanges) hget rfl] at h
  exact hb other blockAccessIndex nonce h

/-- An account write whose new nonce is within the bound keeps every recorded nonce within it. -/
private theorem RecordedFit.recordAccountWrite {b b' : AccessListBuilder}
    {tx : TransactionState} {address : Address} {written : Option State.Account}
    (hb : RecordedFit b) (hle : (written.getD EMPTY_ACCOUNT).nonce ≤ MAX_NONCE)
    (h : b.recordAccountWrite tx address written = .ok b') : RecordedFit b' := by
  refine fun other blockAccessIndex nonce hn => ?_
  by_cases ha : address = other
  · subst ha
    rw [AccessListBuilder.recordAccountWrite_nonce_at h blockAccessIndex] at hn
    dsimp only at hn
    split at hn
    · -- At the current position, the write records its own nonce, or nothing.
      split at hn
      · cases hn
        exact hle
      · cases hn
    · exact hb address blockAccessIndex nonce hn
  · rw [AccessListBuilder.recordAccountWrite_ne h ha] at hn
    exact hb other blockAccessIndex nonce hn

/-- Recording a call within the bound keeps every recorded nonce within the bound. -/
private theorem RecordedFit.recordCall {b b' : AccessListBuilder} {tx : TransactionState}
    (hb : RecordedFit b) (hfit : tx.NoncesFit) (h : b.recordCall tx = .ok b') :
    RecordedFit b' := by
  unfold AccessListBuilder.recordCall at h
  obtain ⟨b₃, h₃, h⟩ := bind_ok_iff.mp h
  cases h
  -- The reads bring accounts into the list and keep every nonce.
  have h₂ : RecordedFit (tx.storageReads.foldl
      (fun b address keys => b.modifyRecord address fun r =>
        { r with storageReads := r.storageReads.insertMany keys.toList })
      (tx.accountReads.foldl (fun b address => b.modifyRecord address id) b)) := by
    rw [Std.ExtTreeMap.foldl_eq_foldl_toList, Std.ExtTreeSet.foldl_eq_foldl_toList]
    refine List.foldlRecOn _ _ (motive := RecordedFit) ?_
      fun c hc _ _ => hc.modifyRecord _ _ fun _ => rfl
    exact List.foldlRecOn _ _ (motive := RecordedFit) hb fun c hc _ _ => hc.modifyRecord _ _
      fun _ => rfl
  -- Each account write records the nonce of an account of the call.
  rw [Std.ExtTreeMap.foldlM_eq_foldlM_toList] at h₃
  have hfit₃ : RecordedFit b₃ := by
    refine foldlM_ok_invariant_of_mem RecordedFit (fun c x c' hx hc hstep => ?_) h₂ h₃
    have hw := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hx
    refine hc.recordAccountWrite ?_ hstep
    have := hfit x.1
    simpa [TransactionState.getAccount, TransactionState.getAccountOptional, hw] using this
  -- The storage writes keep every nonce.
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  refine List.foldlRecOn _ _ (motive := RecordedFit) hfit₃ fun c hc x _ => ?_
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  refine List.foldlRecOn _ _ (motive := RecordedFit) hc fun d hd y _ => ?_
  refine fun other blockAccessIndex nonce hn => ?_
  rw [AccessListBuilder.recordStorageWrite_keep d x.1 other y.1 y.2 (·.nonceChanges)
    (fun _ _ _ => rfl) rfl] at hn
  exact hd other blockAccessIndex nonce hn

/-- The block state and the recorded nonces of a body are all within the bound. -/
private def BodyFits (body : BodyState) : Prop :=
  body.blockState.NoncesFit ∧ RecordedFit body.accessListBuilder

/-- A call within the bound that joins a body within the bound keeps it within the bound. -/
private theorem BodyFits.joinCall {body body' : BodyState} {tx : TransactionState}
    (hb : BodyFits body) (hfit : tx.NoncesFit) (h : body.joinCall tx = .ok body') :
    BodyFits body' := by
  refine ⟨BodyState.noncesFit_joinCall h hfit, ?_⟩
  obtain ⟨builder, hrecord, rfl⟩ := BodyState.joinCall_eq_ok h
  exact hb.2.recordCall hfit hrecord

/-- A system call that joins a body within the bound keeps it within the bound. -/
private theorem BodyFits.systemCall {env : BlockEnvironment fork} {body body' : BodyState}
    {target : Address} {data : ByteArray} {out : SystemCallOutput} (hb : BodyFits body)
    (hcall : systemCall env body.blockState target data = .ok out)
    (hjoin : body.joinCall out.postState = .ok body') : BodyFits body' :=
  hb.joinCall (systemCall_noncesFit hb.1 hcall) hjoin

/-- The body of a block records every new nonce within the bound of EIP-2681.

Every nonce of the block state that it starts from must be within the bound.

So the 64-bit nonces of its block access list hold every recorded nonce unchanged. -/
theorem applyBody_nonceChanges_le {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    -- The state before the block meets the bound.
    (hfit : start.NoncesFit)
    -- The body runs on it and gives `output`.
    (h : applyBody config env block start = .ok output)
    {address : Address} {record : AccountRecord}
    -- An account has a record in the builder of the output.
    (hrecord : output.body.accessListBuilder.accounts[address]? = some record)
    {blockAccessIndex : BlockAccessIndex} {nonce : Nat}
    -- The record holds a nonce at some position.
    (hnonce : record.nonceChanges[blockAccessIndex]? = some nonce) :
    -- That nonce is within the bound.
    nonce ≤ MAX_NONCE := by
  obtain ⟨run, rfl⟩ := applyBody_steps h
  -- The builder starts with no record, on a block state within the bound.
  have fitInit : BodyFits (.init run.transferred) :=
    ⟨daoTransfer_noncesFit hfit run.transferredOk, fun _ _ _ hn => by
      simp [BodyState.init, AccessListBuilder.init] at hn⟩
  -- The system calls at the start.
  have fitSys : BodyFits run.started := by
    obtain ⟨mid, hFirst, hNoFirst, hSecond, hNoSecond⟩ := startSystemCalls_eq_ok run.startedOk
    have first : BodyFits mid := by
      by_cases hd : .dencun ≤ fork
      · obtain ⟨out, hout, hjoin⟩ := hFirst hd
        exact fitInit.systemCall hout hjoin
      · rw [hNoFirst hd]
        exact fitInit
    by_cases hp : .pectra ≤ fork
    · obtain ⟨out, hout, hjoin⟩ := hSecond hp
      exact first.systemCall hout hjoin
    · rw [hNoSecond hp]
      exact first
  -- The transactions, each at its own position.
  have fitTxs : BodyFits run.txs.body :=
    applyTransactions_invariant (fun b : BodyOutput fork => BodyFits b.body)
      (fun _ fit hstep => by
        rcases applyBodyTransaction_cases hstep with ⟨-, hstep⟩ | ⟨_, rfl, -, hstep⟩
        · obtain ⟨txRun, rfl⟩ := applyTransaction_steps hstep
          -- A new position keeps the block state and the records.
          exact BodyFits.joinCall (by exact fit)
            (noncesFit_processTransaction fit.1 txRun.includedOk txRun.outOk) txRun.bodyOk
        · obtain ⟨included, out, hcheck, hout, hjoin, -⟩ := applyFrameTransaction_eq_ok hstep
          exact BodyFits.joinCall (by exact fit)
            (processFrameTransaction_noncesFit fit.1 hcheck hout) hjoin)
      fitSys run.txsOk
  -- A new position keeps the block state and the records.
  have fitBegin : BodyFits (run.txs.body.beginBlockAccessIndex
    (UInt32.ofNat (block.transactions.length + 1))) := fitTxs
  -- The withdrawals change only balances.
  have fitWithdrawn : BodyFits run.withdrawn := by
    by_cases hShapella : .shapella ≤ fork
    · obtain ⟨tx, htx, hj⟩ := run.withdrawnOk hShapella
      refine fitBegin.joinCall (fun address => ?_) hj
      rw [(State.TransactionState.getAccount_foldlM_createEther _ _ _ htx address).2.1]
      exact fitTxs.1 address
    · rw [run.withdrawnBefore hShapella]
      exact fitBegin
  -- The calls to the request contracts.
  have fitRequested : BodyFits run.requested := by
    obtain ⟨hNoPectra, hPectra⟩ := blockRequests_eq_ok run.requestedOk
    by_cases hp : .pectra ≤ fork
    · obtain ⟨_, read, -, hread, hResult⟩ := hPectra hp
      rw [(RequestsOutput.mk.inj hResult).1]
      refine foldlM_ok_invariant (fun st : RequestsOutput => BodyFits st.body)
        (fun st c st' fit hstep => ?_) fitWithdrawn hread
      obtain ⟨out, hout, hjoin, -⟩ := readRequest_eq_ok hstep
      exact BodyFits.systemCall fit (checkedSystemCall_ok hout).2.1 hjoin
    · rw [(RequestsOutput.mk.inj (hNoPectra hp)).1]
      exact fitWithdrawn
  -- The rewards leave the builder as the requests left it.
  refine fitRequested.2 address blockAccessIndex nonce ?_
  -- The builder of the output is the builder after the requests.
  rw [show run.requested.accessListBuilder = run.result.body.accessListBuilder from rfl, hrecord]
  exact hnonce

end EthLib.Execution.Blocks
