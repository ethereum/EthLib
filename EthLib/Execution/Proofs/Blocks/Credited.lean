module

public import EthLib.Execution.Proofs.Blocks.Replay
public import EthLib.Execution.Proofs.Blocks.StorageInvariant
public import EthLib.Execution.Proofs.Transactions.Credited

/-!
# Proofs: a block only credits an account that signs nothing in it

The account has no code.

Its nonce is at least 1, or, from Cancun, no call and no transaction of the block creates it.

It signs no transaction of the block, and no authorization there for this chain and its nonce.

Then it keeps its nonce, still has no code, and holds at least its old balance.

The DAO transfer is the one exception, for the accounts that it empties.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (Account BlockState EMPTY_CODE_HASH State TransactionState)
open EthLib.Execution.State.TransactionState
open EthLib.Execution.Transactions

variable {fork : Fork} {address : Address}

/-- An address signs no transaction of a block, and no authorization for `chainId` and `nonce`.

An authorization for any chain, with the chain ID 0, counts as one for `chainId`. -/
structure SignsNothingIn (chainId : Nat) (address : Address) (nonce : UInt64)
    (block : Block fork Transaction) : Prop where
  /-- The address sends no transaction of the block. -/
  sender : ∀ tx ∈ block.transactions, recoverSender fork tx ≠ .ok address
  /-- The address signs no authorization in the block that is in scope and names that nonce. -/
  authority : ∀ tx ∈ block.transactions, ∀ auth ∈ tx.authorizations,
    authorizationInScope chainId auth = true → recoverAuthority auth = some address →
      auth.nonce ≠ nonce

/-- No system call and no transaction of a body leaves the account at `address` created.

Each of them runs from the block state where the body runs it. -/
def NotCreatedIn (address : Address) (config : ChainConfig) (env : BlockEnvironment fork)
    (block : Block fork Transaction) (start : BlockState) : Prop :=
  BodyChecks config env block start
    (fun state target data => ∀ out, systemCall env state target data = .ok out →
      address ∉ out.postState.createdAccounts)
    (fun state target data => ∀ out, systemCall env state target data = .ok out →
      address ∉ out.postState.createdAccounts)
    (fun _ _ _ out => address ∉ out.state.createdAccounts)

/-- No system call and no transaction of a block on top of `chain` leaves the account created. -/
def NotCreatedInBlock (address : Address) (chain : BlockChain) (block : Block fork Transaction) :
    Prop :=
  ∀ hashes, recentHashes chain.recent = .ok hashes →
    NotCreatedIn address chain.config (blockEnvironment chain.config hashes block.header) block
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }

/-! ## The steps of a block -/

/-- A system call only credits an account with no code that it does not create. -/
theorem onlyCredited_systemCall {env : BlockEnvironment fork} {block : BlockState}
    {target : Address} {data : ByteArray} {out : SystemCallOutput}
    -- The system call gives `out`.
    (h : systemCall env block target data = .ok out)
    -- The account has a nonce of at least 1, or, from Cancun, the call does not create it.
    (kept : 1 ≤ ((TransactionState.ofBlock block).getAccount address).nonce ∨
      .dencun ≤ fork ∧ address ∉ out.postState.createdAccounts)
    -- The account has no code.
    (code : ((TransactionState.ofBlock block).getAccount address).codeHash = EMPTY_CODE_HASH) :
    -- The account keeps its nonce, still has no code, and holds at least its old balance.
    ((TransactionState.ofBlock block).getAccount address).OnlyCredited
      (out.postState.getAccount address) := by
  simp only [systemCall_unfold] at h
  -- The message of the call moves no value, so it only credits the account with either gas meter.
  split at h <;>
  · obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact (onlyCredited_processMessageCall hcall (fun _ ht => (Option.some.inj ht).symm) nofun
      code (by simp [TransactionState.ofBlock])
      (kept.imp_right fun ⟨hd, made⟩ => ⟨hd, by simp [systemSubstate, Substate.empty], made⟩)
      rfl (by simp [systemSubstate, Substate.empty])).1

/-- The DAO transfer only credits every account other than the ones that it empties. -/
theorem onlyCredited_applyDaoFork {tx tx' : TransactionState}
    -- The DAO transfer gives `tx'`.
    (h : applyDaoFork fork tx = .ok tx')
    -- The transfer does not empty the account.
    (spared : address ∉ DAO_ACCOUNTS) :
    -- The account keeps its nonce and code hash, and holds at least its old balance.
    (tx.getAccount address).OnlyCredited (tx'.getAccount address) := by
  refine foldlM_ok_invariant_of_mem
    (fun mid : TransactionState => (tx.getAccount address).OnlyCredited (mid.getAccount address))
    (fun _ _ _ mem credited step => credited.trans (onlyCredited_moveEther step ?_)) (.of_eq rfl) h
  rintro rfl
  exact spared mem

/-- The rewards of a block only credit every account. -/
theorem onlyCredited_payRewards {tx tx' : TransactionState} {coinbase : Address} {number : Nat}
    {ommers : List (Address × Nat)}
    -- The rewards of the block give `tx'`.
    (h : payRewards fork tx coinbase number ommers = .ok tx') (address : Address) :
    -- Every account keeps its nonce and code hash, and holds at least its old balance.
    (tx.getAccount address).OnlyCredited (tx'.getAccount address) := by
  unfold payRewards at h
  split at h
  · cases h
    exact .of_eq rfl
  · obtain ⟨mined, hmine, h⟩ := bind_ok_iff.mp h
    exact (onlyCredited_createEther hmine address).trans
      (onlyCredited_foldlM_createEther _ _ h address)

/-! ## The body of a block -/

/-- A system call that joins the body only credits an account with no code.

Its nonce must be at least 1, or, from Cancun, the call must not create it. -/
private theorem onlyCredited_joinSystemCall {env : BlockEnvironment fork} {state : BlockState}
    {body body' : BodyState} {target : Address} {data : ByteArray} {out : SystemCallOutput}
    -- The system call on `state` gives `out`.
    (h : systemCall env state target data = .ok out)
    -- The state of the call joins the body.
    (hjoin : body.joinCall out.postState = .ok body')
    -- The account has a nonce of at least 1, or, from Cancun, the call does not create it.
    (kept : 1 ≤ ((TransactionState.ofBlock state).getAccount address).nonce ∨
      .dencun ≤ fork ∧ address ∉ out.postState.createdAccounts)
    -- The account has no code.
    (code : ((TransactionState.ofBlock state).getAccount address).codeHash = EMPTY_CODE_HASH) :
    -- The account keeps its nonce, still has no code, and holds at least its old balance.
    ((TransactionState.ofBlock state).getAccount address).OnlyCredited
      ((TransactionState.ofBlock body'.blockState).getAccount address) := by
  show Account.OnlyCredited _ _
  rw [BodyState.getAccount_joinCall hjoin]
  exact onlyCredited_systemCall h kept code

/-- The system calls at the start of a body only credit an account with no code.

Its nonce must be at least 1, or, from Cancun, the body must not create it. -/
theorem ApplyBodyRun.onlyCredited_started {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {overrides : BodyOverrides}
    -- The run of the body.
    (run : ApplyBodyRun config env block start overrides)
    -- After the DAO transfer, a nonce of at least 1, or, from Cancun, no creation in the body.
    (kept : 1 ≤ ((TransactionState.ofBlock run.transferred).getAccount address).nonce ∨
      .dencun ≤ fork ∧ NotCreatedIn address config env block start)
    -- The account has no code after the DAO transfer.
    (code : ((TransactionState.ofBlock run.transferred).getAccount address).codeHash =
      EMPTY_CODE_HASH) :
    -- The account keeps its nonce, still has no code, and holds at least its old balance.
    ((TransactionState.ofBlock run.transferred).getAccount address).OnlyCredited
      ((TransactionState.ofBlock run.started.blockState).getAccount address) := by
  -- The checks of the body, from Cancun, for the block state after the DAO transfer.
  have checks := fun late : .dencun ≤ fork ∧ NotCreatedIn address config env block start =>
    late.2 run.transferred run.transferredOk
  obtain ⟨mid, hfirst, hnoFirst, hsecond, hnoSecond⟩ := startSystemCalls_eq_ok run.startedOk
  -- The call of EIP-4788 runs from Dencun.
  have first : ((TransactionState.ofBlock run.transferred).getAccount address).OnlyCredited
      ((TransactionState.ofBlock mid.blockState).getAccount address) := by
    by_cases dencun : .dencun ≤ fork
    · obtain ⟨out, hout, hjoin⟩ := hfirst dencun
      exact onlyCredited_joinSystemCall hout hjoin
        (kept.imp_right fun late => ⟨late.1, (checks late).1 dencun out hout⟩) code
    · rw [hnoFirst dencun]
      exact .of_eq rfl
  -- The call of EIP-2935 runs from Pectra.
  by_cases pectra : .pectra ≤ fork
  · obtain ⟨out, hout, hjoin⟩ := hsecond pectra
    exact first.trans (onlyCredited_joinSystemCall hout hjoin
      (kept.imp (fun nonce => first.nonce ▸ nonce) fun late =>
        ⟨late.1, (checks late).2.1 mid hfirst hnoFirst pectra out hout⟩)
      (first.codeHash.trans code))
  · rw [hnoSecond pectra]
    exact first

/-- The steps of a body after its transactions only credit an account with no code.

They are the withdrawals, the requests and the rewards.

Its nonce must be at least 1, or, from Cancun, the body must not create it. -/
theorem ApplyBodyRun.onlyCredited_rewarded {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState}
    -- The run of the body.
    (run : ApplyBodyRun config env block start {})
    -- After the transactions, a nonce of at least 1, or, from Cancun, no creation in the body.
    (kept : 1 ≤ ((TransactionState.ofBlock run.txs.block).getAccount address).nonce ∨
      .dencun ≤ fork ∧ NotCreatedIn address config env block start)
    -- The account has no code after the transactions.
    (code : ((TransactionState.ofBlock run.txs.block).getAccount address).codeHash =
      EMPTY_CODE_HASH) :
    -- The account keeps its nonce, still has no code, and holds at least its old balance.
    ((TransactionState.ofBlock run.txs.block).getAccount address).OnlyCredited
      ((TransactionState.ofBlock run.result.block).getAccount address) := by
  -- The checks of the body, from Cancun, for the block state after the DAO transfer.
  have checks := fun late : .dencun ≤ fork ∧ NotCreatedIn address config env block start =>
    late.2 run.transferred run.transferredOk
  -- Up to the block state `state`, the steps have only credited the account.
  let P : BlockState → Prop := fun state =>
    ((TransactionState.ofBlock run.txs.block).getAccount address).OnlyCredited
      ((TransactionState.ofBlock state).getAccount address)
  -- The withdrawals only credit the account, since they only create ether.
  have withdrawn : P run.withdrawn.blockState := by
    by_cases shapella : .shapella ≤ fork
    · obtain ⟨tx, htx, hjoin⟩ := run.withdrawnOk shapella
      show Account.OnlyCredited _ _
      rw [BodyState.getAccount_joinCall hjoin]
      exact onlyCredited_foldlM_createEther _ _ htx address
    · rw [run.withdrawnBefore shapella]
      exact .of_eq rfl
  -- The calls that read the requests only credit the account.
  have requested : P run.requested.blockState := by
    obtain ⟨hnoPectra, hpectra⟩ := blockRequests_eq_ok run.requestedOk
    by_cases pectra : .pectra ≤ fork
    · obtain ⟨_, read, -, hread, hresult⟩ := hpectra pectra
      rw [(RequestsOutput.mk.inj hresult).1]
      refine foldlM_ok_invariant_of_visits (fun soFar : RequestsOutput => P soFar.body.blockState)
        (fun soFar contract next visits credited hstep => ?_) withdrawn hread
      obtain ⟨out, hout, hjoin, -⟩ := readRequest_eq_ok hstep
      have call := (checkedSystemCall_ok hout).2.1
      exact credited.trans (onlyCredited_joinSystemCall call hjoin
        (kept.imp (fun nonce => credited.nonce ▸ nonce) fun late =>
          ⟨late.1, ((checks late).2.2 run.started run.startedOk).2 run.txs run.withdrawn
            run.txsOk run.withdrawnOk run.withdrawnBefore pectra soFar contract visits _ call⟩)
        (credited.codeHash.trans code))
    · rw [(RequestsOutput.mk.inj (hnoPectra pectra)).1]
      exact withdrawn
  -- The rewards only credit the account, since they only create ether.
  obtain ⟨tx, paid, hblock⟩ := runAsTransaction_eq_ok run.rewardedOk
  show Account.OnlyCredited _ ((TransactionState.ofBlock run.rewarded).getAccount address)
  rw [hblock, getAccount_ofBlock_incorporateTxIntoBlock]
  exact requested.trans (onlyCredited_payRewards paid address)

/-- The body of a block only credits an account with no code that signs nothing in the block.

The nonce must be at least 1, or, from Cancun, the body must not create the account.

If the body makes the DAO transfer, the account must not be one that the transfer empties. -/
theorem onlyCredited_applyBody {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    -- The body runs from the block state `start` to `output`.
    (h : applyBody config env block start = .ok output)
    -- The account has a nonce of at least 1, or, from Cancun, the body does not create it.
    (kept : 1 ≤ ((TransactionState.ofBlock start).getAccount address).nonce ∨
      .dencun ≤ fork ∧ NotCreatedIn address config env block start)
    -- The account has no code.
    (code : ((TransactionState.ofBlock start).getAccount address).codeHash = EMPTY_CODE_HASH)
    -- The account signs nothing in the block for this chain and its nonce.
    (silent : SignsNothingIn env.chainId.toNat address
      ((TransactionState.ofBlock start).getAccount address).nonce block)
    -- If the block makes the DAO transfer, the account is not one that the transfer empties.
    (dao : fork < .paris → daoForkBlock config = some block.header.number →
      address ∉ DAO_ACCOUNTS) :
    -- The account keeps its nonce, still has no code, and holds at least its old balance.
    ((TransactionState.ofBlock start).getAccount address).OnlyCredited
      ((TransactionState.ofBlock output.block).getAccount address) := by
  obtain ⟨run, rfl⟩ := applyBody_steps h
  -- Up to the block state `state`, the body has only credited the account.
  let P : BlockState → Prop := fun state =>
    ((TransactionState.ofBlock start).getAccount address).OnlyCredited
      ((TransactionState.ofBlock state).getAccount address)
  -- The premise on the nonce passes to a block state that the body has only credited so far.
  have keeps : ∀ {state : BlockState}, P state →
      1 ≤ ((TransactionState.ofBlock state).getAccount address).nonce ∨
        .dencun ≤ fork ∧ NotCreatedIn address config env block start :=
    fun credited => kept.imp_left fun nonce => credited.nonce ▸ nonce
  -- The checks of the body, from Cancun, for the block state after the DAO transfer.
  have checks := fun late : .dencun ≤ fork ∧ NotCreatedIn address config env block start =>
    late.2 run.transferred run.transferredOk
  -- The DAO transfer only credits the account, which is not one that the transfer empties.
  have transferred : P run.transferred := by
    have hdao := run.transferredOk
    unfold daoTransfer at hdao
    split at hdao
    · rename_i active
      obtain ⟨tx, moved, hblock⟩ := runAsTransaction_eq_ok hdao
      show Account.OnlyCredited _ _
      rw [hblock, getAccount_ofBlock_incorporateTxIntoBlock]
      exact onlyCredited_applyDaoFork moved (dao active.1 active.2)
    · rw [← (Except.ok.inj hdao : start = run.transferred)]
      exact .of_eq rfl
  -- The system calls at the start of the block only credit the account.
  have started : P run.started.blockState := transferred.trans
    (run.onlyCredited_started (keeps transferred) (transferred.codeHash.trans code))
  -- The transactions only credit the account, which sends none and accepts no authorization.
  have processed : P run.txs.body.blockState := by
    have htxs := run.txsOk
    rw [applyTransactions_unfold] at htxs
    refine foldlM_ok_invariant_of_visits (fun before : BodyOutput fork => P before.body.blockState)
      (fun before item after visits credited hstep => ?_) started htxs
    obtain ⟨tx, index⟩ := item
    have member : tx ∈ block.transactions := by
      obtain ⟨pre, post, split, -⟩ := visits
      have pair : (tx, index) ∈ block.transactions.zipIdx := by rw [split]; simp
      exact List.fst_mem_of_mem_zipIdx pair
    obtain ⟨txRun, rfl⟩ := applyTransaction_steps hstep
    obtain ⟨check, included⟩ := checkInclusion_steps txRun.includedOk
    show Account.OnlyCredited _ _
    rw [BodyState.getAccount_joinCall txRun.bodyOk]
    refine credited.trans (onlyCredited_processTransaction txRun.outOk
      ((keeps credited).imp_right fun late =>
        ⟨late.1, ((checks late).2.2 run.started run.startedOk).1 before (tx, index) visits
          txRun.included txRun.out txRun.includedOk txRun.outOk⟩)
      (credited.codeHash.trans code) (fun same => silent.sender tx member ?_) ?_)
    · rw [check.senderOk, ← same, included]
    · exact acceptedBy_eq_nil_iff.mpr (credited.nonce ▸ silent.authority tx member)
  -- The withdrawals, the requests and the rewards only credit the account.
  exact processed.trans
    (run.onlyCredited_rewarded (keeps processed) (processed.codeHash.trans code))

/-! ## A block and a run of blocks -/

/-- A block takes no ether from an account with no code that signs nothing in the block.

The account also keeps its nonce, and has no code after the block.

Its nonce must be at least 1 before the block, or, from Cancun, the block must not create it.

If the block makes the DAO transfer, the account must not be one that the transfer empties. -/
theorem onlyCredited_stateTransition {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State}
    -- The block passes its transition on the chain, to the state `post`.
    (h : stateTransition chain block checkSeal = .ok post)
    -- The account has a nonce of at least 1, or, from Cancun, the block does not create it.
    (kept : 1 ≤ (chain.account address).nonce ∨
      .dencun ≤ fork ∧ NotCreatedInBlock address chain block)
    -- The account has no code.
    (code : (chain.account address).codeHash = EMPTY_CODE_HASH)
    -- The account signs nothing in the block for this chain and its nonce.
    (silent : SignsNothingIn chain.config.chainId.toNat address (chain.account address).nonce
      block)
    -- If the block makes the DAO transfer, the account is not one that the transfer empties.
    (dao : fork < .paris → daoForkBlock chain.config = some block.header.number →
      address ∉ DAO_ACCOUNTS) :
    -- The account keeps its nonce, still has no code, and holds at least its old balance.
    (chain.account address).OnlyCredited ((chain.addBlock block post).account address) := by
  obtain ⟨run, rfl⟩ := stateTransition_steps h
  obtain ⟨hashes, hhashes, hbody, -⟩ := runBody_eq_ok.mp run.bodyOk
  unfold BlockChain.account
  rw [BlockChain.addBlock_state]
  exact (onlyCredited_applyBody hbody (kept.imp_right fun late => ⟨late.1, late.2 hashes hhashes⟩)
    code silent dao).trans
    (.of_eq (State.BlockState.getAccount_applyChanges run.body.output.block address))

/-- A run of blocks takes no ether from an account with no code that signs nothing in them.

The account also keeps its nonce, and has no code after the run.

Its nonce must be at least 1 before the run, or every block must be from Cancun and not create it.

If a block makes the DAO transfer, the account must not be one that the transfer empties. -/
theorem ChainRunTo.onlyCredited {chain last : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)}
    -- The blocks run from `chain` to `last`.
    (run : ChainRunTo chain blocks last)
    -- The account has a nonce of at least 1, or every block is from Cancun and does not create it.
    (kept : 1 ≤ (chain.account address).nonce ∨
      ∀ earlier entry later mid, blocks = earlier ++ entry :: later → ChainRunTo chain earlier mid →
        .dencun ≤ entry.1 ∧ NotCreatedInBlock address mid entry.2)
    -- The account has no code.
    (code : (chain.account address).codeHash = EMPTY_CODE_HASH)
    -- The account signs nothing in any of the blocks for this chain and its nonce.
    (silent : ∀ block ∈ blocks, SignsNothingIn chain.config.chainId.toNat address
      (chain.account address).nonce block.2)
    -- If one of the blocks makes the DAO transfer, the transfer does not empty the account.
    (dao : ∀ block ∈ blocks, block.1 < .paris →
      daoForkBlock chain.config = some block.2.header.number → address ∉ DAO_ACCOUNTS) :
    -- The account keeps its nonce, still has no code, and holds at least its old balance.
    (chain.account address).OnlyCredited (last.account address) := by
  induction run with
  | nil => exact .of_eq rfl
  | cons checkSeal transition rest ih =>
    -- The first block only credits the account.
    have credited := onlyCredited_stateTransition transition
      (kept.imp_right fun later => later [] _ _ _ rfl (.nil _)) code
      (silent _ List.mem_cons_self) (dao _ List.mem_cons_self)
    -- The nonce and the configuration stay, so the premises hold on the chain after the block.
    refine credited.trans (ih (kept.imp (fun nonce => credited.nonce ▸ nonce)
      fun later earlier entry after mid split reach =>
        later (_ :: earlier) entry after mid (by rw [split]; rfl)
          (.cons checkSeal transition reach))
      (credited.codeHash.trans code) (fun block mem => ?_)
      fun block mem => dao block (List.mem_cons_of_mem _ mem))
    rw [credited.nonce]
    exact silent block (List.mem_cons_of_mem _ mem)

end EthLib.Execution.Blocks
