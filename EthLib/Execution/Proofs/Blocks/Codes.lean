module

public import EthLib.Execution.Proofs.Blocks.BodyInvariant
public import EthLib.Execution.Proofs.Blocks.Failures
public import EthLib.Execution.Proofs.Blocks.SystemCall
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Transactions.FrameCodes
public import EthLib.Execution.Proofs.Blocks.Unfold

/-!
# Proofs: a block never aborts for a missing code

A state holds its codes when the code of each of its accounts is in it.

On such a state, the transition of a block never aborts for a missing code.

Nor does it keep a transaction out of the block for the missing code of its sender.

So a block that passes its transition leaves a state that holds its codes.
-/

@[expose] public section

namespace EthLib.Execution.State

/-- Whether the state before a block holds the code of every account. -/
def State.HasCodes (state : State) : Prop :=
  ∀ address account, state.getAccountOptional address = some account →
    ∃ code, state.getCode account.codeHash = .ok code

/-- A block state with no writes holds every code exactly when its state does. -/
theorem State.hasCodes_ofState_iff (state : State) :
    Transactions.HasCodes (TransactionState.ofBlock ⟨state, ∅, ∅, ∅, ∅⟩) ↔ state.HasCodes := by
  have account : ∀ address, (TransactionState.ofBlock ⟨state, ∅, ∅, ∅, ∅⟩).getAccount address =
      (state.getAccountOptional address).getD EMPTY_ACCOUNT := fun _ => by
    simp [TransactionState.getAccount, TransactionState.getAccountOptional,
      TransactionState.ofBlock]
  have code : ∀ hash, (TransactionState.ofBlock ⟨state, ∅, ∅, ∅, ∅⟩).getCode hash =
      state.getCode hash := fun hash => by
    simp only [TransactionState.getCode, TransactionState.ofBlock, Std.ExtTreeMap.getElem?_empty]
    split
    · rename_i empty
      simp [State.getCode, empty]
    · rfl
  constructor
  · intro available address acc hacc
    obtain ⟨c, hc⟩ := available address
    rw [code, account, hacc] at hc
    exact ⟨c, hc⟩
  · intro available address
    rw [code, account]
    cases hacc : state.getAccountOptional address with
    | none => exact ⟨.empty, by simp [State.getCode, EMPTY_ACCOUNT]⟩
    | some acc => exact available address acc hacc

end EthLib.Execution.State

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState State TransactionState)
open EthLib.Execution.Transactions (HasCodes Transaction)

variable {fork : Fork}

/-- The record of an account that a call wrote succeeds when the call holds every code. -/
private theorem recordAccountWrite_ok (b : AccessListBuilder) {tx : TransactionState}
    (available : HasCodes tx) {address : Address} {written : Option State.Account}
    (hw : tx.accountWrites[address]? = some written) :
    ∃ b', b.recordAccountWrite tx address written = .ok b' := by
  have account : tx.getAccount address = written.getD State.EMPTY_ACCOUNT := by
    simp [TransactionState.getAccount, TransactionState.getAccountOptional, hw]
  -- The record of a call in the block access list reads the new code of each account it changed.
  --
  -- That read finds the code, so joining a call to the body never fails.
  obtain ⟨code, hcode⟩ := available address
  rw [account] at hcode
  unfold AccessListBuilder.recordAccountWrite
  dsimp only
  split <;> simp [hcode, bind, Except.bind, pure, Except.pure]

/-- A call that holds every code joins the body. -/
theorem BodyState.joinCall_ok_of_hasCodes (body : BodyState) {tx : TransactionState}
    (available : HasCodes tx) : ∃ body', body.joinCall tx = .ok body' := by
  have writes : ∀ b : AccessListBuilder, ∃ b', tx.accountWrites.foldlM
      (fun b address written => b.recordAccountWrite tx address written) b = .ok b' := by
    intro b
    rw [Std.ExtTreeMap.foldlM_eq_foldlM_toList]
    refine foldlM_exists_ok_of_invariant (fun _ => True) (fun acc x hx _ => ?_) b trivial
    obtain ⟨r, hr⟩ :=
      recordAccountWrite_ok acc available (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hx)
    exact ⟨r, hr, trivial⟩
  unfold BodyState.joinCall AccessListBuilder.recordCall
  obtain ⟨b', hb'⟩ := writes (tx.storageReads.foldl
    (fun b address keys => b.modifyRecord address fun r =>
      { r with storageReads := r.storageReads.insertMany keys.toList })
    (tx.accountReads.foldl (fun b address => b.modifyRecord address id) body.accessListBuilder))
  simp only [hb', bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

/-- A call that holds every code leaves a body that holds every code once it joins. -/
theorem BodyState.hasCodes_joinCall {body body' : BodyState} {tx : TransactionState}
    (h : body.joinCall tx = .ok body') (available : HasCodes tx) :
    HasCodes (.ofBlock body'.blockState) := by
  obtain ⟨_, -, rfl⟩ := BodyState.joinCall_eq_ok h
  exact Transactions.hasCodes_incorporateTxIntoBlock available

/-- A system call on a block that holds every code keeps the code of each account available. -/
theorem systemCall_hasCodes {env : BlockEnvironment fork} {block : BlockState} {target : Address}
    {data : ByteArray} {out : SystemCallOutput} (available : HasCodes (.ofBlock block))
    (h : systemCall env block target data = .ok out) : HasCodes out.postState := by
  simp only [systemCall_unfold] at h
  split at h <;>
  · obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact Transactions.processMessageCall_hasCodes available hcall

/-- A system call on a block that holds every code never aborts for a missing code. -/
theorem systemCall_ne_missingCode (env : BlockEnvironment fork) {block : BlockState}
    (target : Address) (data : ByteArray) (available : HasCodes (.ofBlock block))
    (codeHash : Hash32) :
    systemCall env block target data ≠ .error (.state (.missingCode codeHash)) := by
  intro h
  simp only [systemCall_unfold] at h
  split at h <;>
  · rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
    · exact Transactions.processMessageCall_ne_missingCode available codeHash h
    · cases h

/-- The steps of a block body keep the code of each account available.

A step relates a transaction state that holds every code to one that holds every code. -/
private theorem bodyInvariant_hasCodes :
    BodyInvariant fork (fun b => HasCodes (.ofBlock b.blockState))
      (fun a t => HasCodes a → HasCodes t) where
  refl _ := id
  trans hab hbc available := hbc (hab available)
  -- The DAO transfer moves ether, and it changes only balances.
  move step available := Transactions.hasCodes_moveEther step available
  -- Withdrawals and rewards create ether, and they change only balances.
  create step available := Transactions.hasCodes_createEther step available
  reset _ available := available
  index _ _ available := available
  incorporate available keeps := Transactions.hasCodes_incorporateTxIntoBlock (keeps available)
  join available keeps h := BodyState.hasCodes_joinCall h (keeps available)
  system h available := systemCall_hasCodes available h
  transaction _ h available := (Transactions.processTransaction_hasCodes h available).1
  frame hcheck h available := (Transactions.processFrameTransaction_codes available hcheck h).1

/-- The body of a block keeps the code of each account available. -/
theorem applyBody_hasCodes {config : ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : BlockState} {output : BlockOutput fork}
    (available : HasCodes (.ofBlock start)) (h : applyBody config env block start = .ok output) :
    HasCodes (.ofBlock output.block) :=
  bodyInvariant_hasCodes.applyBody available h

/-! ## Failures with no missing code -/

/-- Whether an error of a block is for a missing code.

It is an abort, a failure of the state, or a transaction kept out of the block for that code. -/
private def Missing (e : BlockError) : Prop :=
  ∃ c, e = .aborted (.state (.missingCode c)) ∨ e = .state (.missingCode c) ∨
    ∃ index, e = .invalidTransaction index (.missingCode c)

/-- An error of the state that is never a missing code gives no missing code of the block. -/
private theorem notMissing_state {α : Type} {x : Except State.StateError α}
    (h : ∀ c, x ≠ .error (.missingCode c)) : ∀ e, x = .error e → ¬Missing (.state e) :=
  fun e he ⟨c, hc⟩ => by
    rcases hc with hc | hc | ⟨_, hc⟩
    · cases hc
    · cases hc
      exact h c he
    · cases hc

/-- An abort with no missing code is no missing code of the block. -/
private theorem notMissing_aborted {α : Type} {x : Except EvmError α}
    (h : ∀ c, x ≠ .error (.state (.missingCode c))) : ∀ e, x = .error e → ¬Missing (.aborted e) :=
  fun e he ⟨c, hc⟩ => by
    rcases hc with hc | hc | ⟨_, hc⟩
    · cases hc
      exact h c he
    · cases hc
    · cases hc

/-- The leaves of a block body that holds every code never fail for a missing code.

Each of them keeps every code available. -/
private theorem leaves (config : ChainConfig) (env : BlockEnvironment fork)
    (block : Block fork Transaction) :
    BodyLeaves config env block (¬Missing ·) (fun s => HasCodes (.ofBlock s))
      (fun s => HasCodes (.ofBlock s)) HasCodes where
  plain _ ha hs _ hi := fun ⟨_, h⟩ => by
    rcases h with h | h | ⟨_, h⟩
    · exact ha _ h
    · exact hs _ h
    · exact hi _ _ h
  dao _ _ := notMissing_state fun _ => foldlM_ne_error_of_step (fun _ _ h => by
    rcases TransactionState.error_moveEther h with h | h <;> cases h) _ _
  dao_inv _ _ available h := bodyInvariant_hasCodes.daoTransfer available h
  start _ available := notMissing_aborted fun c =>
    startSystemCalls_ne_error (fun s => HasCodes (.ofBlock s))
      (fun _ target data codes => systemCall_ne_missingCode env target data codes c)
      (fun b _ _ _ codes called h => by
        obtain ⟨_, hb⟩ := BodyState.joinCall_ok_of_hasCodes b (systemCall_hasCodes codes called)
        rw [hb] at h
        cases h)
      (fun _ _ _ _ _ codes called joined =>
        bodyInvariant_hasCodes.joinSystemCall codes called joined)
      available
  start_inv _ _ available h := bodyInvariant_hasCodes.startSystemCalls available h
  inclusion _ _ _ available _ he := fun ⟨_, h⟩ => by
    rcases h with h | h | ⟨_, h⟩ <;> cases h
    exact Transactions.checkInclusion_ne_missingCode available _ he
  frameRejected _ := fun ⟨_, h⟩ => by rcases h with h | h | ⟨_, h⟩ <;> cases h
  process _ _ _ available _ :=
    notMissing_aborted (Transactions.processTransaction_ne_missingCode available)
  process_out _ _ _ _ available _ h := (Transactions.processTransaction_hasCodes h available).1
  transaction_inv _ _ _ _ available h := bodyInvariant_hasCodes.applyTransaction available h
  joinCall body _ available _ h := by
    obtain ⟨b, hb⟩ := BodyState.joinCall_ok_of_hasCodes body available
    rw [hb] at h
    cases h
  withdraw _ _ _ := notMissing_state fun _ => withdrawalState_ne_error nofun
  withdraw_out _ _ _ available h := bodyInvariant_hasCodes.withdrawalState_rel h available
  withdraw_inv _ _ _ _ available withdrawn joined :=
    (bodyInvariant_hasCodes (fork := fork)).join available
      (bodyInvariant_hasCodes.withdrawalState_rel withdrawn) joined
  skip_inv _ _ available := available
  code s target available _ h := by
    obtain ⟨code, hcode⟩ := available target
    have hat : (TransactionState.ofBlock s).getAccountCode target = .ok code := by
      simp only [TransactionState.getAccountCode, hcode]
    rw [hat] at h
    cases h
  call _ target data available := notMissing_aborted (systemCall_ne_missingCode env target data
    available)
  call_failed _ _ _ _ _ _ _ _ := fun ⟨_, h⟩ => by rcases h with h | h | ⟨_, h⟩ <;> cases h
  call_out _ _ _ _ available h := systemCall_hasCodes available h
  call_inv _ _ _ _ _ available called joined :=
    bodyInvariant_hasCodes.joinSystemCall available called joined
  rewards _ _ := notMissing_state fun _ => payRewards_ne_error nofun

/-- The frame transactions of a block body that holds every code never fail for a missing code.

Each of them keeps every code available. -/
private theorem frameLeaves (env : BlockEnvironment fork) (block : Block fork Transaction) :
    FrameLeaves env block (¬Missing ·) (fun s => HasCodes (.ofBlock s)) HasCodes where
  inclusion _ _ _ _ _ _ _ he := fun ⟨_, h⟩ => by
    rcases h with h | h | ⟨_, h⟩ <;> cases h
    exact Transactions.checkFrameInclusion_ne_missingCode _ he
  invalid _ _ _ _ _ _ _ _ _ _ := fun ⟨_, h⟩ => by rcases h with h | h | ⟨_, h⟩ <;> cases h
  aborted _ _ _ _ _ available hcheck _ he := fun ⟨c, h⟩ => by
    rcases h with h | h | ⟨_, h⟩ <;> cases h
    exact Transactions.processFrameTransaction_ne_missingCode available hcheck c he
  out _ _ _ _ _ _ available hcheck h :=
    (Transactions.processFrameTransaction_codes available hcheck h).1
  inv _ _ _ _ _ _ available h := bodyInvariant_hasCodes.applyFrameTransaction available h

/-- The body of a block on a block state that holds every code never aborts for a missing code.

Nor does it fail with that error outside a call. -/
theorem applyBody_ne_missingCode (config : ChainConfig) (env : BlockEnvironment fork)
    (block : Block fork Transaction)
    {start : BlockState} (available : HasCodes (.ofBlock start))
    (codeHash : Hash32) :
    applyBody config env block start ≠ .error (.aborted (.state (.missingCode codeHash))) ∧
      applyBody config env block start ≠ .error (.state (.missingCode codeHash)) := by
  have fails := (leaves config env block).errorsMeet_applyBody (frameLeaves env block) available
  exact ⟨fun h => fails _ h ⟨codeHash, .inl rfl⟩, fun h => fails _ h ⟨codeHash, .inr (.inl rfl)⟩⟩

/-- A block that passes its transition leaves a state that holds every code.

The state before the block must hold every code. -/
theorem stateTransition_hasCodes {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} (available : chain.state.HasCodes)
    (h : stateTransition chain block checkSeal = .ok post) : post.HasCodes := by
  obtain ⟨run, rfl⟩ := stateTransition_steps h
  obtain ⟨_, -, hbody, -⟩ := runBody_eq_ok.mp run.bodyOk
  -- The state after the block is the state that the output of its body gives.
  dsimp only [StateTransitionRun.result, BodyResult.postState]
  have codes := applyBody_hasCodes ((State.State.hasCodes_ofState_iff _).mpr available) hbody
  intro address account hacc
  obtain ⟨code, hcode⟩ := codes address
  rw [State.BlockState.getAccountOptional_applyChanges] at hacc
  rw [State.BlockState.getCode_applyChanges]
  have : (TransactionState.ofBlock run.body.output.block).getAccount address = account := by
    simp [TransactionState.getAccount, hacc]
  rw [this] at hcode
  exact ⟨code, hcode⟩

/-- The transition of a block on a state that holds every code never fails for a missing code. -/
private theorem errorsMeet_stateTransition_missing {chain : BlockChain}
    {block : Block fork Transaction}
    {checkSeal : Bool} (available : chain.state.HasCodes) :
    ErrorsMeet (¬Missing ·) (stateTransition chain block checkSeal) :=
  errorsMeet_stateTransition_of_plain
    -- An error of the checks is no abort, no error of the state and no excluded transaction.
    --
    -- So it is no missing code.
    (fun _ ha hs _ hi ⟨_, h⟩ => by
      rcases h with h | h | ⟨_, h⟩
      · exact ha _ h
      · exact hs _ h
      · exact hi _ _ h)
    -- The system calls, the transactions and the requests each keep every code available.
    fun _ => (leaves _ _ _).errorsMeet_applyBody (frameLeaves _ _)
      ((State.State.hasCodes_ofState_iff _).mpr available)

/-- The transition of a block never aborts for a missing code, on a state that holds every code.

Nor does it fail with that error outside a call. -/
theorem stateTransition_ne_missingCode (chain : BlockChain) (block : Block fork Transaction)
    (checkSeal : Bool) (available : chain.state.HasCodes) (codeHash : Hash32) :
    stateTransition chain block checkSeal ≠ .error (.aborted (.state (.missingCode codeHash))) ∧
      stateTransition chain block checkSeal ≠ .error (.state (.missingCode codeHash)) := by
  exact ⟨fun h => errorsMeet_stateTransition_missing available _ h ⟨codeHash, .inl rfl⟩,
    fun h => errorsMeet_stateTransition_missing available _ h ⟨codeHash, .inr (.inl rfl)⟩⟩

/-- No transaction of a block is invalid for the missing code of its sender.

The state of the chain must hold the code of every account. -/
theorem stateTransition_ne_invalidTransaction_missingCode (chain : BlockChain)
    (block : Block fork Transaction) (checkSeal : Bool) (available : chain.state.HasCodes)
    (index : Nat) (codeHash : Hash32) :
    stateTransition chain block checkSeal ≠
      .error (.invalidTransaction index (.missingCode codeHash)) :=
  fun h => errorsMeet_stateTransition_missing available _ h ⟨codeHash, .inr (.inr ⟨index, rfl⟩)⟩

end EthLib.Execution.Blocks
