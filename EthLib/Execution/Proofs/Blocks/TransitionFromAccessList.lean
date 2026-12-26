module

public import EthLib.Execution.Proofs.Blocks.TransactionsFromAccessList
import EthLib.Execution.Proofs.State.Root

/-!
# Proofs: a client that validates a block from its block access list

A model of such a client, the theorems on what it accepts, and the hypotheses it keeps.

It accepts only blocks that pass the transition, for any claimed list, unless two codes collide.

It accepts each block that passes, from any list with the hash in the header.

The only other cases there are collisions of two lists or of two codes.

The theorems exclude a block that wipes storage which the list does not show.

Sources: EIP-7928, [BAL Design Choice][choice] and [State Transition Function][validate].

[choice]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#bal-design-choice
[validate]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#state-transition-function
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions

variable {fork : Fork}

/-! ## The model

EIP-7928 gives no algorithm for parallel runs, and a client chooses its own, so this is a model. -/

/-- The steps of a body from Glamsterdam after its transactions, whose output is `output`.

They are the withdrawals, the requests and the hash of the list, as in the specification. -/
def applyAfterTransactions (hFork : .glamsterdam ≤ fork) (config : ChainConfig)
    (env : BlockEnvironment fork) (block : Block fork Transaction) (output : BodyOutput fork) :
    Except BlockError (BlockOutput fork) := do
  -- EIP-7928 gives these steps the position `n + 1` after `n` transactions.
  let body := output.body.beginBlockAccessIndex (UInt32.ofNat (block.transactions.length + 1))
  let withdrawals := block.withdrawals (Nat.le_trans (by decide) hFork)
  let tx ← (withdrawalState fork body.blockState withdrawals).mapError .state
  let body ← (body.joinCall tx).mapError .state
  let read ← blockRequests config.depositContractAddress env body output.logs
  let accessListHash ← accessListHashOf fork read.body block.header.gasLimit
  return { output with body := read.body, requests := read.requestLists, accessListHash }

/-- The transition of a block from Glamsterdam, whose transactions `run` runs.

With the transactions run in order, it is the transition of the specification. -/
def stateTransitionBy (hFork : .glamsterdam ≤ fork) (chain : BlockChain)
    (block : Block fork Transaction) (checkSeal : Bool)
    (run : BlockEnvironment fork → BodyState → Except BlockError (BodyOutput fork)) :
    Except BlockError (BodyResult fork) := do
  let active := chain.config.activeFork block.header.number block.header.timestamp.toNat
  unless active = some fork do throw (.wrongFork active fork)
  checkBlock chain.config checkSeal chain.recent block
  let hashes ← recentHashes chain.recent
  let env := blockEnvironment chain.config hashes block.header
  let started ← (startSystemCalls env block.header.parentHash
    (.init { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅
             storageClears := ∅ })).mapError .aborted
  let output ← run env started
  let output ← applyAfterTransactions hFork chain.config env block output
  let roots ← outputRoots block.transactions block.withdrawals output output.block.applyChanges
  firstFailure (outputChecks block.header output roots)
  return { output, roots }

/-- Run the transactions of a block as a client with the list `bal` does.

Each one runs alone, and the steps after them get the state that the list gives there. -/
def runTransactionsFromAccessList (pre : State) (bal : BlockAccessList)
    (transactions : List Transaction) (env : BlockEnvironment fork) (body : BodyState) :
    Except BlockError (BodyOutput fork) := do
  let output ← applyTransactionsFromAccessList env pre bal body transactions
  let state := applyAccessList pre (bal.upTo (UInt32.ofNat transactions.length))
  return { output with body := { output.body with
    blockState := { preState := state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅
                    storageClears := ∅ } } }

/-- Validate a block with the claimed list `bal`, and give the state after it.

The list is the decoded one, so the model compares lists where the EIP compares their encodings.

It differs from the transition of the specification in the run of the transactions.

It also compares the built list with the claimed one. -/
def stateTransitionFromAccessList (hFork : .glamsterdam ≤ fork) (chain : BlockChain)
    (block : Block fork Transaction) (bal : BlockAccessList) (checkSeal : Bool := true) :
    Except BlockError State := do
  let result ← stateTransitionBy hFork chain block checkSeal
    (runTransactionsFromAccessList chain.state bal block.transactions)
  -- EIP-7928: a block whose claimed list is not the one that its execution gives is invalid.
  --
  -- The header has the hash of that one, so an accepted list has the hash in the header.
  --
  -- The error reuses that of a wrong hash; with a collision, its two hashes can be equal.
  unless result.output.body.accessListBuilder.build = bal do
    throw (.wrongBlockAccessListHash (block.header.blockAccessListHash hFork)
      (BlockAccessList.hash bal).toOption)
  return result.postState

/-- A step that writes nothing keeps the block state. -/
private theorem runAsTransaction_ok (block : BlockState) :
    runAsTransaction block (fun tx => .ok tx) = .ok block := by
  simp [runAsTransaction, TransactionState.ofBlock, TransactionState.incorporateTxIntoBlock,
    Std.ExtTreeMap.foldl_eq_foldl_toList, Std.ExtTreeSet.foldl_eq_foldl_toList,
    Std.ExtTreeMap.toList_eq_nil_iff.mpr, Std.ExtTreeSet.toList_eq_nil_iff.mpr,
    Except.mapError, bind, Except.bind, pure, Except.pure]

/-- With the run in order, the transition with a given run is the transition of the specification.

They give the same result or the same error, so the model has the steps of the specification. -/
theorem stateTransitionWith_eq_stateTransitionBy (hFork : .glamsterdam ≤ fork) (chain : BlockChain)
    (block : Block fork Transaction) (checkSeal : Bool) :
    stateTransitionWith .none chain block checkSeal =
      stateTransitionBy hFork chain block checkSeal fun env body =>
        applyTransactions env body block.transactions := by
  have hParis : Fork.paris ≤ fork := Nat.le_trans (by decide) hFork
  have hShapella : Fork.shapella ≤ fork := Nat.le_trans (by decide) hFork
  rw [stateTransitionWith]
  simp only [liftExcept_except]
  rw [show runBodyWith .none chain block = runBody chain block from rfl, runBody_unfold]
  -- From Paris no DAO transfer runs and no reward is paid.
  simp only [applyBody_unfold, daoTransfer_of_paris_le hParis, hShapella, ↓reduceDIte,
    payRewards_of_paris_le hParis, runAsTransaction_ok]
  unfold stateTransitionBy applyAfterTransactions
  simp only [bind_assoc, pure_bind]
  rfl

/-! ## Step 1: one call after the transactions

The client runs it on the state of the list, and the transition on the state in order. -/

/-- Two bodies read alike: their block states do, and their builders hold the same records. -/
structure BodyState.ReadsAlike (body other : BodyState) : Prop where
  /-- The block states read alike. -/
  blockState : body.blockState.ReadsAlike other.blockState
  /-- The block states at the start of the position read alike. -/
  start : body.accessListBuilder.positionStartState.ReadsAlike
    other.accessListBuilder.positionStartState
  /-- The builders differ in the block state at the start of the position alone. -/
  builder : other.accessListBuilder = { body.accessListBuilder with
    positionStartState := other.accessListBuilder.positionStartState }

/-- Two calls that agree join two bodies that read alike, and leave two that read alike. -/
theorem BodyState.ReadsAlike.joinCall {body other next : BodyState}
    {tx tx' : TransactionState}
    -- The bodies before the calls read alike.
    (alike : body.ReadsAlike other)
    -- Each account after the first call has no code, a written code, or its code hash before.
    (origin : KeepsCodeOrigin (.ofBlock body.blockState) tx)
    -- The calls agree on every account and word, and on the code of each account before them.
    (agrees : tx.AgreesOn (fun _ => True) (fun _ _ => True) (fun codeHash => ∃ address,
      ((TransactionState.ofBlock body.blockState).getAccount address).codeHash = codeHash) tx')
    -- The first call joins the first body, and gives `next`.
    (h : body.joinCall tx = .ok next) :
    -- The second call joins the other body, and gives one that reads as `next`.
    ∃ next', other.joinCall tx' = .ok next' ∧ next.ReadsAlike next' := by
  obtain ⟨builder, record, rfl⟩ := BodyState.joinCall_eq_ok h
  have code : ∀ address, (tx.getAccount address).codeHash = EMPTY_CODE_HASH ∨
      (tx.getAccount address).codeHash ∈ tx.codeWrites ∨ ∃ before,
        ((TransactionState.ofBlock body.blockState).getAccount before).codeHash =
          (tx.getAccount address).codeHash := fun address =>
    (origin.2.2 address).imp_right (.imp_right fun kept => ⟨address, kept.symm⟩)
  have fresh := TransactionState.AgreesOn.ofBlock alike.start
  have record' := AccessListBuilder.recordCall_restart (tx' := tx')
    (start := other.accessListBuilder.positionStartState)
    (fun address => fresh.getAccount_eq (.inr trivial))
    (fun address key => fresh.getStorage_eq (.inr (.inr trivial))) agrees.tracker
    (fun address written wrote => by
      have account : tx.getAccount address = written.getD EMPTY_ACCOUNT := by
        simp [TransactionState.getAccount, TransactionState.getAccountOptional, wrote]
      exact agrees.getCode_eq (account ▸ code address)) record
  rw [← alike.builder] at record'
  refine ⟨_, by unfold BodyState.joinCall; rw [record']; rfl, ?_, ?_, rfl⟩
  · exact readsAlike_incorporateTxIntoBlock origin agrees
  · rw [(AccessListBuilder.recordCall_position record).2]
    exact alike.start

/-- The withdrawals change balances alone, so they keep each code hash. -/
private theorem keepsCodeOrigin_withdrawalState {block : BlockState}
    {withdrawals : List Withdrawal} {tx : TransactionState}
    (h : withdrawalState fork block withdrawals = .ok tx) : KeepsCodeOrigin (.ofBlock block) tx :=
  foldlM_ok_rel KeepsCodeOrigin .refl .trans
    (fun _ _ _ step => .modifyState_of_keeps (fun _ _ credit => codeHash_credit credit) step) h

/-- Each account after a system call has no code, a written code, or its code hash before. -/
theorem keepsCodeOrigin_systemCall {env : BlockEnvironment fork} {block : BlockState}
    {target : Address} {data : ByteArray} {out : SystemCallOutput}
    (h : systemCall env block target data = .ok out) :
    KeepsCodeOrigin (.ofBlock block) out.postState := by
  rw [systemCall_unfold] at h
  split at h <;>
  · obtain ⟨call, ran, h⟩ := bind_ok_iff.mp h
    cases h
    exact keepsCodeOrigin_processMessageCall ran

/-- The calls to request contracts run alike on two bodies that read alike. -/
private theorem foldlM_readRequest_of_readsAlike {env : BlockEnvironment fork} :
    ∀ (contracts : List RequestContract) {soFar last : RequestsOutput} {other : BodyState},
      soFar.body.ReadsAlike other →
      contracts.foldlM (readRequest env) soFar = .ok last →
      ∃ other', contracts.foldlM (readRequest env) { soFar with body := other } =
          .ok { last with body := other' } ∧ last.body.ReadsAlike other'
  | [], _, _, _, alike, h => by
    cases h
    exact ⟨_, rfl, alike⟩
  | contract :: rest, soFar, _, other, alike, h => by
    rw [List.foldlM_cons] at h ⊢
    obtain ⟨next, step, h⟩ := bind_ok_iff.mp h
    obtain ⟨out, called, joined, lists⟩ := readRequest_eq_ok step
    obtain ⟨out', called', same, agrees⟩ := checkedSystemCall_agrees
      ⟨fun address _ => ⟨address, rfl⟩⟩ alike.blockState called
      ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩
    obtain ⟨mid, joined', alike⟩ := alike.joinCall
      (keepsCodeOrigin_systemCall (checkedSystemCall_ok called).2.1) agrees joined
    obtain ⟨other', h', alike⟩ := foldlM_readRequest_of_readsAlike rest alike h
    refine ⟨other', bind_ok_iff.mpr ⟨{ next with body := mid }, ?_, h'⟩, alike⟩
    rw [readRequest_unfold]
    simp only [called', joined', Except.mapError, bind, Except.bind, pure, Except.pure, lists]
    rw [same]

/-! ## Step 2: the block

The steps after the transactions keep their changes, and run alike on bodies that read alike. -/

variable {hFork : .glamsterdam ≤ fork} {chain : BlockChain} {block : Block fork Transaction}
  {bal : BlockAccessList} {checkSeal : Bool}

/-- The steps after the transactions keep every change of the positions before them. -/
private theorem applyAfterTransactions_sameChangesThrough {config : ChainConfig}
    {env : BlockEnvironment fork} {txs : BodyOutput fork} {output : BlockOutput fork}
    (hlength : block.transactions.length < 2 ^ 32 - 1)
    (h : applyAfterTransactions hFork config env block txs = .ok output) :
    output.body.accessListBuilder.SameChangesThrough (UInt32.ofNat block.transactions.length)
      txs.body.accessListBuilder := by
  have hPectra : Fork.pectra ≤ fork := Nat.le_trans (by decide) hFork
  have before : UInt32.ofNat block.transactions.length <
      UInt32.ofNat (block.transactions.length + 1) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (show _ < 2 ^ 32 by omega),
      UInt32.toNat_ofNat_of_lt' (show _ < 2 ^ 32 by omega)]
    omega
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, joined, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, requested, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h
  have joined := mapError_ok_iff.mp joined
  obtain ⟨_, _, -, read, rfl⟩ := (blockRequests_eq_ok requested).2 hPectra
  obtain ⟨_, record, position⟩ := BodyState.joinCall_eq_ok joined
  exact (readRequests_sameChangesThrough ((readRequests_of_pectra hPectra).trans read)
    (by rw [position, (AccessListBuilder.recordCall_position record).1]; exact before)).trans
    ((BodyState.joinCall_sameChangesThrough joined before).trans
      (AccessListBuilder.sameChangesThrough_beginBlockAccessIndex _ _ _ _))

/-- The steps after the transactions run alike on two bodies that read alike. -/
private theorem applyAfterTransactions_of_readsAlike {config : ChainConfig}
    {env : BlockEnvironment fork} {txs : BodyOutput fork} {output : BlockOutput fork}
    {body : BodyState}
    -- The two builders after the transactions hold the same records.
    (records : body.accessListBuilder.accounts = txs.body.accessListBuilder.accounts)
    -- The two block states after them read alike.
    (alike : txs.block.ReadsAlike body.blockState)
    -- The steps run from the first body, and give `output`.
    (h : applyAfterTransactions hFork config env block txs = .ok output) :
    -- They run from the other body too, with the same output except the body.
    ∃ after : BodyState, applyAfterTransactions hFork config env block { txs with body } =
        .ok { output with body := after } ∧
      -- The two builders at the end hold the same records.
      after.accessListBuilder.accounts = output.body.accessListBuilder.accounts ∧
      -- The two block states at the end read alike.
      output.block.ReadsAlike after.blockState := by
  have hPectra : Fork.pectra ≤ fork := Nat.le_trans (by decide) hFork
  obtain ⟨_, txOk, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, joined, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, requested, h⟩ := bind_ok_iff.mp h
  obtain ⟨hash, hashOk, h⟩ := bind_ok_iff.mp h
  cases h
  have begun : (txs.body.beginBlockAccessIndex
      (UInt32.ofNat (block.transactions.length + 1))).ReadsAlike
      (body.beginBlockAccessIndex (UInt32.ofNat (block.transactions.length + 1))) :=
    ⟨alike, alike, by
      simp only [BodyState.beginBlockAccessIndex, AccessListBuilder.beginBlockAccessIndex,
        records]⟩
  have txOk := mapError_ok_iff.mp txOk
  obtain ⟨tx, txOk', agrees⟩ := withdrawalState_agrees begun.blockState txOk
    ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩
  obtain ⟨withdrawn, joined', alike⟩ := begun.joinCall (keepsCodeOrigin_withdrawalState txOk)
    agrees (mapError_ok_iff.mp joined)
  obtain ⟨deposits, last, depositsOk, read, rfl⟩ := (blockRequests_eq_ok requested).2 hPectra
  obtain ⟨after, read', alike⟩ := foldlM_readRequest_of_readsAlike _ alike read
  have hashOk' : accessListHashOf fork after block.header.gasLimit = .ok hash := by
    have built : after.accessListBuilder.build = last.body.accessListBuilder.build := by
      rw [alike.builder]
      rfl
    simpa only [accessListHashOf, built] using hashOk
  refine ⟨after, ?_, by rw [alike.builder], alike.blockState⟩
  simp only [applyAfterTransactions, txOk', joined', blockRequests_unfold, hPectra, ↓reduceIte,
    depositsOk, readRequests_of_pectra hPectra, read', hashOk', Except.mapError, bind, Except.bind,
    pure, Except.pure]

/-- The steps of a block that passes when `run` runs its transactions.

On any other state it passes too, with a run that gives the same output on a body that reads alike.

That body must hold the same records. -/
theorem stateTransitionBy_steps {result : BodyResult fork}
    {run : BlockEnvironment fork → BodyState → Except BlockError (BodyOutput fork)}
    -- The block passes when `run` runs its transactions, and gives `result`.
    (h : stateTransitionBy hFork chain block checkSeal run = .ok result) :
    -- Some recent hashes, a body after the calls at the start and an output of `run` exist.
    ∃ hashes started txs,
      -- The hashes `hashes` come from the recent blocks of the chain.
      recentHashes chain.recent = .ok hashes ∧
      -- The system calls at the start run on the state of the chain, and give `started`.
      startSystemCalls (blockEnvironment chain.config hashes block.header) block.header.parentHash
        (.init { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
                 storageClears := ∅ }) = .ok started ∧
      -- The transactions run after them, and give `txs`.
      run (blockEnvironment chain.config hashes block.header) started = .ok txs ∧
      -- There are fewer than 2^32 transactions, and the end holds the changes that they record.
      block.transactions.length < 2 ^ 32 ∧
      result.output.body.accessListBuilder.SameChangesThrough
        (UInt32.ofNat block.transactions.length) txs.body.accessListBuilder ∧
      -- Take another state, on which the system calls at the start give `started'`.
      ∀ {state started'},
        startSystemCalls (blockEnvironment chain.config hashes block.header) block.header.parentHash
          (.init { preState := state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
                   storageClears := ∅ }) = .ok started' →
      -- Take a run that gives the same output there, but another body.
      ∀ run' body, run' (blockEnvironment chain.config hashes block.header) started' =
          .ok { txs with body } →
        -- The two bodies hold the same records, and their block states read alike.
        body.accessListBuilder.accounts = txs.body.accessListBuilder.accounts →
        txs.block.ReadsAlike body.blockState →
        -- Then the block passes on that state with that run, and gives some `result'`.
        ∃ result', stateTransitionBy hFork { chain with state } block checkSeal run' = .ok result' ∧
          -- The two builders at the end hold the same records.
          result'.output.body.accessListBuilder.accounts =
            result.output.body.accessListBuilder.accounts ∧
          -- The two states after the block read alike.
          result.postState.ReadsAlike result'.postState := by
  rw [stateTransitionBy] at h
  -- The equation keeps the `let`s of the fork and environment as `have`s; `dsimp only` drops them.
  dsimp only at h
  split at h
  swap
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rename_i activeOk
  obtain ⟨_, checksOk, h⟩ := bind_ok_iff.mp h
  obtain ⟨hashes, hashesOk, h⟩ := bind_ok_iff.mp h
  obtain ⟨started, startedOk, h⟩ := bind_ok_iff.mp h
  obtain ⟨txs, ran, h⟩ := bind_ok_iff.mp h
  obtain ⟨output, outputOk, h⟩ := bind_ok_iff.mp h
  obtain ⟨roots, rootsOk, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, outputChecksOk, h⟩ := bind_ok_iff.mp h
  cases h
  have hlength := length_transactions_lt_of_checkBlock (Nat.le_trans (by decide) hFork) checksOk
  refine ⟨hashes, started, txs, hashesOk, mapError_ok_iff.mp startedOk, ran, by omega,
    applyAfterTransactions_sameChangesThrough hlength outputOk,
    fun startedOk' run' body ran' records same => ?_⟩
  have startedOk := (mapError_ok_iff (g := BlockError.aborted)).mpr startedOk'
  obtain ⟨after, outputOk', records', same'⟩ :=
    applyAfterTransactions_of_readsAlike records same outputOk
  have agrees := same'.applyChanges
  -- The two states have the same root, so the checks of the header pass for both.
  have rootsOk' : outputRoots block.transactions block.withdrawals { output with body := after }
      after.blockState.applyChanges = .ok roots := by
    rw [outputRoots_unfold] at rootsOk ⊢
    rw [stateRoot_congr keccak256 (state2 := output.block.applyChanges)
      (fun address => agrees.account address trivial) fun address _ key => by
        rw [getD_storage, getD_storage]
        exact agrees.slot address key trivial]
    exact rootsOk
  have outputChecksOk' : firstFailure (outputChecks block.header { output with body := after }
      roots) = .ok () := outputChecksOk
  refine ⟨{ output := { output with body := after }, roots }, ?_, records', agrees⟩
  simp only [stateTransitionBy, activeOk, ↓reduceIte, checksOk, hashesOk, startedOk, ran',
    outputOk', BodyOutput.block, rootsOk', outputChecksOk', bind, Except.bind, pure, Except.pure]

/-! ## The theorems -/

/-- After some transactions of a block in order, two codes are a Keccak-256 collision.

The block state holds one, and the state before the block with the changes of the list the other. -/
def CodesCollideInBlock (chain : BlockChain) (block : Block fork Transaction)
    (bal : BlockAccessList) : Prop :=
  ∃ hashes started,
    -- The hashes `hashes` come from the recent blocks of the chain.
    recentHashes chain.recent = .ok hashes ∧
    -- The system calls at the start run on the state of the chain, and give `started`.
    startSystemCalls (blockEnvironment chain.config hashes block.header) block.header.parentHash
      (.init { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
               storageClears := ∅ }) = .ok started ∧
    -- The first `i` transactions run in order after them, and give `before`.
    ∃ i ≤ block.transactions.length, ∃ before,
      applyTransactions (blockEnvironment chain.config hashes block.header) started
        (block.transactions.take i) = .ok before ∧
      -- The two states hold codes that collide.
      CodesCollide before.block (applyAccessList chain.state (bal.upTo (UInt32.ofNat i)))

/-- The state meets the hypotheses for validation from the next block access list. -/
structure AccessListReady (state : State) : Prop where
  /-- No account is empty. -/
  noEmpty : state.NoEmptyAccount
  /-- Empty and absent accounts hold only zeros in storage. -/
  noStorage : EmptyAccountsHoldNoStorage
    { preState := state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
      storageClears := ∅ }
  /-- The state holds the code of each account. -/
  available : state.HasCodes
  /-- Each code read has its Keccak-256 hash. -/
  code : ∀ hash code,
    (TransactionState.ofBlock
      { preState := state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }).getCode hash = .ok code →
      keccak256 code = hash
  /-- No account with nonce 0 has the code hash of a delegation indicator. -/
  delegations : DelegationsHaveNonce (.ofBlock
    { preState := state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
      storageClears := ∅ })

/-- Each address that a run alone wipes had a nonzero nonce or code, or no storage, before. -/
def AccessListWipesAllowed (chain : BlockChain) (block : Block fork Transaction)
    (bal : BlockAccessList) : Prop :=
  ∀ hashes started, recentHashes chain.recent = .ok hashes →
    startSystemCalls (blockEnvironment chain.config hashes block.header) block.header.parentHash
      (.init { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
               storageClears := ∅ }) = .ok started →
    ∀ i before,
      applyTransactionsFromAccessList (blockEnvironment chain.config hashes block.header)
        chain.state bal started (block.transactions.take i) = .ok before →
      ∀ address ∈ before.block.storageClears, WipeAllowed chain.state address

/-- The client runs withdrawals and requests on the output of its own transactions. -/
private theorem stateTransitionBy_after {result : BodyResult fork}
    {run : BlockEnvironment fork → BodyState → Except BlockError (BodyOutput fork)}
    {hashes : List Hash32} {started : BodyState} {txs : BodyOutput fork}
    -- The transition succeeds.
    (h : stateTransitionBy hFork chain block checkSeal run = .ok result)
    -- The recent blocks give these hashes.
    (hashesOk : recentHashes chain.recent = .ok hashes)
    -- The calls at the start give the input to the transactions.
    (startedOk : startSystemCalls (blockEnvironment chain.config hashes block.header)
      block.header.parentHash
      (.init { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
               storageClears := ∅ }) = .ok started)
    -- The transactions give the output before withdrawals.
    (ran : run (blockEnvironment chain.config hashes block.header) started = .ok txs) :
    -- The remaining steps give the output of the block.
    applyAfterTransactions hFork chain.config (blockEnvironment chain.config hashes block.header)
      block txs = .ok result.output := by
  rw [stateTransitionBy] at h
  dsimp only at h
  split at h
  swap
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  simp only [hashesOk, startedOk, Except.mapError, ran, bind, Except.bind] at h
  obtain ⟨_, after, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h
  exact after

/-- The list supplies codes with their hashes and the ordered accounts supply the nonces. -/
private theorem rebuildReady_applyAccessList {pre : State} {ordered : BlockState}
    {changes : BlockAccessList}
    -- The state before the block is ready.
    (ready : RebuildReady pre
      { preState := pre, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- The transactions in order leave each delegation with a nonzero nonce.
    (delegations : DelegationsHaveNonce (.ofBlock ordered))
    -- Applying the changes of the list gives the same reads as the transactions in order.
    (same : ordered.ReadsAlike
      { preState := applyAccessList pre changes, accountWrites := ∅, storageWrites := ∅,
        codeWrites := ∅, storageClears := ∅ }) :
    -- The client can start the withdrawals from the state that the list gives.
    RebuildReady (applyAccessList pre changes)
      { preState := applyAccessList pre changes, accountWrites := ∅, storageWrites := ∅,
        codeWrites := ∅, storageClears := ∅ } := by
  refine .start ?_ ?_
  · -- Agreement covers only codes of accounts, but the next block needs every code to fit.
    intro hash code read
    rw [← BlockState.getCode_applyChanges, BlockState.applyChanges_ofPreState] at read
    exact keccak256_eq_of_getCode_applyAccessList _ (fun hash code read =>
      ready.code hash code (by
        rwa [← BlockState.getCode_applyChanges, BlockState.applyChanges_ofPreState])) read
  · intro address code
    rw [TransactionState.getAccount, same.account address trivial]
    exact delegations address code

/-- The steps after the transactions keep the state ready for the next block. -/
private theorem rebuildReady_applyAfterTransactions {config : ChainConfig}
    {env : BlockEnvironment fork} {txs : BodyOutput fork} {output : BlockOutput fork}
    {pre : State}
    -- The state after the transactions is ready.
    (ready : RebuildReady pre txs.block)
    -- The withdrawals and requests succeed and the builder gives the hash of the list.
    (h : applyAfterTransactions hFork config env block txs = .ok output) :
    -- The state that the client takes into the next block is ready.
    RebuildReady output.block.applyChanges
      { preState := output.block.applyChanges, accountWrites := ∅, storageWrites := ∅,
        codeWrites := ∅, storageClears := ∅ } := by
  obtain ⟨_, withdrawn, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, joined, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, requested, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h
  have keeps := keepsFollowable_rebuildReady (Nat.le_trans (by decide) hFork) pre env
  have after := (keeps.withdrawals _ _ _ ready (mapError_ok_iff.mp withdrawn)).keeps
  obtain ⟨_, -, rfl⟩ := BodyState.joinCall_eq_ok (mapError_ok_iff.mp joined)
  obtain ⟨_, _, -, read, rfl⟩ :=
    (blockRequests_eq_ok requested).2 (Nat.le_trans (by decide) hFork)
  have final := (readRequests_tracks (base := txs.block) keeps after
    ((readRequests_of_pectra (Nat.le_trans (by decide) hFork)).trans read)).1
  -- Applying the writes preserves each code read and the nonce and code hash of each account.
  refine .start ?_ ?_
  · intro hash code read
    rw [← BlockState.getCode_applyChanges, BlockState.applyChanges_ofPreState,
      BlockState.getCode_applyChanges] at read
    exact final.code hash code read
  · intro address code
    rw [BlockState.getAccount_applyChanges]
    exact final.delegations address code

/-- An accepted block passes in order and leaves the client ready, unless two codes collide. -/
theorem AccessListReady.stateTransition_or_codesCollideInBlock {post : State}
    -- The state before the block meets the five hypotheses.
    (ready : AccessListReady chain.state)
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- The client checks the storage that each run alone wipes.
    (hwipes : AccessListWipesAllowed chain block bal)
    -- The client accepts this block and returns its own state.
    (h : stateTransitionFromAccessList hFork chain block bal checkSeal = .ok post) :
    -- The state of the client meets the hypotheses again.
    (AccessListReady post ∧
      -- The block passes in order.
      ∃ ordered, stateTransition chain block checkSeal = .ok ordered ∧
        -- The two states after it read alike.
        post.ReadsAlike ordered) ∨
      -- The other case is a collision of codes in this block.
      CodesCollideInBlock chain block bal := by
  obtain ⟨result, passed, h⟩ := bind_ok_iff.mp h
  split at h
  swap
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rename_i built
  cases h
  subst built
  obtain ⟨hashes, started, _, hashesOk, startedOk, ran, hlength, confirmed, passes⟩ :=
    stateTransitionBy_steps passed
  have after := stateTransitionBy_after passed hashesOk startedOk ran
  have rebuild := RebuildReady.start ready.code ready.delegations
  obtain ⟨alone, aloneOk, ran⟩ := bind_ok_iff.mp ran
  cases ran
  obtain ⟨body, ordered, records, same⟩ | collide :=
    applyTransactions_of_applyTransactionsFromAccessList (Nat.le_trans (by decide) hFork)
      ready.noEmpty ready.noStorage ready.available ready.code ready.delegations
      hlength startedOk aloneOk confirmed
      (hwipes hashes started hashesOk startedOk)
  · obtain ⟨result', passed', -, agrees⟩ :=
      passes startedOk (fun env body => applyTransactions env body block.transactions) body ordered
        records same.symm
    have transition : stateTransition chain block checkSeal = .ok result'.postState := by
      rw [stateTransition, stateTransitionWith_eq_stateTransitionBy hFork, passed']
      rfl
    refine .inl ⟨?_, _, transition, agrees⟩
    -- The run in order supplies the nonces and code hashes just before withdrawals.
    have keeps := keepsFollowable_rebuildReady (Nat.le_trans (by decide) hFork) chain.state
      (blockEnvironment chain.config hashes block.header)
    obtain ⟨startReady, -, -, index⟩ := startSystemCalls_tracks
      (base := started.blockState) keeps rebuild startedOk
    have fit := (applyTransactions_tracks (base := started.blockState) keeps block.transactions
      0 ⟨started, .zero, 0, [], [], []⟩ _ startReady
      (by rw [index]; exact Nat.le_refl _) (by omega) ordered).1
    -- Switch to the state of the list for the client's withdrawals and request contracts.
    have final := rebuildReady_applyAfterTransactions
      (rebuildReady_applyAccessList rebuild fit.delegations same) after
    -- The accounts and storage of the ordered result give the other three hypotheses.
    have paris : .paris ≤ fork := Nat.le_trans (by decide) hFork
    refine
      { noEmpty address empty := stateTransition_noEmptyAccount paris ready.noEmpty transition
          address ((agrees.account address trivial).trans empty)
        noStorage := ?_, available := ?_, code := final.code, delegations := final.delegations }
    · intro address empty key
      have alike := agrees.blockState
      rw [← alike.slot address key trivial]
      apply emptyAccountsHoldNoStorage_stateTransition paris ready.noStorage transition address
      simpa only [TransactionState.EmptyAt, TransactionState.getAccount,
        alike.account address trivial] using empty
    · intro address account held
      rw [← agrees.code address account held]
      exact stateTransition_hasCodes ready.available transition address account
        ((agrees.account address trivial).trans held)
  · exact .inr ⟨hashes, started, hashesOk, startedOk, collide⟩

/-- From Glamsterdam, a block that a client accepts passes the transition, under these hypotheses.

For any claimed list, the other case is a collision of a code in order and a code of the list.

A client can check the hypothesis on wiped storage on its own runs.

Each accepted block keeps the other hypotheses on the state of the client. -/
theorem stateTransition_of_stateTransitionFromAccessList {post : State}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- Assumed of the state before, as on mainnet: no account is empty.
    (noEmpty : chain.state.NoEmptyAccount)
    -- Assumed of the state before, as on mainnet: no empty or absent account holds a nonzero word.
    (noStorage : EmptyAccountsHoldNoStorage
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- Assumed of the state before, as on mainnet: it holds the code of each account.
    (available : chain.state.HasCodes)
    -- Assumed of the state before, as on mainnet: each code read in it has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- Assumed of the state before, as on mainnet: no account with nonce 0 has a delegation.
    (hdelegations : DelegationsHaveNonce (.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }))
    -- Each account whose storage a run alone wipes had a nonzero nonce or code, or no storage.
    --
    -- At any other account, the list does not show that the storage is gone.
    (hwipes : AccessListWipesAllowed chain block bal)
    -- The client accepts the block with the list `bal`, and gives the state `post`.
    (h : stateTransitionFromAccessList hFork chain block bal checkSeal = .ok post) :
    -- Case 1: the block passes the transition, and the two states after it read alike.
    (∃ ordered, stateTransition chain block checkSeal = .ok ordered ∧ post.ReadsAlike ordered) ∨
      -- Case 2: two codes are a Keccak-256 collision.
      CodesCollideInBlock chain block bal :=
  (AccessListReady.stateTransition_or_codesCollideInBlock
    { noEmpty, noStorage, available, code := hcode, delegations := hdelegations }
    hFork hwipes h).imp_left And.right

/-- From Glamsterdam, a client accepts a block that passes the transition, under these hypotheses.

It accepts the block from any list with the hash in the header.

The other cases are a Keccak-256 collision of two lists or of two codes. -/
theorem stateTransitionFromAccessList_of_stateTransition {ordered : State}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- Assumed of the state before, as on mainnet: no account is empty.
    (noEmpty : chain.state.NoEmptyAccount)
    -- Assumed of the state before, as on mainnet: no empty or absent account holds a nonzero word.
    (noStorage : EmptyAccountsHoldNoStorage
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- Assumed of the state before, as on mainnet: it holds the code of each account.
    (available : chain.state.HasCodes)
    -- Assumed of the state before, as on mainnet: each code read in it has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- Assumed of the state before, as on mainnet: no account with nonce 0 has a delegation.
    (hdelegations : DelegationsHaveNonce (.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }))
    -- Each account whose storage the transactions wipe had a nonzero nonce or code, or no storage.
    --
    -- At any other account, the list does not show that the storage is gone.
    (hwipes : ∀ hashes started output, recentHashes chain.recent = .ok hashes →
      startSystemCalls (blockEnvironment chain.config hashes block.header) block.header.parentHash
        (.init { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
                 storageClears := ∅ }) = .ok started →
      applyTransactions (blockEnvironment chain.config hashes block.header) started
        block.transactions = .ok output →
      ∀ address ∈ output.block.storageClears, WipeAllowed chain.state address)
    -- The block passes the transition, which gives the state `ordered`.
    (h : stateTransition chain block checkSeal = .ok ordered)
    -- The list has the hash in the header.
    (hbal : BlockAccessList.hash bal = .ok (block.header.blockAccessListHash hFork)) :
    -- Case 1: the client accepts the block, and the two states after it read alike.
    (∃ post, stateTransitionFromAccessList hFork chain block bal checkSeal = .ok post ∧
      ordered.ReadsAlike post) ∨
      -- Case 2: the list and the one that the block built are a Keccak-256 collision.
      CollidesWithBuilt chain block bal ∨
      -- Case 3: two codes are a Keccak-256 collision.
      CodesCollideInBlock chain block bal := by
  obtain ⟨result, passed, rfl⟩ := map_ok_iff.mp h
  -- The header has the hash of the list that the block built, so the list is that one.
  --
  -- Otherwise the encodings of the two lists collide.
  obtain ⟨-, -, bodyOk, checksOk⟩ := stateTransitionWith_eq_ok.mp passed
  obtain ⟨hashes, hashesOk, applied, -⟩ := runBody_eq_ok.mp bodyOk
  obtain ⟨_, valueOk, built⟩ := applyBody_accessListHash applied hFork
  rw [accessListHash_of_outputChecks hFork checksOk] at valueOk
  cases valueOk
  rcases BlockAccessList.hash_binding hbal built with rfl | ⟨_, _, encoded, encoded', collide⟩
  swap
  · exact .inr (.inl ⟨hashes, _, _, _, hashesOk, applied, encoded, encoded', collide⟩)
  rw [stateTransitionWith_eq_stateTransitionBy hFork] at passed
  obtain ⟨hashes, started, txs, hashesOk, startedOk, ran, hlength, built, passes⟩ :=
    stateTransitionBy_steps passed
  have wipes := hwipes hashes started txs hashesOk startedOk ran
  obtain same | collide := readsAlike_applyAccessList_of_applyTransactions
    (Nat.le_trans (by decide) hFork) noEmpty noStorage available hcode hdelegations hlength
    startedOk ran wipes built
  swap
  · exact .inr (.inr ⟨hashes, started, hashesOk, startedOk, _, Nat.le_refl _, txs,
      by rwa [List.take_length], collide⟩)
  obtain ⟨body, aloneOk, records⟩ | collide := applyTransactionsFromAccessList_of_applyTransactions
    (Nat.le_trans (by decide) hFork) noEmpty noStorage available hcode hdelegations hlength
    startedOk ran built wipes
  swap
  · exact .inr (.inr ⟨hashes, started, hashesOk, startedOk, collide⟩)
  obtain ⟨result', passed', records', agrees⟩ :=
    passes startedOk (runTransactionsFromAccessList chain.state _ block.transactions)
      { blockState := { preState := _, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅
                        storageClears := ∅ }
        accessListBuilder := body.accessListBuilder }
      (by rw [runTransactionsFromAccessList, aloneOk]; rfl) records same
  replace passed' : stateTransitionBy hFork chain block checkSeal _ = _ := passed'
  have same' : result'.output.body.accessListBuilder.build =
      result.output.body.accessListBuilder.build := by
    simp only [AccessListBuilder.build, records']
  refine .inl ⟨result'.postState, ?_, agrees⟩
  simp only [stateTransitionFromAccessList, passed', same', ↓reduceIte, bind, Except.bind, pure,
    Except.pure]

end EthLib.Execution.Blocks
