module

public import EthLib.Consensus.Proofs.Containers.Block
public import EthLib.Consensus.Proofs.Transition.Execution
public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.Payload
public import EthLib.Consensus.Proofs.Transition.PayloadInputs
public import EthLib.Consensus.Proofs.Transition.RootLinks
public import EthLib.Consensus.Proofs.Transition.StateTransition
public import EthLib.Engine.Proofs.ExecutionEngine
public import EthLib.Execution.Proofs.Blocks.SystemCall.BeaconRoots
public import EthLib.Execution.Proofs.Blocks.SystemCall.HistoryStorage
public import EthLib.Execution.Proofs.Blocks.Transition
public import EthLib.Execution.Proofs.Blocks.Validity
import EthLib.Consensus.Proofs.Transition.BlockRoots
import EthLib.Consensus.Proofs.Transition.Upgrade

/-!
# Proofs: parent beacon and payload roots in a revealed Gloas block

In a revealed Gloas block, EIP-4788 and EIP-2935 see the beacon parent and the bid's payload parent.

Before transactions run, EIP-4788 answers with the parent beacon block root for the block's time.

At the same point, EIP-2935 holds the parent block hash committed by the block's bid.
-/

@[expose] public section

namespace EthLib.Engine

open EthLib EthLib.Base EthLib.Consensus
open EthLib.Serialization.Ssz.SszType (hashTreeRoot)
open EthLib.Execution.Blocks
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Evm (BlockEnvironment)
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState BlockState)
open EthLib.Execution.Transactions (Transaction)

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A run of slots leaves a latest header whose state root is filled as it is. -/
private theorem latestBlockHeader_advanceSlotsAcross_of_ne_zero :
    ∀ (count : Nat) {first last : ForkedBeaconState preset},
      first.state.latestBlockHeader.stateRoot ≠ Vector.replicate 32 0 →
      advanceSlotsAcross config checks count first = .ok last →
        last.state.latestBlockHeader = first.state.latestBlockHeader
  | 0, first, last, _, ran => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    rfl
  | count + 1, first, last, filled, ran => by
    obtain ⟨next, step, rest⟩ := bind_ok_iff.mp ran
    obtain ⟨-, -, -, _, -, header⟩ := advanceSlotAcross_cases step
    rw [ite_eq_right filled] at header
    rw [latestBlockHeader_advanceSlotsAcross_of_ne_zero count (by rw [header]; exact filled) rest,
      header]

/-- After a checked block and at least one slot, the latest header has the block's root. -/
private theorem hashTreeRoot_latestBlockHeader_of_advanceSlotsAcross
    {parentFork : Fork} {state parentState : BeaconState preset parentFork}
    {engine : ExecutionEngine preset parentFork} {parent : SignedBeaconBlock preset parentFork}
    -- The parent block is accepted with state root verification.
    (parentOk : applySignedBlock config checks engine state parent true = .ok parentState)
    -- The parent state root is nonzero.
    (nonzero : parent.message.stateRoot ≠ Vector.replicate 32 0)
    {count : Nat} {last : ForkedBeaconState preset}
    -- At least one slot advances after the parent block.
    (slots : advanceSlotsAcross config checks (count + 1)
      { fork := parentFork, state := parentState } = .ok last) :
    -- The latest block header hashes to the parent block root.
    hashTreeRoot last.state.latestBlockHeader = hashTreeRoot parent.message := by
  obtain ⟨run, rfl⟩ := applySignedBlock_steps parentOk
  obtain ⟨bodyRoot, bodied, header⟩ := latestBlockHeader_processBlock run.processedOk
  obtain ⟨next, step, rest⟩ := bind_ok_iff.mp slots
  obtain ⟨-, -, -, root, hashed, filled⟩ := advanceSlotAcross_cases step
  have same : root = parent.message.stateRoot :=
    Except.ok.inj (hashed.symm.trans (run.rootOk rfl))
  have zero : ({ fork := parentFork, state := run.result } :
      ForkedBeaconState preset).state.latestBlockHeader.stateRoot = Vector.replicate 32 0 := by
    show run.processed.latestBlockHeader.stateRoot = _
    rw [header]
  rw [ite_eq_left zero] at filled
  have full : next.state.latestBlockHeader.stateRoot ≠ Vector.replicate 32 0 := by
    rw [filled, same]
    exact nonzero
  rw [latestBlockHeader_advanceSlotsAcross_of_ne_zero count full rest, filled, same]
  show hashTreeRoot { run.processed.latestBlockHeader with stateRoot := parent.message.stateRoot }
    = _
  rw [header]
  exact BeaconBlock.hashTreeRoot_header bodied

/-- A chain engine accepts a payload only with a block carrying the request's parent beacon root. -/
private theorem engine_block_of_verifyAndNotify {chain : BlockChain}
    {request : NewPayloadRequest preset fork}
    -- The fork is at or after Dencun.
    (dencun : .dencun ≤ fork)
    -- The execution engine accepted the payload request.
    (accepted : (executionEngine chain : ExecutionEngine preset fork).verifyAndNotifyNewPayload
      request = .ok true) :
    -- There is a built execution block, its recent hashes and its body output.
    ∃ (requests : Since .pectra fork (List ByteArray)) (executionFork : Fork)
      (block : Block executionFork Transaction) (hashes : List Hash32)
      (output : BlockOutput executionFork) (late : .dencun ≤ executionFork),
      -- The payload converts to that block.
      payloadBlock chain.config request.executionPayload request.parentBeaconBlockRoot
        requests = some ⟨executionFork, block⟩ ∧
      -- The header carries the request's parent beacon block root.
      block.header.parentBeaconBlockRoot late = request.parentBeaconBlockRoot dencun ∧
      -- The block passes block validation.
      checkBlock chain.config false chain.recent block = .ok () ∧
      -- The recent block hashes succeed.
      recentHashes chain.recent = .ok hashes ∧
      -- The body runs on the chain's starting block state.
      applyBody chain.config (blockEnvironment chain.config hashes block.header none) block
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅,
          codeWrites := ∅, storageClears := ∅ } = .ok output := by
  have checked : verifyAndNotify
      (executionEngine chain : ExecutionEngine preset fork).isValidBlockHash
      (executionEngine chain : ExecutionEngine preset fork).isValidVersionedHashes
      (executionEngine chain : ExecutionEngine preset fork).notifyNewPayload request =
        .ok true := accepted
  obtain ⟨requests, -, -, -, -, notified⟩ := verifyAndNotify_ok_true_iff.mp checked
  simp only [executionEngine] at notified
  cases made : payloadBlock chain.config request.executionPayload
    request.parentBeaconBlockRoot requests with
  | none => simp [made] at notified
  | some found =>
    obtain ⟨executionFork, block⟩ := found
    simp only [made] at notified
    obtain ⟨_, -, -, -, _, beacon, _, _, _, -, beaconOk, -, -, -, built⟩ :=
      payloadBlock_eq_some_iff.mp made
    have later : ∃ late : .dencun ≤ executionFork,
        beacon late = request.parentBeaconBlockRoot dencun := by
      simp only [sinceValue, dencun, ↓reduceDIte, Json.sinceOfOption] at beaconOk
      split at beaconOk
      · rename_i late
        cases beaconOk
        exact ⟨late, rfl⟩
      · cases beaconOk
    obtain ⟨late, same⟩ := later
    have carried : block.header.parentBeaconBlockRoot late = beacon late := by
      simp only [ExecutionPayload.toBlock, ExecutionPayload.toBlockUnchecked,
        ExecutionPayload.toHeader, bind_ok_iff] at built
      obtain ⟨_, ⟨_, -, _, -, _, -, _, ⟨_, -, shaped⟩, whole⟩, _, -, final⟩ := built
      cases final
      cases whole
      cases shaped
      rfl
    cases ran : stateTransition chain block (checkSeal := false) with
    | error fault => rw [ran] at notified; cases notified
    | ok post =>
      obtain ⟨-, blockOk, hashes, output, -, recent, body, -⟩ := stateTransition_eq_ok ran
      exact ⟨requests, executionFork, block, hashes, output, late, made, carried.trans same,
        blockOk, recent, body⟩

/-- Joining a single-account storage write into a body writes only that account and keeps codes. -/
private theorem joinCall_writesStorage {target : Address} {store : U256 → U256}
    {start : BlockState} {post : TransactionState}
    -- The system call writes only the storage of `target`.
    (writes : WritesStorage target store (.ofBlock start) post)
    {body joinedBody : BodyState}
    -- Joining that call into the body produces `joinedBody`.
    (join : body.joinCall post = .ok joinedBody) :
    -- The target account's storage matches `store`.
    (∀ slot, storageOf (.ofBlock joinedBody.blockState) target slot = store slot) ∧
      -- Every other account's storage is unchanged.
      (∀ other slot, other ≠ target → storageOf (.ofBlock joinedBody.blockState) other slot =
        storageOf (.ofBlock start) other slot) ∧
      -- Every account's code is unchanged.
      ∀ other, (TransactionState.ofBlock joinedBody.blockState).getAccountCode other =
        (TransactionState.ofBlock start).getAccountCode other := by
  unfold BodyState.joinCall at join
  obtain ⟨_, -, join⟩ := bind_ok_iff.mp join
  cases join
  refine ⟨fun slot => ?_, fun other slot differs => ?_, fun other => ?_⟩
  · exact (TransactionState.getStorage_incorporateTxIntoBlock post target _).trans (writes.1 slot)
  · exact (TransactionState.getStorage_incorporateTxIntoBlock post other _).trans
      (writes.2.1 other _ differs)
  · have account : post.getAccount other = (TransactionState.ofBlock start).getAccount other := by
      unfold TransactionState.getAccount
      rw [writes.2.2.1]
    unfold TransactionState.getAccountCode
    dsimp only
    rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock]
    change post.incorporateTxIntoBlock.getCode (post.getAccount other).codeHash = _
    rw [TransactionState.getCode_incorporateTxIntoBlock, account, writes.2.2.2]

/-- The 32 bytes of a root read as one word. -/
private theorem inputWord_of_hash32 (root : Hash32) :
    inputWord { data := root.toArray } = U256.fromBeBytes root := by
  have read := loadWord_wordBytes (U256.fromBeBytes root)
  rw [Execution.Evm.wordBytes, U256.toBeBytes_fromBeBytes] at read
  exact read

/-- After start system calls, EIP-4788 keeps its code and returns the block's parent beacon root. -/
private theorem beaconRoots_after_startSystemCalls {env : BlockEnvironment fork}
    {parentHash : Hash32} {start : BlockState} {ready : BodyState}
    -- The fork is at or after Dencun.
    (dencun : .dencun ≤ fork)
    -- The block number is positive and fits in a 256-bit word.
    (number : 1 ≤ env.number) (bound : env.number < 2 ^ 256)
    -- The block timestamp is nonzero.
    (time : env.timestamp ≠ 0)
    -- The EIP-4788 contract holds its bytecode before the system calls.
    (beacon : (TransactionState.ofBlock start).getAccountCode BEACON_ROOTS_ADDRESS =
      .ok BeaconRoots.CODE)
    -- From Pectra, the EIP-2935 contract holds its bytecode before the system calls.
    (history : .pectra ≤ fork → (TransactionState.ofBlock start).getAccountCode
      HISTORY_STORAGE_ADDRESS = .ok HistoryStorage.CODE)
    -- Running the start system calls produces `ready`.
    (calls : startSystemCalls env parentHash (.init start) = .ok ready) :
    -- The EIP-4788 contract still holds its bytecode.
    (TransactionState.ofBlock ready.blockState).getAccountCode BEACON_ROOTS_ADDRESS =
        .ok BeaconRoots.CODE ∧
      -- Querying EIP-4788 at the block timestamp returns the parent beacon block root.
      BeaconRoots.getRoot (storageOf (.ofBlock ready.blockState) BEACON_ROOTS_ADDRESS)
        (Execution.Evm.wordBytes env.timestamp) =
          some (U256.fromBeBytes (env.parentBeaconBlockRoot dencun)) := by
  obtain ⟨mid, first, -, second, last⟩ := startSystemCalls_eq_ok calls
  obtain ⟨out, called, join⟩ := first dencun
  rw [show (BodyState.init start).blockState = start from rfl] at called
  obtain ⟨out', called', -, -, writes⟩ := BeaconRoots.systemCall_set (env := env)
    (data := { data := (env.parentBeaconBlockRoot dencun).toArray }) dencun beacon
  obtain rfl : out' = out := Except.ok.inj (called'.symm.trans called)
  obtain ⟨stored, -, codes⟩ := joinCall_writesStorage writes join
  have untouched : ∀ slot, storageOf (.ofBlock ready.blockState) BEACON_ROOTS_ADDRESS slot =
        storageOf (.ofBlock mid.blockState) BEACON_ROOTS_ADDRESS slot ∧
      (TransactionState.ofBlock ready.blockState).getAccountCode BEACON_ROOTS_ADDRESS =
        (TransactionState.ofBlock mid.blockState).getAccountCode BEACON_ROOTS_ADDRESS := by
    intro slot
    by_cases pectra : .pectra ≤ fork
    · obtain ⟨next, nextOk, nextJoin⟩ := second pectra
      obtain ⟨next', nextOk', -, -, nextWrites⟩ := HistoryStorage.systemCall_set (env := env)
        (data := { data := parentHash.toArray }) pectra ((codes _).trans (history pectra))
        number bound
      obtain rfl : next' = next := Except.ok.inj (nextOk'.symm.trans nextOk)
      obtain ⟨-, away, code⟩ := joinCall_writesStorage nextWrites nextJoin
      exact ⟨away _ _ (by decide), code _⟩
    · rw [last pectra]
      exact ⟨rfl, rfl⟩
  refine ⟨(untouched 0).2.trans ((codes _).trans beacon), ?_⟩
  have word : inputWord (Execution.Evm.wordBytes env.timestamp) = env.timestamp :=
    loadWord_wordBytes _
  unfold BeaconRoots.getRoot
  rw [word, (untouched _).1, (untouched _).1, stored, stored]
  simp only [BeaconRoots.setRoot, ↓reduceIte, (BeaconRoots.timestampSlot_ne_rootSlot _).symm,
    inputWord_of_hash32]
  rw [ite_eq_left ⟨Execution.Evm.size_wordBytes _, time, trivial⟩]

/-- From Pectra, start system calls write the parent hash to EIP-2935 at the parent number slot. -/
private theorem historyStorage_after_startSystemCalls {env : BlockEnvironment fork}
    {parentHash : Hash32} {start : BlockState} {ready : BodyState}
    -- The fork is at or after Pectra.
    (pectra : .pectra ≤ fork)
    -- The block number is positive and fits in a 256-bit word.
    (number : 1 ≤ env.number) (bound : env.number < 2 ^ 256)
    -- EIP-4788 holds its bytecode before the system calls.
    (beacon : (TransactionState.ofBlock start).getAccountCode BEACON_ROOTS_ADDRESS =
      .ok BeaconRoots.CODE)
    -- EIP-2935 holds its bytecode before the system calls.
    (history : (TransactionState.ofBlock start).getAccountCode HISTORY_STORAGE_ADDRESS =
      .ok HistoryStorage.CODE)
    -- Running the start system calls produces `ready`.
    (calls : startSystemCalls env parentHash (.init start) = .ok ready) :
    -- EIP-2935 stores the parent hash at the slot of the parent block number.
    storageOf (.ofBlock ready.blockState) HISTORY_STORAGE_ADDRESS
      (HistoryStorage.slot (env.number - 1)) = U256.fromBeBytes parentHash := by
  have dencun : .dencun ≤ fork := Nat.le_trans (by decide) pectra
  obtain ⟨mid, first, -, second, -⟩ := startSystemCalls_eq_ok calls
  obtain ⟨out, called, join⟩ := first dencun
  rw [show (BodyState.init start).blockState = start from rfl] at called
  obtain ⟨out', called', -, -, writes⟩ := BeaconRoots.systemCall_set (env := env)
    (data := { data := (env.parentBeaconBlockRoot dencun).toArray }) dencun beacon
  obtain rfl : out' = out := Except.ok.inj (called'.symm.trans called)
  obtain ⟨-, -, codes⟩ := joinCall_writesStorage writes join
  obtain ⟨next, nextOk, nextJoin⟩ := second pectra
  obtain ⟨next', nextOk', -, -, nextWrites⟩ := HistoryStorage.systemCall_set (env := env)
    (data := { data := parentHash.toArray }) pectra ((codes _).trans history) number bound
  obtain rfl : next' = next := Except.ok.inj (nextOk'.symm.trans nextOk)
  obtain ⟨stored, -, -⟩ := joinCall_writesStorage nextWrites nextJoin
  rw [stored]
  simp only [HistoryStorage.setHash, ↓reduceIte, inputWord_of_hash32]

/-- An upgrade from Gloas keeps the block hash of the latest bid. -/
private theorem latestBid_blockHash_upgradeNext {hash : Hash32} {pre : ForkedBeaconState preset}
    {post : { post : ForkedBeaconState preset // pre.fork < post.fork }}
    (kept : ∃ gloas : .glamsterdam ≤ pre.fork,
      (pre.state.latestExecutionPayloadBid gloas).blockHash = hash)
    (computed : upgradeNext config checks pre = .ok post) :
    ∃ gloas : .glamsterdam ≤ post.val.fork,
      (post.val.state.latestExecutionPayloadBid gloas).blockHash = hash := by
  obtain ⟨fork, before⟩ := pre
  obtain ⟨gloas, same⟩ := kept
  change .glamsterdam ≤ fork at gloas
  cases fork <;> simp only [upgradeNext] at computed
  all_goals solve
    | cases computed
    | exact absurd gloas (by decide)

/-- From Gloas, advancing slots and upgrades keeps the block hash of the latest bid. -/
private theorem latestBid_blockHash_advanceSlotsAcross (hash : Hash32) :
    ∀ (count : Nat) {first last : ForkedBeaconState preset},
      (∃ gloas : .glamsterdam ≤ first.fork,
        (first.state.latestExecutionPayloadBid gloas).blockHash = hash) →
      advanceSlotsAcross config checks count first = .ok last →
        ∃ gloas : .glamsterdam ≤ last.fork,
          (last.state.latestExecutionPayloadBid gloas).blockHash = hash
  | 0, first, last, kept, ran => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact kept
  | count + 1, first, last, kept, ran => by
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ran
    obtain ⟨stepped, steppedOk, upgraded⟩ := bind_ok_iff.mp nextOk
    obtain ⟨_, cachedOk, -, -, -, -, bidKept, -⟩ := advanceSlot_cachedRoots steppedOk
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    have slotKept : ∃ gloas : .glamsterdam ≤ first.fork,
        (stepped.latestExecutionPayloadBid gloas).blockHash = hash := by
      obtain ⟨gloas, same⟩ := kept
      exact ⟨gloas, by rw [bidKept]; exact same⟩
    exact latestBid_blockHash_advanceSlotsAcross hash count (processUpgrades_induction
      (property := fun forked => ∃ gloas : .glamsterdam ≤ forked.fork,
        (forked.state.latestExecutionPayloadBid gloas).blockHash = hash)
      (fun held stepOk => latestBid_blockHash_upgradeNext held stepOk) slotKept upgraded) rest

/-- The parent beacon block keeps its root through empty slots up to the next block. -/
private theorem parentRoot_of_applySignedBlock_chain
    {parentFork : Fork} {state parentState : BeaconState preset parentFork}
    {parentEngine : ExecutionEngine preset parentFork}
    {parent : SignedBeaconBlock preset parentFork}
    -- The parent block is accepted with state root verification.
    (parentOk : applySignedBlock config checks parentEngine state parent true = .ok parentState)
    -- The parent state root is nonzero.
    (nonzero : parent.message.stateRoot ≠ Vector.replicate 32 0)
    {skipped : Nat} {before after : BeaconState preset fork}
    -- Empty slots advance from the parent state to `before`.
    (slots : advanceSlotsAcross config checks skipped
      { fork := parentFork, state := parentState } = .ok { fork := fork, state := before })
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    -- The next block is accepted from `before`.
    (applied : applySignedBlock config checks engine before signed true = .ok after) :
    -- The parent block hashes to the next block's parent root.
    hashTreeRoot parent.message = .ok signed.message.parentRoot ∧
      -- The resulting latest header records that same parent root.
      after.latestBlockHeader.parentRoot = signed.message.parentRoot := by
  obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
  obtain ⟨atSlot, newer, linked⟩ := processBlock_parentRoot run.processedOk
  obtain ⟨_, -, header⟩ := latestBlockHeader_processBlock run.processedOk
  refine ⟨?_, by show run.processed.latestBlockHeader.parentRoot = _; rw [header]⟩
  cases skipped with
  | zero =>
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at slots
    cases slots
    rw [atSlot, headerSlot_of_applySignedBlock parentOk] at newer
    exact absurd newer (UInt64.lt_irrefl _)
  | succ count =>
    have same := hashTreeRoot_latestBlockHeader_of_advanceSlotsAcross parentOk nonzero slots
    exact same.symm.trans linked

/-- In a revealed Gloas block, EIP-4788 and EIP-2935 see the beacon parent and bid parent hash.

Before the first transaction runs, EIP-4788 answers with the parent beacon block root.

At the same point, EIP-2935 holds the parent block hash committed by the block's bid. -/
theorem gloasEnvelope_systemContract_roots
    {parentFork : Fork} {state parentState : BeaconState preset parentFork}
    {parentEngine : ExecutionEngine preset parentFork}
    {parent : SignedBeaconBlock preset parentFork}
    -- The beacon chain accepts a signed parent block at any fork.
    (parentOk : applySignedBlock config checks parentEngine state parent true = .ok parentState)
    -- The parent's state root is not 32 zero bytes, which mark an unfilled header.
    (nonzero : parent.message.stateRoot ≠ Vector.replicate 32 0)
    {skipped : Nat} {before after : BeaconState preset fork}
    -- Any number of empty slots and fork upgrades advance the state.
    (slots : advanceSlotsAcross config checks skipped
      { fork := parentFork, state := parentState } = .ok { fork := fork, state := before })
    -- The next block is at a fork from Gloas.
    (gloas : .glamsterdam ≤ fork)
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    -- The beacon chain accepts the next block from `before`.
    (applied : applySignedBlock config checks engine before signed true = .ok after)
    {chain : BlockChain} {envelope : SignedExecutionPayloadEnvelope preset fork}
    -- Its payload envelope passes verification on the execution layer of `chain`.
    (revealed : verifyExecutionPayloadEnvelope config checks (executionEngine chain) after gloas
      envelope = .ok ())
    -- The chain holds the EIP-4788 beacon-roots contract bytecode.
    (beacon : (TransactionState.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅,
        codeWrites := ∅, storageClears := ∅ }).getAccountCode BEACON_ROOTS_ADDRESS =
      .ok BeaconRoots.CODE)
    -- The chain holds the EIP-2935 history-storage contract bytecode.
    (history : (TransactionState.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅,
        codeWrites := ∅, storageClears := ∅ }).getAccountCode HISTORY_STORAGE_ADDRESS =
      .ok HistoryStorage.CODE) :
    -- The parent beacon block has root `root`, named by both the new block and the envelope.
    ∃ root, hashTreeRoot parent.message = .ok root ∧ signed.message.parentRoot = root ∧
      envelope.message.parentBeaconBlockRoot = root ∧
    -- The execution layer builds an Amsterdam block from the payload and `root`.
    ∃ (requests : Since .pectra fork (List ByteArray)) (executionFork : Fork)
      (block : Block executionFork Transaction) (hashes : List Hash32),
      -- The execution block runs at Amsterdam.
      executionFork = .glamsterdam ∧
      -- The payload and beacon root build that execution block.
      payloadBlock chain.config envelope.message.payload (fun _ => root) requests =
          some ⟨executionFork, block⟩ ∧
      -- The recent block hashes of the chain succeed.
      recentHashes chain.recent = .ok hashes ∧
      -- The start system calls produce `ready`, from which the transactions run.
      ∃ (ready : BodyState) (txs : BodyOutput executionFork),
        startSystemCalls (blockEnvironment chain.config hashes block.header none)
          block.header.parentHash (.init
            { preState := chain.state, accountWrites := ∅,
              storageWrites := ∅, codeWrites := ∅, storageClears := ∅ }) = .ok ready ∧
        -- The block transactions run from `ready`.
        applyTransactions (blockEnvironment chain.config hashes block.header none) ready
          block.transactions = .ok txs ∧
        -- EIP-4788 still holds its bytecode after the start system calls.
        (TransactionState.ofBlock ready.blockState).getAccountCode BEACON_ROOTS_ADDRESS =
          .ok BeaconRoots.CODE ∧
        -- Querying EIP-4788 at the block timestamp yields `root`.
        (∃ word, BeaconRoots.getRoot (storageOf (.ofBlock ready.blockState) BEACON_ROOTS_ADDRESS)
            (Execution.Evm.wordBytes block.header.timestamp) = some word ∧
          U256.toBeBytes word = root) ∧
        -- EIP-2935 stores the bid's parent block hash at the parent number's slot.
        storageOf (.ofBlock ready.blockState) HISTORY_STORAGE_ADDRESS
          (HistoryStorage.slot (block.header.number - 1)) =
            U256.fromBeBytes
              (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash ∧
        -- That hash is the previous bid's hash if built on, or else the previous latest hash.
        ((signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
            (before.latestExecutionPayloadBid gloas).blockHash ∨
          (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
              (before.latestExecutionPayloadBid gloas).blockHash ∧
            before.latestBlockHash gloas =
              (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash) ∧
        -- When the parent is from Gloas, that previous bid hash is the parent bid's hash.
        ∀ parentGloas : .glamsterdam ≤ parentFork,
          (before.latestExecutionPayloadBid gloas).blockHash =
            (parent.message.body.signedExecutionPayloadBid parentGloas).message.blockHash := by
  obtain ⟨linked, headed⟩ := parentRoot_of_applySignedBlock_chain parentOk nonzero slots applied
  have parentBid : ∀ parentGloas : .glamsterdam ≤ parentFork,
      (before.latestExecutionPayloadBid gloas).blockHash =
        (parent.message.body.signedExecutionPayloadBid parentGloas).message.blockHash := by
    intro parentGloas
    obtain ⟨run1, rfl⟩ := applySignedBlock_steps parentOk
    obtain ⟨_, same⟩ := latestBid_blockHash_advanceSlotsAcross _ skipped ⟨parentGloas,
      congrArg ExecutionPayloadBid.blockHash
        (latestExecutionPayloadBid_processBlock parentGloas run1.processedOk)⟩ slots
    exact same
  obtain ⟨run2, rfl⟩ := applySignedBlock_steps applied
  have committed : run2.processed.latestBlockHash gloas =
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash := by
    rw [latestBlockHash_processBlock gloas run2.processedOk,
      latestExecutionPayloadBid_processBlock gloas run2.processedOk]
  have cases : (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (before.latestExecutionPayloadBid gloas).blockHash ∨
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
          (before.latestExecutionPayloadBid gloas).blockHash ∧
        before.latestBlockHash gloas =
          (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash := by
    by_cases full : (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (before.latestExecutionPayloadBid gloas).blockHash
    · exact .inl full
    · exact .inr ⟨full, latestBlockHash_of_parentEmpty_processBlock gloas run2.processedOk full⟩
  obtain ⟨-, -, parentNamed, -, -, -, -, -, -, extended, -, -, bound, accepted⟩ :=
    verifyExecutionPayloadEnvelope_ok_iff.mp revealed
  have named : envelope.message.parentBeaconBlockRoot = signed.message.parentRoot :=
    parentNamed.trans headed
  refine ⟨_, linked, rfl, named, ?_⟩
  have dencun : .dencun ≤ fork := Nat.le_trans (by decide) gloas
  obtain ⟨requests, executionFork, block, hashes, output, late, made, carried, checked, recent,
    ran⟩ := engine_block_of_verifyAndNotify dencun accepted
  have source : payloadBlock chain.config envelope.message.payload
      (fun _ => envelope.message.parentBeaconBlockRoot) requests =
        some ⟨executionFork, block⟩ := made
  rw [named] at source
  obtain ⟨run, -⟩ := applyBody_steps ran
  have start : run.transferred =
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅,
        codeWrites := ∅, storageClears := ∅ } := by
    have moved := run.transferredOk
    unfold daoTransfer at moved
    rw [ite_eq_right fun old => absurd old.1 (Nat.not_lt_of_le (Nat.le_trans (by decide) late))]
      at moved
    exact (Except.ok.inj moved).symm
  have ready := run.startedOk
  rw [start] at ready
  obtain ⟨last, -, _, header⟩ := checkBlock_checkHeaderWithoutSeal checked
  obtain ⟨-, number, -, -, -, -, later, -⟩ := checkHeaderWithoutSeal_eq_ok_iff.mp header
  obtain ⟨_, -, -, -, _, _, _, _, _, -, -, -, -, -, built⟩ := payloadBlock_eq_some_iff.mp made
  have numbered := (ExecutionPayload.toBlock_number_timestamp built).1
  have small : block.header.number < 2 ^ 256 := by
    rw [numbered]
    exact Nat.lt_trans (UInt64.toNat_lt _) (by decide)
  have time : block.header.timestamp ≠ 0 := by
    intro zero
    rw [zero] at later
    exact absurd later (Nat.not_lt_zero _)
  obtain ⟨code, answer⟩ :=
    beaconRoots_after_startSystemCalls late number small time beacon (fun _ => history) ready
  have rooted : block.header.parentBeaconBlockRoot late = signed.message.parentRoot :=
    carried.trans named
  have amsterdam := fork_of_payloadBlock_of_gloas gloas made
  have pectra : .pectra ≤ executionFork := by rw [amsterdam]; decide
  have stored := historyStorage_after_startSystemCalls pectra number small beacon history ready
  have parentHash : block.header.parentHash =
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash :=
    ((header_of_payloadBlock made).1.trans extended).trans committed
  rw [parentHash] at stored
  exact ⟨requests, executionFork, block, hashes, amsterdam, source, recent, run.started, run.txs,
    ready, run.txsOk, code, ⟨_, answer, (U256.toBeBytes_fromBeBytes _).trans rooted⟩, stored,
    cases, parentBid⟩

end EthLib.Engine
