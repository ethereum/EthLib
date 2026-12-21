module

public import EthLib.Execution.Blocks.Transition
public import EthLib.Execution.Proofs.Transactions.Unfold

/-!
# Proofs: the steps of a block body with no observer

The system calls, the transactions, the requests, the body and the transition take an observer.

With no observer, in the monad of errors, each one unfolds to a body with no lifts.

Proofs that read that body rewrite with these equations.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState State TransactionState stateRoot)
open EthLib.Execution.Transactions
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- A system call with no observer unfolds to the message of a transaction from the system. -/
theorem systemCall_unfold {fork : Fork}
    -- The block environment, the block state, the target and the call data.
    (env : BlockEnvironment fork) (block : BlockState) (target : Address) (data : ByteArray) :
    -- The system call equals these steps.
    systemCall env block target data = (do
      -- The message is the system message to `target` with the data `data`.
      let message := systemMessage env target data
      -- The call starts from the block state with no write on top.
      let state := TransactionState.ofBlock block
      -- The substate is the start substate of a system call.
      let substate := systemSubstate env target
      -- From Glamsterdam the message runs with a meter of state gas, and before with plain gas.
      let out ← if fork ≥ .glamsterdam then
          processMessageCall (Meter := StateGasMeter) env.chainId.toNat message state substate
        else processMessageCall (Meter := Nat) env.chainId.toNat message state substate
      -- The output keeps the state, the returned data and the error of the message.
      return ⟨out.state, out.output, out.error⟩) := by
  rw [systemCall, systemCallWith, withForkMeter]
  split <;> rfl

/-- A checked system call with no observer unfolds to its checks around the system call. -/
theorem checkedSystemCall_unfold {fork : Fork}
    -- The block environment, the block state, the target and the call data.
    (env : BlockEnvironment fork) (block : BlockState) (target : Address) (data : ByteArray) :
    -- The checked system call equals these steps.
    checkedSystemCall env block target data = (do
      -- It reads the code at `target` in the block state.
      let code ← (((TransactionState.ofBlock block).getAccountCode target).mapError
        EvmError.state).mapError .aborted
      -- It fails when that code is empty.
      if code.size = 0 then throw (.systemContractEmpty target)
      -- It runs the system call.
      let out ← (systemCall env block target data).mapError .aborted
      -- It reads the error of the call.
      match out.error with
      -- It fails when the call stops with an error.
      | some error => throw (.systemCallFailed target error)
      -- It gives the output otherwise.
      | none => return out) := by
  rw [checkedSystemCall, checkedSystemCallWith]
  simp only [liftExcept_except]
  rfl

/-- The system calls at the start of a block, with no observer, unfold to the bump and two calls. -/
theorem startSystemCalls_unfold {fork : Fork}
    -- The block environment, the hash of the parent block and the state of the body.
    (env : BlockEnvironment fork) (parentHash : Hash32) (body : BodyState) :
    -- The system calls at the start of the block equal these steps.
    startSystemCalls env parentHash body = (do
      let body ← if h : BEACON_ROOTS_CONTRACT.since ≤ fork then do
          let out ← systemCall env body.blockState BEACON_ROOTS_CONTRACT.address
            ⟨(env.parentBeaconBlockRoot h).toArray⟩
          (body.joinCall out.postState).mapError .state
        else pure body
      -- Once the history storage contract exists, a call with the parent hash joins the body.
      if HISTORY_STORAGE_CONTRACT.since ≤ fork then do
        -- It calls the history storage contract with the parent hash, and joins its state.
        let out ← systemCall env body.blockState HISTORY_STORAGE_CONTRACT.address
          ⟨parentHash.toArray⟩
        (body.joinCall out.postState).mapError .state
      else pure body) := by
  rw [startSystemCalls, startSystemCallsWith]
  simp only [liftExcept_except]
  rfl

/-- A call to a request contract with no observer unfolds to the checked call and its requests. -/
theorem readRequest_unfold {fork : Fork} (env : BlockEnvironment fork)
    (state : RequestsOutput) (contract : RequestContract) :
    readRequest env state contract = (do
      let out ← checkedSystemCall env state.body.blockState contract.address .empty
      let body ← (state.body.joinCall out.postState).mapError .state
      return { body, requestLists := state.requestLists ++
        requestList contract.requestType out.returnData }) := by
  rw [readRequest, readRequestWith]
  simp only [liftExcept_except]
  rfl

/-- The calls to the request contracts with no observer unfold to one call per contract. -/
theorem readRequests_unfold {fork : Fork} (env : BlockEnvironment fork) (body : BodyState) :
    readRequests env body =
      (requestContracts fork).foldlM (readRequest env) { body, requestLists := [] } :=
  rfl

/-- The requests of a block with no observer unfold to the deposits, then the calls. -/
theorem blockRequests_unfold {fork : Fork}
    -- The address of the deposit contract.
    (depositContract : Address)
    -- The block environment, the state of the body and the logs of its transactions.
    (env : BlockEnvironment fork) (body : BodyState) (logs : List Log) :
    -- The requests of the block equal these steps.
    blockRequests depositContract env body logs = (do
      -- From Pectra, the block has requests.
      if .pectra ≤ fork then
        -- The deposits come from the logs of the deposit contract.
        let deposits ← (depositRequests depositContract logs).mapError .deposit
        -- Then each request contract is called.
        let read ← readRequests env body
        -- The list of deposits comes first, then the lists of the calls.
        return { read with requestLists := requestList .deposit deposits ++ read.requestLists }
      -- Before Pectra, the body stays and there is no request.
      else return { body, requestLists := [] }) := by
  rw [blockRequests, blockRequestsWith]
  simp only [liftExcept_except]
  rfl

/-- A transaction of a body with no observer unfolds to its checks, its run and its receipt. -/
theorem applyTransaction_unfold {fork : Fork}
    -- The block environment and the index of the transaction in the body.
    (env : BlockEnvironment fork) (index : Nat)
    -- The output of the body so far, the transaction and the overrides of a simulation.
    (before : BodyOutput fork) (tx : Transaction) (overrides : BodyOverrides) :
    -- The transaction of the body equals these steps.
    applyTransaction env index before tx overrides = (do
      -- The checks of inclusion pass on the block state so far, or the block is invalid.
      let included ← (checkInclusion env.chainId env before.gas
        (.ofBlock before.block) tx (overrides.senders index) overrides.lifted).mapError
        (.invalidTransaction index)
      -- The transaction runs on the block state so far.
      let out ← (processTransaction env before.block included tx overrides.precompiles
        overrides.lifted).mapError .aborted
      -- Its writes join the body, at the next index of the block access list.
      let body ← ((before.body.beginBlockAccessIndex
        (UInt32.ofNat (index + 1))).joinCall out.state).mapError
        .state
      -- The gas counts of the block add the gas of the transaction.
      let gas := before.gas.add out.blockGas
      -- The cumulative gas adds the gas that the transaction used.
      let cumulativeGasUsed := before.cumulativeGasUsed + out.gasUsed
      -- From Byzantium the receipt holds a status, and before it the state root after the run.
      let outcome : Outcome fork ← if h : .byzantium ≤ fork then pure (.status h out.error.isNone)
        else .postState (Nat.lt_of_not_le h) <$>
          (stateRoot keccak256 body.blockState.applyChanges).mapError .trie
      -- The receipt, the logs and the result of the transaction join those of the body.
      return { body, gas, cumulativeGasUsed
               receipts := before.receipts ++
                 [(tx.type, makeReceipt outcome cumulativeGasUsed out.logs.toList)]
               logs := before.logs ++ out.logs.toList
               transactionResults := before.transactionResults ++
                 [⟨out.messageOutput, out.gasBeforeRefund, out.error,
                   out.simulatedLogs.toList⟩] }) := by
  rw [applyTransaction, applyTransactionWith]
  simp only [liftExcept_except]
  rfl

/-- The transactions of a body with no observer unfold to one transaction after another. -/
theorem applyTransactions_unfold {fork : Fork} (env : BlockEnvironment fork) (body : BodyState)
    (transactions : List Transaction) (overrides : BodyOverrides) :
    applyTransactions env body transactions overrides =
      transactions.zipIdx.foldlM
        (fun before (tx, index) => applyBodyTransaction env index before tx overrides)
        ⟨body, .zero, 0, [], [], []⟩ :=
  rfl

/-- A transaction of a body runs as a frame transaction, or as a transaction with one call. -/
theorem applyBodyTransaction_unfold {fork : Fork} (env : BlockEnvironment fork) (index : Nat)
    (before : BodyOutput fork) (tx : Transaction) (overrides : BodyOverrides) :
    applyBodyTransaction env index before tx overrides = match tx with
      | .frame tx => applyFrameTransaction env index before tx overrides
      | tx => applyTransaction env index before tx overrides := by
  cases tx <;> rfl

/-- A frame transaction of a body unfolds to its checks, its frames and its receipt. -/
theorem applyFrameTransaction_unfold {fork : Fork}
    -- The block environment and the index of the transaction in the body.
    (env : BlockEnvironment fork) (index : Nat)
    -- The output of the body so far, the frame transaction and the overrides of a simulation.
    (before : BodyOutput fork) (tx : FrameTransactions.FrameTransaction)
    (overrides : BodyOverrides) :
    -- The frame transaction of the body equals these steps.
    applyFrameTransaction (N := Except BlockError) env index before tx overrides = (do
      -- The checks of inclusion pass on the block state so far, or the block is invalid.
      let included ← (checkFrameInclusion env.chainId env before.gas
        (.ofBlock before.block) tx).mapError (BlockError.invalidTransaction index)
      -- The frames run; an invalid frame makes the block invalid.
      let out ← (processFrameTransaction fork env included.validation (included.env tx)
        included.fees (baseFeeOf env) (blobGasPriceOf env) included.state
        overrides.precompiles).mapError fun
          | .invalid reason =>
            BlockError.invalidTransaction index (.transaction (.frameExecution reason))
          | .aborted e => BlockError.aborted e
      -- Its writes join the body, at the next index of the block access list.
      let body ←
        ((before.body.beginBlockAccessIndex (UInt32.ofNat (index + 1))).joinCall
          out.state).mapError BlockError.state
      -- The gas, the receipt, the logs and an empty result join those of the body.
      return { body
               gas := before.gas.add ⟨out.settlement.executionGas, out.settlement.stateGas,
                 Transactions.calculateTotalBlobGas (.frame tx)⟩
               cumulativeGasUsed := before.cumulativeGasUsed + out.settlement.gasUsed
               receipts := before.receipts ++ [(.frame,
                 .frame included.since (before.cumulativeGasUsed + out.settlement.gasUsed)
                   out.payer out.receipts)]
               logs := before.logs ++ out.logs
               transactionResults := before.transactionResults ++
                 [{ output := .empty
                    gasBeforeRefund := out.settlement.executionGas + out.settlement.stateGas
                    error := none, simulatedLogs := out.logs }] }) := by
  rw [applyFrameTransaction]
  simp only [liftExcept_except]
  rfl

/-- A transaction of a body that is not a frame transaction runs with its one call. -/
theorem applyBodyTransaction_of_not_frame {fork : Fork} (env : BlockEnvironment fork)
    (index : Nat) (before : BodyOutput fork) {tx : Transaction} (overrides : BodyOverrides)
    (h : tx.isFrame = false) :
    applyBodyTransaction env index before tx overrides =
      applyTransaction env index before tx overrides := by
  cases tx <;> first | rfl | cases h

/-- The body of a block with no observer unfolds to its steps in the monad of errors. -/
theorem applyBody_unfold {fork : Fork}
    -- The chain configuration and the block environment.
    (config : ChainConfig) (env : BlockEnvironment fork)
    -- The block, the block state it starts from and the overrides of a simulation.
    (block : Block fork Transaction) (start : BlockState) (overrides : BodyOverrides) :
    -- The body equals these steps.
    applyBody config env block start overrides = (do
      -- The transfer of the DAO fork applies to the start state, at the block of that fork.
      let state ← daoTransfer config fork block.header.number start
      -- The system calls at the start of the block run.
      let body ← (startSystemCalls env block.header.parentHash (.init state)).mapError .aborted
      -- The transactions run one after another.
      let output ← applyTransactions env body block.transactions overrides
      -- The block access list moves to the index after the last transaction.
      let body := output.body.beginBlockAccessIndex (UInt32.ofNat (block.transactions.length + 1))
      -- From Shapella, the withdrawals apply and join the body.
      let body ← if h : .shapella ≤ fork then do
          let tx ← (withdrawalState fork body.blockState (block.withdrawals h)).mapError .state
          (body.joinCall tx).mapError .state
        else pure body
      -- The requests of the block are read.
      let requestsOutput ← blockRequests config.depositContractAddress env body output.logs
      let body := requestsOutput.body
      let requests := requestsOutput.requestLists
      -- The ommers are given by their beneficiaries and numbers.
      let ommers := block.ommers.map fun ommer => (ommer.2.coinbase, ommer.2.number)
      -- The rewards of the block and its ommers are paid.
      let state ← runAsTransaction body.blockState fun tx =>
        payRewards fork tx block.header.coinbase block.header.number ommers
      -- The hash of the block access list is computed.
      let accessListHash ← accessListHashOf fork body block.header.gasLimit overrides.enforceItemCap
      -- The output holds the state after the rewards, the requests and that hash.
      return { output with
        body := { body with blockState := state }, requests, accessListHash }) := by
  rw [applyBody, applyBodyWith]
  simp only [liftExcept_except]
  rfl

/-- The roots of a block from the state after it unfold to their four computations, in order. -/
theorem outputRoots_unfold {fork : Fork}
    -- The transactions and, from Shapella, the withdrawals of the block.
    (transactions : List Transaction) (withdrawals : Since .shapella fork (List Withdrawal))
    -- The output of the body and the state after the block.
    (output : BlockOutput fork) (post : State) :
    -- The roots equal these steps.
    outputRoots transactions withdrawals output post = (do
      -- First the root of the transactions.
      let txRoot ← (transactionsRoot transactions).mapError .trie
      -- Then the root of the state after the block.
      let postRoot ← (stateRoot keccak256 post).mapError .trie
      -- Then the root of the receipts.
      let receiptRoot ← (receiptsRoot output.receipts).mapError .trie
      -- Then the root of the withdrawals, or none before Shapella.
      let withdrawalRoot ← withdrawalsRootOf withdrawals
      -- The four roots, in that order.
      return ⟨txRoot, postRoot, receiptRoot, withdrawalRoot⟩) := by
  rw [outputRoots, outputRootsWith]
  simp only [liftExcept_except]

/-- Running the body on its chain with no observer gives the output and its roots. -/
theorem runBody_unfold {fork : Fork}
    -- The chain and the block.
    (chain : BlockChain) (block : Block fork Transaction)
    -- The overrides of a simulation and the blob gas price it may give.
    (overrides : BodyOverrides) (blobGasPrice : Option Nat) :
    -- The run of the body equals these steps.
    runBody chain block overrides blobGasPrice = (do
      -- The hashes of the recent blocks are read from the chain.
      let hashes ← recentHashes chain.recent
      let env := blockEnvironment chain.config hashes block.header blobGasPrice
        chain.verifiers
      -- The body runs on the state of the chain, with no write on top.
      let output ← applyBody chain.config env block ⟨chain.state, ∅, ∅, ∅, ∅⟩ overrides
      -- The state root is that of the whole state after the block.
      let roots ← outputRoots block.transactions block.withdrawals output output.block.applyChanges
      -- The result holds the output and its roots.
      return ⟨output, roots⟩) := by
  rw [runBody, runBodyWith]
  simp only [wholeStateRoot, liftExcept_except]
  rfl

/-- The transition with no observer gives the post-state after the checks in order. -/
theorem stateTransition_unfold {fork : Fork}
    -- The chain, the block and whether the seal is checked.
    (chain : BlockChain) (block : Block fork Transaction) (checkSeal : Bool) :
    -- The transition equals these steps.
    stateTransition chain block checkSeal = (do
      -- The fork active at the number and the time of the block is read from the configuration.
      let active := chain.config.activeFork block.header.number block.header.timestamp.toNat
      -- The block fails unless that fork is the fork of the block.
      unless active = some fork do throw (.wrongFork active fork)
      -- The checks of the block before its body pass.
      checkBlock chain.config checkSeal chain.recent block
      -- The body runs.
      let result ← runBody chain block
      -- The checks of the header against the output and its roots pass, in order.
      firstFailure (outputChecks block.header result.output result.roots)
      -- The result is the state after the block.
      return result.postState : Except BlockError State) := by
  rw [stateTransition, stateTransitionWith]
  simp only [liftExcept_except]
  -- Each branch maps the result of the body to the state after it.
  by_cases hactive :
      chain.config.activeFork block.header.number block.header.timestamp.toNat = some fork
  all_goals simp only [hactive, ↓reduceIte, map_bind, map_pure]
  all_goals rfl

end EthLib.Execution.Blocks
