module

public import EthLib.Execution.Proofs.Blocks.AccessListComplete
public import EthLib.Execution.Proofs.Blocks.CallsAgree
public import EthLib.Execution.Proofs.Transactions.FrameNoninterference
public import EthLib.Execution.Proofs.Transactions.NoninterferenceRun
import EthLib.Execution.Proofs.Transactions.Inclusion

/-!
# Proofs: each transaction and call of a block depends only on what its access list names

From Glamsterdam, a block that passes the transition commits to a block access list.

Run one of its transactions, or one of its other calls, on another block state instead.

When that state agrees with the one the call ran on, at what the list names, the call runs alike.

A transaction also needs both states to agree on code.

Source: [EIP-7928, Scope and Inclusion][bal].

[bal]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#scope-and-inclusion
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Transactions

/-- The code hashes in the block state of the accounts that the list names. -/
def BlockAccessList.NamesCode (bal : BlockAccessList) (block : BlockState)
    (codeHash : Hash32) : Prop :=
  ∃ address, bal.NamesAccount address ∧
    ((TransactionState.ofBlock block).getAccount address).codeHash = codeHash

/-- Two block states agree on what a list names.

They agree on each named account and named storage key.

They agree on the code under the code hash, in the first block state, of each named account. -/
abbrev _root_.EthLib.Execution.State.BlockState.AgreesOnList (bal : BlockAccessList)
    (block other : BlockState) : Prop :=
  -- The list names no code.
  BlockState.AgreesOn bal.NamesAccount bal.NamesKey (bal.NamesCode block) block other

/-- Two transaction states agree on what a list names, for runs from the block state `block`.

They agree on each named account and named storage key, with the same tracker.

They agree on the code under the code hash, in `block`, of each named account. -/
abbrev _root_.EthLib.Execution.State.TransactionState.AgreesOnList (bal : BlockAccessList)
    (block : BlockState) (tx other : TransactionState) : Prop :=
  TransactionState.AgreesOn bal.NamesAccount bal.NamesKey (bal.NamesCode block) tx other

/-- Agreement on what a list names holds in both directions.

The code hashes come from the other block state, where the named accounts are the same. -/
theorem _root_.EthLib.Execution.State.BlockState.AgreesOnList.symm {bal : BlockAccessList}
    {block other : BlockState} (h : BlockState.AgreesOnList bal block other) :
    BlockState.AgreesOnList bal other block := by
  have back := BlockState.AgreesOn.symm h
  refine ⟨back.account, back.slot, fun hash named => back.code hash ?_⟩
  -- A named account has the same code hash in both block states.
  obtain ⟨address, hnamed, rfl⟩ := named
  exact ⟨address, hnamed,
    ((TransactionState.AgreesOn.ofBlock h).getAccount_eq (.inr hnamed) ▸ rfl)⟩

/-- A list that covers a transaction state names everything that the state read. -/
theorem BlockAccessList.Covers.readsIn {bal : BlockAccessList} {tx : TransactionState}
    (h : bal.Covers tx) : ReadsIn bal.NamesAccount bal.NamesKey tx := by
  refine ⟨h.accountRead, fun address key hkey => ?_⟩
  cases hkeys : tx.storageReads[address]? with
  | none => simp [Std.ExtTreeMap.getD_eq_getD_getElem?, hkeys] at hkey
  | some keys =>
    exact h.keyRead address keys key hkeys
      (by simpa [Std.ExtTreeMap.getD_eq_getD_getElem?, hkeys] using hkey)

/-- A transaction accepted on one state is accepted alike on a state with the same sender. -/
theorem checkInclusion_of_sender {fork : Fork} {chainId : UInt64}
    -- The environment, the block gas used so far, the two states, the transaction and its result.
    {env : BlockEnvironment fork} {used : BlockGas} {state other : TransactionState}
    {tx : Transaction} {included : Included}
    -- The transaction is accepted on `state`, with the result `included`.
    (h : checkInclusion chainId env used state tx = .ok included)
    -- The other state holds the same account at the sender.
    (hAccount : other.getAccount included.sender = state.getAccount included.sender)
    -- It holds the same code under the code hash of that account.
    (hCode : other.getCode (state.getAccount included.sender).codeHash =
      state.getCode (state.getAccount included.sender).codeHash) :
    -- The transaction is accepted on the other state, with the same result.
    checkInclusion chainId env used other tx = .ok included := by
  obtain ⟨run, rfl⟩ := checkInclusion_steps h
  -- The other state keeps the account of the sender.
  have hAccount' : other.getAccount run.sender = state.getAccount run.sender := hAccount
  -- It also keeps the code under the code hash of that account.
  have hCode' : other.getCode (state.getAccount run.sender).codeHash =
      state.getCode (state.getAccount run.sender).codeHash := hCode
  -- So the rules on the sender pass on the other state too, and the rest of the run carries over.
  exact checkInclusion_eq_result { run with
    nonceOk := hAccount' ▸ run.nonceOk
    balanceOk := hAccount' ▸ run.balanceOk
    codeOk := by rw [hAccount', hCode']; exact run.codeOk
    eoaOk := hAccount' ▸ run.eoaOk }

/-- A transaction that enters the body after `before` runs alike on agreeing block states.

Those block states agree with the one of `before` on what the list `bal` names.

Before Hegotá, or for a transaction other than a frame transaction, it is accepted alike.

It then gives the same output.

A frame transaction is accepted with an agreeing state, from which it gives the same output.

Each output differs only in its state, which agrees on what the list names. -/
def RunAgrees {fork : Fork} (env : BlockEnvironment fork) (before : BodyOutput fork)
    (tx : Transaction) (bal : BlockAccessList) : Prop :=
  ((fork < .hegota ∨ tx.isFrame = false) → ∃ included out,
    checkInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included ∧
    processTransaction env before.block included tx = .ok out ∧
    ∀ other, BlockState.AgreesOnList bal before.block other →
      checkInclusion env.chainId env before.gas (.ofBlock other) tx = .ok included ∧
      ∃ out', processTransaction env other included tx = .ok out' ∧
        out' = { out with state := out'.state } ∧
        TransactionState.AgreesOnList bal before.block out.state out'.state) ∧
  ∀ frame, tx = .frame frame → ∃ included out,
    checkFrameInclusion env.chainId env before.gas (.ofBlock before.block) frame =
      .ok included ∧
    processFrameTransaction fork env included.validation (included.env frame) included.fees
      (baseFeeOf env) (blobGasPriceOf env) included.state = .ok out ∧
    ∀ other, BlockState.AgreesOnList bal before.block other →
      ∃ s', checkFrameInclusion env.chainId env before.gas (.ofBlock other) frame =
          .ok { included with state := s' } ∧
        TransactionState.AgreesOnList bal before.block included.state s' ∧
        ∃ out', processFrameTransaction fork env included.validation (included.env frame)
            included.fees (baseFeeOf env) (blobGasPriceOf env) s' = .ok out' ∧
          out' = { out with state := out'.state } ∧
          TransactionState.AgreesOnList bal before.block out.state out'.state

/-- From Glamsterdam, each transaction of a block that passes depends only on what its list names.

That holds for frame transactions too. -/
theorem stateTransition_transaction_agrees {fork : Fork} {chain : BlockChain}
    -- The block, whether its proof of work is checked, and the state after it.
    {block : Block fork Transaction} {checkSeal : Bool} {post : State.State}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- The block passes the transition, with the state `post` after it.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The transition goes through the steps below.
    ∃ hashes env output body,
      -- The hashes of the blocks before it come from the recent blocks of the chain.
      recentHashes chain.recent = .ok hashes ∧
      -- The environment is that of the header, with those hashes.
      env = blockEnvironment chain.config hashes block.header none chain.verifiers ∧
      -- The body runs on the state of the chain with no writes yet, with the output `output`.
      applyBody chain.config env block ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The list is the one whose hash the header commits to.
      BlockAccessList.hash output.body.accessListBuilder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- The system calls at the start run on that state, and leave the body `body`.
      startSystemCalls env block.header.parentHash (.init ⟨chain.state, ∅, ∅, ∅, ∅⟩) = .ok body ∧
      -- The transaction at index `i`, from 0, runs after the system calls.
      --
      -- It also runs after the transactions before it, and runs alike on agreeing block states.
      ∀ i (hi : i < block.transactions.length), ∃ before,
        -- The transactions before it run after the system calls, and leave the body `before`.
        applyTransactions env body (block.transactions.take i) = .ok before ∧
        RunAgrees env before block.transactions[i] output.body.accessListBuilder.build := by
  obtain ⟨hashes, env, output, body, -, -, hHashes, hEnv, hOutput, hBal, -, hStart, -, hTx, -, -⟩ :=
    stateTransition_accessList_covers hFork h
  refine ⟨hashes, env, output, body, hHashes, hEnv, hOutput, hBal, hStart, fun i hi => ?_⟩
  obtain ⟨before, hBefore, hRunCovered⟩ := hTx i hi
  have hParis : Fork.paris ≤ fork := Nat.le_trans (by decide) hFork
  have covers : CoversBlock before.block output.body.accessListBuilder.build.NamesAccount
      (output.body.accessListBuilder.build.NamesCode before.block) :=
    ⟨fun address h => ⟨address, h, rfl⟩⟩
  refine ⟨before, hBefore, fun regular => ?_, fun frame hframe => ?_⟩
  · obtain ⟨included, out, hIncluded, hRun, hCovers⟩ := hRunCovered.1 regular
    refine ⟨included, out, hIncluded, hRun, fun other hagree => ?_⟩
    have hSender := hCovers.accountRead _ (sender_mem_processTransaction hRun)
    have hFresh := TransactionState.AgreesOn.ofBlock hagree
    refine ⟨checkInclusion_of_sender hIncluded (hFresh.getAccount_eq (.inr hSender))
      (hFresh.getCode_eq (.inr (.inr ⟨_, hSender, rfl⟩))), ?_⟩
    exact processTransaction_agrees hParis covers hagree hRun hCovers.readsIn
  · obtain ⟨included, out, hIncluded, hRun, hCovers⟩ := hRunCovered.2 frame hframe
    refine ⟨included, out, hIncluded, hRun, fun other hagree => ?_⟩
    exact frameTransaction_agrees covers hagree hIncluded hRun hCovers.readsIn

/-- From Glamsterdam, the calls of a block that passes depend only on what its list names.

They are the two system calls at the start, the withdrawals and each call to a request contract. -/
theorem stateTransition_calls_agree {fork : Fork} {chain : BlockChain}
    -- The block, whether its proof of work is checked, and the state after it.
    {block : Block fork Transaction} {checkSeal : Bool} {post : State.State}
    -- The fork is Glamsterdam or later.
    (hFork : .glamsterdam ≤ fork)
    -- The block passes the transition, with the state `post` after it.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The transition goes through the steps below.
    ∃ hashes env output body txOutput withdrawn,
      -- The hashes of the blocks before it come from the recent blocks of the chain.
      recentHashes chain.recent = .ok hashes ∧
      -- The environment is that of the header, with those hashes.
      env = blockEnvironment chain.config hashes block.header none chain.verifiers ∧
      -- The body runs on the state of the chain with no writes yet, with the output `output`.
      applyBody chain.config env block ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The list is the one whose hash the header commits to.
      BlockAccessList.hash output.body.accessListBuilder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- The two system calls at the start run as below.
      (∃ out mid out',
        -- The call to the beacon roots contract runs on that state, with the output `out`.
        systemCall env ⟨chain.state, ∅, ∅, ∅, ∅⟩ BEACON_ROOTS_ADDRESS
          ⟨(block.header.parentBeaconBlockRoot (Nat.le_trans (by decide) hFork)).toArray⟩ =
          .ok out ∧
        -- Its state joins the body, which gives the body `mid`.
        (BodyState.init ⟨chain.state, ∅, ∅, ∅, ∅⟩).joinCall out.postState = .ok mid ∧
        -- The call to the history storage contract runs on the block state of `mid`.
        systemCall env mid.blockState HISTORY_STORAGE_ADDRESS ⟨block.header.parentHash.toArray⟩ =
          .ok out' ∧
        -- Take a block state that agrees with the one of the first call on what the list names.
        (∀ other,
          BlockState.AgreesOnList output.body.accessListBuilder.build
            ⟨chain.state, ∅, ∅, ∅, ∅⟩ other →
          -- The first call runs there too, with the output `o`.
          ∃ o, systemCall env other BEACON_ROOTS_ADDRESS
              ⟨(block.header.parentBeaconBlockRoot (Nat.le_trans (by decide) hFork)).toArray⟩ =
              .ok o ∧
            -- It returns the same data and error.
            o = { out with postState := o.postState } ∧
            -- It leaves a state that agrees on what the list names.
            TransactionState.AgreesOnList output.body.accessListBuilder.build
              ⟨chain.state, ∅, ∅, ∅, ∅⟩ out.postState o.postState) ∧
        -- Take a block state that agrees with the one of the second call on what the list names.
        ∀ other, BlockState.AgreesOnList output.body.accessListBuilder.build mid.blockState other →
          -- The second call runs there too, with the output `o`.
          ∃ o, systemCall env other HISTORY_STORAGE_ADDRESS ⟨block.header.parentHash.toArray⟩ =
              .ok o ∧
            -- It returns the same data and error.
            o = { out' with postState := o.postState } ∧
            -- It leaves a state that agrees on what the list names.
            TransactionState.AgreesOnList output.body.accessListBuilder.build mid.blockState
              out'.postState o.postState) ∧
      -- The system calls at the start run on the state of the chain, and leave the body `body`.
      startSystemCalls env block.header.parentHash (.init ⟨chain.state, ∅, ∅, ∅, ∅⟩) = .ok body ∧
      -- The transactions run after them, with the output `txOutput`.
      applyTransactions env body block.transactions = .ok txOutput ∧
      -- The withdrawals run as below.
      (∃ tx,
        -- They run on the block state after the transactions, and leave the state `tx`.
        withdrawalState fork txOutput.body.blockState
          (block.withdrawals (Nat.le_trans (by decide) hFork)) = .ok tx ∧
        -- That state joins the body at the position after the transactions, giving `withdrawn`.
        (txOutput.body.beginBlockAccessIndex
          (UInt32.ofNat (block.transactions.length + 1))).joinCall tx = .ok withdrawn ∧
        -- Take a block state that agrees with the one they ran on, on what the list names.
        ∀ other, BlockState.AgreesOnList output.body.accessListBuilder.build
          txOutput.body.blockState other →
          -- The withdrawals run there too, and leave the state `tx'`.
          ∃ tx', withdrawalState fork other
              (block.withdrawals (Nat.le_trans (by decide) hFork)) = .ok tx' ∧
            -- That state agrees with `tx` on what the list names.
            TransactionState.AgreesOnList output.body.accessListBuilder.build
              txOutput.body.blockState tx tx') ∧
      -- Take the request contract at index `j`, from 0.
      ∀ j (hj : j < (requestContracts fork).length), ∃ mid out,
        -- The calls to the request contracts before it run after the withdrawals.
        ((requestContracts fork).take j).foldlM (readRequest env)
          { body := withdrawn, requestLists := [] } = .ok mid ∧
        -- The call to it, with no data, runs after them and succeeds, with the output `out`.
        checkedSystemCall env mid.body.blockState (requestContracts fork)[j].address .empty =
          .ok out ∧
        -- Take a block state that agrees with the one of that call on what the list names.
        ∀ other,
          BlockState.AgreesOnList output.body.accessListBuilder.build mid.body.blockState other
          →
          -- The call runs there too and succeeds, with the output `o`.
          ∃ o, checkedSystemCall env other (requestContracts fork)[j].address .empty = .ok o ∧
            -- It returns the same data and error.
            o = { out with postState := o.postState } ∧
            -- It leaves a state that agrees on what the list names.
            TransactionState.AgreesOnList output.body.accessListBuilder.build mid.body.blockState
              out.postState o.postState := by
  obtain ⟨hashes, env, output, body, txOutput, withdrawn, hHashes, hEnv, hOutput, hBal,
    ⟨out, mid, out', hOut, hMid, hOut', hCovers, hCovers'⟩, hStart, hTx, -,
    ⟨tx, hWithdrawn, hJoin, hCoversTx⟩, hRequests⟩ := stateTransition_accessList_covers hFork h
  have covers (b : BlockState) : CoversBlock b output.body.accessListBuilder.build.NamesAccount
      (output.body.accessListBuilder.build.NamesCode b) :=
    ⟨fun address h => ⟨address, h, rfl⟩⟩
  refine ⟨hashes, env, output, body, txOutput, withdrawn, hHashes, hEnv, hOutput, hBal,
    ⟨out, mid, out', hOut, hMid, hOut',
      fun _ hagree => systemCall_agrees (covers _) hagree hOut hCovers.readsIn,
      fun _ hagree => systemCall_agrees (covers _) hagree hOut' hCovers'.readsIn⟩,
    hStart, hTx,
    ⟨tx, hWithdrawn, hJoin, fun _ hagree => withdrawalState_agrees hagree hWithdrawn
      hCoversTx.readsIn⟩, fun j hj => ?_⟩
  obtain ⟨mid, out, hMid, hCall, hCoversCall⟩ := hRequests j hj
  exact ⟨mid, out, hMid, hCall,
    fun _ hagree => checkedSystemCall_agrees (covers _) hagree hCall hCoversCall.readsIn⟩

end EthLib.Execution.Blocks
