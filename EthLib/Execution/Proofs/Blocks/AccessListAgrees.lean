module

public import EthLib.Execution.Proofs.Blocks.AccessListComplete
public import EthLib.Execution.Proofs.Blocks.CallsAgree
public import EthLib.Execution.Proofs.Transactions.FrameNoninterference
public import EthLib.Execution.Proofs.Transactions.NoninterferenceRun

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

/-- A list that covers a transaction state names everything that the state read. -/
private theorem BlockAccessList.Covers.readsIn {bal : BlockAccessList} {tx : TransactionState}
    (h : bal.Covers tx) : ReadsIn bal.NamesAccount bal.NamesKey tx := by
  refine ⟨h.accountRead, fun address key hkey => ?_⟩
  cases hkeys : tx.storageReads[address]? with
  | none => simp [Std.ExtTreeMap.getD_eq_getD_getElem?, hkeys] at hkey
  | some keys =>
    exact h.keyRead address keys key hkeys
      (by simpa [Std.ExtTreeMap.getD_eq_getD_getElem?, hkeys] using hkey)

/-- A transaction accepted on one state is accepted alike on a state with the same sender.

That state must hold the same account at the sender, and the same code under its code hash. -/
private theorem checkInclusion_of_sender {fork : Fork} {chainId : UInt64}
    {env : BlockEnvironment fork} {used : BlockGas} {state other : TransactionState}
    {tx : Transaction} {included : Included}
    (h : checkInclusion chainId env used state tx = .ok included)
    (hAccount : other.getAccount included.sender = state.getAccount included.sender)
    (hCode : other.getCode (state.getAccount included.sender).codeHash =
      state.getCode (state.getAccount included.sender).codeHash) :
    checkInclusion chainId env used other tx = .ok included := by
  have hSender : ∀ sender signed, sender = included.sender →
      checkSender fork other sender tx signed = checkSender fork state sender tx signed := by
    rintro _ _ rfl
    unfold checkSender
    dsimp only
    rw [hAccount, hCode]
  unfold checkInclusion at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i hg
    rw [ite_eq_left_of_eq_true _ _ (eq_true hg)]
    obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, h2, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, h3, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, h4, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, h5, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, h6, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, h7, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, h8, h⟩ := bind_ok_iff.mp h
    cases h
    rw [← hSender _ _ rfl] at h8
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, bind, Except.bind]
    rfl
  · rename_i hg
    rw [ite_eq_right_of_eq_false _ _ (eq_false hg)]
    obtain ⟨_, h1, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, h2, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, h3, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, h4, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, h5, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, h6, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, h7, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, h8, h⟩ := bind_ok_iff.mp h
    obtain ⟨_, h9, h⟩ := bind_ok_iff.mp h
    cases h
    rw [← hSender _ _ rfl] at h9
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, bind, Except.bind]
    rfl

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
    {block : Block fork Transaction} {checkSeal : Bool} {post : State.State}
    (hFork : .glamsterdam ≤ fork) (h : stateTransition chain block checkSeal = .ok post) :
    ∃ hashes env output body,
      recentHashes chain.recent = .ok hashes ∧
      env = blockEnvironment chain.config hashes block.header chain.parentFork ∧
      applyBody chain.config env block ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The list is the one whose hash the header commits to.
      BlockAccessList.hash output.body.builder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      startSystemCalls env block.header.parentHash (.init ⟨chain.state, ∅, ∅, ∅, ∅⟩) = .ok body ∧
      -- The transaction at index `i`, from 0, runs after the system calls.
      --
      -- It also runs after the transactions before it, and runs alike on agreeing block states.
      ∀ i (hi : i < block.transactions.length), ∃ before,
        applyTransactions env body (block.transactions.take i) = .ok before ∧
        RunAgrees env before block.transactions[i] output.body.builder.build := by
  obtain ⟨hashes, env, output, body, -, -, hHashes, hEnv, hOutput, hBal, -, hStart, -, hTx, -, -⟩ :=
    stateTransition_accessList_covers hFork h
  refine ⟨hashes, env, output, body, hHashes, hEnv, hOutput, hBal, hStart, fun i hi => ?_⟩
  obtain ⟨before, hBefore, hRunCovered⟩ := hTx i hi
  have hParis : Fork.paris ≤ fork := Nat.le_trans (by decide) hFork
  have covers : CoversBlock before.block output.body.builder.build.NamesAccount
      (output.body.builder.build.NamesCode before.block) := ⟨fun address h => ⟨address, h, rfl⟩⟩
  refine ⟨before, hBefore, fun regular => ?_, fun frame hframe => ?_⟩
  · obtain ⟨included, out, hIncluded, hRun, hCovers⟩ := hRunCovered.1 regular
    refine ⟨included, out, hIncluded, hRun, fun other hagree => ?_⟩
    have hSender := hCovers.accountRead _ (sender_mem_processTransaction hParis hRun)
    have hFresh := TransactionState.AgreesOn.ofBlock hagree
    refine ⟨checkInclusion_of_sender hIncluded (hFresh.getAccount_eq (.inr hSender))
      (hFresh.getCode_eq (.inr (.inr ⟨_, hSender, rfl⟩))), ?_⟩
    exact processTransaction_agrees hParis covers hagree hRun hCovers.readsIn
  · obtain ⟨included, out, hIncluded, hRun, hCovers⟩ := hRunCovered.2 frame hframe
    refine ⟨included, out, hIncluded, hRun, fun other hagree => ?_⟩
    -- The list names the nonce manager when it names one of its slots.
    have hnm : frame.nonceKeys ≠ [] → output.body.builder.build.NamesAccount
        FrameTransactions.NONCE_MANAGER := fun hne => by
      obtain ⟨key, hkey⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨entry, hmem, haddr, -⟩ := hCovers.readsIn.slot _ _
        ((readsLe_processFrameTransaction hRun).storageReads _ _
          ((reads_checkFrameInclusion hIncluded).2 key hkey))
      exact ⟨entry, hmem, haddr⟩
    exact frameTransaction_agrees covers hagree hnm hIncluded hRun hCovers.readsIn

/-- From Glamsterdam, the calls of a block that passes depend only on what its list names.

They are the two system calls at the start, the withdrawals and each call to a request contract.

The system calls at the start run after the nonces of EIP-8253. -/
theorem stateTransition_calls_agree {fork : Fork} {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State.State}
    (hFork : .glamsterdam ≤ fork) (h : stateTransition chain block checkSeal = .ok post) :
    ∃ hashes env output body txOutput withdrawn,
      recentHashes chain.recent = .ok hashes ∧
      env = blockEnvironment chain.config hashes block.header chain.parentFork ∧
      applyBody chain.config env block ⟨chain.state, ∅, ∅, ∅, ∅⟩ = .ok output ∧
      -- The list is the one whose hash the header commits to.
      BlockAccessList.hash output.body.builder.build =
        .ok (block.header.blockAccessListHash hFork) ∧
      -- The system calls run after the nonces of EIP-8253.
      (∃ bumped out mid out',
        bumpBody env (.init ⟨chain.state, ∅, ∅, ∅, ∅⟩) = .ok bumped ∧
        systemCall env bumped.block bumped.created BEACON_ROOTS_ADDRESS
          ⟨(block.header.parentBeaconBlockRoot (Nat.le_trans (by decide) hFork)).toArray⟩ =
          .ok out ∧
        bumped.join out.state = .ok mid ∧
        systemCall env mid.block mid.created HISTORY_STORAGE_ADDRESS
          ⟨block.header.parentHash.toArray⟩ = .ok out' ∧
        -- Take a block state that agrees with that of each system call on what the list names.
        --
        -- A system call gives the same output there.
        --
        -- It leaves a state that agrees on what the list names.
        (∀ other,
          BlockState.AgreesOnList output.body.builder.build bumped.block other →
          ∃ o, systemCall env other bumped.created BEACON_ROOTS_ADDRESS
              ⟨(block.header.parentBeaconBlockRoot (Nat.le_trans (by decide) hFork)).toArray⟩ =
              .ok o ∧ o = { out with state := o.state } ∧
            TransactionState.AgreesOnList output.body.builder.build bumped.block
              out.state o.state) ∧
        ∀ other, BlockState.AgreesOnList output.body.builder.build mid.block other →
          ∃ o, systemCall env other mid.created HISTORY_STORAGE_ADDRESS
              ⟨block.header.parentHash.toArray⟩ = .ok o ∧ o = { out' with state := o.state } ∧
            TransactionState.AgreesOnList output.body.builder.build mid.block out'.state o.state) ∧
      startSystemCalls env block.header.parentHash (.init ⟨chain.state, ∅, ∅, ∅, ∅⟩) = .ok body ∧
      applyTransactions env body block.transactions = .ok txOutput ∧
      (∃ tx,
        withdrawalState fork txOutput.body.block
          (block.withdrawals (Nat.le_trans (by decide) hFork)) = .ok tx ∧
        (txOutput.body.beginIndex (block.transactions.length + 1)).join tx = .ok withdrawn ∧
        -- The withdrawals give a state that agrees on what the list names.
        ∀ other, BlockState.AgreesOnList output.body.builder.build txOutput.body.block other →
          ∃ tx', withdrawalState fork other
              (block.withdrawals (Nat.le_trans (by decide) hFork)) = .ok tx' ∧
            TransactionState.AgreesOnList output.body.builder.build txOutput.body.block tx tx') ∧
      ∀ j (hj : j < (requestContracts fork).length), ∃ mid out,
        ((requestContracts fork).take j).foldlM (readRequest env) (withdrawn, []) = .ok mid ∧
        checkedSystemCall env mid.1.block mid.1.created (requestContracts fork)[j].2 .empty =
          .ok out ∧
        -- A call to a request contract gives the same output there.
        --
        -- It leaves a state that agrees on what the list names.
        ∀ other, BlockState.AgreesOnList output.body.builder.build mid.1.block other →
          ∃ o, checkedSystemCall env other mid.1.created (requestContracts fork)[j].2 .empty =
              .ok o ∧
            o = { out with state := o.state } ∧
            TransactionState.AgreesOnList output.body.builder.build mid.1.block
              out.state o.state := by
  obtain ⟨hashes, env, output, body, txOutput, withdrawn, hHashes, hEnv, hOutput, hBal,
    ⟨bumped, out, mid, out', hBump, -, hOut, hMid, hOut', hCovers, hCovers'⟩, hStart, hTx, -,
    ⟨tx, hWithdrawn, hJoin, hCoversTx⟩, hRequests⟩ := stateTransition_accessList_covers hFork h
  have covers (b : BlockState) : CoversBlock b output.body.builder.build.NamesAccount
      (output.body.builder.build.NamesCode b) :=
    ⟨fun address h => ⟨address, h, rfl⟩⟩
  refine ⟨hashes, env, output, body, txOutput, withdrawn, hHashes, hEnv, hOutput, hBal,
    ⟨bumped, out, mid, out', hBump, hOut, hMid, hOut',
      fun _ hagree => systemCall_agrees (covers _) hagree hOut hCovers.readsIn,
      fun _ hagree => systemCall_agrees (covers _) hagree hOut' hCovers'.readsIn⟩,
    hStart, hTx,
    ⟨tx, hWithdrawn, hJoin, fun _ hagree => withdrawalState_agrees hagree hWithdrawn
      hCoversTx.readsIn⟩, fun j hj => ?_⟩
  obtain ⟨mid, out, hMid, hCall, hCoversCall⟩ := hRequests j hj
  exact ⟨mid, out, hMid, hCall,
    fun _ hagree => checkedSystemCall_agrees (covers _) hagree hCall hCoversCall.readsIn⟩

end EthLib.Execution.Blocks
