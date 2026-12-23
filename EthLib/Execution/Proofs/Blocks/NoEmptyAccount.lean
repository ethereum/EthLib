module

public import EthLib.Execution.Proofs.Blocks.BodyInvariant
public import EthLib.Execution.Proofs.Blocks.Reaches
public import EthLib.Execution.Proofs.Transactions.NoEmptyAccount

/-!
# Proofs: from Paris, no block adds an empty account

An empty account has nonce 0, balance 0 and no code.

From Paris, a block that passes its transition adds none.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code.

So a chain whose state holds none never reaches one by such blocks.

Source: [EIP-7523][eip7523], which allows no empty account from Paris.

[eip7523]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7523.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm (BlockEnvironment)
open EthLib.Execution.State (BlockState EMPTY_ACCOUNT State TransactionState)
open EthLib.Execution.State.TransactionState (AddsNoEmptyAccount addsNoEmptyAccount_modifyState
  addsNoEmptyAccount_moveEther getAccountOptional_ofBlock_incorporateTxIntoBlock)
open EthLib.Execution.Transactions (IndicatorsNotEmpty Transaction
  addsNoEmptyAccount_processFrameTransaction addsNoEmptyAccount_processMessageCall
  addsNoEmptyAccount_processTransaction)

variable {fork : Fork}

/-- From Paris, a system call adds no empty account. -/
theorem addsNoEmptyAccount_systemCall {env : BlockEnvironment fork} {block : BlockState}
    {target : Address} {data : ByteArray} {out : SystemCallOutput}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    -- The system call to `target` on the block state `block` gives `out`.
    (h : systemCall env block target data = .ok out) :
    -- Each empty account after the call was already empty in the block state.
    (TransactionState.ofBlock block).AddsNoEmptyAccount out.postState := by
  simp only [systemCall_unfold] at h
  split at h <;>
  · obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact addsNoEmptyAccount_processMessageCall hfork (fun _ => rfl) nonempty hcall

/-- From Paris, the steps of a block body add no empty account to the state `start`. -/
private theorem bodyInvariant_addsNoEmptyAccount (hfork : .paris ≤ fork)
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty) (start : TransactionState) :
    BodyInvariant fork (fun b => start.AddsNoEmptyAccount (.ofBlock b.blockState))
      TransactionState.AddsNoEmptyAccount where
  refl := .refl
  trans := .trans
  -- The DAO transfer moves ether.
  move := addsNoEmptyAccount_moveEther hfork
  -- Withdrawals and rewards create ether, each at one account.
  create := addsNoEmptyAccount_modifyState hfork
  reset _ held := held
  index _ _ held := held
  incorporate held step := (held.trans step).trans
    (.of_getAccountOptional (getAccountOptional_ofBlock_incorporateTxIntoBlock _))
  join held step h := by
    obtain ⟨_, -, rfl⟩ := BodyState.joinCall_eq_ok h
    exact (held.trans step).trans
      (.of_getAccountOptional (getAccountOptional_ofBlock_incorporateTxIntoBlock _))
  system := addsNoEmptyAccount_systemCall hfork nonempty
  transaction _ := addsNoEmptyAccount_processTransaction hfork nonempty
  frame hcheck h := addsNoEmptyAccount_processFrameTransaction hfork nonempty hcheck h

/-- From Paris, no empty account exists around a transaction if none exists before the first. -/
theorem noEmptyAccount_applyTransactions_each {env : BlockEnvironment fork}
    -- Take the body before the transactions, the transactions and the output.
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    -- The state before the first transaction holds no empty account.
    (noEmpty : body.blockState.applyChanges.NoEmptyAccount)
    -- The transactions run from `body` and give `output`.
    (h : applyTransactions env body transactions = .ok output)
    -- Take the index of a transaction of the block.
    (i : Nat) (hi : i < transactions.length) :
    -- There are the outputs `before` and `next` around that transaction.
    ∃ before next,
      -- The transactions before it run from `body` and give `before`.
      applyTransactions env body (transactions.take i) = .ok before ∧
      -- The transaction then enters the body, with the output `next`.
      applyBodyTransaction env i before transactions[i] = .ok next ∧
      -- The state before it holds no empty account.
      before.block.applyChanges.NoEmptyAccount ∧
      -- Nor does the state after it.
      next.block.applyChanges.NoEmptyAccount := by
  obtain ⟨-, steps⟩ := applyTransactions_steps (fun _ _ => True) (fun _ => trivial)
    (fun _ _ => trivial) (fun _ => trivial) h
  obtain ⟨before, next, hbefore, hnext, -⟩ := steps i hi
  have inv := bodyInvariant_addsNoEmptyAccount hfork nonempty (.ofBlock body.blockState)
  have adds := inv.applyTransactions (.refl _) hbefore
  refine ⟨before, next, hbefore, hnext, fun address empty => noEmpty address ?_,
    fun address empty => noEmpty address ?_⟩ <;>
    rw [BlockState.getAccountOptional_applyChanges] at empty ⊢
  · exact adds address empty
  · exact inv.applyBodyTransaction adds hnext address empty

/-- From Paris, a block that passes its transition adds no empty account to the state before it. -/
theorem emptyAccount_of_stateTransition {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State} {address : Address}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    -- The block passes the transition, with the state `post` after it.
    (h : stateTransition chain block checkSeal = .ok post)
    -- The address holds an empty account after the block.
    (empty : post.getAccountOptional address = some EMPTY_ACCOUNT) :
    -- It already held one before the block.
    chain.state.getAccountOptional address = some EMPTY_ACCOUNT := by
  obtain ⟨-, -, _, _, _, -, hbody, -, -, rfl⟩ := stateTransition_eq_ok h
  rw [BlockState.getAccountOptional_applyChanges] at empty
  have held :=
    (bodyInvariant_addsNoEmptyAccount hfork nonempty _).applyBody (.refl _) hbody address empty
  simpa [BodyState.init, TransactionState.getAccountOptional, TransactionState.ofBlock] using held

/-- From Paris, a block that passes its transition keeps a state free of empty accounts. -/
theorem stateTransition_noEmptyAccount {chain : BlockChain} {block : Block fork Transaction}
    {checkSeal : Bool} {post : State}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    -- The state before the block holds no empty account.
    (noEmpty : chain.state.NoEmptyAccount)
    -- The block passes the transition, with the state `post` after it.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- The state after the block holds none either.
    post.NoEmptyAccount :=
  fun address empty => noEmpty address (emptyAccount_of_stateTransition hfork nonempty h empty)

/-- A chain whose state holds no empty account reaches only such states by blocks from Paris.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem BlockChain.Reaches.noEmptyAccount {chain last : BlockChain}
    -- Blocks of forks from Paris lead from `chain` to `last`, with no empty indicator from Hegotá.
    (reaches : chain.Reaches
      (fun _ fork _ => .paris ≤ fork ∧ (.hegota ≤ fork → IndicatorsNotEmpty)) last)
    -- The state of `chain` holds no empty account.
    (noEmpty : chain.state.NoEmptyAccount) :
    -- The state of `last` holds none either.
    last.state.NoEmptyAccount :=
  reaches.invariant (P := State.NoEmptyAccount)
    (fun allowed h noEmpty => stateTransition_noEmptyAccount allowed.1 allowed.2 noEmpty h) noEmpty

end EthLib.Execution.Blocks
