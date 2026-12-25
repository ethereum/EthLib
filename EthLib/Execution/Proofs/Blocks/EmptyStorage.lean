module

public import EthLib.Execution.Proofs.Blocks.BodyInvariant
public import EthLib.Execution.Proofs.Blocks.Unfold
public import EthLib.Execution.Proofs.Transactions.EmptyStorage

/-!
# Proofs: from Paris, a block keeps every empty or absent account free of storage

Each step of the body of a block keeps every empty account free of storage, from Paris.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code.

So the block state before each transaction has it, as the refund of a transaction needs.

So does a whole block, from the state before it to the state after it.

Source: [EIP-7523][eip7523], which allows no empty account from Paris.

[eip7523]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7523.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState State TransactionState)
open EthLib.Execution.State.TransactionState (emptyAccountsHoldNoStorage_modifyState
  emptyAccountsHoldNoStorage_moveEther emptyAccountsHoldNoStorage_ofBlock_incorporateTxIntoBlock)
open EthLib.Execution.Transactions (EmptyAccountsHoldNoStorage IndicatorsNotEmpty Transaction
  emptyAccountsHoldNoStorage_processFrameTransaction emptyAccountsHoldNoStorage_processMessageCall
  emptyAccountsHoldNoStorage_processTransaction)

variable {fork : Fork}

/-- From Paris, a system call keeps every empty account free of storage. -/
theorem emptyAccountsHoldNoStorage_systemCall {env : BlockEnvironment fork} {block : BlockState}
    {target : Address} {data : ByteArray} {out : SystemCallOutput} (hfork : .paris ≤ fork)
    (empty : EmptyAccountsHoldNoStorage block) (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    (h : systemCall env block target data = .ok out) :
    out.postState.EmptyAccountsHoldNoStorage := by
  -- A system call runs at its own target.
  have own : ∀ callee, (systemMessage env target data).target = some callee →
      callee = (systemMessage env target data).currentTarget := fun _ h => by
    simp only [systemMessage, Option.some.injEq] at h
    exact h.symm
  simp only [systemCall_unfold] at h
  split at h <;>
  · obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact emptyAccountsHoldNoStorage_processMessageCall hfork own empty (fun _ => rfl) nonempty
      hcall

/-- From Paris, the steps of a block body keep every empty account free of storage.

A step relates a transaction state with no storage at an empty account to one with none. -/
theorem bodyInvariant_emptyAccountsHoldNoStorage (hfork : .paris ≤ fork)
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty) :
    BodyInvariant fork (fun b => EmptyAccountsHoldNoStorage b.blockState)
      (fun a t => a.EmptyAccountsHoldNoStorage → t.EmptyAccountsHoldNoStorage) where
  refl _ := id
  trans hab hbc empty := hbc (hab empty)
  -- The DAO transfer moves ether.
  move step empty := emptyAccountsHoldNoStorage_moveEther hfork empty step
  -- Withdrawals and rewards create ether, each at one account.
  create step empty := emptyAccountsHoldNoStorage_modifyState hfork empty step
  reset _ empty := empty
  index _ _ empty := empty
  incorporate empty keeps := emptyAccountsHoldNoStorage_ofBlock_incorporateTxIntoBlock (keeps empty)
  join empty keeps h := by
    obtain ⟨_, -, rfl⟩ := BodyState.joinCall_eq_ok h
    exact emptyAccountsHoldNoStorage_ofBlock_incorporateTxIntoBlock (keeps empty)
  -- Each system call and each transaction keeps it.
  system h empty := emptyAccountsHoldNoStorage_systemCall hfork empty nonempty h
  transaction _ h empty := emptyAccountsHoldNoStorage_processTransaction hfork empty nonempty h
  frame hcheck h empty :=
    emptyAccountsHoldNoStorage_processFrameTransaction hfork empty nonempty hcheck h

/-- From Paris, a transaction that enters the body keeps every empty account free of storage. -/
theorem emptyAccountsHoldNoStorage_applyTransaction {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction} (hfork : .paris ≤ fork)
    (empty : EmptyAccountsHoldNoStorage before.block)
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    (h : applyTransaction env index before tx = .ok after) :
    EmptyAccountsHoldNoStorage after.block :=
  (bodyInvariant_emptyAccountsHoldNoStorage hfork nonempty).applyTransaction empty h

/-- From Paris, the transactions of a block keep every empty account free of storage. -/
theorem emptyAccountsHoldNoStorage_applyTransactions {env : BlockEnvironment fork}
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    (hfork : .paris ≤ fork) (empty : EmptyAccountsHoldNoStorage body.blockState)
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    (h : applyTransactions env body transactions = .ok output) :
    EmptyAccountsHoldNoStorage output.block :=
  (bodyInvariant_emptyAccountsHoldNoStorage hfork nonempty).applyTransactions empty h

/-- From Paris, no empty account holds storage before or after each transaction of a block. -/
theorem emptyAccountsHoldNoStorage_applyTransactions_each {env : BlockEnvironment fork}
    -- Take the body before the transactions, the transactions and the output.
    {body : BodyState} {transactions : List Transaction} {output : BodyOutput fork}
    -- The fork is Paris or later, so no empty account may exist, by EIP-7523.
    (hfork : .paris ≤ fork)
    -- No empty or absent account holds a word of storage other than 0 before the transactions.
    (empty : EmptyAccountsHoldNoStorage body.blockState)
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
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
      -- No empty account holds a word of storage other than 0 in the block state before it.
      EmptyAccountsHoldNoStorage before.block ∧
      -- Nor in the block state after it.
      EmptyAccountsHoldNoStorage next.block := by
  obtain ⟨-, steps⟩ := applyTransactions_steps (fun _ _ => True) (fun _ => trivial)
    (fun _ _ => trivial) (fun _ => trivial) h
  obtain ⟨before, next, hbefore, hnext, -⟩ := steps i hi
  have ebefore := emptyAccountsHoldNoStorage_applyTransactions hfork empty nonempty hbefore
  exact ⟨before, next, hbefore, hnext, ebefore,
    (bodyInvariant_emptyAccountsHoldNoStorage hfork nonempty).applyBodyTransaction ebefore hnext⟩

/-- From Paris, the body of a block keeps every empty account free of storage.

Its steps are the system calls, the transactions, the withdrawals, the requests and the rewards. -/
theorem emptyAccountsHoldNoStorage_applyBody {config : ChainConfig}
    {env : BlockEnvironment fork} {block : Block fork Transaction} {start : BlockState}
    {output : BlockOutput fork} (hfork : .paris ≤ fork) (empty : EmptyAccountsHoldNoStorage start)
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    (h : applyBody config env block start = .ok output) :
    EmptyAccountsHoldNoStorage output.block :=
  (bodyInvariant_emptyAccountsHoldNoStorage hfork nonempty).applyBody empty h

/-- From Paris, a block keeps every empty or absent account free of storage words other than 0.

Those after the block may be other accounts than those before it. -/
theorem emptyAccountsHoldNoStorage_stateTransition {chain : BlockChain}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- No empty or absent account holds a word of storage other than 0 before the block.
    (empty : EmptyAccountsHoldNoStorage
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    -- The block passes the transition, with the state `post` after it.
    (h : stateTransition chain block checkSeal = .ok post) :
    -- After the block, no empty or absent account holds such a word either.
    EmptyAccountsHoldNoStorage
      { preState := post, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ } := by
  obtain ⟨-, -, _, _, _, -, hbody, -, -, rfl⟩ := stateTransition_eq_ok h
  intro address hempty key
  -- The state after the block gives the accounts and the words that the body left.
  unfold TransactionState.EmptyAt at hempty
  rw [BlockState.getAccount_applyChanges] at hempty
  rw [← BlockState.getStorage_applyChanges, BlockState.applyChanges_ofPreState,
    BlockState.getStorage_applyChanges]
  exact emptyAccountsHoldNoStorage_applyBody hfork empty nonempty hbody address hempty key

end EthLib.Execution.Blocks
