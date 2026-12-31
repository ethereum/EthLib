module

public import EthLib.Execution.Proofs.Blocks.StorageInvariant
public import EthLib.Execution.Proofs.Evm.Call.SlotWrite

/-!
# Proofs: a slot of a contract changes across a chain only by an SSTORE at the contract

Take an account that holds a given code, and one slot of its storage.

From Cancun, a chain keeps the slot when no frame of its blocks changes it with an SSTORE there.

A frame at the account counts even when it runs another code, as after DELEGATECALL.

No system call and no transaction of the blocks may output or set a code that collides with it.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState State TransactionState)
open EthLib.Execution.Transactions

variable {fork : Fork}

/-- No frame of the block, on top of `chain`, changes the slot `key` with an SSTORE at `address`.

Each system call and transaction counts where the block runs it, with the gas meter of the fork.

Every frame of their runs counts, a frame at `address` that runs another code included. -/
def BlockNoSlotWrite (address : Address) (key : Bytes32) (chain : BlockChain)
    (block : Block fork Transaction) : Prop :=
  ∀ hashes, recentHashes chain.recent = .ok hashes →
    BodyChecks chain.config (blockEnvironment chain.config hashes block.header) block
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅,
        codeWrites := ∅, storageClears := ∅ }
      (SystemCallAll (fun _ _ frame => ¬SlotWrite address key frame)
        (blockEnvironment chain.config hashes block.header))
      (SystemCallAll (fun _ _ frame => ¬SlotWrite address key frame)
        (blockEnvironment chain.config hashes block.header))
      (TransactionAllAtFork (fun _ _ frame => ¬SlotWrite address key frame)
        (blockEnvironment chain.config hashes block.header))

private theorem getStorage_ofBlock_empty {state : State} {address : Address} {key : Bytes32} :
    (TransactionState.ofBlock
      { preState := state, accountWrites := ∅, storageWrites := ∅,
        codeWrites := ∅, storageClears := ∅ }).getStorage address key =
      state.getStorage address key := by
  simp [TransactionState.getStorage, TransactionState.ofBlock, State.getStorage,
    State.StorageMap.slot]

/-- From Cancun, a chain keeps a slot of a contract unless an SSTORE at the contract changes it.

The contract keeps its code too.

No block on the way may output or set a code that collides with that code. -/
theorem BlockChain.Reaches.getStorage_eq_of_noSlotWrite {code : ByteArray}
    -- The hash of `code` is not that of the empty code, and `code` names no delegate.
    (hyp : CodeHyp code) {address : Address} {key : Bytes32} {chain chain' : BlockChain}
    -- Each block on the way runs from Cancun on, sets no colliding code and writes no slot.
    (reaches : chain.Reaches (fun chain fork block => .dencun ≤ fork ∧
      BlockApart code chain block ∧ BlockNoSlotWrite address key chain block) chain')
    -- Where the chain starts, the account at `address` holds `code`.
    (start : HoldsCode address code (.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅,
        codeWrites := ∅, storageClears := ∅ })) :
    -- In the state of `chain'`, the account still holds `code`,
    HoldsCode address code (.ofBlock
      { preState := chain'.state, accountWrites := ∅, storageWrites := ∅,
        codeWrites := ∅, storageClears := ∅ }) ∧
      -- and the slot holds the same word as at the start.
      chain'.state.getStorage address key = chain.state.getStorage address key := by
  have kept := reaches.invariant (P := fun state => GoodAt address code
      (fun storage => storage key = chain.state.getStorage address key)
      (.ofBlock
        { preState := state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }))
    (fun {_ fork block _ _} ⟨hfork, apart, quiet⟩ transition good => by
      have frames : ∀ (Meter : Type) [GasMeter Meter] [LawfulGasMeter Meter],
          FramesKeepCodeOn address code fork Meter
            (fun storage => storage key = chain.state.getStorage address key)
            (fun e => ¬Collides code e.output ∧ ¬SlotWrite address key e) :=
        fun _ _ _ => framesKeepCodeOn_of_noSlotWrite hyp _
      obtain ⟨run, rfl⟩ := stateTransition_steps transition
      obtain ⟨hashes, hhashes, hbody, -⟩ := runBody_eq_ok.mp run.bodyOk
      dsimp only [StateTransitionRun.result, BodyResult.postState]
      generalize run.body.output = output at hbody ⊢
      exact goodAt_applyChanges (goodAt_applyBody_of_checks hyp hbody (apart hashes hhashes)
        (quiet hashes hhashes)
        (fun hb hout hapart only => goodAt_systemCall_of_all (P := fun _ _ frame =>
          ¬SlotWrite address key frame) hyp (fun _ => frames Nat) (fun _ => frames StateGasMeter)
          hout hapart only hb)
        (fun hb hout hapart only => goodAt_systemCall_of_all (P := fun _ _ frame =>
          ¬SlotWrite address key frame) hyp (fun _ => frames Nat) (fun _ => frames StateGasMeter)
          hout hapart only hb)
        (fun htx hapart only hb => goodAt_processTransaction_of_all (P := fun _ _ frame =>
          ¬SlotWrite address key frame) hyp (fun _ => frames Nat) (fun _ => frames StateGasMeter)
          hfork htx hapart only hb) good))
    ⟨start, getStorage_ofBlock_empty⟩
  exact ⟨kept.1, getStorage_ofBlock_empty.symm.trans kept.2⟩

end EthLib.Execution.Blocks
