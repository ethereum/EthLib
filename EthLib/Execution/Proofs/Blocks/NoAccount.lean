module

public import EthLib.Execution.Proofs.Blocks.Failures
public import EthLib.Execution.Proofs.Transactions.NoAccount
public import EthLib.Execution.Proofs.Blocks.Unfold
public import EthLib.Execution.Proofs.Blocks.KeepsNonceOrCode
public import EthLib.Execution.Proofs.Evm.Call.Rebuild
import EthLib.Execution.Proofs.Transactions.FrameInclusion
import EthLib.Execution.Proofs.Transactions.FrameValidity

/-!
# Proofs: no block writes storage at an address with no account

A system call runs the code that its target holds, so a target that runs code is settled.

No transaction writes storage at an address with no account.

A frame transaction with nonce keys writes the slots of the nonce manager on an approval.

From the provisional fork, such a block needs a nonce or code at the nonce manager before it.

Each step of the block keeps it there.

The reads of the requests are system calls.

The DAO transfer, the withdrawals and the rewards write no storage.

So the transition of a block never fails with the state error for an absent account.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState State TransactionState)
open EthLib.Execution.Transactions (Transaction getCode_ne_noAccount)

variable {fork : Fork}

/-- Whether an error of a block is an absent account, in a call or outside one. -/
private abbrev Absent : BlockError → Prop := StateErrorOf .noAccount

/-! ## The calls of a block -/

/-- A system call runs at its own target, so it never fails for no account. -/
private theorem systemCall_ne_noAccount (env : BlockEnvironment fork)
    (block : BlockState) (target : Address) (data : ByteArray) (other : Address) :
    systemCall env block target data ≠ .error (.state (.noAccount other)) := by
  have own : ∀ dest, (systemMessage env target data).target = some dest →
      dest = (systemMessage env target data).currentTarget := fun _ h => by
    simp only [systemMessage, Option.some.injEq] at h
    exact h.symm
  intro h
  simp only [systemCall_unfold] at h
  split at h <;>
  · rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
    · exact Transactions.processMessageCall_ne_noAccount own (fun _ _ => .of_none rfl) other h
    · cases h

/-! ## The body of a block -/

/-- Whether a block with a keyed frame transaction finds a nonce or code at the nonce manager.

That binds only from the provisional fork. -/
private def ManagerReady (block : Block fork Transaction) (state : BlockState) : Prop :=
  .provisional ≤ fork → (∃ frame, .frame frame ∈ block.transactions ∧ frame.nonceKeys ≠ []) →
    NonceManagerReady state

/-- The leaves of the body of a block never fail for no account.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
private theorem leaves (config : ChainConfig) (env : BlockEnvironment fork)
    (block : Block fork Transaction) (nonempty : .hegota ≤ fork → Transactions.IndicatorsNotEmpty) :
    BodyLeaves config env block (¬Absent ·) (ManagerReady block) (fun _ => True)
      (fun _ => True) where
  plain _ ha hs _ _ := StateErrorOf.not_plain ha hs
  -- Each step before the withdrawals keeps the nonce or code of the nonce manager.
  dao_inv _ _ ready h hf keyed := daoTransfer_hasNonceOrCode h (ready hf keyed)
  start_inv _ _ ready h hf keyed :=
    startSystemCalls_hasNonceOrCode h nonempty (ready hf keyed)
  transaction_inv _ _ _ _ ready h hf keyed :=
    applyTransaction_hasNonceOrCode hf h nonempty (ready hf keyed)
  dao _ _ := StateErrorOf.not_state fun _ => foldlM_ne_error_of_step (fun _ _ h => by
    rcases TransactionState.error_moveEther h with h | h <;> cases h) _ _
  start _ _ := StateErrorOf.not_aborted fun a =>
    startSystemCalls_ne_error (fun _ => True)
      (fun block target data _ => systemCall_ne_noAccount env block target data a)
      (fun b _ _ out _ _ => b.join_ne_error (getCode_ne_noAccount out.state · a))
      (fun _ _ _ _ _ _ _ _ => trivial)
      (fun tx _ _ => BodyState.join_ne_error _ (getCode_ne_noAccount tx · a))
      (fun _ _ _ _ _ => trivial) trivial
  inclusion _ _ _ _ _ _ := fun ⟨_, h⟩ => by rcases h with h | h <;> cases h
  frameRejected _ := fun ⟨_, h⟩ => by rcases h with h | h <;> cases h
  process _ _ _ _ _ := StateErrorOf.not_aborted Transactions.processTransaction_ne_noAccount
  join body tx _ := StateErrorOf.not_state fun a => body.join_ne_error (getCode_ne_noAccount tx · a)
  withdraw _ _ _ := StateErrorOf.not_state fun _ => withdrawalState_ne_error nofun
  code _ _ _ := StateErrorOf.not_aborted fun a h => by
    obtain ⟨_, h, ⟨⟩⟩ := mapError_eq_error h
    exact getCode_ne_noAccount _ _ _ h
  call s target data _ := StateErrorOf.not_aborted (systemCall_ne_noAccount env s target data)
  call_failed _ _ _ _ _ _ _ _ := fun ⟨_, h⟩ => by rcases h with h | h <;> cases h
  rewards _ _ := StateErrorOf.not_state fun _ => payRewards_ne_error nofun

/-- The frame transactions of a block never fail for no account.

From the provisional fork, keyed nonces find a nonce or code at the nonce manager.

Each frame keeps it.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
private theorem frameLeaves (env : BlockEnvironment fork) (block : Block fork Transaction)
    (nonempty : .hegota ≤ fork → Transactions.IndicatorsNotEmpty) :
    FrameLeaves env block (¬Absent ·) (ManagerReady block) (fun _ => True) where
  inclusion _ _ _ _ _ _ _ _ := fun ⟨_, h⟩ => by rcases h with h | h <;> cases h
  invalid _ _ _ _ _ _ _ _ _ _ := fun ⟨_, h⟩ => by rcases h with h | h <;> cases h
  aborted hf frame hmem before _ ready hcheck _ he := fun ⟨a, hc⟩ => by
    rcases hc with hc | hc
    · cases hc
      -- With keys, the block state holds a nonce or code at the nonce manager.
      --
      -- Before the provisional fork, the static rules leave it no key.
      have nm : frame.nonceKeys = [] ∨
          HasNonceOrCode (.ofBlock before.block) FrameTransactions.NONCE_MANAGER := by
        by_cases late : Fork.provisional ≤ fork
        · exact or_iff_not_imp_left.mpr fun keys => ready late ⟨frame, hmem, keys⟩
        · exact .inl (Transactions.checkFrameTransaction_nonceKeys
            (Transactions.checkFrameInclusion_ok hcheck).1 (Nat.lt_of_not_le late))
      exact Transactions.processFrameTransaction_ne_noAccount (Nat.le_trans (by decide) hf) nm
        nonempty hcheck a he
    · cases hc
  out _ _ _ _ _ _ _ _ _ := trivial
  inv _ _ _ _ _ _ ready h hf' keyed :=
    applyFrameTransaction_hasNonceOrCode h nonempty (ready hf' keyed)

/-- The body of a block never fails with the state error for an absent account.

That holds as an abort and as an error of the state of the block.

From the provisional fork, a block with a keyed frame transaction needs the nonce manager.

EIP-8250 asks that the state hold the nonce manager from its activation.

Without it the theorem is false.

An approval with nonce keys writes the slots of the nonce manager.

It fails for no account when the nonce manager has none.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code.

The write of a pending indicator then leaves its account some code. -/
theorem applyBody_ne_noAccount (config : ChainConfig) (env : BlockEnvironment fork)
    (block : Block fork Transaction) (start : BlockState)
    -- From the provisional fork, a keyed frame transaction needs the nonce manager.
    (nonceManager : .provisional ≤ fork →
      (∃ frame, .frame frame ∈ block.transactions ∧ frame.nonceKeys ≠ []) →
      NonceManagerReady start)
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → Transactions.IndicatorsNotEmpty)
    (address : Address) :
    applyBody config env block start ≠ .error (.aborted (.state (.noAccount address))) ∧
      applyBody config env block start ≠ .error (.state (.noAccount address)) :=
  ⟨fun h => (leaves config env block nonempty).errorsMeet_applyBody (frameLeaves env block nonempty)
    nonceManager _ h ⟨address, .inl rfl⟩,
    fun h => (leaves config env block nonempty).errorsMeet_applyBody
      (frameLeaves env block nonempty) nonceManager _ h ⟨address, .inr rfl⟩⟩

/-- The transition of a block never fails with the state error for an absent account.

That holds as an abort and as an error of the state of the block.

From the provisional fork, a block with a keyed frame transaction needs the nonce manager.

EIP-8250 asks that the state hold the nonce manager from its activation.

Without it the theorem is false.

An approval with nonce keys writes the slots of the nonce manager.

It fails for no account when the nonce manager has none.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code.

The write of a pending indicator then leaves its account some code. -/
theorem stateTransition_ne_noAccount (chain : BlockChain) (block : Block fork Transaction)
    -- From the provisional fork, a keyed frame transaction needs the nonce manager.
    (nonceManager : .provisional ≤ fork →
      (∃ frame, .frame frame ∈ block.transactions ∧ frame.nonceKeys ≠ []) →
      NonceManagerReady ⟨chain.state, ∅, ∅, ∅, ∅⟩)
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → Transactions.IndicatorsNotEmpty)
    (checkSeal : Bool) (address : Address) :
    stateTransition chain block checkSeal ≠ .error (.aborted (.state (.noAccount address))) ∧
      stateTransition chain block checkSeal ≠ .error (.state (.noAccount address)) := by
  have fails : ErrorsMeet (¬Absent ·) (stateTransition chain block checkSeal) :=
    errorsMeet_stateTransition (fun _ ha hs => StateErrorOf.not_plain ha hs)
      fun _ => (leaves _ _ _ nonempty).errorsMeet_applyBody (frameLeaves _ _ nonempty) nonceManager
  exact ⟨fun h => fails _ h ⟨address, .inl rfl⟩, fun h => fails _ h ⟨address, .inr rfl⟩⟩

end EthLib.Execution.Blocks
