module

public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Proofs.Blocks.AccessListFollow
public import EthLib.Execution.Proofs.Blocks.SystemCall.Contract
public import EthLib.Execution.Proofs.Evm.Call.Rebuild
public import EthLib.Execution.Proofs.Transactions.Rebuild
public import EthLib.Execution.Proofs.Blocks.Unfold

/-!
# Proofs: the access-list builder follows the system calls

A system call keeps the rebuild property, as a transaction does.

The access-list builder follows it when each storage that it wipes held no word before the block.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions

/-- The access-list builder follows a state with the rebuild property on its block.

The block state must be ready on `pre`, and each wipe of the state allowed there. -/
theorem _root_.EthLib.Execution.Evm.RebuildEnd.followable {pre : State} {block : BlockState}
    {tx : TransactionState} (valid : RebuildEnd fork block tx) (kept : PlainKept pre block)
    (hwipes : ∀ address ∈ tx.storageClears, WipeAllowed pre address) : Followable block tx :=
  -- Unwritten storage words keep their block values, and each read code hashes to its key.
  ⟨valid.blockState,
    fun _ _ hslot => valid.getStorage_of_slot_eq_none (valid.wipes_zero kept hwipes) hslot,
    fun _ _ code _ hread => valid.code _ code hread⟩

/-- From Spurious Dragon, running a system message keeps the rebuild property.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
private theorem processMessageCall_systemMessage {fork : Fork} {Meter : Type} [GasMeter Meter]
    -- From Spurious Dragon, a created account starts at nonce 1, so it may hold storage.
    [LawfulGasMeter Meter] (hfork : .spuriousDragon ≤ fork)
    -- The block environment, the block state, the target, the call data and the output.
    {env : BlockEnvironment fork} {block : BlockState} {target : Address} {data : ByteArray}
    {out : CallOutput}
    -- Each code read in the block state has that hash.
    (code : ∀ hash code, (TransactionState.ofBlock block).getCode hash = .ok code →
      keccak256 code = hash)
    -- No account of the block state with nonce 0 has the code hash of a delegation.
    (delegations : DelegationsHaveNonce fork (.ofBlock block))
    (nonempty : .hegota ≤ fork → Transactions.IndicatorsNotEmpty)
    -- The system message to `target` runs and gives the output `out`.
    (h : processMessageCall (Meter := Meter) env.chainId.toNat (systemMessage env target data)
      (.ofBlock block) (systemSubstate env target) = .ok out) :
    -- The state of the output has the rebuild property on the block state.
    RebuildState fork block out.state :=
  -- A system message is a call to its target, with no authorization and no frame transaction.
  processMessageCall_rebuildState hfork (fun _ _ hmem => absurd hmem List.not_mem_nil)
    (fun _ => rfl) nonempty (RebuildState.ofBlock code delegations)
    (fun _ h => by cases h; rfl) h

/-- From Spurious Dragon, a system call keeps the rebuild property of its block state.

Each code read in the block state must have its hash.

That state must hold no delegation at an account with nonce 0.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem systemCall_rebuildState {fork : Fork} (hfork : .spuriousDragon ≤ fork)
    {env : BlockEnvironment fork} {block : BlockState}
    {target : Address} {data : ByteArray}
    {out : SystemCallOutput}
    -- Each code read in the block state has that hash.
    (code : ∀ hash code, (TransactionState.ofBlock block).getCode hash = .ok code →
      keccak256 code = hash)
    -- No account of the block state with nonce 0 has the code hash of a delegation.
    (delegations : DelegationsHaveNonce fork (.ofBlock block))
    (nonempty : .hegota ≤ fork → Transactions.IndicatorsNotEmpty)
    -- The system call to `target` succeeds with the output `out`.
    (h : systemCall env block target data = .ok out) :
    -- The state of the output has the rebuild property on the block state.
    RebuildState fork block out.postState := by
  rw [systemCall_unfold] at h
  split at h <;>
  · obtain ⟨call, hcall, hpure⟩ := bind_ok_iff.mp h
    cases hpure
    exact processMessageCall_systemMessage hfork code delegations nonempty hcall


/-- From Paris, a system call on the empty block state succeeds, and the builder follows it.

The call goes to the beacon roots address, which holds no code there.

The empty state is ready for the rebuild before and after the call.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem exists_rebuildReady_systemCall {fork : Fork} (hfork : .paris ≤ fork)
    (env : BlockEnvironment fork) (data : ByteArray)
    (nonempty : .hegota ≤ fork → Transactions.IndicatorsNotEmpty) :
    -- Some block state and some output of the call exist.
    ∃ (block : BlockState) (out : SystemCallOutput),
      -- The block state is ready for the rebuild on the empty state.
      RebuildReady fork ⟨∅, ∅, ∅⟩ block ∧
      -- The system call to the beacon roots address succeeds with the output `out`.
      systemCall env block BEACON_ROOTS_ADDRESS data = .ok out ∧
      -- The call ends with no error.
      out.error = none ∧
      -- The access-list builder follows the call.
      Followable block out.postState ∧
      -- The block state after the call is still ready for the rebuild on the empty state.
      RebuildReady fork ⟨∅, ∅, ∅⟩ out.block := by
  let block : BlockState := ⟨⟨∅, ∅, ∅⟩, ∅, ∅, ∅, ∅⟩
  have hcodes : ∀ hash code, (TransactionState.ofBlock block).getCode hash = .ok code →
      keccak256 code = hash := by
    intro hash code hread
    unfold TransactionState.getCode TransactionState.ofBlock State.getCode at hread
    dsimp only [block] at hread
    have hnone : (∅ : Std.ExtTreeMap Hash32 ByteArray)[hash]? = none :=
      Std.ExtTreeMap.getElem?_empty
    by_cases hempty : hash = EMPTY_CODE_HASH
    · subst hempty
      simp only [↓reduceIte, Except.ok.injEq] at hread
      subst hread
      rfl
    · simp only [hempty, ↓reduceIte, hnone] at hread
      cases hread
  have hpre : Precompiles.addedAt BEACON_ROOTS_ADDRESS.toU256.toNat = none := by
    rw [BEACON_ROOTS_ADDRESS, EthLib.Base.Address.toNat_toU256_ofNat]
    rfl
  -- The call goes to the beacon roots address, which holds no code in the empty block state.
  have hcode : (TransactionState.ofBlock block).getAccountCode BEACON_ROOTS_ADDRESS =
      .ok .empty := by
    unfold TransactionState.getAccountCode TransactionState.getAccount
      TransactionState.getAccountOptional
      TransactionState.getCode TransactionState.ofBlock State.getAccountOptional
    dsimp only [block]
    have hnone : (∅ : Std.ExtTreeMap Address (Option Account))[BEACON_ROOTS_ADDRESS]? = none :=
      Std.ExtTreeMap.getElem?_empty
    have hnone' : (∅ : Std.ExtTreeMap Address Account)[BEACON_ROOTS_ADDRESS]? = none :=
      Std.ExtTreeMap.getElem?_empty
    simp only [hnone, hnone', Option.getD_none, EMPTY_ACCOUNT, ↓reduceIte]
  -- Every account of the empty state has the hash of the empty code.
  have hempty : ∀ address,
      ((TransactionState.ofBlock block).getAccount address).codeHash = EMPTY_CODE_HASH := by
    intro address
    unfold TransactionState.getAccount TransactionState.getAccountOptional
      TransactionState.ofBlock State.getAccountOptional
    dsimp only [block]
    have hnone : (∅ : Std.ExtTreeMap Address (Option Account))[address]? = none :=
      Std.ExtTreeMap.getElem?_empty
    have hnone' : (∅ : Std.ExtTreeMap Address Account)[address]? = none :=
      Std.ExtTreeMap.getElem?_empty
    simp only [hnone, hnone', Option.getD_none, EMPTY_ACCOUNT]
  have hdeleg : DelegationsHaveNonce fork (.ofBlock block) :=
    ⟨fun _ address _ _ hhash _ => absurd (hempty address) hhash, fun _ address _ => by
      rw [hempty address, getCode_empty_hash]
      exact ⟨_, rfl, isValidDelegation_empty⟩⟩
  have hverifier : isProtocolVerifier fork BEACON_ROOTS_ADDRESS = false :=
    SystemContract.isProtocolVerifier_of_mem_SYSTEM_CONTRACTS (contract := BEACON_ROOTS_CONTRACT)
      (by simp [SYSTEM_CONTRACTS])
  have hcall := SystemContract.systemCall_of_empty (env := env) (block := block)
    (target := BEACON_ROOTS_ADDRESS) (data := data) hfork hcode hpre hverifier
  have hsd : .spuriousDragon ≤ fork := Nat.le_trans (by decide) hfork
  have ready : RebuildReady fork ⟨∅, ∅, ∅⟩ block := RebuildReady.start hcodes hdeleg
  have valid := systemCall_rebuildState hsd hcodes hdeleg nonempty hcall
  -- The empty state holds no storage, so every wipe is allowed.
  have hwipes : ∀ address, WipeAllowed ⟨∅, ∅, ∅⟩ address := fun address =>
    .inr fun key => by
      unfold State.getStorage StorageMap.slot
      simp
  exact ⟨block, _, ready, hcall, rfl, valid.followable ready.plain fun address _ => hwipes address,
    valid.rebuildReady ready⟩

end EthLib.Execution.Blocks
