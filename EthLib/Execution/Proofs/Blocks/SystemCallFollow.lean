module

public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Proofs.Blocks.AccessListFollow
public import EthLib.Execution.Proofs.Blocks.SystemCall.Contract
public import EthLib.Execution.Proofs.Evm.Call.Rebuild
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
  ⟨valid.parent,
    fun _ _ hslot => valid.getStorage_of_slot_eq_none (valid.wipes_zero kept hwipes) hslot,
    fun _ _ code _ hread => valid.code _ code hread⟩

/-- Preparing the first frame of a system message keeps the rebuild property and moves no value.

If the frame runs code, its target has a nonce or code. -/
private theorem prepareFirstFrame_systemMessage {fork : Fork} {Meter : Type} [GasMeter Meter]
    {env : BlockEnvironment fork} {block : BlockState} {target : Address} {data : ByteArray}
    {first : FirstFrame fork Meter} (valid : RebuildState fork block (.ofBlock block))
    -- A system call runs one message with zero value and no authorization.
    (h : prepareFirstFrame (Meter := Meter) env.chainId.toNat (systemMessage env target data)
      (.ofBlock block) (systemSubstate env target) [] ∅ = .ok first) :
    RebuildState fork block first.state ∧
      first.message.shouldTransferValue = false ∧
      (first.message.code.size ≠ 0 → HasNonceOrCode first.state first.message.currentTarget) := by
  obtain ⟨done, hdone, s0, _, code, hread, -, hcode, hframe⟩ :=
    prepareFirstFrame_call_eq_ok (target := target) rfl h
  -- A system call applies no authorization and moves no ether, so it starts from the block.
  have hs0 : s0 = .ofBlock block := by
    simp only [systemMessage, applyAuthorizations, List.foldlM_nil] at hdone
    cases hdone
    simpa [systemMessage] using hread
  subst hs0
  let s1 := (TransactionState.ofBlock block).recordAccountRead target
  have hs1_sw : SameWrites s1 (.ofBlock block) := SameWrites.recordAccountRead _ _
  have hs1_p : s1.parent = (TransactionState.ofBlock block).parent := rfl
  have vs1 : RebuildState fork block s1 := valid.of_sameWrites hs1_sw hs1_p rfl
  have hhash_of_nonempty : code ≠ .empty → (s1.getAccount target).codeHash ≠ EMPTY_CODE_HASH := by
    intro hne hh
    rw [hh] at hcode
    simp only [TransactionState.getCode, ↓reduceIte, Except.ok.injEq] at hcode
    exact hne hcode.symm
  rcases hframe with ⟨-, rfl⟩ | ⟨delegate, _, _, hdel, -, -, rfl⟩
  · -- With no delegation, the target has code whenever the frame runs nonempty bytecode.
    refine ⟨vs1, rfl, fun hsize => .inr (hhash_of_nonempty ?_)⟩
    intro hempty
    rw [hempty] at hsize
    exact hsize rfl
  · have hcode_ne : code ≠ .empty := by
      intro hempty
      rw [hempty, delegatedAddress_empty, ite_self] at hdel
      cases hdel
    -- When the frame follows a delegation indicator, its target has code.
    have hs1_nc : HasNonceOrCode s1 target := .inr (hhash_of_nonempty hcode_ne)
    let s2 := s1.recordAccountRead delegate
    have hs2_sw : SameWrites s2 s1 := SameWrites.recordAccountRead _ _
    have hs2_p : s2.parent = s1.parent := rfl
    have vs2 : RebuildState fork block s2 := vs1.of_sameWrites hs2_sw hs2_p rfl
    have hs2_nc : HasNonceOrCode s2 target :=
      (SameWrites.keepsNonceOrCode hs2_sw hs2_p).2 target hs1_nc
    exact ⟨vs2, rfl, fun _ => hs2_nc⟩

/-- From Spurious Dragon, running a system message keeps the rebuild property. -/
private theorem processMessageCall_systemMessage {fork : Fork} {Meter : Type} [GasMeter Meter]
    -- From Spurious Dragon, a created account starts at nonce 1, so it may hold storage.
    [LawfulGasMeter Meter] (hfork : .spuriousDragon ≤ fork)
    {env : BlockEnvironment fork} {block : BlockState} {target : Address} {data : ByteArray}
    {out : CallOutput}
    (code : ∀ hash code, (TransactionState.ofBlock block).getCode hash = .ok code →
      keccak256 code = hash)
    (delegations : DelegationsHaveNonce fork (.ofBlock block))
    (h : processMessageCall (Meter := Meter) env.chainId.toNat (systemMessage env target data)
      (.ofBlock block) (systemSubstate env target) = .ok out) :
    RebuildState fork block out.state := by
  have v0 := RebuildState.ofBlock code delegations
  rw [processMessageCall_unfold] at h
  rcases hprep : prepareFirstFrame (Meter := Meter) env.chainId.toNat
      (systemMessage env target data) (.ofBlock block) (systemSubstate env target) [] ∅
    with ⟨e, read⟩ | first
  · rw [hprep] at h
    dsimp only at h
    split at h
    · cases h
    · cases h
      exact v0.of_sameWrites (SameWrites.withReadsOf _ _) rfl rfl
  · rw [hprep] at h
    obtain ⟨vfirst, -, hcode⟩ := prepareFirstFrame_systemMessage v0 hprep
    have htarget : (systemMessage env target data).target = some target := rfl
    rw [htarget] at h
    dsimp only at h
    obtain ⟨ended, hended, hpure⟩ := bind_ok_iff.mp h
    cases hpure
    obtain ⟨vended, -⟩ := processMessage_rebuildState hfork vfirst hcode
      (fun _ hv => by rw [txEnv_prepareFirstFrame hprep] at hv; cases hv) hended
    have hframe_state : ∀ {r t}, (CallOutput.ofFrame ended.val r t).state = ended.val.state := by
      intro r t
      unfold CallOutput.ofFrame
      dsimp only
      split <;> rfl
    rw [hframe_state]
    exact vended

/-- From Spurious Dragon, a system call keeps the rebuild property of its block state.

Each code read in the block state must have its hash.

That state must hold no delegation at an account with nonce 0. -/
theorem systemCall_rebuildState {fork : Fork} (hfork : .spuriousDragon ≤ fork)
    {env : BlockEnvironment fork} {block : BlockState}
    {target : Address} {data : ByteArray}
    {out : SystemCallOutput}
    (code : ∀ hash code, (TransactionState.ofBlock block).getCode hash = .ok code →
      keccak256 code = hash)
    (delegations : DelegationsHaveNonce fork (.ofBlock block))
    (h : systemCall env block target data = .ok out) :
    RebuildState fork block out.state := by
  rw [systemCall_unfold] at h
  split at h <;>
  · obtain ⟨call, hcall, hpure⟩ := bind_ok_iff.mp h
    cases hpure
    exact processMessageCall_systemMessage hfork code delegations hcall

/-- From Paris, a system call on the empty block state succeeds, and the builder follows it.

The call goes to the beacon roots address, which holds no code there.

The empty state is ready for the rebuild before and after the call. -/
theorem exists_rebuildReady_systemCall {fork : Fork} (hfork : .paris ≤ fork)
    (env : BlockEnvironment fork) (data : ByteArray) :
    ∃ (block : BlockState) (out : SystemCallOutput),
      RebuildReady fork ⟨∅, ∅, ∅⟩ block ∧
      systemCall env block BEACON_ROOTS_ADDRESS data = .ok out ∧
      out.error = none ∧
      Followable block out.state ∧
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
    rw [BEACON_ROOTS_ADDRESS, EthLib.Base.toNat_toU256_toAddressMasked]
    rfl
  have hcode : codeAt block BEACON_ROOTS_ADDRESS = .ok .empty := by
    unfold codeAt TransactionState.getAccount TransactionState.getAccountOptional
      TransactionState.getCode TransactionState.ofBlock State.getAccountOptional
    dsimp only [block]
    have hnone : (∅ : Std.ExtTreeMap Address (Option Account))[BEACON_ROOTS_ADDRESS]? = none :=
      Std.ExtTreeMap.getElem?_empty
    have hnone' : (∅ : Std.ExtTreeMap Address Account)[BEACON_ROOTS_ADDRESS]? = none :=
      Std.ExtTreeMap.getElem?_empty
    simp only [hnone, hnone', Option.getD_none, EMPTY_ACCOUNT, ↓reduceIte, Except.mapError]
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
  have valid := systemCall_rebuildState hsd hcodes hdeleg hcall
  -- The empty state holds no storage, so every wipe is allowed.
  have hwipes : ∀ address, WipeAllowed ⟨∅, ∅, ∅⟩ address := fun address =>
    .inr fun key => by
      unfold State.getStorage StorageMap.slot
      simp
  exact ⟨block, _, ready, hcall, rfl, valid.followable ready.plain fun address _ => hwipes address,
    valid.rebuildReady ready⟩

end EthLib.Execution.Blocks
