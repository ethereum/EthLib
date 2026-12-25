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
    {tx : TransactionState} (valid : RebuildEnd block tx) (kept : PlainKept pre block)
    (hwipes : ∀ address ∈ tx.storageClears, WipeAllowed pre address) : Followable block tx :=
  -- Unwritten storage words keep their block values, and each read code hashes to its key.
  ⟨valid.blockState,
    fun _ _ hslot => valid.getStorage_of_slot_eq_none (valid.wipes_zero kept hwipes) hslot,
    fun _ _ code _ hread => valid.code _ code hread⟩

/-- Preparing the first frame of a system message keeps the rebuild property and moves no value. -/
private theorem prepareFirstFrame_systemMessage {fork : Fork} {Meter : Type} [GasMeter Meter]
    -- The block environment, the block state, the target, the call data and the first frame.
    {env : BlockEnvironment fork} {block : BlockState} {target : Address} {data : ByteArray}
    {first : FirstFrame fork Meter}
    -- The block state, with no write on top, has the rebuild property.
    (valid : RebuildState block (.ofBlock block))
    -- Preparing the system message to `target`, with no authorization, gives the frame `first`.
    (h : prepareFirstFrame (Meter := Meter) env.chainId.toNat (systemMessage env target data)
      (.ofBlock block) (systemSubstate env target) [] ∅ = .ok first) :
    -- The state of the frame has the rebuild property on the block state.
    RebuildState block first.state ∧
      -- The message of the frame moves no value.
      first.message.shouldTransferValue = false ∧
      -- If the frame runs code, its target has a nonce or code.
      (first.message.code.size ≠ 0 → HasNonceOrCode first.state first.message.currentTarget) := by
  obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps (target := target) rfl h
  -- Name the read of the code of the recipient, as the rest of the proof rewrites it.
  have hcode := run.codeOk
  -- A system call applies no authorization and moves no ether, so it starts from the block.
  have hs0 : run.read = .ofBlock block := by
    have hdone := run.doneOk
    simp only [systemMessage, applyAuthorizations, List.foldlM_nil] at hdone
    rw [run.readOk, ← Except.ok.inj hdone]
    simp [systemMessage]
  rw [hs0] at hcode
  let s1 := (TransactionState.ofBlock block).recordAccountRead target
  have hs1_sw : SameWrites s1 (.ofBlock block) := SameWrites.recordAccountRead _ _
  have hs1_p : s1.blockState = (TransactionState.ofBlock block).blockState := rfl
  have vs1 : RebuildState block s1 := valid.of_sameWrites hs1_sw hs1_p rfl
  have hhash_of_nonempty :
      run.code ≠ .empty → (s1.getAccount target).codeHash ≠ EMPTY_CODE_HASH := by
    intro hne hh
    rw [hh] at hcode
    simp only [TransactionState.getCode, ↓reduceIte, Except.ok.injEq] at hcode
    exact hne hcode.symm
  -- The frame starts from the read of its code: of the recipient, or also of the delegate.
  refine run.result_of (fun _ => ?_) (fun delegate _ hdel => ?_) <;> rw [hs0]
  · -- With no delegation, the target has code whenever the frame runs nonempty bytecode.
    refine ⟨vs1, rfl, fun hsize => .inr (hhash_of_nonempty ?_)⟩
    intro hempty
    rw [hempty] at hsize
    exact hsize rfl
  · -- The code of the recipient names the delegate, so it is not empty.
    have hcode_ne : run.code ≠ .empty := by
      intro hempty
      rw [hempty, delegateOf_eq_none delegatedAddress_empty] at hdel
      cases hdel
    -- When the frame follows a delegation indicator, its target has code.
    have hs1_nc : HasNonceOrCode s1 target := .inr (hhash_of_nonempty hcode_ne)
    let s2 := s1.recordAccountRead delegate
    have hs2_sw : SameWrites s2 s1 := SameWrites.recordAccountRead _ _
    have hs2_p : s2.blockState = s1.blockState := rfl
    have vs2 : RebuildState block s2 := vs1.of_sameWrites hs2_sw hs2_p rfl
    have hs2_nc : HasNonceOrCode s2 target :=
      (SameWrites.keepsNonceOrCode hs2_sw hs2_p).2 target hs1_nc
    exact ⟨vs2, rfl, fun _ => hs2_nc⟩

/-- From Spurious Dragon, running a system message keeps the rebuild property. -/
private theorem processMessageCall_systemMessage {fork : Fork} {Meter : Type} [GasMeter Meter]
    -- The gas meter follows the laws of a meter.
    [LawfulGasMeter Meter]
    -- From Spurious Dragon, a created account starts at nonce 1, so it may hold storage.
    (hfork : .spuriousDragon ≤ fork)
    -- The block environment, the block state, the target, the call data and the output.
    {env : BlockEnvironment fork}
    {block : BlockState} {target : Address} {data : ByteArray} {out : CallOutput}
    -- Each code read in the block state has that hash.
    (code : ∀ hash code, (TransactionState.ofBlock block).getCode hash = .ok code →
      keccak256 code = hash)
    -- No account of the block state with nonce 0 has the code hash of a delegation.
    (delegations : DelegationsHaveNonce (.ofBlock block))
    -- The system message to `target` runs and gives the output `out`.
    (h : processMessageCall (Meter := Meter) env.chainId.toNat (systemMessage env target data)
      (.ofBlock block) (systemSubstate env target) = .ok out) :
    -- The state of the output has the rebuild property on the block state.
    RebuildState block out.state := by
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
    obtain ⟨vfirst, hval, hcode⟩ := prepareFirstFrame_systemMessage v0 hprep
    have htarget : (systemMessage env target data).target = some target := rfl
    rw [htarget] at h
    dsimp only at h
    obtain ⟨ended, hended, hpure⟩ := bind_ok_iff.mp h
    cases hpure
    obtain ⟨vended, -⟩ := processMessage_rebuildState hfork vfirst hcode
      (.inl fun hc => Bool.noConfusion (hval.symm.trans hc.1)) hended
    rw [state_ofFrame]
    exact vended

/-- From Spurious Dragon, a system call keeps the rebuild property of its block state. -/
theorem systemCall_rebuildState {fork : Fork}
    -- The fork is Spurious Dragon or later.
    (hfork : .spuriousDragon ≤ fork)
    -- The block environment, the block state, the target, the call data and the output.
    {env : BlockEnvironment fork} {block : BlockState} {target : Address} {data : ByteArray}
    {out : SystemCallOutput}
    -- Each code read in the block state has that hash.
    (code : ∀ hash code, (TransactionState.ofBlock block).getCode hash = .ok code →
      keccak256 code = hash)
    -- No account of the block state with nonce 0 has the code hash of a delegation.
    (delegations : DelegationsHaveNonce (.ofBlock block))
    -- The system call to `target` succeeds with the output `out`.
    (h : systemCall env block target data = .ok out) :
    -- The state of the output has the rebuild property on the block state.
    RebuildState block out.postState := by
  rw [systemCall_unfold] at h
  split at h <;>
  · obtain ⟨call, hcall, hpure⟩ := bind_ok_iff.mp h
    cases hpure
    exact processMessageCall_systemMessage hfork code delegations hcall

/-- From Paris, a system call on the empty block state succeeds, and the builder follows it. -/
theorem exists_rebuildReady_systemCall {fork : Fork}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The block environment and the call data.
    (env : BlockEnvironment fork) (data : ByteArray) :
    -- Some block state and some output of the call exist.
    ∃ (block : BlockState) (out : SystemCallOutput),
      -- The block state is ready for the rebuild on the empty state.
      RebuildReady ⟨∅, ∅, ∅⟩ block ∧
      -- The system call to the beacon roots address succeeds with the output `out`.
      systemCall env block BEACON_ROOTS_ADDRESS data = .ok out ∧
      -- The call ends with no error.
      out.error = none ∧
      -- The access-list builder follows the call.
      Followable block out.postState ∧
      -- The block state after the call is still ready for the rebuild on the empty state.
      RebuildReady ⟨∅, ∅, ∅⟩ out.block := by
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
  have hdeleg : DelegationsHaveNonce (.ofBlock block) := by
    intro address code _ hhash _
    exfalso
    apply hhash
    unfold TransactionState.getAccount TransactionState.getAccountOptional
      TransactionState.ofBlock State.getAccountOptional
    dsimp only [block]
    have hnone : (∅ : Std.ExtTreeMap Address (Option Account))[address]? = none :=
      Std.ExtTreeMap.getElem?_empty
    have hnone' : (∅ : Std.ExtTreeMap Address Account)[address]? = none :=
      Std.ExtTreeMap.getElem?_empty
    simp only [hnone, hnone', Option.getD_none, EMPTY_ACCOUNT]
  have hcall := SystemContract.systemCall_of_empty (env := env) (block := block)
    (target := BEACON_ROOTS_ADDRESS) (data := data) hfork hcode hpre
  have hsd : .spuriousDragon ≤ fork := Nat.le_trans (by decide) hfork
  have ready : RebuildReady ⟨∅, ∅, ∅⟩ block := RebuildReady.start hcodes hdeleg
  have valid := systemCall_rebuildState hsd hcodes hdeleg hcall
  -- The empty state holds no storage, so every wipe is allowed.
  have hwipes : ∀ address, WipeAllowed ⟨∅, ∅, ∅⟩ address := fun address =>
    .inr fun key => by
      unfold State.getStorage StorageMap.slot
      simp
  exact ⟨block, _, ready, hcall, rfl, valid.followable ready.plain fun address _ => hwipes address,
    valid.rebuildReady ready⟩

end EthLib.Execution.Blocks
