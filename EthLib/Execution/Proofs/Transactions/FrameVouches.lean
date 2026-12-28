-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Execution.Proofs.Evm.Call.VouchTrace
public import EthLib.Execution.Proofs.Transactions.Vouch

/-!
# Vouch writes of an EIP-8141 frame

A successful frame can write through the [sender operation][sender] or through [EVM code][evm].

[sender]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#vouch-operation
[evm]: https://github.com/ethereum/EIPs/blob/70b153fe0fa9a472de8debaaa8e1b0cf83fc1c12/EIPS/eip-8565.md#vouch
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base Evm Evm.GasCosts FrameTransactions State State.TransactionState

variable {fork : Fork} {block : BlockEnvironment fork} {env : FrameTxEnv}
  {price index : Nat} {pc : Address → Option Address} {frame : Frame} {run : FrameRun}
  {out : FrameOutcome} {ws : List VouchWrite}

/-- A frame can reach a native write, enter a message, or do neither. -/
inductive VouchSource (fork : Fork) where
  | other
  | native (write : VouchWrite)
  | call (first : FirstFrame fork FrameGasMeter)

/-- Follow the [frame entry checks][entry] up to the operation that can write a vouch.

[entry]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#behavior -/
def vouchSource (block : BlockEnvironment fork) (env : FrameTxEnv) (price : Nat)
    (pc : Address → Option Address) (index : Nat) (frame : Frame) (run : FrameRun) :
    VouchSource fork :=
  let target := env.tx.resolveTarget frame
  -- Proof frames keep only reads.
  if frame.mode = .proof then .other else
  if frame.limits.execution.toNat <
      accountAccessCost fork (AccessKind.of target (frameWarm fork block run)) then .other else
  let state := run.state.recordAccountRead target
  -- Native verification takes precedence over the call.
  if frame.mode = .verify ∧ frameHasPrecompile fork pc target = false ∧
      !isProtocolVerifier fork target ∧
      ((state.getAccount target).codeHash = EMPTY_CODE_HASH ∨ isKeyedAccount fork state target)
    then .other else
  let origin := frameOrigin env frame
  let state := if frame.value ≠ 0 then state.recordAccountRead origin else state
  if frame.value ≠ 0 ∧ (state.getAccount origin).balance.toNat < frame.value.toNat then .other else
  if runsDefaultOperation fork state env frame target pc VOUCH_SELECTOR then
    if size : frame.data.size = VOUCH_DATA_LENGTH then
      let (key, value) := vouchWords frame.data size
      .native { account := env.tx.sender, key, value }
    else .other
  else if runsKeyedSetDelegate fork state env frame target pc then .other
  else if runsDefaultOperation fork state env frame target pc SET_KEY_SELECTOR then .other
  else
    match framePrepare fork block env price pc index frame run state with
    | .error _ => .other
    | .ok first => .call first

/-- The writes a completed frame contributes, before any batch rollback. -/
def FrameVouches (source : VouchSource fork) (out : FrameOutcome) (ws : List VouchWrite) : Prop :=
  if out.receipt.status = .failure then ws = [] else
  match source with
  | .other => ws = []
  | .native w => ws = [w]
  | .call first =>
    ∃ ended, processMessage fork first.message first.state first.substate first.meter first.held =
        .ok ended ∧
      VouchTrace (.call first.message first.state first.substate first.meter) none ended.val ws

/-- A successful native vouch contributes the sender's write, including a zero that clears it. -/
theorem FrameVouches.native
    -- The sender selects the vouch operation in a frame to itself.
    (selected : runsDefaultOperation fork run.state env frame (env.tx.resolveTarget frame)
      pc VOUCH_SELECTOR = true)
    -- Execution returns an outcome.
    (ran : executeFrame fork block env price pc index frame run = .ok out)
    -- The receipt records success.
    (success : out.receipt.status = .success) :
    -- The two words after the selector give the key and value.
    ∃ size : frame.data.size = VOUCH_DATA_LENGTH,
      let (key, value) := vouchWords frame.data size
      -- This frame writes only that slot.
      FrameVouches (vouchSource block env price pc index frame run) out
        [{ account := env.tx.sender, key, value }] := by
  obtain ⟨paid, balance, -, -, -, -, size, -⟩ := executeFrame_vouch_success selected ran success
  have guards := selected
  simp only [runsDefaultOperation, Bool.and_eq_true, beq_iff_eq, and_assoc] at guards
  have ht : env.tx.resolveTarget frame = env.tx.sender := guards.2.2.1
  have mode : frame.mode = .sender := guards.2.1
  rw [ht] at selected
  have active : runsDefaultOperation fork (run.state.recordAccountRead env.tx.sender)
      env frame env.tx.sender pc VOUCH_SELECTOR = true := selected
  refine ⟨size, ?_⟩
  simp only [FrameVouches, success, vouchSource, mode, ht, reduceCtorEq, ↓reduceIte,
    Nat.not_lt.mpr paid, false_and, frameOrigin, recordAccountRead_recordAccountRead, ite_self,
    getAccount_recordAccountRead, Nat.not_lt.mpr balance, and_false, active, dite_eq_left size]

private theorem keyReads (check : KeyCheck) (s : TransactionState) (a : Address) :
    (check.record s a).vouchStorage = s.vouchStorage := by
  rw [KeyCheck.record_eq]
  generalize check.slots = slots
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih => exact ih _

private theorem pending (s : TransactionState) :
    (s.writePendingCode fork).vouchStorage = s.vouchStorage := by
  refine writePendingCode_induction (P := fun t => t.vouchStorage = s.vouchStorage)
    fork rfl ?_ (fun _ h => h)
  intro t a hash _ h
  rcases adoptCode_cases t a hash with he | ⟨_, -, -, he⟩ <;> rw [he] <;> exact h

-- Relate the selected source to the state the actual operation returned.
private def Effect (s t : TransactionState) : VouchSource fork → Prop
  | .other => t.vouchStorage = s.vouchStorage
  | .native w => t.vouchStorage = (s.setVouchStorage w.account w.key w.value).vouchStorage
  | .call first =>
    first.state.vouchStorage = s.vouchStorage ∧
      ∃ ended, processMessage fork first.message first.state first.substate first.meter first.held =
        .ok ended ∧ t.vouchStorage = ended.val.state.vouchStorage

private theorem approval {s t : TransactionState} {view : FrameView} {pool pool' : Nat}
    {st st' : FrameTxState} {scope : Nat}
    (h : attemptApproval fork s view pool st scope = .approved t pool' st') :
    t.vouchStorage = s.vouchStorage := by
  rcases attemptApproval_approved h with rfl | ⟨_, _, _, nonce, balance, -, -⟩
  · rfl
  · exact (vouchStorage_modifyState balance).trans (vouchStorage_modifyState nonce)

private theorem effect_of_executeFrame
    (ran : executeFrame fork block env price pc index frame run = .ok out)
    (ok : out.receipt.status ≠ .failure) :
    Effect run.state out.run.state (vouchSource block env price pc index frame run) := by
  unfold executeFrame at ran
  unfold vouchSource
  dsimp only at ran ⊢
  generalize env.tx.resolveTarget frame = target at ran ⊢
  generalize frameOrigin env frame = origin at ran ⊢
  generalize hs : (if frame.value ≠ 0 then (run.state.recordAccountRead target).recordAccountRead
    origin else run.state.recordAccountRead target) = state at ran ⊢
  have same : state.vouchStorage = run.state.vouchStorage := by
    subst state
    split <;> rfl
  rcases frameResult_cases ran with ⟨proof, ran⟩ | ⟨plain, ran⟩
  · rw [ite_eq_left proof]
    obtain ⟨⟨_, _⟩, claim, ran⟩ := bind_ok_iff.mp ran
    cases ran
    exact (congrArg TransactionState.vouchStorage (proveClaim_readsMore claim).rest).trans rfl
  rw [ite_eq_right plain]
  rcases frameResult_cases ran with ⟨-, ran⟩ | ⟨paid, ran⟩
  · cases ran
    exact absurd rfl ok
  rw [ite_eq_right paid]
  rcases frameResult_cases ran with ⟨verify, ran⟩ | ⟨other, ran⟩
  · rw [ite_eq_left verify]
    split at ran
    · rename_i approved
      cases ran
      obtain ⟨_, ha⟩ := verifyApproval_approved approved
      simp only [Effect, keyReads, approval ha]
      rfl
    · cases ran; exact absurd rfl ok
    · cases ran; exact absurd rfl ok
    · cases ran
  rw [ite_eq_right other]
  rcases frameResult_cases ran with ⟨-, ran⟩ | ⟨balance, ran⟩
  · cases ran
    exact absurd rfl ok
  rw [ite_eq_right balance]
  rcases frameResult_cases ran with ⟨selected, ran⟩ | ⟨other, ran⟩
  · rw [ite_eq_left selected]
    have sender := (runsDefaultOperation_sender selected).2.1
    unfold executeVouch at ran
    dsimp only at ran
    split at ran
    · rename_i size
      rw [dite_eq_left size]
      split at ran
      · cases ran
        simp only [Effect, setVouchStorage, keyReads, same, sender]
      · cases ran
        exact absurd rfl ok
    · cases ran
      exact absurd rfl ok
  rw [ite_eq_right other]
  rcases frameResult_cases ran with ⟨keyed, ran⟩ | ⟨other, ran⟩
  · rw [ite_eq_left keyed]
    split at ran
    · cases ran; exact absurd rfl ok
    · cases ran; exact absurd rfl ok
    · cases ran
    rename_i written
    cases ran
    obtain ⟨_, -, h⟩ := keyedSetDelegateOperation_eq_written written
    simp only [Effect, keyReads, vouchStorage_setCode h, same]
  rw [ite_eq_right other]
  rcases frameResult_cases ran with ⟨set, ran⟩ | ⟨other, ran⟩
  · rw [ite_eq_left set]
    cases ran
    refine executeSetKey_preserves (P := fun s => s.vouchStorage = run.state.vouchStorage)
      (fun _ h => h) (fun h hw => (vouchStorage_setCode hw).trans h) ?_ same
    intro s t slot value _ _ h hw
    rw [((setStorage_eq_ok_iff _ _ _ _ _).mp hw).2]
    exact h
  rw [ite_eq_right other]
  -- Only the message branch can transfer EVM writes to the frame result.
  split at ran
  · split at ran <;> cases ran
    exact absurd rfl ok
  · rename_i first prep
    have prepared : framePrepare fork block env price pc index frame run state = .ok first := prep
    rw [prepared]
    obtain ⟨⟨evm, used⟩, call, ran⟩ := bind_ok_iff.mp ran
    refine ⟨(framePrepare_rel (R := fun s t => t.vouchStorage = s.vouchStorage)
      (fun _ => rfl) (fun ab bc => bc.trans ab) (fun _ _ => rfl) prepared).trans same,
      _, call, ?_⟩
    split at ran
    · split at ran
      · split at ran
        · cases ran; exact absurd rfl ok
        · cases ran; exact absurd rfl ok
        · cases ran
        rename_i written
        cases ran
        obtain ⟨_, -, -, -, -, -, -, -, h⟩ := setDelegateOperation_eq_written written
        exact (vouchStorage_setCode h).trans (pending _)
      · cases ran
        exact pending _
    · cases ran
      exact absurd rfl ok

/-- Every frame that returns an outcome has a list of surviving writes. -/
theorem exists_frameVouches
    (ran : executeFrame fork block env price pc index frame run = .ok out) :
    ∃ writes, FrameVouches (vouchSource block env price pc index frame run) out writes := by
  unfold FrameVouches
  by_cases failed : out.receipt.status = .failure
  · exact ⟨[], by rw [ite_eq_left failed]⟩
  have effect := effect_of_executeFrame ran failed
  simp only [failed, ↓reduceIte]
  generalize vouchSource block env price pc index frame run = src at effect ⊢
  cases src with
  | other => exact ⟨[], rfl⟩
  | native w => exact ⟨[w], rfl⟩
  | call first =>
    obtain ⟨-, ended, h, -⟩ := effect
    obtain ⟨_, cert⟩ := (processMessage_runBurns _).1 _ _ _ _ _ rfl _ h
    obtain ⟨writes, trace⟩ := cert.vouchTrace
    exact ⟨writes, ended, h, trace⟩

/-- A completed frame leaves the newest write to each slot, or its entry value. -/
theorem FrameVouches.getVouchStorage
    (ran : executeFrame fork block env price pc index frame run = .ok out)
    (writes : FrameVouches (vouchSource block env price pc index frame run) out ws)
    (a : Address) (k : Bytes32) :
    out.run.state.getVouchStorage a k = latestVouch a k (run.state.getVouchStorage a k) ws := by
  unfold FrameVouches at writes
  split at writes
  · rename_i failed
    simp only [writes, latestVouch, TransactionState.getVouchStorage,
      vouchStorage_executeFrame_of_failure ran failed]
  · rename_i ok
    have effect := effect_of_executeFrame ran ok
    generalize vouchSource block env price pc index frame run = src at effect writes
    cases src with
    | other =>
      change ws = [] at writes
      unfold Effect at effect
      simp only [writes, latestVouch, TransactionState.getVouchStorage, effect]
    | native w =>
      change ws = [w] at writes
      have set : out.run.state.getVouchStorage a k =
          (run.state.setVouchStorage w.account w.key w.value).getVouchStorage a k := by
        unfold Effect at effect
        simp only [TransactionState.getVouchStorage, effect]
      rw [set, writes, latestVouch]
      split
      · rename_i hit
        rw [hit.1, hit.2, getVouchStorage_setVouchStorage_self]
      · rename_i miss
        apply getVouchStorage_setVouchStorage_of_ne
        by_cases ha : a = w.account
        · exact .inr fun hk => miss ⟨ha, hk⟩
        · exact .inl ha
    | call first =>
      obtain ⟨entry, ended, call, final⟩ := effect
      obtain ⟨result, ran, trace⟩ := writes
      rw [call] at ran
      cases ran
      simpa only [Option.getD_none, BurnStart.state, TransactionState.getVouchStorage,
        entry, final]
        using trace.getVouchStorage a k

end EthLib.Execution.Transactions
