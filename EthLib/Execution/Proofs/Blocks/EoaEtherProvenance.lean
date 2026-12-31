module

public import EthLib.Execution.Proofs.Blocks.Reaches
public import EthLib.Execution.Proofs.Blocks.Replay
import EthLib.Execution.Proofs.Blocks.StorageInvariant
import EthLib.Execution.Proofs.Evm.Call.AccessesRun
import EthLib.Execution.Proofs.Evm.Call.Escrow
import EthLib.Execution.Proofs.Transactions.Deletion
import EthLib.Execution.Proofs.Transactions.FrameNonceLe

/-!
# Proofs: a codeless account that neither signs, sends nor pays keeps its ether

From Cancun on, take an account with no code and a nonzero nonce.

Exclude the entry point, senders and signers of [EIP-7702 authorizations][auth].

For one block, the [receipts][receipts] identify the payers after [rollback][rollback].

Along a chain, it suffices to exclude targets with [payment permission][approve].

[auth]: https://eips.ethereum.org/EIPS/eip-7702#behavior
[receipts]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#receipt-encoding
[rollback]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#behavior
[approve]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#approve-instruction-0xaa
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base (Address Fork U256 bind_ok_iff foldlM_ok_rel foldlM_ok_invariant_of_visits)
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState EMPTY_CODE_HASH)
open EthLib.Execution.State.TransactionState
open EthLib.Execution.Transactions

/-! ## What stays safe for an account -/

/-- The balance at `A` does not drop, and its nonce and code hash stay the same. -/
private def Safe (A : Address) (s t : TransactionState) : Prop :=
  (s.getAccount A).balance.toNat ≤ (t.getAccount A).balance.toNat ∧
    (t.getAccount A).nonce = (s.getAccount A).nonce ∧
    (t.getAccount A).codeHash = (s.getAccount A).codeHash

private theorem Safe.refl (A : Address) (s : TransactionState) : Safe A s s :=
  ⟨Nat.le_refl _, rfl, rfl⟩

private theorem Safe.trans {A : Address} {s t u : TransactionState}
    (h : Safe A s t) (h' : Safe A t u) :
    Safe A s u :=
  ⟨Nat.le_trans h.1 h'.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

private theorem Safe.of_getAccount_eq {A : Address} {s t : TransactionState}
    (h : t.getAccount A = s.getAccount A) : Safe A s t := by
  unfold Safe; rw [h]; exact ⟨Nat.le_refl _, rfl, rfl⟩

private theorem Safe.of_sameOutside {A : Address} {touched : List Address} {s t : TransactionState}
    (h : SameOutside touched s t) (hA : A ∉ touched) : Safe A s t :=
  Safe.of_getAccount_eq (h.getAccount_eq hA)

private theorem safe_moveEther {fork : Fork} {A sender recipient : Address} {amount : U256}
    {tx tx' : TransactionState} (h : tx.moveEther fork sender recipient amount = .ok tx')
    (hs : sender ≠ A) : Safe A tx tx' := by
  have nc := moveEther_nonce_codeHash h A
  refine ⟨?_, nc.1, nc.2⟩
  by_cases hsr : sender = recipient
  · subst hsr
    obtain ⟨-, hrest⟩ := moveEther_self h
    exact Nat.le_of_eq (by rw [hrest A (Ne.symm hs)])
  · obtain ⟨-, hfit, -, hrec, hrest⟩ := moveEther_eq_ok hsr h
    by_cases hr : A = recipient
    · subst hr
      rw [hrec]
      simp only [BitVec.toNat_add, Nat.mod_eq_of_lt hfit]
      exact Nat.le_add_right _ _
    · exact Nat.le_of_eq (by rw [hrest A (Ne.symm hs) hr])

private theorem safe_createEther {fork : Fork} {A other : Address} {amount : U256}
    {tx tx' : TransactionState} (h : tx.createEther fork other amount = .ok tx') :
    Safe A tx tx' := by
  obtain ⟨account, hf, hself, hrest⟩ := modifyState_eq_ok h
  by_cases hA : A = other
  · subst hA
    unfold EthLib.Execution.State.Account.credit at hf
    split at hf
    · rename_i hfit
      cases hf
      refine ⟨?_, by rw [hself], by rw [hself]⟩
      rw [hself]
      simp only [BitVec.toNat_add, Nat.mod_eq_of_lt hfit]
      exact Nat.le_add_right _ _
    · cases hf
  · exact Safe.of_getAccount_eq (hrest A hA)

private theorem safe_selfdestructTransfer {fork : Fork} {A originator beneficiary : Address}
    {tx tx' : TransactionState} (h : selfdestructTransfer fork tx originator beneficiary = .ok tx')
    (hne : originator ≠ A) : Safe A tx tx' := by
  have hout : A ∉ [originator] := by simpa using Ne.symm hne
  unfold selfdestructTransfer at h
  split at h
  · obtain ⟨mid, h1, h⟩ := bind_ok_iff.mp h
    have moved := safe_moveEther h1 hne
    split at h
    · exact moved.trans (.of_sameOutside (sameOutside_setAccountBalance h) hout)
    · cases h
      exact moved
  · obtain ⟨mid, h1, h⟩ := bind_ok_iff.mp h
    exact (safe_createEther h1).trans (.of_sameOutside (sameOutside_setAccountBalance h) hout)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

private theorem state_of_step_code_empty {evm after : Evm fork Meter}
    (hc : evm.code.size = 0) (h : step fork evm = .ok (.next after)) : after.state = evm.state := by
  unfold EthLib.Execution.Evm.step EthLib.Execution.Evm.stepWith at h
  dsimp (config := { zeta := false }) only [id] at h
  split at h
  · omega
  · simp only [stopStep, Functor.map, Except.map, Except.ok.injEq, StepResult.next.injEq] at h
    subst h
    rfl

private theorem stepRules_safe (A : Address) :
    StepRules fork (fun a b : Evm fork Meter => b.message = a.message ∧
      (a.message.currentTarget ≠ A → Safe A a.state b.state)) where
  trans hab hbc := ⟨hbc.1.trans hab.1, fun hne =>
    (hab.2 hne).trans (hbc.2 (by rw [hab.1]; exact hne))⟩
  static h := ⟨h.message, fun _ => .of_sameOutside h.state List.not_mem_nil⟩
  sstore _ _ _ _ h _ := ⟨rfl, fun hne =>
    .of_sameOutside (sameOutside_setStorage h) (by simpa using Ne.symm hne)⟩
  tstore _ _ _ := ⟨rfl, fun _ => .of_getAccount_eq rfl⟩
  vouch _ _ _ := ⟨rfl, fun _ => .of_getAccount_eq rfl⟩
  log _ hs _ hm _ := ⟨hm, fun _ => by rw [hs]; exact Safe.refl _ _⟩
  selfdestruct _ _ h := ⟨message_finishSelfdestruct h, fun hne => by
    obtain ⟨⟨-, st, hst⟩, rfl⟩ := finishSelfdestruct_steps h
    exact safe_selfdestructTransfer hst hne⟩
  incrementNonce _ _ _ h := ⟨rfl, fun hne =>
    .of_sameOutside (sameOutside_incrementNonce h) (by simpa using Ne.symm hne)⟩
  selfDelegate _ _ _ _ _ _ _ := ⟨rfl, fun _ =>
    .of_getAccount_eq (getAccount_selfDelegateState _ _ _ _)⟩
  incorporate h := ⟨message_incorporateChild _ _, fun hne => by
    rw [state_incorporateChild]
    exact h.2 hne⟩

private theorem stepRules_nopend (A : Address) :
    StepRules fork (fun a b : Evm fork Meter => b.message = a.message ∧
      (a.message.currentTarget ≠ A → A ∉ a.state.pendingCode → A ∉ b.state.pendingCode)) where
  trans hab hbc := ⟨hbc.1.trans hab.1, fun hne hp =>
    hbc.2 (by rw [hab.1]; exact hne) (hab.2 hne hp)⟩
  static h := ⟨h.message, fun _ hp => by
    rw [show _ = _ from (congrArg TransactionState.pendingCode h.tracker.rest).trans rfl]
    exact hp⟩
  sstore _ _ _ _ h _ := ⟨rfl, fun _ hp hm => hp (by
    have e := TransactionState.pendingCode_setStorage h
    simp only [advance] at hm
    rw [e] at hm
    exact hm)⟩
  tstore _ _ _ := ⟨rfl, fun _ hp hm =>
    hp (by simpa [advance, TransactionState.setTransientStorage] using hm)⟩
  vouch _ _ _ := ⟨rfl, fun _ hp hm =>
    hp (by simpa [advance, TransactionState.setVouchStorage] using hm)⟩
  log _ hs _ hm _ := ⟨hm, fun _ hp => by rw [hs]; exact hp⟩
  selfdestruct _ _ h := ⟨message_finishSelfdestruct h, fun _ hp => by
    rw [pendingCode_finishSelfdestruct h]; exact hp⟩
  incrementNonce _ _ _ h := ⟨rfl, fun _ hp => by
    show A ∉ _
    rw [TransactionState.pendingCode_modifyState h]; exact hp⟩
  selfDelegate _ evm _ _ _ _ _ := ⟨rfl, fun hne hp hm => by
    simp only [pendingCode_selfDelegateState] at hm
    rcases Std.ExtTreeMap.mem_insert.mp hm with hx | hx
    · exact hne (Std.LawfulEqCmp.compare_eq_iff_eq.mp hx)
    · exact hp hx⟩
  incorporate h := ⟨message_incorporateChild _ _, fun hne => by
    rw [state_incorporateChild]
    exact h.2 hne⟩

private theorem safe_adoptClear {A address : Address} (t : TransactionState)
    (codeHash : EthLib.Base.Hash32)
    (h : address ≠ A) : Safe A t ((t.adoptCode address codeHash).clearPendingCode address) :=
  Safe.of_getAccount_eq (by
    unfold TransactionState.getAccount
    rw [show ((t.adoptCode address codeHash).clearPendingCode address).getAccountOptional A =
      (t.adoptCode address codeHash).getAccountOptional A from rfl,
      TransactionState.getAccountOptional_adoptCode_of_ne t codeHash (Ne.symm h)])

private theorem nopend_adoptClear {A address : Address} {t : TransactionState}
    {codeHash : EthLib.Base.Hash32} (hp : A ∉ t.pendingCode) :
    A ∉ ((t.adoptCode address codeHash).clearPendingCode address).pendingCode := by
  intro hm
  simp only [TransactionState.clearPendingCode, Std.ExtTreeMap.mem_erase] at hm
  rw [(adoptCode_fields t address codeHash).2.2.2.2.2.2.2.2] at hm
  exact hp hm.2

/-- The frame transaction, if any, does not come from `A`. -/
private def FrameOk (A : Address) (frame : Option FrameView) : Prop :=
  ∀ view, frame = some view → view.env.tx.sender ≠ A

private theorem FrameOk.of_none (A : Address) : FrameOk A none := fun _ h => by cases h

private theorem attemptApproval_payer {state state' : TransactionState} {view : FrameView}
    {pool pool' : Nat} {st st' : FrameTxState} {scope : Nat}
    -- An approval succeeds.
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st') :
    -- Either the state stays the same, or the frame collects the escrow.
    state' = state ∨ ∃ frame mid value, view.frame? = some frame ∧
      frame.flags.approvePayment = true ∧
      -- The resolved target becomes the payer.
      st'.payer = some (view.env.tx.resolveTarget frame) ∧
      -- The sender's nonce rises and the target pays.
      state.incrementNonce fork view.env.tx.sender = .ok mid ∧
      mid.setAccountBalance fork (view.env.tx.resolveTarget frame) value = .ok state' := by
  unfold attemptApproval at h
  simp only [Id.run] at h
  repeat' split at h
  all_goals first
    | (simp only [pure, reduceCtorEq] at h; done)
    | (left; simp only [pure, ApprovalOutcome.approved.injEq] at h; exact h.1.symm)
    | (right; simp only [pure, ApprovalOutcome.approved.injEq] at h
       obtain ⟨rfl, -, rfl⟩ := h
       exact ⟨_, _, _, by assumption, by simp_all, rfl, by assumption, by assumption⟩)

private theorem safe_attemptApproval {A : Address} {state state' : TransactionState}
    {view : FrameView} {pool pool' : Nat} {st st' : FrameTxState} {scope : Nat}
    -- The sender differs from `A`.
    (hsend : view.env.tx.sender ≠ A)
    -- If the frame pays, its target differs from `A`.
    (away : ∀ f, view.frame? = some f → f.flags.approvePayment = true →
      st'.payer = some (view.env.tx.resolveTarget f) → view.env.tx.resolveTarget f ≠ A)
    -- Approval succeeds.
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st') :
    -- The two possible writes leave the account unchanged.
    Safe A state state' := by
  rcases attemptApproval_payer h with hs | ⟨frame, mid, value, hf, flag, payer, hc, hb⟩
  · rw [hs]; exact Safe.refl _ _
  exact (Safe.of_sameOutside (sameOutside_incrementNonce hc)
    (by simpa using Ne.symm hsend)).trans
    (.of_sameOutside (sameOutside_setAccountBalance hb)
      (by simpa using Ne.symm (away frame hf flag payer)))

-- The instruction can collect the escrow only from the account running the code.
private theorem approve_safe {A : Address} {evm : Evm fork Meter}
    (fo : FrameOk A evm.message.txEnv.frame) :
    ∀ after, approveStep evm = .ok after → after.message = evm.message ∧
      (evm.message.currentTarget ≠ A → Safe A evm.state after.state) := by
  intro after h
  refine ⟨(approveStep_eq_ok h).2.1, fun ne => ?_⟩
  obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := bind_ok_iff.mp h
  have c := (((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
    (popWord_sameContext h3)).trans (chargeGasAndMemory_sameContext h4)
  obtain ⟨view, hv, h⟩ := bind_ok_iff.mp h
  obtain ⟨frame, hf, h⟩ := bind_ok_iff.mp h
  have same : Safe A evm.state e4.state := by rw [c.state]; exact Safe.refl _ _
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h; exact same
  · rename_i target
    split at h
    · cases h; exact same
    split at h
    · cases h; exact same
    · cases h
    · cases h
    · rename_i approved
      obtain ⟨_, h5, h⟩ := bind_ok_iff.mp h
      cases h
      dsimp only
      rw [(chargeStateGas_sameContext h5).state]
      refine same.trans (safe_attemptApproval (fo view (c.message ▸ available_eq_ok hv)) ?_
        approved)
      intro f found _ _
      rw [available_eq_ok hf] at found
      cases found
      rw [← not_ne_iff.mp target, c.message]
      exact ne

-- No instruction can replace an existing payer.
private theorem stepRules_payer (A : Address) :
    StepRules fork (fun a b : Evm fork Meter =>
      a.substate.frame.payer = some A → b.substate.frame.payer = some A) where
  trans hab hbc hp := hbc (hab hp)
  static h hp := h.payer.trans hp
  sstore _ _ _ _ _ _ hp := hp
  tstore _ _ _ hp := hp
  vouch _ _ _ hp := hp
  log _ _ hs _ _ hp := by rw [hs]; exact hp
  selfdestruct _ _ h hp := by
    obtain ⟨_, rfl⟩ := finishSelfdestruct_steps h
    exact hp
  incrementNonce _ _ _ _ hp := hp
  selfDelegate _ _ _ _ _ _ _ hp := hp
  incorporate h hp := by
    rw [frame_incorporateChild]
    split
    · exact h hp
    · exact hp

private theorem RunBurns.payer {A : Address} {start : BurnStart fork Meter}
    {ended : Evm fork Meter} {log : BurnLog} (h : RunBurns fork Meter start ended log)
    (hp : start.substate.frame.payer = some A) : ended.substate.frame.payer = some A := by
  have keeps := fun {evm : Evm fork Meter} {result} (stepOk : step fork evm = .ok result) =>
    (stepRules_payer A).step_of_approve (fun _ ha paid =>
      (approveStep_of_payer (by rw [paid]; rfl) ha).2.1.trans paid) stepOk
  induction h with
  | stopped | halt | failedResume | skipPrecompile | verifierSkip | verifierHalt => exact hp
  | precompile _ _ _ hr => exact (staticStep_runPrecompile hr).payer.trans hp
  | next _ hs _ ih => exact ih (keeps hs hp)
  | @child evm caller child after ended message resume middle rest _ hs _ resumed _ ihRun ihTail =>
    apply ihTail
    refine (keeps hs).2 _ _ resumed ?_ hp
    intro hc
    apply ihRun
    unfold BurnStart.child
    split <;> exact hc
  | bodyFrame _ _ _ ih => exact ih hp
  | call entered _ _ ih =>
    have paid := ih (by
      simp only [BurnStart.substate, startFrame, frame_entered entered]
      exact hp)
    unfold rollbackOnError
    split <;> exact paid
  | createRollback _ _ deposit _ _ ih | createKeep _ _ deposit _ ih =>
    rw [(depositCode_cases deposit).1]
    exact ih hp

private theorem approve_nopend {A : Address} {evm : Evm fork Meter} :
    ∀ after, approveStep evm = .ok after → after.message = evm.message ∧
      (evm.message.currentTarget ≠ A → A ∉ evm.state.pendingCode →
        A ∉ after.state.pendingCode) := by
  intro after ha
  refine ⟨(approveStep_eq_ok ha).2.1, fun _ hp => ?_⟩
  have e : after.state.pendingCode = evm.state.pendingCode :=
    rel_approveStep (P := fun a b => b.pendingCode = a.pendingCode) (fun _ => rfl)
      (fun hab hbc => hbc.trans hab)
      (fun h => TransactionState.pendingCode_modifyState h)
      (fun h => TransactionState.pendingCode_modifyState h) ha
  rw [e]; exact hp

/-- A run may start: no value leaves `A`, and any code that runs at `A` is empty. -/
private def StartOk (A : Address) : BurnStart fork Meter → Prop
  | .frame evm | .body evm => evm.message.currentTarget = A → evm.code.size = 0
  | .call message _ _ _ =>
    (message.shouldTransferValue = true → message.value ≠ 0 → message.caller ≠ A) ∧
      (message.currentTarget = A → message.code.size = 0)
  | .create message _ _ _ =>
    (message.shouldTransferValue = true → message.value ≠ 0 → message.caller ≠ A) ∧
      message.currentTarget ≠ A

/-- The child of a call or creation from a frame that does not run at `A` starts as allowed. -/
private theorem startOk_child {A : Address} {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : step fork evm = .ok (.child caller message resume))
    (hne : evm.message.currentTarget ≠ A)
    (codeless : (evm.state.getAccount A).codeHash = EMPTY_CODE_HASH)
    (hnonce : (evm.state.getAccount A).nonce ≠ 0) :
    StartOk A (BurnStart.child caller message) := by
  have hsend : message.shouldTransferValue = true → message.value ≠ 0 → message.caller ≠ A :=
    fun ht _ hc => hne ((step_eq_child_caller hstep ht).symm.trans hc)
  cases htarget : message.target with
  | some target =>
    simp only [BurnStart.child, htarget, StartOk]
    refine ⟨hsend, fun hA => ?_⟩
    have hcalls := step_eq_child_callsCode hstep (by rw [htarget]; exact Option.some_ne_none _)
      (by rw [hA]; exact Ne.symm hne)
    rw [hcalls .empty (by rw [hA, codeless]; exact getCode_empty_hash _)
      (by split <;> simp [delegatedAddress_empty])]
    rfl
  | none =>
    simp only [BurnStart.child, htarget, StartOk]
    refine ⟨hsend, fun hA => hnonce ?_⟩
    have hdep := step_eq_child_deployable hstep htarget
    rw [hA] at hdep
    exact nonce_eq_zero_of_accountDeployable hdep

/-- The entry of a call keeps the account at `A` when no value leaves `A`. -/
private theorem safe_entered {A : Address} {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate}
    (entered : Entered fork message state substate entry entrySubstate)
    (hcaller : message.shouldTransferValue = true → message.value ≠ 0 → message.caller ≠ A) :
    Safe A state entry := by
  have hstart : Safe A state (startState fork message state) := by
    apply Safe.of_getAccount_eq
    unfold startState
    split
    · by_cases ht : A = message.currentTarget
      · rw [ht]; exact getAccount_touchAccount_self state _
      · exact getAccount_touchAccount ht
    · rfl
  rcases entered with ⟨-, rfl, -⟩ | ⟨⟨ht, hv⟩, moved, -⟩
  · exact hstart
  · exact hstart.trans (safe_moveEther moved (hcaller ht hv))

private theorem RunBurns.safe {A : Address} {start : BurnStart fork Meter} {ended : Evm fork Meter}
    {log : BurnLog} (h : RunBurns fork Meter start ended log) (ok : StartOk A start)
    (plain : FrameOk A start.message.txEnv.frame)
    (codeless : (start.state.getAccount A).codeHash = EMPTY_CODE_HASH)
    (hnonce : (start.state.getAccount A).nonce ≠ 0) :
    Safe A start.state ended.state := by
  let T := stepRules_safe (fork := fork) (Meter := Meter) A
  induction h with
  | stopped | skipPrecompile | verifierSkip => exact Safe.refl _ _
  | halt | failedResume | verifierHalt =>
    exact .of_sameOutside (staticStep_exceptionalHalt _ _).state List.not_mem_nil
  | precompile _ _ _ hrun =>
    exact .of_sameOutside (staticStep_runPrecompile hrun).state List.not_mem_nil
  | @next evm after ended rest running hstep _ ih =>
    have km := StepRules.step_keepsMessageCode hstep
    have k := T.step_of_approve (approve_safe plain) hstep
    simp only [BurnStart.state, BurnStart.message, StartOk] at ok plain codeless hnonce ⊢
    by_cases hne : evm.message.currentTarget = A
    · have hst := state_of_step_code_empty (ok hne) hstep
      have := ih (fun ht => by rw [km.2]; exact ok (by rw [← km.1]; exact ht))
        (by simp only [BurnStart.message]; rw [km.1]; exact plain)
        (by simp only [BurnStart.state]; rw [hst]; exact codeless)
        (by simp only [BurnStart.state]; rw [hst]; exact hnonce)
      simp only [BurnStart.state] at this
      rw [← hst]; exact this
    · have hs := k.2 hne
      have := ih (fun ht => absurd (by rw [← km.1]; exact ht) hne)
        (by simp only [BurnStart.message]; rw [km.1]; exact plain)
        (by simp only [BurnStart.state]; rw [hs.2.2]; exact codeless)
        (by simp only [BurnStart.state]; rw [hs.2.1]; exact hnonce)
      exact hs.trans this
  | @child evm caller child after ended message resume middle rest running hstep run resumed _
      ihRun ihTail =>
    simp only [BurnStart.state, BurnStart.message, StartOk] at ok plain codeless hnonce ⊢
    have hne : evm.message.currentTarget ≠ A := fun he =>
      code_size_ne_zero_of_step_child hstep (ok he)
    have kc := (T.step_of_approve (approve_safe plain) hstep).1
    have hs := kc.2 hne
    have henv := (env_of_step_eq_child hstep).2
    have childOk := startOk_child hstep hne codeless hnonce
    have hrun := ihRun childOk (by rw [BurnStart.message_child, henv]; exact plain)
      (by rw [BurnStart.state_child, hs.2.2]; exact codeless)
      (by rw [BurnStart.state_child, hs.2.1]; exact hnonce)
    rw [BurnStart.state_child] at hrun
    have same := sameContext_of_step_eq_child hstep resumed
    have hmsg : after.message = evm.message := by
      rw [same.message, message_incorporateChild, kc.1]
    have hst : after.state = child.state := by rw [same.state, state_incorporateChild]
    have htail := ihTail (fun ht => absurd (by rw [← hmsg]; exact ht) hne)
      (by simp only [BurnStart.message]; rw [hmsg]; exact plain)
      (by simp only [BurnStart.state]; rw [hst, (hs.trans hrun).2.2]; exact codeless)
      (by simp only [BurnStart.state]; rw [hst, (hs.trans hrun).2.1]; exact hnonce)
    simp only [BurnStart.state] at htail
    rw [hst] at htail
    exact hs.trans (hrun.trans htail)
  | bodyFrame selected _ _ ih => exact ih ok plain codeless hnonce
  | @call message state entry substate entrySubstate meter ended log entered _ parent ih =>
    simp only [BurnStart.state, BurnStart.message, StartOk] at ok plain codeless hnonce ⊢
    have hentry := safe_entered entered ok.1
    have hrun := ih (fun ht => ok.2 ht) plain
      (by simp only [BurnStart.state, startFrame]; rw [hentry.2.2]; exact codeless)
      (by simp only [BurnStart.state, startFrame]; rw [hentry.2.1]; exact hnonce)
    simp only [BurnStart.state, startFrame] at hrun
    unfold rollbackOnError
    split
    · exact .of_sameOutside (sameOutside_restoreTxState parent) List.not_mem_nil
    · exact hentry.trans hrun
  | @createRollback message state prepared substate meter evm after log preparation run deposit
      rolled parent ih =>
    simp only [BurnStart.state]
    rw [rolled]
    exact .of_sameOutside (sameOutside_restoreTxState parent) List.not_mem_nil
  | @createKeep message state prepared substate meter evm after log preparation run deposit
      kept ih =>
    simp only [BurnStart.state, BurnStart.message, StartOk] at ok plain codeless hnonce ⊢
    have hprep : Safe A state prepared :=
      .of_sameOutside (sameOutside_prepareCreation preparation) (by simpa using Ne.symm ok.2)
    have hrun := ih ⟨ok.1, fun hA => absurd hA ok.2⟩ plain
      (by simp only [BurnStart.state]; rw [hprep.2.2]; exact codeless)
      (by simp only [BurnStart.state]; rw [hprep.2.1]; exact hnonce)
    simp only [BurnStart.state] at hrun
    have hat : evm.message.currentTarget ≠ A := by
      rw [run.message_eq]
      exact ok.2
    refine hprep.trans (hrun.trans ?_)
    rcases kept with hk | hk | ⟨codeHash, hk⟩
    · rw [hk]; exact Safe.refl _ _
    · exact .of_sameOutside (sameOutside_setCode hk) (by simpa using Ne.symm hat)
    · rw [hk]; exact safe_adoptClear _ _ hat

omit [GasMeter Meter] in
private theorem pending_of_staticStep {a b : Evm fork Meter} (h : StaticStep a b) :
    b.state.pendingCode = a.state.pendingCode :=
  (congrArg TransactionState.pendingCode h.tracker.rest).trans rfl

private theorem RunBurns.nopend {A : Address} {start : BurnStart fork Meter}
    {ended : Evm fork Meter}
    {log : BurnLog} (h : RunBurns fork Meter start ended log) (ok : StartOk A start)
    -- Any frame transaction has another sender.
    (plain : FrameOk A start.message.txEnv.frame)
    -- `A` has empty code.
    (codeless : (start.state.getAccount A).codeHash = EMPTY_CODE_HASH)
    -- `A` has a nonzero nonce.
    (hnonce : (start.state.getAccount A).nonce ≠ 0)
    -- `A` has no pending code.
    (nopend : A ∉ start.state.pendingCode) :
    -- `A` still has no pending code after the run.
    A ∉ ended.state.pendingCode := by
  let T := stepRules_safe (fork := fork) (Meter := Meter) A
  let T2 := stepRules_nopend (fork := fork) (Meter := Meter) A
  induction h with
  | stopped | skipPrecompile | verifierSkip => exact nopend
  | halt | failedResume | verifierHalt =>
    simp only [BurnStart.state] at nopend ⊢
    rw [pending_of_staticStep (staticStep_exceptionalHalt _ _)]; exact nopend
  | precompile _ _ _ hrun =>
    simp only [BurnStart.state] at nopend ⊢
    rw [pending_of_staticStep (staticStep_runPrecompile hrun)]; exact nopend
  | @next evm after ended rest running hstep _ ih =>
    have km := StepRules.step_keepsMessageCode hstep
    have k := T.step_of_approve (approve_safe plain) hstep
    have k2 := T2.step_of_approve approve_nopend hstep
    simp only [BurnStart.state, BurnStart.message, StartOk] at ok plain codeless hnonce nopend ⊢
    by_cases hne : evm.message.currentTarget = A
    · have hst := state_of_step_code_empty (ok hne) hstep
      exact ih (fun ht => by rw [km.2]; exact ok (by rw [← km.1]; exact ht))
        (by simp only [BurnStart.message]; rw [km.1]; exact plain)
        (by simp only [BurnStart.state]; rw [hst]; exact codeless)
        (by simp only [BurnStart.state]; rw [hst]; exact hnonce)
        (by simp only [BurnStart.state]; rw [hst]; exact nopend)
    · have hs := k.2 hne
      exact ih (fun ht => absurd (by rw [← km.1]; exact ht) hne)
        (by simp only [BurnStart.message]; rw [km.1]; exact plain)
        (by simp only [BurnStart.state]; rw [hs.2.2]; exact codeless)
        (by simp only [BurnStart.state]; rw [hs.2.1]; exact hnonce)
        (k2.2 hne nopend)
  | @child evm caller child after ended message resume middle rest running hstep run resumed _
      ihRun ihTail =>
    simp only [BurnStart.state, BurnStart.message, StartOk] at ok plain codeless hnonce nopend ⊢
    have hne : evm.message.currentTarget ≠ A := fun he =>
      code_size_ne_zero_of_step_child hstep (ok he)
    have kc := (T.step_of_approve (approve_safe plain) hstep).1
    have kc2 :=
      (T2.step_of_approve approve_nopend hstep).1
    have hs := kc.2 hne
    have henv := (env_of_step_eq_child hstep).2
    have childOk := startOk_child hstep hne codeless hnonce
    have hplain : FrameOk A (BurnStart.child caller message).message.txEnv.frame := by
      rw [BurnStart.message_child, henv]; exact plain
    have hcl :
        ((BurnStart.child caller message).state.getAccount A).codeHash = EMPTY_CODE_HASH := by
      rw [BurnStart.state_child, hs.2.2]; exact codeless
    have hnn : ((BurnStart.child caller message).state.getAccount A).nonce ≠ 0 := by
      rw [BurnStart.state_child, hs.2.1]; exact hnonce
    have hrun := RunBurns.safe run childOk hplain hcl hnn
    have hrunp := ihRun childOk hplain hcl hnn
      (by rw [BurnStart.state_child]; exact kc2.2 hne nopend)
    rw [BurnStart.state_child] at hrun
    have same := sameContext_of_step_eq_child hstep resumed
    have hmsg : after.message = evm.message := by
      rw [same.message, message_incorporateChild, kc.1]
    have hst : after.state = child.state := by rw [same.state, state_incorporateChild]
    exact ihTail (fun ht => absurd (by rw [← hmsg]; exact ht) hne)
      (by simp only [BurnStart.message]; rw [hmsg]; exact plain)
      (by simp only [BurnStart.state]; rw [hst, (hs.trans hrun).2.2]; exact codeless)
      (by simp only [BurnStart.state]; rw [hst, (hs.trans hrun).2.1]; exact hnonce)
      (by simp only [BurnStart.state]; rw [hst]; exact hrunp)
  | bodyFrame selected _ _ ih => exact ih ok plain codeless hnonce nopend
  | @call message state entry substate entrySubstate meter ended log entered _ parent ih =>
    simp only [BurnStart.state, BurnStart.message, StartOk] at ok plain codeless hnonce nopend ⊢
    have hentry := safe_entered entered ok.1
    have hrun := ih (fun ht => ok.2 ht) plain
      (by simp only [BurnStart.state, startFrame]; rw [hentry.2.2]; exact codeless)
      (by simp only [BurnStart.state, startFrame]; rw [hentry.2.1]; exact hnonce)
      (by simp only [BurnStart.state, startFrame]; rw [pendingCode_entered entered]; exact nopend)
    unfold rollbackOnError
    split
    · simpa [TransactionState.restoreTxState] using nopend
    · exact hrun
  | @createRollback message state prepared substate meter evm after log preparation run deposit
      rolled parent ih =>
    simp only [BurnStart.state] at nopend ⊢
    rw [rolled]
    simpa [TransactionState.restoreTxState] using nopend
  | @createKeep message state prepared substate meter evm after log preparation run deposit
      kept ih =>
    simp only [BurnStart.state, BurnStart.message, StartOk] at ok plain codeless hnonce nopend ⊢
    have hprep : Safe A state prepared :=
      .of_sameOutside (sameOutside_prepareCreation preparation) (by simpa using Ne.symm ok.2)
    have hrun := ih ⟨ok.1, fun hA => absurd hA ok.2⟩ plain
      (by simp only [BurnStart.state]; rw [hprep.2.2]; exact codeless)
      (by simp only [BurnStart.state]; rw [hprep.2.1]; exact hnonce)
      (by simp only [BurnStart.state]; rw [pendingCode_prepareCreation preparation]; exact nopend)
    rcases kept with hk | hk | ⟨codeHash, hk⟩
    · rw [hk]; exact hrun
    · rw [TransactionState.pendingCode_setCode hk]; exact hrun
    · rw [hk]; exact nopend_adoptClear hrun

/-! ## Messages -/

variable [LawfulGasMeter Meter]

private theorem safe_processMessage {A : Address} {message : Message fork}
    {state : TransactionState}
    {substate : Substate} {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (ok : StartOk A (.call message state substate meter)) (plain : FrameOk A message.txEnv.frame)
    (codeless : (state.getAccount A).codeHash = EMPTY_CODE_HASH)
    (hnonce : (state.getAccount A).nonce ≠ 0) : Safe A state ended.val.state := by
  obtain ⟨log, run⟩ := (processMessage_runBurns message.gas).1 message state substate meter held
    rfl ended h
  exact RunBurns.safe run ok plain codeless hnonce

private theorem safe_processCreateMessage {A : Address} {message : Message fork}
    {state : TransactionState}
    {substate : Substate} {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (ok : StartOk A (.create message state substate meter)) (plain : FrameOk A message.txEnv.frame)
    (codeless : (state.getAccount A).codeHash = EMPTY_CODE_HASH)
    (hnonce : (state.getAccount A).nonce ≠ 0) : Safe A state ended.val.state := by
  obtain ⟨log, run⟩ := (processMessage_runBurns message.gas).2 message state substate meter held
    rfl ended h
  exact RunBurns.safe run ok plain codeless hnonce

private theorem nopend_processMessage {A : Address} {message : Message fork}
    {state : TransactionState}
    -- The gas held fits the gas of the message.
    {substate : Substate} {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- The message succeeds.
    (h : processMessage fork message state substate meter held = .ok ended)
    -- The message may start, and any frame transaction has another sender.
    (ok : StartOk A (.call message state substate meter)) (plain : FrameOk A message.txEnv.frame)
    -- `A` has empty code.
    (codeless : (state.getAccount A).codeHash = EMPTY_CODE_HASH)
    -- `A` has a nonzero nonce.
    (hnonce : (state.getAccount A).nonce ≠ 0) (nopend : A ∉ state.pendingCode) :
    -- `A` still has no pending code after the run.
    A ∉ ended.val.state.pendingCode := by
  obtain ⟨log, run⟩ := (processMessage_runBurns message.gas).1 message state substate meter held
    rfl ended h
  exact RunBurns.nopend run ok plain codeless hnonce nopend

private theorem nopend_processCreateMessage {A : Address} {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The gas held fits the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- Creating a contract succeeds.
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    -- The message may start, and any frame transaction has another sender.
    (ok : StartOk A (.create message state substate meter))
    (plain : FrameOk A message.txEnv.frame)
    -- `A` has empty code.
    (codeless : (state.getAccount A).codeHash = EMPTY_CODE_HASH)
    -- `A` has a nonzero nonce.
    (hnonce : (state.getAccount A).nonce ≠ 0)
    -- `A` has no pending code.
    (nopend : A ∉ state.pendingCode) :
    -- `A` still has no pending code after creation.
    A ∉ ended.val.state.pendingCode := by
  obtain ⟨log, run⟩ := (processMessage_runBurns message.gas).2 message state substate meter held
    rfl ended h
  exact RunBurns.nopend run ok plain codeless hnonce nopend

private theorem safe_writePendingCode {A : Address} {s : TransactionState}
    (hp : A ∉ s.pendingCode) :
    Safe A s (s.writePendingCode fork) := by
  refine TransactionState.writePendingCode_induction (P := fun t => Safe A s t) fork
    (Safe.refl A s) (fun t address codeHash hget ht => ?_) (fun t ht => ?_)
  · have hne : address ≠ A := fun he => hp (by
      rw [← he]; exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [hget]; rfl))
    exact ht.trans (.of_sameOutside (sameOutside_adoptCode t address codeHash)
      (by simpa using Ne.symm hne))
  · exact ht.trans (.of_getAccount_eq rfl)


private theorem safe_creditEther {A address : Address} {amount : Nat} {s t : TransactionState}
    (h : creditEther fork s address amount = .ok t) : Safe A s t := by
  unfold creditEther at h
  split at h
  · exact safe_createEther h
  · cases h

private theorem safe_settleGas {A sender : Address}
    {env : EthLib.Execution.Evm.BlockEnvironment fork}
    {tx : Transaction} {gasLeft refund used : Nat} {state state' : TransactionState}
    (hfork : .paris ≤ fork)
    (h : settleGas env state sender tx gasLeft refund = .ok (state', used)) :
    Safe A state state' := by
  unfold settleGas at h
  obtain ⟨refunded, hrefund, h⟩ := bind_ok_iff.mp h
  obtain ⟨paid, hpay, h⟩ := bind_ok_iff.mp h
  cases h
  refine (safe_creditEther hrefund).trans ?_
  unfold payBeneficiary at hpay
  split at hpay
  · rename_i hc
    exact absurd hfork (Nat.not_le_of_lt hc.2.1)
  · exact safe_creditEther hpay

private theorem safe_processMessageCall {A : Address}
    {chainId : Nat} {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    -- Any frame transaction has another sender.
    (plain : FrameOk A message.txEnv.frame)
    -- Any message target matches the current target.
    (recipient : ∀ target, message.target = some target → target = message.currentTarget)
    -- A value-transferring caller is not `A`.
    (hcaller : message.shouldTransferValue = true → message.value ≠ 0 → message.caller ≠ A)
    -- No EIP-7702 authorization recovers to `A`.
    (hauth : A ∉ auths.filterMap recoverAuthority)
    -- The message call succeeds.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- `A` has empty code.
    (codeless : (state.getAccount A).codeHash = EMPTY_CODE_HASH)
    -- `A` has a nonzero nonce.
    (hnonce : (state.getAccount A).nonce ≠ 0)
    -- `A` is not among the accounts created so far.
    (fresh : A ∉ state.createdAccounts)
    -- `A` has no pending code.
    (nopend : A ∉ state.pendingCode) :
    -- The balance at `A` does not drop, its nonce and code hash stay, and `A` is not created.
    Safe A state output.state ∧ A ∉ output.state.createdAccounts := by
  rw [processMessageCall_unfold] at h
  cases hfirst : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid with
  | error er =>
    obtain ⟨e, read⟩ := er
    rw [hfirst] at h
    dsimp only at h
    split at h
    · cases h
    · cases h
      exact ⟨.of_sameOutside (sameOutside_withReadsOf _ _) List.not_mem_nil, fresh⟩
  | ok first =>
    rw [hfirst] at h
    dsimp only at h
    have hs1 : Safe A state first.state :=
      .of_sameOutside (prepareFirstFrame_sameOutside hfirst) hauth
    have codeless1 : (first.state.getAccount A).codeHash = EMPTY_CODE_HASH := by
      rw [hs1.2.2]; exact codeless
    have hnonce1 : (first.state.getAccount A).nonce ≠ 0 := by rw [hs1.2.1]; exact hnonce
    have fresh1 : A ∉ first.state.createdAccounts := by
      rw [createdAccounts_prepareFirstFrame hfirst]; exact fresh
    obtain ⟨hcl, hval, hst, -⟩ := transfer_prepareFirstFrame hfirst
    have hsend : first.message.shouldTransferValue = true → first.message.value ≠ 0 →
        first.message.caller ≠ A := by
      rw [hcl, hval, hst]; exact hcaller
    have nopend1 : A ∉ first.state.pendingCode := by
      rw [pendingCode_prepareFirstFrame hfirst]; exact nopend
    have plain1 : FrameOk A first.message.txEnv.frame := by
      rw [txEnv_prepareFirstFrame hfirst]; exact plain
    cases hnone : message.target with
    | none =>
      rw [hnone] at h
      dsimp only at h
      obtain ⟨⟨evm, _⟩, hrun, h⟩ := bind_ok_iff.mp h
      cases h
      have hne : first.message.currentTarget ≠ A := by
        intro hA
        obtain ⟨⟨-, hdep, -, -⟩, -⟩ := prepareFirstFrame_create_steps hnone hfirst
        rw [← currentTarget_prepareFirstFrame hfirst, hA] at hdep
        apply hnonce
        have := nonce_eq_zero_of_accountDeployable hdep
        simpa using this
      have hsafe := safe_processCreateMessage hrun ⟨hsend, hne⟩ plain1 codeless1 hnonce1
      have hpend := nopend_processCreateMessage hrun ⟨hsend, hne⟩ plain1 codeless1 hnonce1 nopend1
      have fr := createsFresh_processCreateMessage
        (by rw [prepareFirstFrame_create_nonce hnone hfirst]; decide) hrun
      refine ⟨?_, ?_⟩
      · show Safe A state (CallOutput.ofFrame evm 0 evm.substate.touchedAccounts).state
        rw [state_ofFrame]
        split
        · exact hs1.trans hsafe
        · exact hs1.trans (hsafe.trans (safe_writePendingCode hpend))
      · show A ∉ (CallOutput.ofFrame evm 0 evm.substate.touchedAccounts).state.createdAccounts
        rw [state_ofFrame]
        intro mem
        have mem' : A ∈ evm.state.createdAccounts := by
          split at mem
          · exact mem
          · rwa [(TransactionState.writePendingCode_fields fork evm.state).2.2.2.1] at mem
        clear mem
        have mem := mem'
        rcases fr.fresh A mem fresh1 with h0 | h0
        · exact hnonce1 h0.1
        · exact hne h0.symm
    | some t =>
      have hsome := hnone
      rw [hnone] at h
      dsimp only at h
      obtain ⟨⟨evm, _⟩, hrun, h⟩ := bind_ok_iff.mp h
      cases h
      have htgt : message.target = some message.currentTarget := by
        rw [hsome, ← recipient t hsome]
      have hcode : first.message.currentTarget = A → first.message.code.size = 0 := by
        intro hA
        rcases Nat.eq_zero_or_pos first.message.code.size with h0 | hpos
        · exact h0
        · exact absurd (by rw [hA]; exact codeless1)
            (codeHash_prepareFirstFrame htgt hfirst (Nat.pos_iff_ne_zero.mp hpos))
      have hsafe := safe_processMessage hrun ⟨hsend, hcode⟩ plain1 codeless1 hnonce1
      have hpend := nopend_processMessage hrun ⟨hsend, hcode⟩ plain1 codeless1 hnonce1 nopend1
      have fr := createsFresh_processMessage hrun fun hs =>
        .inl (codeHash_prepareFirstFrame htgt hfirst hs)
      refine ⟨?_, ?_⟩
      · show Safe A state (CallOutput.ofFrame evm first.refund _).state
        rw [state_ofFrame]
        split
        · exact hs1.trans hsafe
        · exact hs1.trans (hsafe.trans (safe_writePendingCode hpend))
      · show A ∉ (CallOutput.ofFrame evm first.refund _).state.createdAccounts
        rw [state_ofFrame]
        intro mem
        have mem' : A ∈ evm.state.createdAccounts := by
          split at mem
          · exact mem
          · rwa [(TransactionState.writePendingCode_fields fork evm.state).2.2.2.1] at mem
        clear mem
        have mem := mem'
        rcases fr.fresh A mem fresh1 with h0 | h0
        · exact hnonce1 h0.1
        · exact h0.elim

private theorem safe_runTransaction {A : Address}
    -- The fork is at least Cancun.
    (hfork : .dencun ≤ fork)
    {env : BlockEnvironment fork} {block : EthLib.Execution.State.BlockState}
    {included : Included} {tx : Transaction} {out : TransactionOutput}
    -- Running the transaction succeeds.
    (h : runTransaction Meter env block included tx = .ok out)
    -- `A` does not send the transaction.
    (hsender : included.sender ≠ A)
    -- No EIP-7702 authorization recovers to `A`.
    (hauth : A ∉ tx.authorizations.filterMap recoverAuthority)
    -- `A` has empty code.
    (codeless : ((TransactionState.ofBlock block).getAccount A).codeHash = EMPTY_CODE_HASH)
    -- `A` has a nonzero nonce.
    (hnonce : ((TransactionState.ofBlock block).getAccount A).nonce ≠ 0) :
    -- The balance at `A` does not drop, and its nonce and code hash stay the same.
    Safe A (TransactionState.ofBlock block) out.state := by
  obtain ⟨target, bought, message, output, settled, htarget, hbought, hmessage, houtput, hsettle,
    hdelete, same⟩ := runTransaction_deletes_created hfork h
  have hb : Safe A (TransactionState.ofBlock block) bought :=
    .of_sameOutside (sameOutside_buyGas hbought) (by simpa using Ne.symm hsender)
  have fresh : A ∉ bought.createdAccounts := by
    obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp hbought
    rw [createdAccounts_modifyState h2, createdAccounts_modifyState h1]
    simp [TransactionState.ofBlock]
  have recipient : ∀ dst, ({ message with
      reservoir := (allocateGas fork tx included.intrinsicGas).reservoir } : Message fork).target =
        some dst → dst = ({ message with
          reservoir := (allocateGas fork tx included.intrinsicGas).reservoir } :
            Message fork).currentTarget := by
    intro dst hto
    obtain ⟨hmt, hmc⟩ := target_transactionMessage hmessage
    dsimp only at hto ⊢
    rw [hmc]
    rw [hmt] at hto
    unfold messageTarget at htarget
    rw [hto] at htarget
    exact Except.ok.inj htarget
  have hcaller := caller_transactionMessage hmessage
  have nopend : A ∉ bought.pendingCode := by
    obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp hbought
    rw [TransactionState.pendingCode_modifyState h2, TransactionState.pendingCode_modifyState h1]
    simp [TransactionState.ofBlock]
  obtain ⟨hcall, hcreated⟩ := safe_processMessageCall
    (by show FrameOk A message.txEnv.frame; rw [txEnv_transactionMessage hmessage]
        exact FrameOk.of_none A)
    recipient (fun _ _ hc => hsender (by rw [← hcaller]; exact hc)) hauth houtput
    (by rw [hb.2.2]; exact codeless) (by rw [hb.2.1]; exact hnonce) fresh nopend
  have hset := safe_settleGas (A := A) (Nat.le_trans (by decide) hfork) hsettle
  have hout : A ∉ settled.createdAccounts.toList := by
    rw [Std.ExtTreeSet.mem_toList, createdAccounts_settleGas hsettle]
    exact hcreated
  exact hb.trans (hcall.trans (hset.trans (.of_sameOutside same hout)))

private theorem safe_processTransaction {A : Address}
    -- The fork is at least Cancun.
    (hfork : .dencun ≤ fork)
    {env : BlockEnvironment fork} {block : EthLib.Execution.State.BlockState}
    {included : Included} {tx : Transaction} {out : TransactionOutput}
    -- Processing the transaction succeeds.
    (h : processTransaction env block included tx = .ok out)
    -- `A` does not send the transaction.
    (hsender : included.sender ≠ A)
    -- No EIP-7702 authorization recovers to `A`.
    (hauth : A ∉ tx.authorizations.filterMap recoverAuthority)
    -- `A` has empty code.
    (codeless : ((TransactionState.ofBlock block).getAccount A).codeHash = EMPTY_CODE_HASH)
    -- `A` has a nonzero nonce.
    (hnonce : ((TransactionState.ofBlock block).getAccount A).nonce ≠ 0) :
    -- The balance at `A` does not drop, and its nonce and code hash stay the same.
    Safe A (TransactionState.ofBlock block) out.state := by
  by_cases hglam : .glamsterdam ≤ fork
  · rw [processTransaction_of_glamsterdam hglam] at h
    exact safe_runTransaction hfork h hsender hauth codeless hnonce
  · rw [processTransaction_of_lt_glamsterdam (Nat.lt_of_not_le hglam)] at h
    exact safe_runTransaction hfork h hsender hauth codeless hnonce

/-! ## Frame transactions -/

private theorem nopend_writePendingCode {A : Address} {s : TransactionState}
    (hp : A ∉ s.pendingCode) :
    A ∉ (s.writePendingCode fork).pendingCode :=
  TransactionState.writePendingCode_induction (P := fun t => A ∉ t.pendingCode) fork hp
    (fun t address codeHash _ ht => by
      rw [(adoptCode_fields t address codeHash).2.2.2.2.2.2.2.2]; exact ht)
    (fun t _ => by simp)

/-- The account at `A` is kept, has no pending code, and the block state is unchanged. -/
private def FrameGood (A : Address) (s0 s : TransactionState) : Prop :=
  Safe A s0 s ∧ A ∉ s.pendingCode ∧ s.blockState = s0.blockState

open EthLib.Execution.FrameTransactions (Frame FrameTransaction)

-- If `A` is the payer, require the chain theorem's exclusion of all payment targets at `A`.
--
-- A receipt naming another account satisfies this implication for any flags.
private def PayerOk (A : Address) (tx : FrameTransaction) (payer : Option Address) : Prop :=
  payer = some A → ∀ f ∈ tx.frames, f.flags.approvePayment = true → tx.resolveTarget f ≠ A

private theorem FrameGood.restore {A : Address} {s0 state point : TransactionState}
    (good : FrameGood A s0 point) (parent : state.blockState = s0.blockState) :
    FrameGood A s0 (state.restoreTxState point) :=
  ⟨good.1.trans (.of_sameOutside (sameOutside_restoreTxState (parent.trans good.2.2.symm))
    List.not_mem_nil), good.2.1, parent⟩

private theorem FrameGood.code {A sender : Address} {s0 state state' : TransactionState}
    {code : ByteArray} (good : FrameGood A s0 state) (hsend : sender ≠ A)
    (h : state.setCode fork sender code = .ok state') : FrameGood A s0 state' :=
  ⟨good.1.trans (.of_sameOutside (sameOutside_setCode h) (by simpa using Ne.symm hsend)),
    by rw [TransactionState.pendingCode_setCode h]; exact good.2.1,
    (blockState_setCode h).trans good.2.2⟩

private theorem FrameGood.approve {A : Address} {s0 state state' : TransactionState}
    {view : FrameView} {pool pool' scope : Nat} {st st' : FrameTxState}
    -- The sender is another account.
    (hsend : view.env.tx.sender ≠ A)
    -- An approval succeeds.
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st')
    -- The account is safe if the previous payer meets the exclusion.
    (good : PayerOk A view.env.tx st.payer → FrameGood A s0 state)
    -- The payer after approval meets the exclusion.
    (ok : PayerOk A view.env.tx st'.payer) :
    -- The account is safe after approval.
    FrameGood A s0 state' := by
  have before := good fun paid => ok (by
    rcases attemptApproval_pool h with ⟨-, -, same⟩ | ⟨_, _, _, -, -, -, -, none, -⟩
    · exact same.trans paid
    · rw [none] at paid; cases paid)
  have safe := safe_attemptApproval hsend (fun f found flag payer eq =>
    ok (by rw [payer, eq]) f (List.mem_of_getElem? found) flag eq) h
  rcases attemptApproval_approved h with same | ⟨_, _, _, hc, hb, -⟩
  · rw [same]; exact before
  refine ⟨before.1.trans safe, ?_, ?_⟩
  · rw [TransactionState.pendingCode_modifyState hb, TransactionState.pendingCode_modifyState hc]
    exact before.2.1
  · rw [blockState_setAccountBalance hb, blockState_incrementNonce hc]
    exact before.2.2

section Frames

variable {A : Address} {s0 : TransactionState}
  {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
  {precompiles : Address → Option Address}
  (codeless0 : (s0.getAccount A).codeHash = EMPTY_CODE_HASH)
  (nonce0 : (s0.getAccount A).nonce ≠ 0)
  (hsend : env.tx.sender ≠ A) (hentry : ENTRY_POINT ≠ A)

include codeless0 nonce0 hsend hentry

private theorem good_call {index : Nat} {frame : Frame} {run : FrameRun}
    {state : TransactionState} {first : FirstFrame fork FrameGasMeter} {ended}
    -- The account is safe before the call.
    (hP : FrameGood A s0 state)
    -- Preparation gives the first frame.
    (h1 : framePrepare fork blockEnv env gasPrice precompiles index frame run state = .ok first)
    -- The call returns a frame.
    (hrun : processMessage fork first.message first.state first.substate first.meter first.held =
      .ok ended) :
    -- The account is safe and has no pending code.
    FrameGood A s0 ended.val.state := by
  have hs1 : Safe A state first.state :=
    .of_sameOutside (prepareFirstFrame_sameOutside h1) (by simp)
  have hpar1 : first.state.blockState = state.blockState :=
    framePrepare_rel (R := fun a b => b.blockState = a.blockState) (fun _ => rfl)
      (fun hab hbc => hbc.trans hab) (fun _ _ => rfl) h1
  have codeless1 : (first.state.getAccount A).codeHash = EMPTY_CODE_HASH := by
    rw [hs1.2.2, hP.1.2.2]; exact codeless0
  have nonce1 : (first.state.getAccount A).nonce ≠ 0 := by
    rw [hs1.2.1, hP.1.2.1]; exact nonce0
  have pend1 : A ∉ first.state.pendingCode := by
    rw [pendingCode_prepareFirstFrame h1]; exact hP.2.1
  obtain ⟨hcl, hval, hst, -⟩ := transfer_prepareFirstFrame h1
  have hsendOk : first.message.shouldTransferValue = true → first.message.value ≠ 0 →
      first.message.caller ≠ A := by
    intro _ _
    rw [hcl]
    show frameOrigin env frame ≠ A
    unfold frameOrigin
    split
    · exact hsend
    · exact hentry
  have htgt : (frameCall fork blockEnv env gasPrice precompiles index frame run).1.target =
      some (frameCall fork blockEnv env gasPrice precompiles index frame run).1.currentTarget :=
    rfl
  have hcode : first.message.currentTarget = A → first.message.code.size = 0 := by
    intro hA
    rcases Nat.eq_zero_or_pos first.message.code.size with h0 | hpos
    · exact h0
    · exact absurd (by rw [hA]; exact codeless1)
        (codeHash_prepareFirstFrame htgt h1 (Nat.pos_iff_ne_zero.mp hpos))
  have hfo : FrameOk A first.message.txEnv.frame := by
    rw [txEnv_prepareFirstFrame h1]
    intro view hv
    simp only [frameCall, Option.some.injEq] at hv
    subst hv
    exact hsend
  have hsafe := safe_processMessage hrun ⟨hsendOk, hcode⟩ hfo codeless1 nonce1
  have hpend := nopend_processMessage hrun ⟨hsendOk, hcode⟩ hfo codeless1 nonce1 pend1
  exact ⟨hP.1.trans (hs1.trans hsafe), hpend,
    (blockState_processMessage hrun).trans (hpar1.trans hP.2.2)⟩

private theorem good_executeFrame {index : Nat} {frame : Frame} {run : FrameRun}
    {outcome : FrameOutcome}
    -- The frame returns an outcome, including a possible revert.
    (h : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome)
    -- The account is safe if the payer at entry meets the exclusion.
    (good : PayerOk A env.tx run.st.payer → FrameGood A s0 run.state)
    -- The payer after the frame meets the exclusion.
    (ok : PayerOk A env.tx outcome.run.st.payer) :
    -- The account is safe in the state that survives the frame.
    FrameGood A s0 outcome.run.state := by
  unfold executeFrame at h
  dsimp only at h
  generalize env.tx.resolveTarget frame = target at h
  generalize frameOrigin env frame = origin at h
  generalize hs2 : (if frame.value ≠ 0 then (run.state.recordAccountRead target).recordAccountRead
    origin else run.state.recordAccountRead target) = s2 at h
  have g2 : PayerOk A env.tx run.st.payer → FrameGood A s0 s2 := by
    subst hs2
    split <;> exact good
  by_cases proof : frame.mode = .proof
  · rw [ite_eq_left proof] at h
    obtain ⟨⟨holds, state⟩, hc, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨hw, hp, -⟩ := proveClaim_sameWrites hc
    have before := good ok
    refine ⟨before.1.trans (Safe.of_getAccount_eq (hw.getAccount hp A)), ?_,
      hp.trans before.2.2⟩
    dsimp only
    rw [proveClaim_pendingCode hc]
    exact before.2.1
  rw [ite_eq_right proof] at h
  by_cases short : frame.limits.execution.toNat <
      accountAccessCost fork (AccessKind.of target (frameWarm fork blockEnv run))
  · rw [ite_eq_left short] at h
    cases h
    exact good ok
  rw [ite_eq_right short] at h
  -- Native VERIFY can collect the escrow even at an account with empty code.
  rcases frameResult_cases h with ⟨-, h⟩ | ⟨-, h⟩
  · split at h
    · rename_i hd
      cases h
      obtain ⟨scope, ha⟩ := verifyApproval_approved hd
      have approved := FrameGood.approve (A := A) (s0 := s0) (h := ha) hsend good ok
      exact approved
    · cases h; exact good ok
    · cases h; exact good ok
    · cases h
  split at h
  · cases h; exact g2 ok
  split at h
  · unfold executeVouch at h
    dsimp only at h
    repeat' split at h
    all_goals cases h; exact g2 ok
  split at h
  · split at h
    · cases h; exact g2 ok
    · cases h; exact g2 ok
    · cases h
    · rename_i hw
      cases h
      obtain ⟨_, -, hset⟩ := keyedSetDelegateOperation_eq_written hw
      have kept := (g2 ok).code hsend hset
      exact kept
  split at h
  · cases h
    rw [executeSetKey_payer] at ok
    refine executeSetKey_preserves (P := FrameGood A s0) (fun _ g => g)
      (fun g => g.code hsend) ?_ (g2 ok)
    intro s t slot value _ _ g hset
    exact ⟨g.1.trans (.of_sameOutside (sameOutside_setStorage hset)
      (by simpa using Ne.symm hsend)), by rw [pendingCode_setStorage hset]; exact g.2.1,
      (blockState_setStorage hset).trans g.2.2⟩
  split at h
  · split at h
    · cases h
    · cases h; exact g2 ok
  · rename_i first hprep
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    have call := fun hp => good_call codeless0 nonce0 hsend hentry (g2 hp) hprep hrun
    -- A successful call carries any earlier payer through all its child calls.
    have written : PayerOk A env.tx evm.substate.frame.payer →
        FrameGood A s0 (evm.state.writePendingCode fork) := by
      intro paid
      have g := call fun hp => paid (by
        obtain ⟨_, cert⟩ := (processMessage_runBurns first.message.gas).1 _ _ _ _ first.held
          rfl _ hrun
        apply RunBurns.payer cert
        rw [BurnStart.substate, frame_prepareFirstFrame hprep]
        exact hp)
      exact ⟨g.1.trans (safe_writePendingCode g.2.1), nopend_writePendingCode g.2.1,
        (blockState_writePendingCode fork _).trans g.2.2⟩
    split at h
    · split at h
      · split at h
        · cases h; exact (g2 ok).restore (call ok).2.2
        · cases h; exact (g2 ok).restore (call ok).2.2
        · cases h
        · rename_i hw
          cases h
          obtain ⟨_, _, _, _, _, _, _, _, hset⟩ := setDelegateOperation_eq_written hw
          exact (written ok).code hsend hset
      · cases h; exact written ok
    -- A failed call restores the writes and leaves the old payer in the loop.
    · cases h; exact call ok

private def RunGood (A : Address) (s0 : TransactionState) (tx : FrameTransaction)
    (r : FrameRun) : Prop :=
  r.state.blockState = s0.blockState ∧ (PayerOk A tx r.st.payer → FrameGood A s0 r.state)

private def LoopGood (A : Address) (s0 : TransactionState) (tx : FrameTransaction)
    (loop : FrameLoop) : Prop :=
  RunGood A s0 tx loop.run ∧ ∀ point, loop.batch = some point → RunGood A s0 tx point.run

-- The checkpoint saves the payer together with the account.
private theorem good_runFrames :
    ∀ (frames : List Frame) (index : Nat) (loop : FrameLoop) (run : FrameRun),
      runFrames fork blockEnv env gasPrice precompiles frames index loop = .ok run →
      LoopGood A s0 env.tx loop → RunGood A s0 env.tx run
  | [], _, _, _, h, valid => by cases h; exact valid.1
  | frame :: rest, index, loop, run, h, valid => by
    rw [runFrames] at h
    have v1 : LoopGood A s0 env.tx (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true
        then { loop with batch := some ⟨index, loop.run⟩ } else loop) := by
      split
      · exact ⟨valid.1, fun _ e => by cases e; exact valid.1⟩
      · exact valid
    generalize (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
      { loop with batch := some ⟨index, loop.run⟩ } else loop) = loop at h v1
    clear valid
    by_cases skip : loop.skip = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true skip)] at h
      refine good_runFrames rest (index + 1) _ run h ?_
      split
      · exact ⟨v1.1, v1.2⟩
      · exact ⟨v1.1, fun _ e => nomatch e⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false skip)] at h
    extract_lets r0 src run0 ends jp at h
    split at h
    · cases h
    obtain ⟨outcome, hout, h⟩ := bind_ok_iff.mp h
    have hex := EthLib.Base.mapError_ok_iff.mp hout
    extract_lets receipt r1 st1 journal1 r2 l1 l2 jp2 jp3 at h
    have step : RunGood A s0 env.tx r2 := by
      have par := (frameSteps_nonceLe run0.state).executeFrame hex ⟨NonceLe.refl _, rfl⟩
      exact ⟨par.2.trans v1.1.1, good_executeFrame codeless0 nonce0 hsend hentry hex v1.1.2⟩
    split at h
    · cases h
    change (if _ then _ else _) = _ at h
    split at h
    · cases h
    refine good_runFrames rest (index + 1) l2 run h ?_
    dsimp only [l2, l1]
    split
    · rename_i point saved
      have back : RunGood A s0 env.tx (r2.rollback point) :=
        ⟨step.1, fun ok => ((v1.2 point saved).2 ok).restore step.1⟩
      split
      · split
        · exact ⟨back, fun _ e => nomatch e⟩
        · exact ⟨back, v1.2⟩
      · split
        · exact ⟨step, fun _ e => nomatch e⟩
        · exact ⟨step, v1.2⟩
    · exact ⟨step, v1.2⟩

end Frames

private theorem safe_processFrameTransaction {A : Address} {s0 : TransactionState}
    -- `A` has empty code.
    (codeless0 : (s0.getAccount A).codeHash = EMPTY_CODE_HASH)
    -- `A` has a nonzero nonce.
    (nonce0 : (s0.getAccount A).nonce ≠ 0)
    {blockEnv : BlockEnvironment fork} {validation : FrameValidation} {env : FrameTxEnv}
    {fees : FrameFees} {baseFee blobBaseFee : Nat} {state : TransactionState}
    {precompiles : Address → Option Address} {out : FrameTxOutput}
    -- `A` does not send the frame transaction.
    (hsend : env.tx.sender ≠ A)
    -- The payer in the output meets the exclusion.
    (hframes : PayerOk A env.tx (some out.payer))
    -- `A` is not the EIP-8141 entry point.
    (hentry : ENTRY_POINT ≠ A)
    -- Processing the frame transaction succeeds.
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out)
    -- The account at `A` is kept so far, with no pending code there, and the same block state.
    (valid : FrameGood A s0 state) :
    -- The same holds after the frame transaction.
    FrameGood A s0 out.state := by
  obtain ⟨run, hrun, paid, ⟨mid, h1, h2⟩⟩ := processFrameTransaction_eq_ok (h := h)
  have kept := good_runFrames codeless0 nonce0 hsend hentry _ _ _ run hrun
    ⟨⟨valid.2.2, fun _ => valid⟩, fun _ e => nomatch e⟩
  have g := kept.2 (by rw [paid]; exact hframes)
  -- Settlement credits the refund and then the tip, even when both go to the same account.
  refine ⟨g.1.trans ((safe_createEther h1).trans (safe_createEther h2)), ?_, ?_⟩
  · rw [TransactionState.pendingCode_modifyState h2, TransactionState.pendingCode_modifyState h1]
    exact g.2.1
  · rw [blockState_createEther h2, blockState_createEther h1]
    exact g.2.2

/-! ## Blocks -/

private theorem safe_foldlM_createEther {A : Address} {β : Type} (f : β → Address) (g : β → U256) :
    ∀ {l : List β} {tx tx' : TransactionState},
      l.foldlM (fun tx b => tx.createEther fork (f b) (g b)) tx = .ok tx' → Safe A tx tx' :=
  fun {_ _ _} => foldlM_ok_rel (Safe A) (Safe.refl A) Safe.trans
    (fun _ _ _ h => safe_createEther h)

private theorem safe_systemCall {A : Address}
    {env : BlockEnvironment fork} {block : EthLib.Execution.State.BlockState}
    {target : Address} {data : ByteArray}
    {out : SystemCallOutput} (h : systemCall env block target data = .ok out)
    (codeless : ((TransactionState.ofBlock block).getAccount A).codeHash = EMPTY_CODE_HASH)
    (hnonce : ((TransactionState.ofBlock block).getAccount A).nonce ≠ 0) :
    Safe A (TransactionState.ofBlock block) out.postState := by
  have recipient : ∀ dst, (systemMessage env target data).target = some dst →
      dst = (systemMessage env target data).currentTarget := fun _ hto =>
        (Option.some.inj hto).symm
  have fresh : A ∉ (TransactionState.ofBlock block).createdAccounts := by
    simp [TransactionState.ofBlock]
  have hval : (systemMessage env target data).shouldTransferValue = true →
      (systemMessage env target data).value ≠ 0 →
      (systemMessage env target data).caller ≠ A := fun _ hv => absurd rfl hv
  rw [systemCall_unfold] at h
  dsimp only at h
  split at h
  · obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact (safe_processMessageCall (FrameOk.of_none A) recipient hval (by simp)
      hcall codeless hnonce
      fresh (by simp [TransactionState.ofBlock])).1
  · obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact (safe_processMessageCall (FrameOk.of_none A) recipient hval (by simp)
      hcall codeless hnonce
      fresh (by simp [TransactionState.ofBlock])).1

private theorem safe_applyBody {A : Address}
    -- The fork is at least Cancun.
    (hfork : .dencun ≤ fork)
    {config : EthLib.Base.ChainConfig} {env : BlockEnvironment fork}
    {block : Block fork Transaction} {start : EthLib.Execution.State.BlockState}
    {output : BlockOutput fork}
    -- `A` is not the EIP-8141 entry point.
    (hentry : ENTRY_POINT ≠ A)
    -- Each frame transaction has another sender and meets the payer exclusion.
    (frames : ∀ tx ∈ block.transactions, ∀ f, tx = .frame f →
      f.sender ≠ A ∧ ∀ since gas payer rs,
        (.frame, .frame since gas payer rs) ∈ output.receipts → PayerOk A f (some payer))
    -- No transaction or authorization recovers to `A`.
    (signed : ∀ tx ∈ block.transactions,
      recoverSender fork tx ≠ .ok A ∧ A ∉ tx.authorizations.filterMap recoverAuthority)
    -- Applying the block body succeeds.
    (h : applyBody config env block start = .ok output)
    -- `A` has empty code.
    (codeless : ((TransactionState.ofBlock start).getAccount A).codeHash = EMPTY_CODE_HASH)
    -- `A` has a nonzero nonce.
    (hnonce : ((TransactionState.ofBlock start).getAccount A).nonce ≠ 0) :
    -- The balance at `A` does not drop, and its nonce and code hash stay the same.
    Safe A (TransactionState.ofBlock start) (TransactionState.ofBlock output.block) := by
  let P : EthLib.Execution.State.BlockState → Prop := fun b =>
    Safe A (TransactionState.ofBlock start) (TransactionState.ofBlock b)
  have call : ∀ {b : EthLib.Execution.State.BlockState}
      {target : Address} {data : ByteArray} {out : SystemCallOutput},
      P b → systemCall env b target data = .ok out →
        Safe A (TransactionState.ofBlock start) out.postState :=
    fun hb hout => hb.trans (safe_systemCall hout (by rw [hb.2.2]; exact codeless)
      (by rw [hb.2.1]; exact hnonce))
  have join : ∀ {body body' : BodyState} {tx : TransactionState},
      Safe A (TransactionState.ofBlock start) tx → body.joinCall tx = .ok body' →
        P body'.blockState :=
    fun hs hj => hs.trans (Safe.of_getAccount_eq (BodyState.getAccount_joinCall hj A))
  obtain ⟨⟨state, hState, body, hBody, txs, hTxs, withdrawn, hW, hNotW, requested, _, hRequests,
    rewarded, hRewards, _, _⟩, rfl⟩ := applyBody_steps h
  change P rewarded
  obtain ⟨mid, hFirst, hNoFirst, hSecond, hNoSecond⟩ :=
    startSystemCalls_eq_ok hBody
  have h₀ : P state := by
    unfold daoTransfer at hState
    split at hState
    · rename_i hc
      exact absurd (Nat.le_trans (by decide) hfork) (Nat.not_le_of_lt hc.1)
    · cases hState
      exact Safe.refl _ _
  have hbumped : P (BodyState.init state).blockState := h₀
  have hmid : P mid.blockState := by
    by_cases hDencun : .dencun ≤ fork
    · obtain ⟨out, hOut, hJoin⟩ := hFirst hDencun
      exact join (call hbumped hOut) hJoin
    · rw [hNoFirst hDencun]
      exact hbumped
  have h₁ : P body.blockState := by
    by_cases hPectra : .pectra ≤ fork
    · obtain ⟨out, hOut, hJoin⟩ := hSecond hPectra
      exact join (call hmid hOut) hJoin
    · rw [hNoSecond hPectra]
      exact hmid
  have h₂ : P txs.body.blockState := by
    rw [applyTransactions_unfold] at hTxs
    -- Every receipt in a prefix remains in the output, including its payer.
    refine foldlM_ok_invariant_of_visits
      (fun before : BodyOutput fork => before.receipts ⊆ txs.receipts → P before.body.blockState)
      (fun before item after visits prev hstep subset => ?_) (fun _ => h₁) hTxs
      (fun _ mem => mem)
    obtain ⟨tx, index⟩ := item
    obtain ⟨receipt, added, -⟩ := applyBodyTransaction_receipts hstep
    have hb := prev fun _ mem => subset (by rw [added]; exact List.mem_append_left _ mem)
    have hmem : tx ∈ block.transactions := by
      obtain ⟨pre, post, hsplit, -⟩ := visits
      refine List.fst_mem_of_mem_zipIdx (k := 0) (x := (tx, index)) ?_
      rw [hsplit]
      exact List.mem_append_right _ List.mem_cons_self
    rcases applyBodyTransaction_cases hstep with ⟨-, hstep⟩ | ⟨frame, rfl, hf, hstep⟩
    · obtain ⟨⟨included, hInclusion, out, hRun, body, hJoin, -, -, -⟩, rfl⟩ :=
        applyTransaction_steps hstep
      have hsender : included.sender ≠ A := fun he =>
        (signed tx hmem).1 (by
          rw [← he]; obtain ⟨run, rfl⟩ := checkInclusion_steps hInclusion; exact run.senderOk)
      exact join (hb.trans (safe_processTransaction hfork hRun hsender (signed tx hmem).2
        (by rw [hb.2.2]; exact codeless) (by rw [hb.2.1]; exact hnonce))) hJoin
    · obtain ⟨included, out, hi, ho, hJoin, -, -, receipts, -⟩ := applyFrameTransaction_eq_ok hstep
      obtain ⟨hw, hp⟩ := checkFrameInclusion_sameWrites hi
      obtain ⟨hsend, hfr⟩ := frames _ hmem frame rfl
      have codelessB : ((TransactionState.ofBlock before.body.blockState).getAccount A).codeHash =
          EMPTY_CODE_HASH := by rw [hb.2.2]; exact codeless
      have nonceB : ((TransactionState.ofBlock before.body.blockState).getAccount A).nonce ≠ 0 := by
        rw [hb.2.1]; exact hnonce
      have valid : FrameGood A (TransactionState.ofBlock before.body.blockState) included.state :=
        ⟨Safe.of_getAccount_eq (hw.getAccount hp A), by
          rw [checkFrameInclusion_pendingCode hi]; simp [TransactionState.ofBlock], hp⟩
      have paid := hfr included.since after.cumulativeGasUsed out.payer out.receipts
        (subset (by rw [receipts]; exact List.mem_append_right _ List.mem_cons_self))
      have hg := safe_processFrameTransaction (env := included.env frame) codelessB nonceB
        hsend paid hentry ho valid
      exact join (hb.trans hg.1) hJoin
  have h₃ : P withdrawn.blockState := by
    by_cases hShapella : .shapella ≤ fork
    · obtain ⟨tx, hTx, hJoin⟩ := hW hShapella
      unfold withdrawalState at hTx
      exact join (h₂.trans (safe_foldlM_createEther _ _ hTx)) hJoin
    · rw [hNotW hShapella]
      exact h₂
  have h₄ : P requested.blockState := by
    obtain ⟨hNoPectra, hPectra⟩ := blockRequests_eq_ok hRequests
    by_cases hp : .pectra ≤ fork
    · obtain ⟨_, read, -, hRead, hResult⟩ := hPectra hp
      have e : requested = read.body := congrArg RequestsOutput.body hResult
      subst e
      refine foldlM_ok_invariant_of_visits
        (fun s : RequestsOutput => P s.body.blockState)
        (fun s contract s' visits hs hstep => ?_) h₃ hRead
      obtain ⟨out, hOut, hJoin, -⟩ := readRequest_eq_ok hstep
      exact join (call hs (checkedSystemCall_ok hOut).2.1) hJoin
    · have e : requested = withdrawn := congrArg RequestsOutput.body (hNoPectra hp)
      subst e
      exact h₃
  obtain ⟨tx, htx, hout⟩ := runAsTransaction_eq_ok hRewards
  rw [hout]
  unfold payRewards at htx
  split at htx
  · cases htx
    exact h₄.trans (Safe.of_getAccount_eq (getAccount_ofBlock_incorporateTxIntoBlock _ A))
  · rename_i hp
    exact absurd (Nat.le_trans (by decide) hfork) hp

private theorem safe_stateTransition {A : Address}
    -- The fork is at least Cancun.
    (hfork : .dencun ≤ fork)
    {chain : BlockChain} {block : Block fork Transaction} {checkSeal : Bool}
    {post : EthLib.Execution.State.State}
    -- `A` is not the EIP-8141 entry point.
    (hentry : ENTRY_POINT ≠ A)
    -- No frame transaction comes from `A` or lets a frame at `A` approve payment.
    (frames : ∀ tx ∈ block.transactions, ∀ f, tx = .frame f →
      f.sender ≠ A ∧ ∀ fr ∈ f.frames, fr.flags.approvePayment = true → f.resolveTarget fr ≠ A)
    -- No transaction or authorization recovers to `A`.
    (signed : ∀ tx ∈ block.transactions,
      recoverSender fork tx ≠ .ok A ∧ A ∉ tx.authorizations.filterMap recoverAuthority)
    -- The block transition succeeds.
    (h : stateTransition chain block checkSeal = .ok post)
    -- `A` has empty code.
    (codeless : (chain.account A).codeHash = EMPTY_CODE_HASH)
    -- `A` has a nonzero nonce.
    (hnonce : (chain.account A).nonce ≠ 0) :
    -- The balance at `A` does not drop, and its nonce and code hash stay the same.
    (chain.account A).balance.toNat ≤ ((chain.addBlock block post).account A).balance.toNat ∧
      ((chain.addBlock block post).account A).nonce = (chain.account A).nonce ∧
      ((chain.addBlock block post).account A).codeHash = (chain.account A).codeHash := by
  obtain ⟨-, -, hashes, output, _, hhashes, hbody, -, -, rfl⟩ := stateTransition_eq_ok h
  have hs := safe_applyBody hfork hentry (fun tx mem f hf =>
    ⟨(frames tx mem f hf).1, fun _ _ _ _ _ _ => (frames tx mem f hf).2⟩)
    signed hbody codeless hnonce
  have hacc := EthLib.Execution.State.BlockState.getAccount_applyChanges output.block A
  unfold BlockChain.account
  simp only [BlockChain.addBlock_state]
  rw [hacc]
  exact hs

/-! ## Blocks and chains -/

/-- From Cancun, a codeless account that neither signs, sends nor pays keeps its ether. -/
theorem eoa_account_kept_of_stateTransitionWith {address : Address}
    {chain : BlockChain} {block : Block fork Transaction} {checkSeal : Bool}
    {verifiers : ProofVerifiers} {result : BodyResult fork}
    -- The block runs at Cancun or later.
    (hfork : .dencun ≤ fork)
    -- The transition returns the state and the receipts of this block.
    (h : stateTransitionWith .none chain block checkSeal (verifiers := verifiers) = .ok result)
    -- The account differs from the caller of DEFAULT and VERIFY frames.
    (notEntry : ENTRY_POINT ≠ address)
    -- The account has no code.
    (codeless : (chain.account address).codeHash = EMPTY_CODE_HASH)
    -- Its nonzero nonce prevents creation there.
    (nonceNonzero : (chain.account address).nonce ≠ 0)
    -- No transaction or EIP-7702 authorization recovers to the account.
    (notSigner : ∀ tx ∈ block.transactions, recoverSender fork tx ≠ .ok address ∧
      address ∉ tx.authorizations.filterMap recoverAuthority)
    -- Frame transactions name their sender explicitly.
    (notSender : ∀ tx ∈ block.transactions, ∀ f, tx = .frame f → f.sender ≠ address)
    -- No frame transaction receipt names this account as the payer.
    (notPayer : ∀ since gas rs, (.frame, .frame since gas address rs) ∉ result.output.receipts) :
    -- The account holds at least its starting balance.
    (chain.account address).balance.toNat ≤
      ((chain.addBlock block result.postState).account address).balance.toNat ∧
    -- It keeps its nonce.
    ((chain.addBlock block result.postState).account address).nonce =
      (chain.account address).nonce ∧
    -- Its code is still empty.
    ((chain.addBlock block result.postState).account address).codeHash = EMPTY_CODE_HASH := by
  obtain ⟨_, _, body, _⟩ := runBody_eq_ok.mp (stateTransitionWith_eq_ok.mp h).2.2.1
  have safe := safe_applyBody hfork notEntry (fun tx mem f hf =>
    ⟨notSender tx mem f hf, fun since gas payer rs seen eq => by
      cases eq
      exact absurd seen (notPayer since gas rs)⟩) notSigner body codeless nonceNonzero
  unfold BlockChain.account
  rw [BlockChain.addBlock_state, BodyResult.postState,
    EthLib.Execution.State.BlockState.getAccount_applyChanges]
  exact ⟨safe.1, safe.2.1, safe.2.2.trans codeless⟩

/-- From Cancun, an account that no block lets sign or pay keeps its ether, nonce and empty code.

The account has no code and a nonzero nonce.

No transaction or EIP-7702 authorization recovers to it.

No frame transaction lets it send or pay. -/
theorem eoa_account_kept_of_reaches {address : Address}
    {allowed : BlockChain → (fork : Fork) → Block fork Transaction → Prop}
    -- Every admitted block runs at Cancun or later.
    --
    -- The proof needs the EIP-6780 deletion rule of Cancun; earlier forks are not covered.
    (forks : ∀ chain fork block, allowed chain fork block → .dencun ≤ fork)
    -- No admitted frame transaction comes from `address` or lets a frame there approve payment.
    --
    -- A frame transaction has no outer signature to recover, so its sender is excluded here.
    (notInFrames : ∀ chain fork block, allowed chain fork block → ∀ tx ∈ block.transactions,
      ∀ frameTx, tx = .frame frameTx → frameTx.sender ≠ address ∧
        ∀ fr ∈ frameTx.frames, fr.flags.approvePayment = true →
          frameTx.resolveTarget fr ≠ address)
    -- No admitted transaction or EIP-7702 authorization recovers to `address`.
    (notSigner : ∀ chain fork block, allowed chain fork block → ∀ tx ∈ block.transactions,
      recoverSender fork tx ≠ .ok address ∧
        address ∉ tx.authorizations.filterMap recoverAuthority)
    -- The chain reaches `chain'` through admitted blocks.
    {chain chain' : BlockChain} (run : chain.Reaches allowed chain')
    -- The account is not the EIP-8141 entry point, whose key nobody holds.
    (notEntry : ENTRY_POINT ≠ address)
    -- The account starts with empty code.
    (codeless : (chain.account address).codeHash = EMPTY_CODE_HASH)
    -- The account starts with a nonzero nonce, so no creation can deploy code there.
    (nonceNonzero : (chain.account address).nonce ≠ 0) :
    -- Its balance does not decrease, and its nonce and empty code hash stay unchanged.
    (chain.account address).balance.toNat ≤ (chain'.account address).balance.toNat ∧
      (chain'.account address).nonce = (chain.account address).nonce ∧
      (chain'.account address).codeHash = EMPTY_CODE_HASH := by
  induction run with
  | refl => exact ⟨Nat.le_refl _, rfl, codeless⟩
  | @step chain chain' fork block post hallowed checkSeal transition tail ih =>
    have hb := safe_stateTransition (forks chain fork block hallowed) notEntry
      (notInFrames chain fork block hallowed) (notSigner chain fork block hallowed) transition
      codeless nonceNonzero
    have ht := ih (by rw [hb.2.2]; exact codeless) (by rw [hb.2.1]; exact nonceNonzero)
    exact ⟨Nat.le_trans hb.1 ht.1, ht.2.1.trans hb.2.1, ht.2.2⟩

end EthLib.Execution.Blocks
