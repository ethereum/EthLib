module

public import EthLib.Execution.Proofs.Evm.Call.AccessesRun
public import EthLib.Execution.Proofs.Evm.Call.Escrow
public import EthLib.Execution.Proofs.Evm.Call.StorageAt
public import EthLib.Execution.Proofs.Evm.Call.Unmarked

/-!
# Proofs: a run that reaches no frame at an address keeps or wipes its storage

A run of a call or a creation reaches the frames that its certificate steps through.

When none of them runs at an address, the storage of that address ends as it started, or wiped.

A wipe comes only from an empty account that a change deletes, as EIP-161 asks.

So a wiped account was empty at the start.

No such run marks the account for deletion, unless it was marked at the start.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.State.TransactionState

variable {fork : Fork} {Meter : Type} [GasMeter Meter] {address : Address}

/-- A message from `address` that moves value starts where the account has a nonce above 0.

The move of value then leaves the account with a nonce, so the account is not empty. -/
def SenderHasNonce (address : Address) (message : Message fork) (state : TransactionState) : Prop :=
  message.shouldTransferValue = true → message.value ≠ 0 → message.caller = address →
    (state.getAccount address).nonce ≠ 0

/-- What a run from `start` asks of the message that it starts with, if any.

A move of value from `address` starts where the account has a nonce.

A creation must have no code address, so it selects no precompile. -/
def BurnStart.Funded (address : Address) : BurnStart fork Meter → Prop
  | .frame _ | .body _ => True
  | .call message state _ _ => SenderHasNonce address message state
  | .create message state _ _ => SenderHasNonce address message state ∧ message.codeAddress = none

/-- The keyed nonces of the frame transaction of `txEnv`, if any, live at another account.

An approval with payment writes them at the nonce manager, by EIP-8250.

A transaction approves payment once, so a run that starts with a payer writes none of them.

The theorems that take this condition also accept such a run. -/
def KeyedNoncesElsewhere (address : Address) (txEnv : TransactionEnvironment fork) : Prop :=
  ∀ view, txEnv.frame = some view →
    view.env.tx.nonceKeys = [] ∨ address ≠ FrameTransactions.NONCE_MANAGER

omit [GasMeter Meter] in
/-- Outside a frame transaction, the keyed nonces are elsewhere. -/
theorem KeyedNoncesElsewhere.of_none {txEnv : TransactionEnvironment fork}
    (h : txEnv.frame = none) : KeyedNoncesElsewhere address txEnv := by
  intro view hv
  rw [h] at hv
  cases hv

/-! ## The writes outside a frame at the address -/

/-- A consumption of the nonce domain keeps the storage of `address`, or wipes an empty account.

With nonce keys, `address` must not be the nonce manager, whose slots it writes by EIP-8250. -/
theorem keptOrWipedEmpty_consumeNonceSet {state mid : TransactionState}
    {tx : FrameTransactions.FrameTransaction}
    (h : FrameTransactions.consumeNonceSet fork state tx = .ok mid)
    (keys : tx.nonceKeys = [] ∨ address ≠ FrameTransactions.NONCE_MANAGER) :
    KeptOrWipedEmpty address state mid := by
  unfold FrameTransactions.consumeNonceSet at h
  split at h
  · exact keptOrWipedEmpty_incrementNonce h
  · rename_i hkeys
    have hout : address ∉ [FrameTransactions.NONCE_MANAGER] := by
      simpa using keys.resolve_left fun he => hkeys (by simp [he])
    dsimp only at h
    generalize tx.nonceKeys = nonceKeys at h
    induction nonceKeys generalizing state with
    | nil =>
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact .refl _ _
    | cons key rest ih =>
      rw [List.foldlM_cons] at h
      obtain ⟨_, hs, h⟩ := Base.bind_ok_iff.mp h
      exact (KeptOrWipedEmpty.of_sameOutside (sameOutside_setStorage hs) hout).trans (ih h)

omit [GasMeter Meter] in
/-- An approval keeps the storage of `address`, or wipes an empty account.

The payer must be another account, and so must the nonce manager when there are nonce keys. -/
theorem keptOrWipedEmpty_attemptApproval {state state' : TransactionState} {view : FrameView}
    {pool pool' : Nat} {st st' : FrameTxState} {scope : Nat}
    (h : attemptApproval fork state view pool st scope = .approved state' pool' st')
    (payer : ∀ frame, view.frame? = some frame → view.env.tx.resolveTarget frame ≠ address)
    (keys : view.env.tx.nonceKeys = [] ∨ address ≠ FrameTransactions.NONCE_MANAGER) :
    KeptOrWipedEmpty address state state' := by
  unfold attemptApproval at h
  simp only [Id.run] at h
  repeat' split at h
  all_goals first
    | (simp only [pure, reduceCtorEq] at h; done)
    | (simp only [pure, ApprovalOutcome.approved.injEq] at h
       obtain ⟨rfl, -, -⟩ := h
       exact .refl _ _)
    | (simp only [pure, ApprovalOutcome.approved.injEq] at h
       obtain ⟨rfl, -, -⟩ := h
       -- The escrow comes from the payer, the resolved target of the frame.
       exact (keptOrWipedEmpty_consumeNonceSet ‹_› keys).trans
         (.of_sameOutside (sameOutside_setAccountBalance ‹_›)
           (by simpa using (payer _ ‹_›).symm)))

/-- APPROVE in a frame at another account keeps the storage of `address`, or wipes it.

It wipes it only from an empty account.

With nonce keys, `address` must not be the nonce manager, whose slots an approval writes. -/
theorem keptOrWipedEmpty_approveStep {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) (hne : evm.message.currentTarget ≠ address)
    (keys : KeyedNoncesElsewhere address evm.message.txEnv) :
    KeptOrWipedEmpty address evm.state after.state := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  have c := (((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
    (popWord_sameContext h3)).trans (chargeGasAndMemory_sameContext h4)
  obtain ⟨view, hv, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨frame, hf, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  have kept : KeptOrWipedEmpty address evm.state e4.state := by
    rw [c.state]
    exact .refl _ _
  -- A revert keeps the state.
  split at h
  · cases h
  split at h
  · cases h
    exact kept
  rename_i htarget
  split at h
  · cases h
    exact kept
  split at h
  · cases h
    exact kept
  · cases h
  · cases h
  · rename_i happ
    obtain ⟨e5, h5, h⟩ := Base.bind_ok_iff.mp h
    cases h
    show KeptOrWipedEmpty address evm.state e5.state
    rw [(chargeStateGas_sameContext h5).state]
    rw [c.state] at happ
    -- Only the frame at the resolved target approves, and it is not at `address`.
    refine keptOrWipedEmpty_attemptApproval happ (fun frame' hf' => ?_)
      (keys view (c.message ▸ available_eq_ok hv))
    rw [← Option.some.inj ((available_eq_ok hf).symm.trans hf'), ← Classical.not_not.mp htarget,
      c.message]
    exact hne

/-- APPROVE in a frame whose approval context has a payer keeps the storage of `address`.

Only an approval with payment writes the state, and it needs that no payer is set. -/
theorem keptOrWipedEmpty_approveStep_of_payer {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) (payer : evm.substate.frame.payer.isSome) :
    KeptOrWipedEmpty address evm.state after.state := by
  rw [(approveStep_of_payer payer h).1]
  exact .refl _ _

/-- A move of the balance of a destroyed account keeps the storage of `address`, or wipes it.

It wipes it only from an empty account.

The destroyed account must be another one. -/
theorem keptOrWipedEmpty_selfdestructTransfer {originator beneficiary : Address}
    {tx tx' : TransactionState} (h : selfdestructTransfer fork tx originator beneficiary = .ok tx')
    (hne : originator ≠ address) : KeptOrWipedEmpty address tx tx' := by
  have hout : address ∉ [originator] := by simpa using Ne.symm hne
  rcases selfdestructTransfer_eq_ok h with ⟨-, mid, h1, ⟨-, h⟩ | ⟨-, rfl⟩⟩ | ⟨-, mid, h1, h⟩
  · exact (keptOrWipedEmpty_moveEther h1 fun hs => absurd hs hne).trans
      (.of_sameOutside (sameOutside_setAccountBalance h) hout)
  · exact keptOrWipedEmpty_moveEther h1 fun hs => absurd hs hne
  · exact (keptOrWipedEmpty_createEther h1).trans
      (.of_sameOutside (sameOutside_setAccountBalance h) hout)

omit [GasMeter Meter] in
/-- The end of a SELFDESTRUCT at another account keeps the storage of `address`, or wipes it.

It wipes it only from an empty account. -/
theorem keptOrWipedEmpty_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after)
    (hne : evm.message.currentTarget ≠ address) :
    KeptOrWipedEmpty address evm.state after.state := by
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
  exact keptOrWipedEmpty_selfdestructTransfer run.stateOk hne

/-- The preparation of a creation touches only its target. -/
theorem sameOutside_prepareCreation {target : Address} {tx tx' : TransactionState}
    (h : prepareCreation fork tx target = .ok tx') : SameOutside [target] tx tx' := by
  have wipe : SameOutside [target] tx ((tx.destroyStorage target).markAccountCreated target) :=
    ((sameOutside_destroyStorage tx target).trans (sameOutside_markAccountCreated _ target)).mono
      (by simp)
  rcases prepareCreation_eq_ok h with ⟨-, h⟩ | ⟨-, rfl⟩
  · exact (wipe.trans (sameOutside_incrementNonce h)).mono (by simp)
  · exact wipe

/-- The state that a message enters keeps the storage of `address`, or wipes an empty account.

A move of value from `address` must start where the account has a nonce. -/
theorem keptOrWipedEmpty_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate)
    (funded : SenderHasNonce address message state) : KeptOrWipedEmpty address state entry := by
  -- Before Paris, the message gives its target the empty account, which reads as no account.
  have hacc : (startState fork message state).getAccount address = state.getAccount address := by
    rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    · by_cases ht : address = message.currentTarget
      · rw [ht]
        exact getAccount_touchAccount_self state _
      · exact getAccount_touchAccount ht
  have start : KeptOrWipedEmpty address state (startState fork message state) := by
    rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    · exact keptOrWipedEmpty_touchAccount _
    · exact .refl _ _
  rcases h with ⟨-, rfl, -⟩ | ⟨⟨ht, hv⟩, moved, -⟩
  · exact start
  · refine start.trans (keptOrWipedEmpty_moveEther moved fun hs => ?_)
    rw [hacc]
    exact funded ht hv hs

/-- Each step of a frame at another account keeps the storage of `address`, or wipes it.

It wipes it only from an empty account.

The steps keep the message, so the frames on the way are not at `address` either. -/
theorem stepRules_keptOrWipedEmpty (address : Address) :
    StepRules fork (fun a b : Evm fork Meter => b.message = a.message ∧
      (a.message.currentTarget ≠ address → KeptOrWipedEmpty address a.state b.state)) where
  trans hab hbc := ⟨hbc.1.trans hab.1, fun hne =>
    (hab.2 hne).trans (hbc.2 (by rw [hab.1]; exact hne))⟩
  static h := ⟨h.message, fun _ => .of_sameOutside h.state List.not_mem_nil⟩
  -- SSTORE writes the storage of the account of the frame, which is another one.
  sstore _ _ _ _ h _ := ⟨rfl, fun hne =>
    .of_sameOutside (sameOutside_setStorage h) (by simpa using Ne.symm hne)⟩
  tstore _ _ _ := ⟨rfl, fun _ => .of_eq rfl fun _ => rfl⟩
  vouch _ _ _ := ⟨rfl, fun _ => .of_eq rfl fun _ => rfl⟩
  log _ hs _ hm _ := ⟨hm, fun _ => by rw [hs]; exact .refl _ _⟩
  selfdestruct _ _ h := ⟨message_finishSelfdestruct h, keptOrWipedEmpty_finishSelfdestruct h⟩
  incrementNonce _ _ _ h := ⟨rfl, fun _ => keptOrWipedEmpty_incrementNonce h⟩
  selfDelegate _ evm delegate _ _ _ _ := by
    obtain ⟨_, e⟩ := selfDelegateState_eq evm.state evm.message.currentTarget delegate
    rw [e]
    exact ⟨rfl, fun _ => .refl _ _⟩
  incorporate h := ⟨message_incorporateChild _ _, fun hne => by
    rw [state_incorporateChild]
    exact h.2 hne⟩

/-- Each step of a frame other than APPROVE keeps the payer of the approval context, once set.

A caller takes in the context of a child that succeeds. -/
theorem stepRules_payerKept :
    StepRules fork (fun a b : Evm fork Meter =>
      a.substate.frame.payer.isSome → b.substate.frame.payer.isSome) where
  trans hab hbc hp := hbc (hab hp)
  static h hp := h.payer ▸ hp
  sstore _ _ _ _ _ _ hp := hp
  tstore _ _ _ hp := hp
  vouch _ _ _ hp := hp
  log _ _ hsub _ _ hp := by rw [hsub]; exact hp
  selfdestruct _ _ h hp := by
    obtain ⟨⟨-, st, -⟩, rfl⟩ := finishSelfdestruct_steps h
    exact hp
  incrementNonce _ _ _ _ hp := hp
  selfDelegate _ evm delegate _ _ _ _ := by
    obtain ⟨_, e⟩ := selfDelegateState_eq evm.state evm.message.currentTarget delegate
    rw [e]
    exact fun hp => hp
  incorporate h hp := by
    rw [frame_incorporateChild]
    split
    · exact h hp
    · exact hp

/-! ## Runs -/

/-- A certified run ends in a frame with the message it starts with. -/
theorem RunBurns.message_eq {start : BurnStart fork Meter} {ended : Evm fork Meter}
    {log : BurnLog} (h : RunBurns fork Meter start ended log) : ended.message = start.message := by
  induction h with
  | stopped | skipPrecompile | verifierSkip => rfl
  | halt | failedResume | verifierHalt => exact (staticStep_exceptionalHalt _ _).message
  | next _ hstep _ ih => exact ih.trans (StepRules.step_keepsMessageCode hstep).1
  | child _ hstep _ resumed _ _ ihTail =>
    -- The caller of the message has the message of the frame that sends it.
    exact ihTail.trans ((sameContext_of_step_eq_child hstep resumed).message.trans
      ((message_incorporateChild _ _).trans (StepRules.step_keepsMessageCode hstep).1.1))
  | bodyFrame _ _ _ ih => exact ih
  | precompile _ _ _ hrun => exact (staticStep_runPrecompile hrun).message
  | call _ _ _ ih => exact (message_rollbackOnError _ _).trans ih
  | createRollback _ _ deposit _ _ ih | createKeep _ _ deposit _ ih =>
    exact (message_depositCode deposit).trans ih

/-- A message starts with the approval context of the caller that sends it. -/
theorem BurnStart.frame_child (caller : Evm fork Meter) (message : Message fork) :
    (BurnStart.child caller message).substate.frame = caller.substate.frame := by
  unfold BurnStart.child
  split <;> rfl

/-- A certified run that starts with a payer ends with one. -/
theorem RunBurns.payer_isSome {start : BurnStart fork Meter} {ended : Evm fork Meter}
    {log : BurnLog} (h : RunBurns fork Meter start ended log)
    (payer : start.substate.frame.payer.isSome) : ended.substate.frame.payer.isSome := by
  have approve : ∀ {a b : Evm fork Meter}, approveStep a = .ok b →
      a.substate.frame.payer.isSome → b.substate.frame.payer.isSome := fun ha hp => by
    rw [(approveStep_of_payer hp ha).2.1]
    exact hp
  have ofStatic : ∀ {a b : Evm fork Meter}, StaticStep a b →
      a.substate.frame.payer.isSome → b.substate.frame.payer.isSome := fun h hp => h.payer ▸ hp
  induction h with
  | stopped | skipPrecompile | verifierSkip => exact payer
  | halt | failedResume | verifierHalt => exact ofStatic (staticStep_exceptionalHalt _ _) payer
  | precompile _ _ _ hrun => exact ofStatic (staticStep_runPrecompile hrun) payer
  | next _ hstep _ ih =>
    exact ih (stepRules_payerKept.step_of_approve (fun _ ha => approve ha) hstep payer)
  | child _ hstep run resumed _ ihRun ihTail =>
    have kc := (stepRules_payerKept.step_of_approve (fun _ ha => approve ha) hstep).1 payer
    have hchild := ihRun (by rw [BurnStart.frame_child]; exact kc)
    have same := sameContext_of_step_eq_child hstep resumed
    refine ihTail ?_
    simp only [BurnStart.substate]
    rw [same.substate, frame_incorporateChild]
    split
    · exact hchild
    · exact kc
  | bodyFrame _ _ _ ih => exact ih payer
  | @call _ _ _ _ entrySubstate _ _ _ entered _ _ ih =>
    have := ih (by
      show entrySubstate.frame.payer.isSome = true
      rw [frame_entered entered]
      exact payer)
    unfold rollbackOnError
    split <;> exact this
  | createRollback _ _ deposit _ _ ih | createKeep _ _ deposit _ ih =>
    rw [(depositCode_cases deposit).1]
    exact ih payer

/-- A creation that runs the code of no account reaches the frame of its init code. -/
theorem RunBurns.reaches_initFrame {message : Message fork} {state prepared : TransactionState}
    {substate : Substate} {meter : Meter} {evm : Evm fork Meter} {log : BurnLog}
    (preparation : prepareCreation fork state message.currentTarget = .ok prepared)
    (run : RunBurns fork Meter (.call message prepared substate meter) evm log)
    (creates : message.codeAddress = none) :
    ∃ frame : Evm fork Meter, frame.message = message ∧
      RunReaches fork Meter (.create message state substate meter) frame := by
  cases run with
  | @call _ _ entry _ entrySubstate _ _ _ entered _ _ =>
    have selected :
        precompileAddress fork (startFrame message entry entrySubstate meter).message = none := by
      simp [precompileAddress, startFrame, creates]
    exact ⟨_, rfl, .create preparation (.call entered (.body selected (.here _)))⟩

/-- A certified run that reaches no frame at `address` keeps its storage, or wipes an empty account.

An account empty at the end was empty at the start.

The run does not mark the account for deletion, if it was not marked at the start.

A move of value from `address` at the start must find a nonce, and a creation no code address.

With nonce keys, `address` must not be the nonce manager, unless the run starts with a payer.

There an approval with payment writes its slots by EIP-8250, though no frame runs there. -/
theorem RunBurns.keptOrWipedEmpty {start : BurnStart fork Meter} {ended : Evm fork Meter}
    {log : BurnLog} (h : RunBurns fork Meter start ended log) (away : RunsAway address start)
    (funded : start.Funded address)
    (keys : KeyedNoncesElsewhere address start.message.txEnv ∨ start.substate.frame.payer.isSome) :
    KeptOrWipedEmpty address start.state ended.state ∧
      (address ∉ start.substate.accountsToDelete →
        address ∉ ended.substate.accountsToDelete) := by
  let T := (stepRules_keptOrWipedEmpty (fork := fork) (Meter := Meter) address).and
    (stepRules_unmarked address)
  have ofStatic : ∀ {a b : Evm fork Meter}, StaticStep a b →
      KeptOrWipedEmpty address a.state b.state ∧
        (address ∉ a.substate.accountsToDelete → address ∉ b.substate.accountsToDelete) :=
    fun h => ⟨.of_sameOutside h.state List.not_mem_nil, fun hx => h.toDelete ▸ hx⟩
  -- APPROVE keeps the message and marks nothing for deletion.
  have approve : ∀ {a : Evm fork Meter},
      (KeyedNoncesElsewhere address a.message.txEnv ∨ a.substate.frame.payer.isSome) →
      ∀ b, approveStep a = .ok b →
        (b.message = a.message ∧
          (a.message.currentTarget ≠ address → KeptOrWipedEmpty address a.state b.state)) ∧
        ((a.message.currentTarget ≠ address → b.message.currentTarget ≠ address) ∧
          (a.message.currentTarget ≠ address → address ∉ a.substate.accountsToDelete →
            address ∉ b.substate.accountsToDelete)) :=
    fun hk _ ha => ⟨⟨(approveStep_eq_ok ha).2.1, fun hne => hk.elim
        (keptOrWipedEmpty_approveStep ha hne) (keptOrWipedEmpty_approveStep_of_payer ha)⟩,
      fun hne => (approveStep_eq_ok ha).2.1 ▸ hne,
      fun _ hx => by rw [(approveStep_writes ha).1]; exact hx⟩
  induction h with
  | stopped | skipPrecompile | verifierSkip => exact ⟨.refl _ _, id⟩
  | halt | failedResume | verifierHalt => exact ofStatic (staticStep_exceptionalHalt _ _)
  | precompile _ _ _ hrun => exact ofStatic (staticStep_runPrecompile hrun)
  | next running hstep _ ih =>
    have hne := away _ (.here _)
    have k := T.step_of_approve (approve keys) hstep
    have kp := stepRules_payerKept.step_of_approve
      (fun _ ha hp => ((approveStep_of_payer hp ha).2.1).symm ▸ hp) hstep
    have ht := ih (fun r hr => away r (.next running hstep hr)) trivial (by
      simp only [BurnStart.message, BurnStart.substate] at keys ⊢
      rw [(StepRules.step_keepsMessageCode hstep).1]
      exact keys.imp_right kp)
    exact ⟨(k.1.2 hne).trans ht.1, fun hx => ht.2 (k.2.2 hne hx)⟩
  | @child evm caller child after _ message _ _ _ running hstep run resumed _ ihRun ihTail =>
    have hne := away _ (.here _)
    have kc := (T.step_of_approve (approve keys) hstep).1
    -- A child that moves value moves it from the frame, which is not at `address`.
    have hfund : SenderHasNonce address message caller.state := fun ht _ hc =>
      absurd (hc.symm.trans (step_eq_child_caller hstep ht)).symm hne
    have childFunded : (BurnStart.child caller message).Funded address := by
      unfold BurnStart.child
      split
      · exact hfund
      · rename_i hnone
        exact ⟨hfund, step_eq_child_codeAddress hstep hnone⟩
    -- The message and the caller that resumes have the transaction of the frame.
    have kp := (stepRules_payerKept.step_of_approve
      (fun _ ha hp => ((approveStep_of_payer hp ha).2.1).symm ▸ hp) hstep).1
    have hrun := ihRun (fun r hr => away r (.childRun running hstep hr)) childFunded (by
      rw [BurnStart.message_child, BurnStart.frame_child, (env_of_step_eq_child hstep).2]
      exact keys.imp_right kp)
    rw [BurnStart.state_child] at hrun
    have hsub : (BurnStart.child caller message).substate.accountsToDelete =
        caller.substate.accountsToDelete := by
      unfold BurnStart.child
      split <;> rfl
    rw [hsub] at hrun
    -- The caller resumes in the state of the child.
    have same := sameContext_of_step_eq_child hstep resumed
    have htail := ihTail (fun r hr => away r (.childTail running hstep run resumed hr)) trivial
      (by
        simp only [BurnStart.message, BurnStart.substate]
        rw [same.message, message_incorporateChild, (StepRules.step_keepsMessageCode hstep).1.1,
          same.substate, frame_incorporateChild]
        refine keys.imp id fun hp => ?_
        split
        · exact RunBurns.payer_isSome run (by rw [BurnStart.frame_child]; exact kp hp)
        · exact kp hp)
    simp only [BurnStart.state, BurnStart.substate] at htail ⊢
    rw [same.state, state_incorporateChild, same.substate] at htail
    exact ⟨(kc.1.2 hne).trans (hrun.1.trans htail.1), fun hx =>
      htail.2 (unmarked_incorporateChild (kc.2.2 hne hx) (hrun.2 (kc.2.2 hne hx)))⟩
  | bodyFrame selected _ _ ih => exact ih (fun r hr => away r (.body selected hr)) trivial keys
  | @call message state entry substate entrySubstate meter ended log entered _ parent ih =>
    have hrun := ih (fun r hr => away r (.call entered hr)) trivial (keys.imp_right fun p => by
      show entrySubstate.frame.payer.isSome = true
      rw [frame_entered entered]
      exact p)
    simp only [BurnStart.state, BurnStart.substate, startFrame] at hrun ⊢
    have hentry := keptOrWipedEmpty_entered entered funded
    have hsub : entrySubstate.accountsToDelete = substate.accountsToDelete := by
      rcases entered with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
    rw [hsub] at hrun
    rw [(createdAccounts_rollbackOnError state ended).2]
    refine ⟨?_, hrun.2⟩
    rcases rollbackOnError_cases state ended with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr]
    · -- A call that fails gives back the state it was sent from.
      exact .of_sameOutside (sameOutside_restoreTxState parent) List.not_mem_nil
    · exact hentry.trans hrun.1
  | @createRollback message state prepared substate meter evm after log preparation run deposit
      rolled parent ih =>
    obtain ⟨frame, hm, hreach⟩ := run.reaches_initFrame preparation funded.2
    have htarget : message.currentTarget ≠ address := hm ▸ away frame hreach
    have hrun := ih (fun r hr => away r (.create preparation hr)) (fun ht hv hc => by
      rw [(sameOutside_prepareCreation preparation).getAccount_eq (by simpa using Ne.symm htarget)]
      exact funded.1 ht hv hc) keys
    simp only [BurnStart.state, BurnStart.substate] at hrun ⊢
    rw [rolled, (createdAccounts_depositCode deposit).2]
    exact ⟨.of_sameOutside (sameOutside_restoreTxState parent) List.not_mem_nil, hrun.2⟩
  | @createKeep message state prepared substate meter evm after log preparation run deposit
      kept ih =>
    obtain ⟨frame, hm, hreach⟩ := run.reaches_initFrame preparation funded.2
    have htarget : message.currentTarget ≠ address := hm ▸ away frame hreach
    have hrun := ih (fun r hr => away r (.create preparation hr)) (fun ht hv hc => by
      rw [(sameOutside_prepareCreation preparation).getAccount_eq (by simpa using Ne.symm htarget)]
      exact funded.1 ht hv hc) keys
    simp only [BurnStart.state, BurnStart.substate] at hrun ⊢
    rw [(createdAccounts_depositCode deposit).2]
    refine ⟨(KeptOrWipedEmpty.of_sameOutside (sameOutside_prepareCreation preparation)
      (by simpa using Ne.symm htarget)).trans (hrun.1.trans ?_), hrun.2⟩
    -- The code goes to the new account, the current target of the frame that ends the run.
    have hat : evm.message.currentTarget ≠ address := by
      rw [run.message_eq]
      exact htarget
    rcases kept with hk | hk | ⟨codeHash, hk⟩
    · rw [hk]
      exact .refl _ _
    · exact .of_sameOutside (sameOutside_setCode hk) (by simpa using Ne.symm hat)
    · rw [hk]
      exact .of_sameOutside (sameOutside_adoptCode _ _ codeHash) (by simpa using Ne.symm hat)

variable [LawfulGasMeter Meter]

/-- A call that reaches no frame at `address` keeps its storage, or wipes an empty account.

A move of value from `address` must start where the account has a nonce.

An account empty at the end was empty at the start, and the call marks it only if it was marked.

With nonce keys, `address` must not be the nonce manager, unless the run starts with a payer.

There an approval with payment writes its slots by EIP-8250, though no frame runs there. -/
theorem keptOrWipedEmpty_processMessage_of_away {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (away : RunsAway address (.call message state substate meter))
    (funded : SenderHasNonce address message state)
    (keys : KeyedNoncesElsewhere address message.txEnv ∨ substate.frame.payer.isSome) :
    KeptOrWipedEmpty address state ended.val.state ∧
      (address ∉ substate.accountsToDelete → address ∉ ended.val.substate.accountsToDelete) := by
  obtain ⟨log, run⟩ := (processMessage_runBurns message.gas).1 message state substate meter held
    rfl ended h
  exact run.keptOrWipedEmpty away funded keys

/-- A creation that reaches no frame at `address` keeps its storage, or wipes an empty account.

A move of value from `address` must start where the account has a nonce.

The creation must run the code of no account.

An account empty at the end was empty at the start, and the creation marks it only if it was.

With nonce keys, `address` must not be the nonce manager, unless the run starts with a payer.

There an approval with payment writes its slots by EIP-8250, though no frame runs there. -/
theorem keptOrWipedEmpty_processCreateMessage_of_away {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (away : RunsAway address (.create message state substate meter))
    (funded : SenderHasNonce address message state) (creates : message.codeAddress = none)
    (keys : KeyedNoncesElsewhere address message.txEnv ∨ substate.frame.payer.isSome) :
    KeptOrWipedEmpty address state ended.val.state ∧
      (address ∉ substate.accountsToDelete → address ∉ ended.val.substate.accountsToDelete) := by
  obtain ⟨log, run⟩ := (processMessage_runBurns message.gas).2 message state substate meter held
    rfl ended h
  exact run.keptOrWipedEmpty away ⟨funded, creates⟩ keys

end EthLib.Execution.Evm
