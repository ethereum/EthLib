module

public import EthLib.Execution.Proofs.Evm.Call.Fresh
public import EthLib.Execution.Proofs.Evm.Call.PendingRead
public import EthLib.Execution.Proofs.State.Credited

/-!
# Proofs: a message only credits an account without code

Only code that runs at an account takes ether from it.

A message also moves its value from its caller when it starts.

So a message only credits an account without code, with three exceptions.

The message can move value from that account or run code there, or the transaction has created it.

These facts hold at every fork, whether or not the message ends with an error.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (EMPTY_CODE_HASH MAX_NONCE TransactionState)
open EthLib.Execution.State.TransactionState

variable {fork : Fork} {Meter : Type} [GasMeter Meter] {address : Address}

/-! ## A step -/

omit [GasMeter Meter] in
/-- The end of a SELFDESTRUCT only credits every account other than the one that runs it. -/
theorem onlyCredited_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter}
    -- The SELFDESTRUCT ends with the frame `after`.
    (h : finishSelfdestruct fork beneficiary refund evm = .ok after)
    -- The frame runs at another account.
    (hne : evm.message.currentTarget ≠ address) :
    -- The account keeps its nonce and code hash, and holds at least its old balance.
    (evm.state.getAccount address).OnlyCredited (after.state.getAccount address) := by
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
  have hout : address ∉ [evm.message.currentTarget] := by simpa using hne.symm
  rcases selfdestructTransfer_eq_ok run.stateOk with
    ⟨-, moved, h1, ⟨-, h2⟩ | ⟨-, rfl⟩⟩ | ⟨-, credited, h1, h2⟩
  · exact (onlyCredited_moveEther h1 hne).trans
      (.of_eq ((sameOutside_setAccountBalance h2).getAccount_eq hout))
  · exact onlyCredited_moveEther h1 hne
  · exact (onlyCredited_createEther h1 address).trans
      (.of_eq ((sameOutside_setAccountBalance h2).getAccount_eq hout))

/-- Each write of a frame only credits every account other than the one that the frame runs at.

The writes keep the message, so the frame runs at the same account after each of them. -/
theorem stepRules_onlyCredited (address : Address) :
    StepRules fork (fun a b : Evm fork Meter => b.message = a.message ∧
      (a.message.currentTarget ≠ address →
        (a.state.getAccount address).OnlyCredited (b.state.getAccount address))) where
  trans hab hbc := ⟨hbc.1.trans hab.1, fun hne =>
    (hab.2 hne).trans (hbc.2 (by rw [hab.1]; exact hne))⟩
  static h := ⟨h.message, fun _ => .of_eq (getAccount_of_staticStep h address)⟩
  sstore _ _ _ _ h _ := ⟨rfl, fun hne =>
    .of_eq ((sameOutside_setStorage h).getAccount_eq (by simpa using hne.symm))⟩
  tstore _ _ _ := ⟨rfl, fun _ => .of_eq rfl⟩
  vouch _ _ _ := ⟨rfl, fun _ => .of_eq rfl⟩
  log _ hs _ hm _ := ⟨hm, fun _ => .of_eq (by rw [hs])⟩
  selfdestruct _ _ h := ⟨message_finishSelfdestruct h, onlyCredited_finishSelfdestruct h⟩
  -- A creation raises the nonce of the account that sends it.
  incrementNonce _ _ _ h := ⟨rfl, fun hne =>
    .of_eq ((sameOutside_incrementNonce h).getAccount_eq (by simpa using hne.symm))⟩
  -- A pending indicator keeps every account.
  selfDelegate _ evm delegate _ _ _ _ := ⟨rfl, fun _ =>
    .of_eq (getAccount_selfDelegateState evm.state evm.message.currentTarget delegate address)⟩
  incorporate h := ⟨message_incorporateChild _ _, fun hne => by
    rw [state_incorporateChild]
    exact h.2 hne⟩

/-- Each write of a frame records no pending code hash at an account other than its own. -/
private theorem stepRules_noPending (address : Address) :
    StepRules fork (fun a b : Evm fork Meter => b.message = a.message ∧
      (a.message.currentTarget ≠ address → address ∉ a.state.pendingCode →
        address ∉ b.state.pendingCode)) where
  trans hab hbc := ⟨hbc.1.trans hab.1, fun hne hp =>
    hbc.2 (by rw [hab.1]; exact hne) (hab.2 hne hp)⟩
  static h := ⟨h.message, fun _ hp => by
    rw [show _ = _ from (congrArg TransactionState.pendingCode h.tracker.rest).trans rfl]
    exact hp⟩
  sstore _ _ _ _ h _ := ⟨rfl, fun _ hp hm => hp (by
    simp only [advance] at hm
    rw [TransactionState.pendingCode_setStorage h] at hm
    exact hm)⟩
  tstore _ _ _ := ⟨rfl, fun _ hp hm =>
    hp (by simpa [advance, TransactionState.setTransientStorage] using hm)⟩
  vouch _ _ _ := ⟨rfl, fun _ hp hm =>
    hp (by simpa [advance, TransactionState.setVouchStorage] using hm)⟩
  log _ hs _ hm _ := ⟨hm, fun _ hp => by rw [hs]; exact hp⟩
  selfdestruct _ _ h := ⟨message_finishSelfdestruct h, fun _ hp => by
    rw [pendingCode_finishSelfdestruct h]; exact hp⟩
  incrementNonce _ _ _ h := ⟨rfl, fun _ hp => by
    show address ∉ _
    rw [TransactionState.pendingCode_modifyState h]; exact hp⟩
  -- SETSELFDELEGATE records a pending code hash for the account of its frame only.
  selfDelegate _ evm _ _ _ _ _ := ⟨rfl, fun hne hp hm => by
    simp only [pendingCode_selfDelegateState] at hm
    rcases Std.ExtTreeMap.mem_insert.mp hm with hx | hx
    · exact hne (Std.LawfulEqCmp.compare_eq_iff_eq.mp hx)
    · exact hp hx⟩
  incorporate h := ⟨message_incorporateChild _ _, fun hne => by
    rw [state_incorporateChild]
    exact h.2 hne⟩

/-- The adoption of a pending code hash records no pending code hash at another account. -/
private theorem not_mem_pendingCode_adoptClear {other : Address} {t : TransactionState}
    {codeHash : EthLib.Base.Hash32} (hp : address ∉ t.pendingCode) :
    address ∉ ((t.adoptCode other codeHash).clearPendingCode other).pendingCode := by
  intro hm
  simp only [TransactionState.clearPendingCode, Std.ExtTreeMap.mem_erase] at hm
  rw [(adoptCode_fields t other codeHash).2.2.2.2.2.2.2.2] at hm
  exact hp hm.2

/-! ## Messages -/

/-- The second state only credits the account at `address`, if the first has no code there.

It records no pending code hash there either, if the first has none.

The account must not be among the created accounts of the second state. -/
def CreditsCodeless (address : Address) (tx tx' : TransactionState) : Prop :=
  (tx.getAccount address).codeHash = EMPTY_CODE_HASH → address ∉ tx'.createdAccounts →
    (tx.getAccount address).OnlyCredited (tx'.getAccount address) ∧
      (address ∉ tx.pendingCode → address ∉ tx'.pendingCode)

/-- Two runs in a row only credit an account without code, if each of them does.

The second run must keep every account that was created before it. -/
theorem CreditsCodeless.trans {a b c : TransactionState} (hab : CreditsCodeless address a b)
    (hbc : CreditsCodeless address b c) (created : CreatedLe b c) : CreditsCodeless address a c :=
  fun codeless kept =>
    have first := hab codeless fun h => kept (created address h)
    have second := hbc (first.1.codeHash.trans codeless) kept
    ⟨first.1.trans second.1, fun hp => second.2 (first.2 hp)⟩

/-- The message moves no value from the account at `address`. -/
def MovesNoneFrom (address : Address) (message : Message fork) : Prop :=
  message.shouldTransferValue = true → message.value ≠ 0 → message.caller ≠ address

/-- The start of a message only credits every account that the message moves no value from. -/
theorem onlyCredited_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    -- The message starts from `state` in the state `entry`.
    (h : Entered fork message state substate entry entrySubstate)
    -- The message moves no value from the account.
    (funds : MovesNoneFrom address message) :
    -- The account keeps its nonce and code hash, and holds at least its old balance.
    (state.getAccount address).OnlyCredited (entry.getAccount address) := by
  -- Before Paris, a message touches its target, which keeps every account.
  have start : (startState fork message state).getAccount address = state.getAccount address := by
    rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    by_cases here : address = message.currentTarget
    · rw [here]
      exact getAccount_touchAccount_self state _
    · exact getAccount_touchAccount here
  rcases h with ⟨-, rfl, -⟩ | ⟨⟨transfers, value⟩, moved, -⟩
  · exact .of_eq start
  · exact (State.Account.OnlyCredited.of_eq start).trans
      (onlyCredited_moveEther moved (funds transfers value))

/-- Every message that returns a frame only credits an account without code.

It must move no value from that account, and a call there must run no code.

From Hegotá, it must approve no payment: that raises the nonce of the sender, by EIP-8141. -/
private theorem creditsCodeless_induction [LawfulGasMeter Meter] (address : Address) (n : Nat) :
    -- At any fork, every call from a message, a state, a substate and a meter meets the rest.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message, and that gas is `n`.
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call runs to the frame `ended`, which may have halted with an error.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- A call that runs code runs it at an account that holds code or was created.
        (message.code.size ≠ 0 → CodeOrCreated state message.currentTarget) →
        -- The fork is before Hegotá, or the message approves no payment.
        fork < .hegota ∨ NoPayment message.txEnv →
        -- A call must run no code when its current target is `address`.
        (message.currentTarget = address → message.code.size = 0) →
          -- The call moves no value from `address`, so it only credits it.
          MovesNoneFrom address message → CreditsCodeless address state ended.val.state) ∧
    -- At any fork, every creation from a message, a state, a substate and a meter meets the rest.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message, and that gas is `n`.
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation runs to the frame `ended`, which may have halted with an error.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- The nonce of its new address is not the greatest nonce of EIP-2681.
        (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE →
        -- The fork is before Hegotá, or the message approves no payment.
        fork < .hegota ∨ NoPayment message.txEnv →
          -- The creation moves no value from `address`, so it only credits it.
          MovesNoneFrom address message → CreditsCodeless address state ended.val.state) := by
  have C := (stepRules_createsFresh (fork := fork) (Meter := Meter)).and stepRules_messageCode
  have T := C.and (stepRules_onlyCredited address)
  have P := stepRules_noPending (fork := fork) (Meter := Meter) address
  -- Both halves need the first frame to run code only where code is or was created.
  let R : Evm fork Meter → Evm fork Meter → Prop := fun a b =>
    (b.message = a.message ∧ b.code = a.code ∧
      (CodeAtCodeOrCreated a → CreatesFresh (fun _ => False) a.state b.state)) ∧
      (CodeAtCodeOrCreated a → (a.message.currentTarget = address → a.code.size = 0) →
        CreditsCodeless address a.state b.state)
  -- A frame runs code only where code is or was created, and approves no payment from Hegotá.
  let Inv : Evm fork Meter → Prop := fun a =>
    CodeAtCodeOrCreated a ∧ (fork < .hegota ∨ NoPayment a.message.txEnv)
  have ofStatic : ∀ {a b : Evm fork Meter}, StaticStep a b → R a b := fun h =>
    ⟨⟨h.message, h.code, fun _ => createsFresh_of_staticStep h⟩,
      fun _ _ _ _ => ⟨.of_eq (getAccount_of_staticStep h address), fun hp => by
        rw [show _ = _ from (congrArg TransactionState.pendingCode h.tracker.rest).trans rfl]
        exact hp⟩⟩
  have keepsCode : ∀ {a b : Evm fork Meter}, CodeAtCodeOrCreated a → R a b →
      CodeAtCodeOrCreated b := fun ha hab hs => by
    rw [hab.1.1]
    exact (ha (hab.1.2.1 ▸ hs)).of_createsFresh (hab.1.2.2 ha) id
  have keeps : ∀ {a b : Evm fork Meter}, Inv a → R a b → Inv b := fun ha hab =>
    ⟨keepsCode ha.1 hab, by rw [hab.1.1]; exact ha.2⟩
  -- A call returns its message, and only credits the account, as the theorem says.
  let Mcall0 : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop :=
    fun message state _ _ ended =>
      CreatesFresh (fun _ => False) state ended.state ∧ ended.message = message ∧
        ((message.currentTarget = address → message.code.size = 0) →
          MovesNoneFrom address message → CreditsCodeless address state ended.state)
  let Mcall : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop :=
    fun message state substate meter ended =>
      (message.code.size ≠ 0 → CodeOrCreated state message.currentTarget) →
        fork < .hegota ∨ NoPayment message.txEnv → Mcall0 message state substate meter ended
  let Mcreate0 : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop :=
    fun message state _ _ ended =>
      CreatesFresh (· = message.currentTarget) state ended.state ∧
        (MovesNoneFrom address message → CreditsCodeless address state ended.state)
  let Mcreate : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop :=
    fun message state substate meter ended =>
      fork < .hegota ∨ NoPayment message.txEnv → Mcreate0 message state substate meter ended
  have steps : ∀ {evm : Evm fork Meter} {result : StepResult fork Meter},
      Inv evm → step fork evm = .ok result →
        StepResult.Keeps R (ChildRelByKind Mcall Mcreate) evm result := by
    intro evm result hinv h
    -- A frame without code, such as a frame at the account, stops at once.
    by_cases hsize : evm.code.size = 0
    · rw [step_of_size_le (by omega)] at h
      cases h
      exact ofStatic (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩)
    have home := hinv.1 hsize
    -- APPROVE without payment changes only the substate.
    have r := T.step_of_approveSince
      (fun hf _ ha => T.static (staticStep_approveStep_of_hegota hf hinv.2 ha)) h
    have rp := P.step_of_approveSince
      (fun hf _ ha => P.static (staticStep_approveStep_of_hegota hf hinv.2 ha)) h
    have conv : ∀ {b : Evm fork Meter},
        ((b.message = evm.message ∧ (CodeOrCreated evm.state evm.message.currentTarget →
          CreatesFresh (fun _ => False) evm.state b.state)) ∧
          b.message = evm.message ∧ b.code = evm.code) ∧
          (b.message = evm.message ∧ (evm.message.currentTarget ≠ address →
            (evm.state.getAccount address).OnlyCredited (b.state.getAccount address))) →
          (b.message = evm.message ∧ (evm.message.currentTarget ≠ address →
            address ∉ evm.state.pendingCode → address ∉ b.state.pendingCode)) →
          R evm b :=
      fun t tp => ⟨⟨t.1.2.1, t.1.2.2, fun _ => t.1.1.2 home⟩,
        fun _ empty _ _ => ⟨t.2.2 fun heq => hsize (empty heq), tp.2 fun heq => hsize (empty heq)⟩⟩
    cases result with
    | next after => exact conv r rp
    | child caller message resume =>
      have rc := conv r.1 rp.1
      have hcf : CreatesFresh (fun _ => False) evm.state caller.state := r.1.1.1.2 home
      -- The message that the step sends belongs to the same transaction.
      have pay : fork < .hegota ∨ NoPayment message.txEnv := by
        rw [(env_of_step_eq_child h).2]
        exact hinv.2
      refine ⟨rc, fun child after hres hc0 => ?_⟩
      -- The call that the step sends runs code only where code is or was created.
      have hc : ChildRelByKind Mcall0 Mcreate0 caller message child := by
        unfold ChildRelByKind ChildRel at hc0 ⊢
        rcases ht : message.target with _ | target
        · simp only [ht] at hc0 ⊢
          exact hc0 pay
        · simp only [ht] at hc0 ⊢
          exact hc0 (codeOrCreated_of_step_child hinv.1 h hcf (by simp [ht])) pay
      obtain ⟨hf, hm, hcode⟩ := createsFresh_messageCode_resume h hres ⟨hcf, rc.1.1, rc.1.2.1⟩
        (hc.mono (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ h => h.1))
      refine ⟨⟨hm, hcode, fun _ => hf⟩, fun _ empty => ?_⟩
      have hne : evm.message.currentTarget ≠ address := fun heq => hsize (empty heq)
      have before : CreditsCodeless address evm.state caller.state := fun _ _ =>
        ⟨r.1.2.2 hne, rp.1.2 hne⟩
      -- The new message moves no value from `address`, since its sender runs at another account.
      have funds : MovesNoneFrom address message := fun transfers _ hcaller =>
        hne ((step_eq_child_caller h transfers).symm.trans hcaller)
      -- The caller resumes in the state of the child.
      rw [(sameContext_of_step_eq_child h hres).state, state_incorporateChild]
      unfold ChildRelByKind ChildRel at hc
      rcases ht : message.target with _ | target <;> simp only [ht] at hc
      · exact before.trans (hc.2 funds) hc.1.created
      · intro codeless
        refine before.trans (hc.2.2 (fun heq => ?_) funds) hc.1.created codeless
        -- A call runs code at the account of the frame, or at an account with code.
        rcases step_eq_child_staticCode h (by simp [ht]) with he | hcode
        · exact absurd (he ▸ heq) hne
        · exact Classical.byContradiction fun size => hcode size (heq ▸ codeless)
  -- Calls and creations both meet their relations, by strong induction on the gas of the message.
  have both := processMessage_rel_guarded_byKind (fork := fork) (Meter := Meter) (R := R)
    (Inv := Inv) (Mcall := Mcall) (Mcreate := Mcreate)
    (fun evm => ofStatic (.refl evm))
    (fun {a b c} hab hbc => ⟨⟨hbc.1.1.trans hab.1.1, hbc.1.2.1.trans hab.1.2.1, fun ha =>
        (hab.1.2.2 ha).trans (hbc.1.2.2 (keepsCode ha hab)) fun _ h => h.elim⟩,
      fun ha empty => (hab.2 ha empty).trans
        (hbc.2 (keepsCode ha hab) (by rw [hab.1.1, hab.1.2.1]; exact empty))
        (hbc.1.2.2 (keepsCode ha hab)).created⟩)
    keeps
    (fun evm error _ => ofStatic (staticStep_exceptionalHalt evm error))
    steps
    (fun _ _ => ofStatic (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩))
    (fun h _ => ofStatic (staticStep_runPrecompile h))
    (fun {_ state _ _ _ _ ended} hentry hrun home pay => by
      -- The frame starts from the state that the message enters, which keeps the account.
      have hstart := fun hs => (home hs).of_createsFresh (createsFresh_entered hentry) id
      have hr := hrun ⟨hstart, pay⟩
      refine ⟨createsFresh_rollbackOnError hentry (hr.1.2.2 hstart),
        (message_rollbackOnError state ended).trans hr.1.1, fun empty funds => ?_⟩
      rcases rollbackOnError_cases state ended with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
      -- A call that fails gives back the state that it was sent from.
      · have block := (hr.1.2.2 hstart).blockState.trans (createsFresh_entered hentry).blockState
        exact fun _ _ => ⟨.of_eq ((sameOutside_restoreTxState block).getAccount_eq
          List.not_mem_nil), fun hp => by rw [pendingCode_restoreTxState]; exact hp⟩
      · exact CreditsCodeless.trans (fun _ _ => ⟨onlyCredited_entered hentry funds,
          fun hp => by rw [pendingCode_entered hentry]; exact hp⟩)
          (hr.2 hstart empty) (hr.1.2.2 hstart).created)
    (fun {message state prepared _ _ evm after} guard hp hm hd pay => by
      -- Init code runs at the address of the creation, which the preparation created.
      have hm := hm (fun _ => .inr (mem_createdAccounts_prepareCreation hp)) pay
      refine ⟨createsFresh_depositCode guard hp hm.1 (congrArg (·.currentTarget) hm.2.1) hd,
        fun funds codeless kept => ?_⟩
      rw [(createdAccounts_depositCode hd).1] at kept
      -- The creation records its own address as created, so that is not the account.
      have hne : address ≠ message.currentTarget := by
        rintro rfl
        refine kept (hm.1.created _ ?_)
        rcases prepareCreation_eq_ok hp with ⟨-, h⟩ | ⟨-, rfl⟩
        · rw [createdAccounts_modifyState h]
          exact Std.ExtTreeSet.mem_insert_self
        · exact Std.ExtTreeSet.mem_insert_self
      have run : (state.getAccount address).OnlyCredited (evm.state.getAccount address) ∧
          (address ∉ state.pendingCode → address ∉ evm.state.pendingCode) := by
        rw [← (createsFresh_prepareCreation guard hp).2 address hne] at codeless ⊢
        have inner := hm.2.2 (fun heq => absurd heq.symm hne) funds codeless kept
        exact ⟨inner.1, fun noPending =>
          inner.2 (by rw [pendingCode_prepareCreation hp]; exact noPending)⟩
      rcases (depositCode_cases hd).2.2 with hs | hs | hs | ⟨codeHash, -, hs⟩
      · rw [hs]
        exact ⟨.of_eq ((sameOutside_restoreTxState (hm.1.blockState.trans
          (blockState_prepareCreation hp))).getAccount_eq List.not_mem_nil),
          fun noPending => by rw [pendingCode_restoreTxState]; exact noPending⟩
      · rw [hs]
        exact run
      -- The code goes to the new account.
      · refine ⟨run.1.trans (.of_eq ((sameOutside_setCode hs).getAccount_eq ?_)),
          fun noPending => by rw [pendingCode_setCode hs]; exact run.2 noPending⟩
        simpa [hm.2.1] using hne
      -- The pending indicator goes to the new account.
      · rw [hs]
        refine ⟨run.1.trans (.of_eq ?_),
          fun noPending => not_mem_pendingCode_adoptClear (run.2 noPending)⟩
        rw [getAccount_clearPendingCode]
        exact (sameOutside_adoptCode _ _ _).getAccount_eq (by simpa [hm.2.1] using hne))
    n
  exact ⟨fun message state substate meter held hn ended h home pay =>
      (both.1 message state substate meter held hn ended h home pay).2.2,
    fun message state substate meter held hn ended h guard pay =>
      (both.2 message state substate meter held hn ended h guard pay).2⟩

/-- A call only credits an account without code that is not among the created ones at its end.

That holds at every fork, whether or not the call ends with an error.

The call must move no value from that account, and must run no code there.

A call that runs code must run it at an account that holds code or was created.

From Hegotá, the call must approve no payment: that raises the nonce of the sender, by EIP-8141. -/
theorem creditsCodeless_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- The call runs to the frame `ended`, which may have halted with an error.
    (h : processMessage fork message state substate meter held = .ok ended)
    -- A call that runs code runs it at an account that holds code or was created.
    (home : message.code.size ≠ 0 → CodeOrCreated state message.currentTarget)
    -- The fork is before Hegotá, or the call approves no payment.
    (payment : fork < .hegota ∨ NoPayment message.txEnv)
    -- The call runs no code when its current target is the account.
    (empty : message.currentTarget = address → message.code.size = 0)
    -- The call moves no value from the account.
    (funds : MovesNoneFrom address message) :
    -- The call only credits the account, if it has no code and is not created at the end.
    CreditsCodeless address state ended.val.state :=
  (creditsCodeless_induction address message.gas).1 message state substate meter held rfl ended h
    home payment empty funds

/-- A creation only credits an account without code that is not among the created ones at its end.

That holds at every fork, whether or not the creation ends with an error.

The creation must move no value from that account.

The nonce of its new address must not be the greatest nonce of EIP-2681.

From Hegotá, it must approve no payment: that raises the nonce of the sender, by EIP-8141. -/
theorem creditsCodeless_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- The nonce of the new address is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The creation runs to the frame `ended`, which may have halted with an error.
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    -- The fork is before Hegotá, or the creation approves no payment.
    (payment : fork < .hegota ∨ NoPayment message.txEnv)
    -- The creation moves no value from the account.
    (funds : MovesNoneFrom address message) :
    -- The creation only credits the account, if it has no code and is not created at the end.
    CreditsCodeless address state ended.val.state :=
  (creditsCodeless_induction address message.gas).2 message state substate meter held rfl ended h
    guard payment funds

end EthLib.Execution.Evm
