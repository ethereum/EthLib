module

public import EthLib.Execution.Proofs.Evm.Call.Fresh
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
  sstore _ _ _ _ h := ⟨rfl, fun hne =>
    .of_eq ((sameOutside_setStorage h).getAccount_eq (by simpa using hne.symm))⟩
  tstore _ _ _ _ := ⟨rfl, fun _ => .of_eq rfl⟩
  log _ hs _ hm _ := ⟨hm, fun _ => .of_eq (by rw [hs])⟩
  selfdestruct _ _ h := ⟨message_finishSelfdestruct h, onlyCredited_finishSelfdestruct h⟩
  -- A creation raises the nonce of the account that sends it.
  incrementNonce _ _ _ h := ⟨rfl, fun hne =>
    .of_eq ((sameOutside_incrementNonce h).getAccount_eq (by simpa using hne.symm))⟩
  incorporate h := ⟨message_incorporateChild _ _, fun hne => by
    rw [state_incorporateChild]
    exact h.2 hne⟩

/-! ## Messages -/

/-- The second state only credits the account at `address`, if the first has no code there.

The account must not be among the created accounts of the second state. -/
def CreditsCodeless (address : Address) (tx tx' : TransactionState) : Prop :=
  (tx.getAccount address).codeHash = EMPTY_CODE_HASH → address ∉ tx'.createdAccounts →
    (tx.getAccount address).OnlyCredited (tx'.getAccount address)

/-- Two runs in a row only credit an account without code, if each of them does.

The second run must keep every account that was created before it. -/
theorem CreditsCodeless.trans {a b c : TransactionState} (hab : CreditsCodeless address a b)
    (hbc : CreditsCodeless address b c) (created : CreatedLe b c) : CreditsCodeless address a c :=
  fun codeless kept =>
    have first := hab codeless fun h => kept (created address h)
    first.trans (hbc (first.codeHash.trans codeless) kept)

/-- The message moves no value from the account at `address`. -/
def MovesNoneFrom (address : Address) (message : Message fork) : Prop :=
  message.shouldTransferValue = true → message.value ≠ 0 → message.caller ≠ address

/-- Starting a message leaves the account at every address as it was.

Before Paris, it touches the target, which keeps every account. -/
theorem getAccount_startState (message : Message fork) (state : TransactionState)
    (address : Address) :
    (startState fork message state).getAccount address = state.getAccount address := by
  rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
  by_cases here : address = message.currentTarget
  · rw [here]
    exact getAccount_touchAccount_self state _
  · exact getAccount_touchAccount here

/-- The start of a message only credits every account that the message moves no value from. -/
theorem onlyCredited_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    -- The message starts from `state` in the state `entry`.
    (h : Entered fork message state substate entry entrySubstate)
    -- The message moves no value from the account.
    (funds : MovesNoneFrom address message) :
    -- The account keeps its nonce and code hash, and holds at least its old balance.
    (state.getAccount address).OnlyCredited (entry.getAccount address) := by
  have start := getAccount_startState message state address
  rcases h with ⟨-, rfl, -⟩ | ⟨⟨transfers, value⟩, moved, -⟩
  · exact .of_eq start
  · exact (State.Account.OnlyCredited.of_eq start).trans
      (onlyCredited_moveEther moved (funds transfers value))

/-- Every message that returns a frame only credits an account without code.

It must move no value from that account, and a call there must run no code. -/
private theorem creditsCodeless_induction [LawfulGasMeter Meter] (address : Address) (n : Nat) :
    -- At any fork, every call from a message, a state, a substate and a meter meets the rest.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message, and that gas is `n`.
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call runs to the frame `ended`, which may have halted with an error.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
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
          -- The creation moves no value from `address`, so it only credits it.
          MovesNoneFrom address message → CreditsCodeless address state ended.val.state) := by
  have C := (stepRules_createsFresh (fork := fork) (Meter := Meter)).and stepRules_messageCode
  have T := C.and (stepRules_onlyCredited address)
  let R : Evm fork Meter → Evm fork Meter → Prop := fun a b =>
    (CreatesFresh (fun _ => False) a.state b.state ∧ b.message = a.message ∧ b.code = a.code) ∧
      ((a.message.currentTarget = address → a.code.size = 0) →
        CreditsCodeless address a.state b.state)
  have ofStatic : ∀ {a b : Evm fork Meter}, StaticStep a b → R a b := fun h =>
    ⟨C.static h, fun _ _ _ => .of_eq (getAccount_of_staticStep h address)⟩
  let Mcall : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop :=
    fun message state _ _ ended =>
      CreatesFresh (fun _ => False) state ended.state ∧ ended.message = message ∧
        ((message.currentTarget = address → message.code.size = 0) →
          MovesNoneFrom address message → CreditsCodeless address state ended.state)
  let Mcreate : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop :=
    fun message state _ _ ended =>
      CreatesFresh (· = message.currentTarget) state ended.state ∧
        (MovesNoneFrom address message → CreditsCodeless address state ended.state)
  have steps : ∀ {evm : Evm fork Meter} {result : StepResult fork Meter}, True →
      step fork evm = .ok result →
        StepResult.Keeps R (ChildRelByKind Mcall Mcreate) evm result := by
    intro evm result _ h
    -- A frame at the account runs its code, which is empty, so that frame stops at once.
    by_cases hstop : evm.message.currentTarget = address ∧ evm.code.size = 0
    · rw [step_of_size_le (by omega)] at h
      cases h
      exact ofStatic (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩)
    have r := T.step h
    cases result with
    | next after =>
      exact ⟨r.1, fun empty _ _ => r.2.2 fun heq => hstop ⟨heq, empty heq⟩⟩
    | child caller message resume =>
      refine ⟨⟨r.1.1, fun empty _ _ => r.1.2.2 fun heq => hstop ⟨heq, empty heq⟩⟩,
        fun child after hres hc => ⟨createsFresh_messageCode_resume h hres r.1.1
          (hc.mono (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ h => h.1)), fun empty => ?_⟩⟩
      have hne : evm.message.currentTarget ≠ address := fun heq => hstop ⟨heq, empty heq⟩
      have before : CreditsCodeless address evm.state caller.state := fun _ _ => r.1.2.2 hne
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
    (Inv := fun _ => True) (Mcall := Mcall) (Mcreate := Mcreate)
    (fun evm => ofStatic (.refl evm))
    (fun {a b c} hab hbc => ⟨C.trans hab.1 hbc.1, fun empty =>
      (hab.2 empty).trans (hbc.2 (by rw [hab.1.2.1, hab.1.2.2]; exact empty)) hbc.1.1.created⟩)
    (fun _ _ => trivial)
    (fun evm error _ => ofStatic (staticStep_exceptionalHalt evm error))
    steps
    (fun _ _ => ofStatic (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩))
    (fun h _ => ofStatic (staticStep_runPrecompile h))
    (fun {_ state _ _ _ _ ended} hentry hrun => by
      have hr := hrun trivial
      refine ⟨createsFresh_rollbackOnError hentry hr.1.1,
        (message_rollbackOnError state ended).trans hr.1.2.1, fun empty funds => ?_⟩
      rcases rollbackOnError_cases state ended with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
      -- A call that fails gives back the state that it was sent from.
      · exact fun _ _ => .of_eq ((sameOutside_restoreTxState
          (hr.1.1.blockState.trans (createsFresh_entered hentry).blockState)).getAccount_eq
            List.not_mem_nil)
      · exact CreditsCodeless.trans (fun _ _ => onlyCredited_entered hentry funds) (hr.2 empty)
          hr.1.1.created)
    (fun {message state prepared _ _ evm after} guard hp hm hd => by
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
      have run : (state.getAccount address).OnlyCredited (evm.state.getAccount address) := by
        rw [← (createsFresh_prepareCreation guard hp).2 address hne] at codeless ⊢
        exact hm.2.2 (fun heq => absurd heq.symm hne) funds codeless kept
      rcases (depositCode_cases hd).2.2 with hs | hs | hs
      · rw [hs]
        exact .of_eq ((sameOutside_restoreTxState (hm.1.blockState.trans
          (blockState_prepareCreation hp))).getAccount_eq List.not_mem_nil)
      · rw [hs]
        exact run
      -- The code goes to the new account.
      · refine run.trans (.of_eq ((sameOutside_setCode hs).getAccount_eq ?_))
        simpa [hm.2.1] using hne)
    n
  exact ⟨fun message state substate meter held hn ended h =>
      (both.1 message state substate meter held hn ended h).2.2,
    fun message state substate meter held hn ended h guard =>
      (both.2 message state substate meter held hn ended h guard).2⟩

/-- A call only credits an account without code that is not among the created ones at its end.

That holds at every fork, whether or not the call ends with an error.

The call must move no value from that account, and must run no code there. -/
theorem creditsCodeless_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- The call runs to the frame `ended`, which may have halted with an error.
    (h : processMessage fork message state substate meter held = .ok ended)
    -- The call runs no code when its current target is the account.
    (empty : message.currentTarget = address → message.code.size = 0)
    -- The call moves no value from the account.
    (funds : MovesNoneFrom address message) :
    -- The call only credits the account, if it has no code and is not created at the end.
    CreditsCodeless address state ended.val.state :=
  (creditsCodeless_induction address message.gas).1 message state substate meter held rfl ended h
    empty funds

/-- A creation only credits an account without code that is not among the created ones at its end.

That holds at every fork, whether or not the creation ends with an error.

The creation must move no value from that account.

The nonce of its new address must not be the greatest nonce of EIP-2681. -/
theorem creditsCodeless_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- The nonce of the new address is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The creation runs to the frame `ended`, which may have halted with an error.
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    -- The creation moves no value from the account.
    (funds : MovesNoneFrom address message) :
    -- The creation only credits the account, if it has no code and is not created at the end.
    CreditsCodeless address state ended.val.state :=
  (creditsCodeless_induction address message.gas).2 message state substate meter held rfl ended h
    guard funds

end EthLib.Execution.Evm
