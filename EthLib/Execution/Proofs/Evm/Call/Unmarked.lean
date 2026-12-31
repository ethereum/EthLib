module

public import EthLib.Execution.Proofs.Evm.Call.Credited

/-!
# Proofs: a message keeps an account with a nonce above 0 and no code

Only a frame that runs code at an account can mark it for deletion or raise its nonce.

Take an account with a nonce above 0, no code, and not created in its transaction.

No frame runs code at it, so no message marks it or changes its nonce.

These facts hold at every fork, whether or not the message ends with an error.

The proofs about transactions use them for the sender, which has a nonce once it pays for gas.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (EMPTY_CODE_HASH MAX_NONCE TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The account at `address` has a nonce above 0 and no code.

Its transaction has not created it. -/
def PlainAccount (address : Address) (tx : TransactionState) : Prop :=
  1 ≤ (tx.getAccount address).nonce ∧ address ∉ tx.createdAccounts ∧
    (tx.getAccount address).codeHash = EMPTY_CODE_HASH

/-- A run that creates only fresh accounts keeps an account plain. -/
theorem PlainAccount.of_createsFresh {allowed : Address → Prop} {address : Address}
    {tx tx' : TransactionState} (h : CreatesFresh allowed tx tx') (plain : PlainAccount address tx)
    (hallowed : ¬allowed address) : PlainAccount address tx' := by
  obtain ⟨hn, hc, hcode⟩ := plain
  have hc' : address ∉ tx'.createdAccounts := fun hx =>
    (h.fresh address hx hc).elim (fun h0 => absurd (h0.1 ▸ hn) (by decide)) hallowed
  -- A message never creates the account, so it keeps no code.
  exact ⟨UInt64.le_trans hn (h.nonce address), hc', h.code address hc' hcode⟩

/-- A caller that takes in a child marks `address` only if the caller or the child marks it. -/
theorem unmarked_incorporateChild {caller child : Evm fork Meter} {address : Address}
    (hcaller : address ∉ caller.substate.accountsToDelete)
    (hchild : address ∉ child.substate.accountsToDelete) :
    address ∉ (incorporateChild fork caller child).substate.accountsToDelete := fun hx =>
  (mem_accountsToDelete_incorporateChild.mp hx).elim hcaller fun h => hchild h.2

/-- A step from a frame that does not run at `address` never marks `address` for deletion.

The frames on the way keep the message, so they do not run at `address` either. -/
theorem stepRules_unmarked (address : Address) :
    StepRules fork (fun a b : Evm fork Meter =>
      (a.message.currentTarget ≠ address → b.message.currentTarget ≠ address) ∧
        (a.message.currentTarget ≠ address → address ∉ a.substate.accountsToDelete →
          address ∉ b.substate.accountsToDelete)) where
  trans hab hbc := ⟨fun h => hbc.1 (hab.1 h), fun h hx => hbc.2 (hab.1 h) (hab.2 h hx)⟩
  static h := ⟨fun hne => h.message ▸ hne, fun _ hx => h.toDelete ▸ hx⟩
  sstore _ _ _ _ _ := ⟨id, fun _ hx => hx⟩
  tstore _ _ _ _ := ⟨id, fun _ hx => hx⟩
  log _ _ hsub hm _ := ⟨fun hne => hm ▸ hne, fun _ hx => by rw [hsub]; exact hx⟩
  -- SELFDESTRUCT marks for deletion at most the account that runs it.
  selfdestruct _ _ h := by
    refine ⟨fun hne => message_finishSelfdestruct h ▸ hne, fun hne hx => ?_⟩
    obtain ⟨_, rfl⟩ := finishSelfdestruct_steps h
    dsimp only
    split
    · rw [Std.ExtTreeSet.mem_insert]
      rintro (heq | hin)
      · exact hne (Std.LawfulEqCmp.eq_of_compare heq)
      · exact hx hin
    · exact hx
  incrementNonce _ _ _ _ := ⟨id, fun _ hx => hx⟩
  incorporate h := ⟨fun hne => by rw [message_incorporateChild]; exact hne,
    fun hne hx => unmarked_incorporateChild hx (h.2 hne hx)⟩

/-- The start of a message keeps every nonce, whether or not it moves value. -/
private theorem nonce_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate} {address : Address}
    -- The message starts from `state` in the state `entry`.
    (h : Entered fork message state substate entry entrySubstate) :
    -- The account at `address` keeps its nonce.
    (entry.getAccount address).nonce = (state.getAccount address).nonce := by
  have start := getAccount_startState message state address
  rcases h with ⟨-, rfl, -⟩ | ⟨-, moved, -⟩
  · rw [start]
  · rw [(TransactionState.moveEther_nonce_codeHash moved address).1, start]

/-- Every message that returns a frame keeps the nonce of a plain account and leaves it unmarked.

It must not run code there. -/
private theorem plainAccount_processMessage_induction [LawfulGasMeter Meter] (address : Address)
    (n : Nat) :
    -- At any fork, every call from a message, a state, a substate and a meter meets the rest.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message, and that gas is `n`.
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call runs to the frame `ended`, which may have halted with an error.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- A call must run no code when its current target is `address`.
        (message.currentTarget = address → message.code.size = 0) →
          -- The account at `address` must be plain in the state that the message starts from.
          PlainAccount address state →
          -- The account keeps its nonce.
          (ended.val.state.getAccount address).nonce = (state.getAccount address).nonce ∧
            -- If `address` is not marked at the start, it is not marked at the end.
            (address ∉ substate.accountsToDelete →
              address ∉ ended.val.substate.accountsToDelete)) ∧
    -- At any fork, every creation from a message, a state, a substate and a meter meets the rest.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message, and that gas is `n`.
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation runs to the frame `ended`, which may have halted with an error.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- The nonce of its new address is not the greatest nonce of EIP-2681.
        (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE →
        -- A creation must not go to `address`.
        message.currentTarget ≠ address →
          -- The account at `address` must be plain in the state that the creation starts from.
          PlainAccount address state →
          -- The account keeps its nonce.
          (ended.val.state.getAccount address).nonce = (state.getAccount address).nonce ∧
            -- If `address` is not marked at the start, it is not marked at the end.
            (address ∉ substate.accountsToDelete →
              address ∉ ended.val.substate.accountsToDelete)) := by
  have C := (stepRules_createsFresh (fork := fork) (Meter := Meter)).and stepRules_messageCode
  have T := C.and ((stepRules_unmarked address).and (stepRules_onlyCredited address))
  -- What a plain account keeps from one frame to the next.
  let Keeps : TransactionState → Substate → TransactionState → Substate → Prop :=
    fun state substate state' substate' =>
      (state'.getAccount address).nonce = (state.getAccount address).nonce ∧
        (address ∉ substate.accountsToDelete → address ∉ substate'.accountsToDelete)
  let R : Evm fork Meter → Evm fork Meter → Prop := fun a b =>
    (CreatesFresh (fun _ => False) a.state b.state ∧ b.message = a.message ∧ b.code = a.code) ∧
      ((a.message.currentTarget = address → a.code.size = 0) → PlainAccount address a.state →
        Keeps a.state a.substate b.state b.substate)
  have ofStatic : ∀ {a b : Evm fork Meter}, StaticStep a b → R a b := fun h =>
    ⟨C.static h, fun _ _ =>
      ⟨congrArg (·.nonce) (getAccount_of_staticStep h address), fun hx => h.toDelete ▸ hx⟩⟩
  have conv : ∀ {a b : Evm fork Meter},
      (CreatesFresh (fun _ => False) a.state b.state ∧ b.message = a.message ∧ b.code = a.code) ∧
        (((a.message.currentTarget ≠ address → b.message.currentTarget ≠ address) ∧
          (a.message.currentTarget ≠ address → address ∉ a.substate.accountsToDelete →
            address ∉ b.substate.accountsToDelete)) ∧
        (b.message = a.message ∧ (a.message.currentTarget ≠ address →
          (a.state.getAccount address).OnlyCredited (b.state.getAccount address)))) →
      ¬(a.message.currentTarget = address ∧ a.code.size = 0) → R a b :=
    fun h hstop => ⟨h.1, fun hinv _ =>
      have hne := fun heq => hstop ⟨heq, hinv heq⟩
      ⟨(h.2.2.2 hne).nonce, h.2.1.2 hne⟩⟩
  let Mcall : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop :=
    fun message state substate _ ended =>
      CreatesFresh (fun _ => False) state ended.state ∧ ended.message = message ∧
        ((message.currentTarget = address → message.code.size = 0) → PlainAccount address state →
          Keeps state substate ended.state ended.substate)
  let Mcreate : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop :=
    fun message state substate _ ended =>
      CreatesFresh (· = message.currentTarget) state ended.state ∧
        (message.currentTarget ≠ address → PlainAccount address state →
          Keeps state substate ended.state ended.substate)
  have steps : ∀ {evm : Evm fork Meter} {result : StepResult fork Meter}, True →
      step fork evm = .ok result →
        StepResult.Keeps R (ChildRelByKind Mcall Mcreate) evm result := by
    intro evm result _ h
    -- A call to the account runs its code, which is empty, so that frame stops at once.
    by_cases hstop : evm.message.currentTarget = address ∧ evm.code.size = 0
    · have h' := h
      unfold step stepWith at h'
      dsimp (config := { zeta := false }) only [id] at h'
      simp only [hstop.2, Nat.not_lt_zero, ↓reduceDIte, stopStep, Functor.map, Except.map,
        Except.ok.injEq] at h'
      subst h'
      exact ofStatic (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩)
    have r := T.step h
    cases result with
    | next after => exact conv r hstop
    | child caller message resume =>
      have rc := conv r.1 hstop
      refine ⟨rc, fun child after hres hc => ⟨createsFresh_messageCode_resume h hres rc.1
        (hc.mono (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ h => h.1)), fun hinv plain => ?_⟩⟩
      have hne : evm.message.currentTarget ≠ address := fun heq => hstop ⟨heq, hinv heq⟩
      have pcaller : PlainAccount address caller.state :=
        PlainAccount.of_createsFresh rc.1.1 plain id
      have kept : Keeps caller.state caller.substate child.state child.substate := by
        unfold ChildRelByKind ChildRel at hc
        rcases ht : message.target with _ | target
        · simp only [ht] at hc
          refine hc.2 (fun heq => ?_) pcaller
          -- A creation never goes to the account, since it has a nonce.
          have hd := TransactionState.nonce_eq_zero_of_accountDeployable
            (step_eq_child_deployable h ht)
          rw [heq] at hd
          exact absurd (hd ▸ plain.1) (by decide)
        · simp only [ht] at hc
          refine hc.2.2 (fun heq => ?_) pcaller
          -- CALLCODE and DELEGATECALL run at the account of their sender.
          --
          -- No code there sends them.
          rcases step_eq_child_staticCode h (by simp [ht]) with he | sc
          · exact absurd (he ▸ heq) hne
          · apply Classical.byContradiction
            intro hsize
            exact sc hsize (heq ▸ plain.2.2)
      have context := sameContext_of_step_eq_child h hres
      rw [context.state, context.substate, state_incorporateChild]
      exact ⟨kept.1.trans (r.1.2.2.2 hne).nonce, fun hx =>
        unmarked_incorporateChild (r.1.2.1.2 hne hx) (kept.2 (r.1.2.1.2 hne hx))⟩
  -- The proof is by strong induction on the gas of the message, for calls and creations together.
  have both := processMessage_rel_guarded_byKind (fork := fork) (Meter := Meter) (R := R)
    (Inv := fun _ => True) (Mcall := Mcall) (Mcreate := Mcreate)
    (fun evm => ofStatic (.refl evm))
    (fun {a b c} hab hbc => ⟨C.trans hab.1 hbc.1, fun hinv plain =>
        have first := hab.2 hinv plain
        have second := hbc.2 (by rw [hab.1.2.1, hab.1.2.2]; exact hinv)
          (PlainAccount.of_createsFresh hab.1.1 plain id)
        ⟨second.1.trans first.1, fun hx => second.2 (first.2 hx)⟩⟩)
    (fun _ _ => trivial)
    (fun evm error _ => ofStatic (staticStep_exceptionalHalt evm error))
    steps
    (fun _ _ => ofStatic (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩))
    (fun h _ => ofStatic (staticStep_runPrecompile h))
    (fun {_ state _ substate _ _ ended} hentry hrun => by
      have hr := hrun trivial
      refine ⟨createsFresh_rollbackOnError hentry hr.1.1,
        (message_rollbackOnError state ended).trans hr.1.2.1, fun hinv plain => ?_⟩
      have run := hr.2 hinv (PlainAccount.of_createsFresh (createsFresh_entered hentry) plain id)
      refine ⟨?_, fun hx => ?_⟩
      -- A rollback restores the account as it was before the message.
      · rcases rollbackOnError_cases state ended with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
        · have hblock := ((createsFresh_entered hentry).trans hr.1.1 fun _ h => h.elim).blockState
          unfold TransactionState.getAccount
          rw [TransactionState.getAccountOptional_restoreTxState hblock]
        · exact run.1.trans (nonce_entered hentry)
      · rw [(createdAccounts_rollbackOnError state ended).2]
        refine run.2 ?_
        rcases hentry with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
        · exact hx
        · exact hx)
    (fun guard hp hm hd => by
      refine ⟨createsFresh_depositCode guard hp hm.1 (congrArg (·.currentTarget) hm.2.1) hd,
        fun hne plain => ?_⟩
      have prepared := createsFresh_prepareCreation guard hp
      have run := hm.2.2 (fun heq => absurd heq hne)
        (PlainAccount.of_createsFresh prepared.1 plain (Ne.symm hne))
      have total := run.1.trans (congrArg (·.nonce) (prepared.2 address (Ne.symm hne)))
      refine ⟨?_, fun hx => ?_⟩
      -- A deposit of code restores the state, keeps it, or writes code at the new address.
      · rcases (depositCode_cases hd).2.2 with hs | hs | hs
        · rw [hs]
          unfold TransactionState.getAccount
          rw [TransactionState.getAccountOptional_restoreTxState
            (hm.1.blockState.trans prepared.1.blockState)]
        · rw [hs]
          exact total
        · refine (congrArg (·.nonce)
            ((TransactionState.sameOutside_setCode hs).getAccount_eq ?_)).trans total
          rw [hm.2.1]
          simpa using Ne.symm hne
      · rw [(createdAccounts_depositCode hd).2]
        exact run.2 hx)
    n
  exact ⟨fun message state substate meter held hn ended h =>
      (both.1 message state substate meter held hn ended h).2.2,
    fun message state substate meter held hn ended h guard =>
      (both.2 message state substate meter held hn ended h guard).2⟩

/-- A call never marks a plain account for deletion, unless it runs code there.

It must run no code when its current target is that account.

That holds at every fork, whether or not the call ends with an error. -/
theorem unmarked_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended} {address : Address}
    (h : processMessage fork message state substate meter held = .ok ended)
    (empty : message.currentTarget = address → message.code.size = 0)
    (plain : PlainAccount address state) (unmarked : address ∉ substate.accountsToDelete) :
    address ∉ ended.val.substate.accountsToDelete :=
  ((plainAccount_processMessage_induction address message.gas).1 message state substate meter held
    rfl ended h empty plain).2 unmarked

/-- A creation never marks a plain account for deletion, unless it goes to that account.

That holds at every fork, whether or not the creation ends with an error. -/
theorem unmarked_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended} {address : Address}
    -- The nonce of the new address is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (ne : message.currentTarget ≠ address) (plain : PlainAccount address state)
    (unmarked : address ∉ substate.accountsToDelete) :
    address ∉ ended.val.substate.accountsToDelete :=
  ((plainAccount_processMessage_induction address message.gas).2 message state substate meter held
    rfl ended h guard ne plain).2 unmarked

/-- A call keeps the nonce of a plain account, unless it runs code there.

That holds at every fork, whether or not the call ends with an error. -/
theorem nonce_processMessage_of_plainAccount [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended} {address : Address}
    -- The call runs to the frame `ended`, which may have halted with an error.
    (h : processMessage fork message state substate meter held = .ok ended)
    -- A call must run no code when its current target is the account.
    (empty : message.currentTarget = address → message.code.size = 0)
    -- The account is plain at the start.
    (plain : PlainAccount address state) :
    -- The account keeps its nonce.
    (ended.val.state.getAccount address).nonce = (state.getAccount address).nonce :=
  ((plainAccount_processMessage_induction address message.gas).1 message state substate meter held
    rfl ended h empty plain).1

/-- A creation keeps the nonce of a plain account, unless it goes to that account.

That holds at every fork, whether or not the creation ends with an error. -/
theorem nonce_processCreateMessage_of_plainAccount [LawfulGasMeter Meter]
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended} {address : Address}
    -- The nonce of the new address is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The creation runs to the frame `ended`, which may have halted with an error.
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    -- The creation does not go to the account.
    (ne : message.currentTarget ≠ address)
    -- The account is plain at the start.
    (plain : PlainAccount address state) :
    -- The account keeps its nonce.
    (ended.val.state.getAccount address).nonce = (state.getAccount address).nonce :=
  ((plainAccount_processMessage_induction address message.gas).2 message state substate meter held
    rfl ended h guard ne plain).1

end EthLib.Execution.Evm
