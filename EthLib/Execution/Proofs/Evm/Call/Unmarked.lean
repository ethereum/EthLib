module

public import EthLib.Execution.Proofs.Evm.Call.Fresh

/-!
# Proofs: a message never marks for deletion an account with a nonce above 0 and no code

Only a frame that runs code at an account can mark it for deletion.

Take an account with a nonce above 0, no code, and not created in its transaction.

No frame that runs code has it as its current target, so no message marks it.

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
  sstore _ _ _ _ _ _ := ⟨id, fun _ hx => hx⟩
  tstore _ _ _ := ⟨id, fun _ hx => hx⟩
  vouch _ _ _ := ⟨id, fun _ hx => hx⟩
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
  selfDelegate _ evm delegate _ _ _ _ := by
    obtain ⟨_, e⟩ := selfDelegateState_eq evm.state evm.message.currentTarget delegate
    rw [e]
    exact ⟨id, fun _ hx => hx⟩
  incorporate h := ⟨fun hne => by rw [message_incorporateChild]; exact hne,
    fun hne hx => unmarked_incorporateChild hx (h.2 hne hx)⟩

/-- Every message that returns a frame keeps a plain account unmarked, unless it runs code there. -/
theorem unmarked_processMessage_induction [LawfulGasMeter Meter] (address : Address) (n : Nat) :
    -- At any fork, every call from a message, a state, a substate and a meter meets the rest.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message, and that gas is `n`.
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call runs to the frame `ended`, which may have halted with an error.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- A call that runs code has a target that holds code or that the transaction created.
        (message.code.size ≠ 0 → CodeOrCreated state message.currentTarget) →
        -- A call must run no code when its current target is `address`.
        (message.currentTarget = address → message.code.size = 0) →
          -- The account at `address` must be plain in the state that the message starts from.
          PlainAccount address state →
          -- If `address` is not marked at the start, it is not marked at the end.
          address ∉ substate.accountsToDelete →
            address ∉ ended.val.substate.accountsToDelete) ∧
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
          -- If `address` is not marked at the start, it is not marked at the end.
          address ∉ substate.accountsToDelete →
            address ∉ ended.val.substate.accountsToDelete) := by
  have C := (stepRules_createsFresh (fork := fork) (Meter := Meter)).and stepRules_messageCode
  have T := C.and (stepRules_unmarked address)
  -- Both halves need the first frame to run code only where code is or was created.
  let R : Evm fork Meter → Evm fork Meter → Prop := fun a b =>
    (b.message = a.message ∧ b.code = a.code ∧
      (CodeAtCodeOrCreated a → CreatesFresh (fun _ => False) a.state b.state)) ∧
      (CodeAtCodeOrCreated a → (a.message.currentTarget = address → a.code.size = 0) →
        -- The account at `address` must be plain in the state that the message starts from.
        PlainAccount address a.state →
          address ∉ a.substate.accountsToDelete → address ∉ b.substate.accountsToDelete)
  have ofStatic : ∀ {a b : Evm fork Meter}, StaticStep a b → R a b := fun h =>
    ⟨⟨h.message, h.code, fun _ => createsFresh_of_staticStep h⟩, fun _ _ _ hx => h.toDelete ▸ hx⟩
  have keeps : ∀ {a b : Evm fork Meter}, CodeAtCodeOrCreated a → R a b →
      CodeAtCodeOrCreated b := fun ha hab hs => by
    rw [hab.1.1]
    exact (ha (hab.1.2.1 ▸ hs)).of_createsFresh (hab.1.2.2 ha) id
  -- A call returns its message, and keeps the account unmarked, as the theorem says.
  let Mcall0 : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop :=
    fun message state substate _ ended =>
      CreatesFresh (fun _ => False) state ended.state ∧ ended.message = message ∧
        ((message.currentTarget = address → message.code.size = 0) → PlainAccount address state →
          address ∉ substate.accountsToDelete → address ∉ ended.substate.accountsToDelete)
  let Mcall : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop :=
    fun message state substate meter ended =>
      (message.code.size ≠ 0 → CodeOrCreated state message.currentTarget) →
        Mcall0 message state substate meter ended
  let Mcreate : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop :=
    fun message state substate _ ended =>
      CreatesFresh (· = message.currentTarget) state ended.state ∧
        (message.currentTarget ≠ address → PlainAccount address state →
          address ∉ substate.accountsToDelete → address ∉ ended.substate.accountsToDelete)
  have steps : ∀ {evm : Evm fork Meter} {result : StepResult fork Meter},
      CodeAtCodeOrCreated evm → step fork evm = .ok result →
        StepResult.Keeps R (ChildRelByKind Mcall Mcreate) evm result := by
    intro evm result hinv h
    -- A frame without code, such as a call to the account, stops at once.
    by_cases hsize : evm.code.size = 0
    · have h' := h
      unfold step stepWith at h'
      dsimp (config := { zeta := false }) only [id] at h'
      simp only [hsize, Nat.not_lt_zero, ↓reduceDIte, stopStep, Functor.map, Except.map,
        Except.ok.injEq] at h'
      subst h'
      exact ofStatic (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩)
    have home := hinv hsize
    -- APPROVE keeps the message and the code, and marks nothing for deletion.
    have r := T.step_of_approve (fun _ ha => ⟨⟨⟨(approveStep_eq_ok ha).2.1,
      fun _ => createsFresh_approveStep ha⟩,
      (approveStep_eq_ok ha).2.1, (approveStep_eq_ok ha).2.2.1⟩,
      fun hne => (approveStep_eq_ok ha).2.1 ▸ hne,
      fun _ hx => by rw [(approveStep_writes ha).1]; exact hx⟩) h
    have conv : ∀ {b : Evm fork Meter},
        ((b.message = evm.message ∧ (CodeOrCreated evm.state evm.message.currentTarget →
          CreatesFresh (fun _ => False) evm.state b.state)) ∧
          b.message = evm.message ∧ b.code = evm.code) ∧
          ((evm.message.currentTarget ≠ address → b.message.currentTarget ≠ address) ∧
            (evm.message.currentTarget ≠ address → address ∉ evm.substate.accountsToDelete →
              address ∉ b.substate.accountsToDelete)) → R evm b :=
      fun t => ⟨⟨t.1.2.1, t.1.2.2, fun _ => t.1.1.2 home⟩,
        fun _ hinv' _ hx => t.2.2 (fun heq => hsize (hinv' heq)) hx⟩
    cases result with
    | next after => exact conv r
    | child caller message resume =>
      have rc := conv r.1
      have hcf : CreatesFresh (fun _ => False) evm.state caller.state := r.1.1.1.2 home
      refine ⟨rc, fun child after hres hc0 => ?_⟩
      -- The call that the step sends runs code only where code is or was created.
      have hc : ChildRelByKind Mcall0 Mcreate caller message child := by
        unfold ChildRelByKind ChildRel at hc0 ⊢
        rcases ht : message.target with _ | target
        · simp only [ht] at hc0 ⊢
          exact hc0
        · simp only [ht] at hc0 ⊢
          exact hc0 (codeOrCreated_of_step_child hinv h hcf (by simp [ht]))
      obtain ⟨hf, hm, hcode⟩ := createsFresh_messageCode_resume h hres ⟨hcf, rc.1.1, rc.1.2.1⟩
        (hc.mono (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ h => h.1))
      refine ⟨⟨hm, hcode, fun _ => hf⟩, fun _ hinv' plain hx => ?_⟩
      have hne : evm.message.currentTarget ≠ address := fun heq => hsize (hinv' heq)
      have hcaller : address ∉ caller.substate.accountsToDelete := r.1.2.2 hne hx
      -- The account at `address` must be plain in the state that the creation starts from.
      have pcaller : PlainAccount address caller.state :=
        PlainAccount.of_createsFresh hcf plain id
      rw [(sameContext_of_step_eq_child h hres).substate]
      refine unmarked_incorporateChild hcaller ?_
      unfold ChildRelByKind ChildRel at hc
      rcases ht : message.target with _ | target
      · simp only [ht] at hc
        refine hc.2 (fun heq => ?_) pcaller hcaller
        -- A creation never goes to the account, since it has a nonce.
        have hd := TransactionState.nonce_eq_zero_of_accountDeployable
          (step_eq_child_deployable h ht)
        rw [heq] at hd
        exact absurd (hd ▸ plain.1) (by decide)
      · simp only [ht] at hc
        refine hc.2.2 (fun heq => ?_) pcaller hcaller
        -- CALLCODE and DELEGATECALL run at the account of their sender.
        -- No code there sends them.
        rcases step_eq_child_staticCode h (by simp [ht]) with he | sc
        · exact absurd (he ▸ heq) hne
        · apply Classical.byContradiction
          intro hsize
          exact sc hsize (heq ▸ plain.2.2)
  -- The proof is by strong induction on the gas of the message, for calls and creations together.
  have both := processMessage_rel_guarded_byKind (fork := fork) (Meter := Meter) (R := R)
    (Inv := CodeAtCodeOrCreated) (Mcall := Mcall) (Mcreate := Mcreate)
    (fun evm => ofStatic (.refl evm))
    (fun {a b c} hab hbc => ⟨⟨hbc.1.1.trans hab.1.1, hbc.1.2.1.trans hab.1.2.1, fun ha =>
        (hab.1.2.2 ha).trans (hbc.1.2.2 (keeps ha hab)) fun _ h => h.elim⟩,
      fun ha hinv plain hx =>
        hbc.2 (keeps ha hab) (by rw [hab.1.1, hab.1.2.1]; exact hinv)
          (PlainAccount.of_createsFresh (hab.1.2.2 ha) plain id) (hab.2 ha hinv plain hx)⟩)
    keeps
    (fun evm error _ => ofStatic (staticStep_exceptionalHalt evm error))
    steps
    (fun _ _ => ofStatic (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩))
    (fun h _ => ofStatic (staticStep_runPrecompile h))
    (fun {_ state _ substate _ _ ended} hentry hrun home => by
      -- The frame starts from the state that the message enters, which keeps the account.
      have hstart := fun hs => (home hs).of_createsFresh (createsFresh_entered hentry) id
      have hr := hrun hstart
      refine ⟨createsFresh_rollbackOnError hentry (hr.1.2.2 hstart),
        (message_rollbackOnError state ended).trans hr.1.1, fun hinv plain hx => ?_⟩
      rw [(createdAccounts_rollbackOnError state ended).2]
      refine hr.2 hstart hinv
        (PlainAccount.of_createsFresh (createsFresh_entered hentry) plain id) ?_
      rcases hentry with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
      · exact hx
      · exact hx)
    (fun guard hp hm hd => by
      -- Init code runs at the address of the creation, which the preparation created.
      have hm := hm fun _ => .inr (mem_createdAccounts_prepareCreation hp)
      refine ⟨createsFresh_depositCode guard hp hm.1 (congrArg (·.currentTarget) hm.2.1) hd,
        fun hne plain hx => ?_⟩
      rw [(createdAccounts_depositCode hd).2]
      exact hm.2.2 (fun heq => absurd heq hne)
        (PlainAccount.of_createsFresh (createsFresh_prepareCreation guard hp).1 plain
          (Ne.symm hne)) hx)
    n
  exact ⟨fun message state substate meter held hn ended h home =>
      (both.1 message state substate meter held hn ended h home).2.2,
    fun message state substate meter held hn ended h guard =>
      (both.2 message state substate meter held hn ended h guard).2⟩

/-- A call never marks a plain account for deletion, unless it runs code there.

It must run no code when its current target is that account.

A call that runs code must run it at an account that holds code or was created.

That holds at every fork, whether or not the call ends with an error. -/
theorem unmarked_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended} {address : Address}
    (h : processMessage fork message state substate meter held = .ok ended)
    (home : message.code.size ≠ 0 → CodeOrCreated state message.currentTarget)
    (empty : message.currentTarget = address → message.code.size = 0)
    (plain : PlainAccount address state) (unmarked : address ∉ substate.accountsToDelete) :
    address ∉ ended.val.substate.accountsToDelete :=
  (unmarked_processMessage_induction address message.gas).1 message state substate meter held rfl
    ended h home empty plain unmarked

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
  (unmarked_processMessage_induction address message.gas).2 message state substate meter held rfl
    ended h guard ne plain unmarked

end EthLib.Execution.Evm
