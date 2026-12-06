module

public import EthLib.Execution.Proofs.Evm.Call.Noninterference
public import EthLib.Execution.Proofs.Evm.Call.CodeOrigin
public import EthLib.Execution.Proofs.Evm.Call.ReadsGrow
public import EthLib.Execution.Proofs.Evm.Call.ToDelete
public import EthLib.Execution.Proofs.Evm.Call.WritesRead

/-!
# Proofs: a message depends only on what it records

Run the same message on two states that agree on three sets of accounts, slots and code hashes.

When the first run ends with every read in the sets, the second ends in an agreeing frame.

The two frames differ only in their states, and both carry the same tracker.

The sets play the part of a block access list in [EIP-7928, Scope and Inclusion][bal].

[bal]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#scope-and-inclusion
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Hash32)
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.State.TransactionState (AgreesOn)

variable {fork : Base.Fork} {Meter : Type} [GasMeter Meter]

/-- Sets that hold, for each account in the account set, what the block says of it.

The code set holds its code hash in the block. -/
structure CoversBlock (block : BlockState) (account : Address → Prop)
    (code : Hash32 → Prop) : Prop where
  /-- The code hash in the block of each account in the account set is in the code set. -/
  code : ∀ address, account address →
    code ((TransactionState.ofBlock block).getAccount address).codeHash

/-- The read and written accounts, slots and code hashes of a transaction cover its block. -/
theorem CoversBlock.ofTracker (block : BlockState) (endState : TransactionState) :
    CoversBlock block (TransactionState.accessedAccount endState)
      (TransactionState.accessedCode block endState) :=
  ⟨fun address h => ⟨address, h, rfl⟩⟩

/-! ## A caller always has room to resume -/

section Room

open EthLib.Base (U256)

omit [GasMeter Meter] in
/-- A pop leaves one word fewer on the stack. -/
private theorem length_popWord {evm after : Evm fork Meter} {x : U256}
    (h : popWord evm = .ok (x, after)) : after.stack.val.length + 1 = evm.stack.val.length := by
  rw [(popWord_eq_ok h).1, List.length_cons]

omit [GasMeter Meter] in
/-- An access to an address keeps the stack. -/
private theorem stack_accessAddress (evm : Evm fork Meter) (address : Address) :
    (accessAddress evm address).2.stack = evm.stack := by
  obtain ⟨_, h⟩ := accessAddress_snd evm address
  rw [h]

/-- A charge keeps the stack. -/
private theorem stack_chargeGas {evm after : Evm fork Meter} {cost : Nat}
    (h : chargeGas evm cost = .ok after) : after.stack = evm.stack := by
  obtain ⟨_, -, rfl⟩ := chargeGas_eq_ok_iff_charge.mp h
  rfl

/-- A charge of state gas keeps the stack. -/
private theorem stack_chargeStateGas {evm after : Evm fork Meter} {cost : Nat}
    (h : chargeStateGas evm cost = .ok after) : after.stack = evm.stack := by
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  rfl

/-- The access to a delegate keeps the stack. -/
private theorem stack_accessDelegation {evm after : Evm fork Meter} {address : Address}
    {known : Nat} {callee : Callee} (h : accessDelegation evm address known = .ok (callee, after)) :
    after.stack = evm.stack := by
  obtain ⟨code, -, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact stack_accessAddress _ _
  · cases h
    rfl

/-- The payment of a call keeps the stack. -/
private theorem stack_payCall {kind : CallKind} {call : CallOperands}
    {memoryCost extraGas newAccount subCall : Nat} {evm after : Evm fork Meter}
    (h : payCall kind call memoryCost extraGas newAccount evm = .ok (subCall, after)) :
    after.stack = evm.stack := by
  rw [payCall_eq] at h
  split at h
  · obtain ⟨e1, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact (stack_chargeGas h3).trans ((stack_chargeStateGas h2).trans (stack_chargeGas h1))
  · obtain ⟨e1, h1, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact stack_chargeGas h1

/-- The frame that a step leaves to send a message holds fewer words than the frame before. -/
private def ShortCaller (evm : Evm fork Meter) : StepResult fork Meter → Prop
  | .next _ => True
  | .child caller _ _ => caller.stack.val.length < evm.stack.val.length

/-- The end of a call sends a message from a frame with the stack it starts from. -/
private theorem shortCaller_finishCall {kind : CallKind} {call : CallOperands}
    {callee : Callee} {subCall newAccount expandBy : Nat} {evm before : Evm fork Meter}
    {result : StepResult fork Meter}
    (hlt : evm.stack.val.length < before.stack.val.length)
    (h : finishCall kind call callee subCall newAccount expandBy evm = .ok result) :
    ShortCaller before result := by
  unfold Evm.finishCall finishCallUsing at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · obtain ⟨after, -, rfl⟩ := Base.map_ok_iff.mp h
    trivial
  · unfold Evm.genericCall at h
    split at h
    · obtain ⟨after, -, rfl⟩ := Base.map_ok_iff.mp h
      trivial
    · cases h
      exact hlt

omit [GasMeter Meter] in
/-- The pops of a call take at least one word. -/
private theorem length_popCallOperands {kind : CallKind} {evm after : Evm fork Meter}
    {call : CallOperands} (h : popCallOperands kind evm = .ok (call, after)) :
    after.stack.val.length < evm.stack.val.length := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e6⟩, h6, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e7⟩, h7, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have l3 : e3.stack.val.length ≤ e2.stack.val.length := by
    unfold popCallValue at h3
    split at h3
    · exact Nat.le_of_lt_succ (Nat.lt_succ_of_le (by have := length_popWord h3; omega))
    · cases h3
      exact Nat.le_refl _
  have := length_popWord h1
  have := length_popWord h2
  have := length_popWord h4
  have := length_popWord h5
  have := length_popWord h6
  have := length_popWord h7
  omega

/-- A call sends its message from a frame that holds fewer words. -/
private theorem shortCaller_callStep {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : callStep kind evm = .ok result) :
    ShortCaller evm result := by
  rw [Evm.callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  have l1 := length_popCallOperands h1
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  let e2 := (accessAddress e1 call.address).2
  have s2 : e2.stack = e1.stack := stack_accessAddress e1 call.address
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨⟨callee, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
    have s4 := stack_accessDelegation h4
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    · obtain ⟨⟨subCall, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
      refine shortCaller_finishCall ?_ h
      rw [stack_payCall h5, s4]
      change e2.stack.val.length < _
      rw [s2]
      exact l1
    · trivial
  · trivial

/-- A launch of a creation sends its message from a frame with the stack it starts from. -/
private theorem shortCaller_launchCreate {evm before : Evm fork Meter} {value : U256}
    {initCode : ByteArray} {salt : Option U256} {result : StepResult fork Meter}
    (hlt : evm.stack.val.length < before.stack.val.length)
    (h : launchCreate evm value initCode salt = .ok result) : ShortCaller before result := by
  unfold Evm.launchCreate launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨after, -, rfl⟩ := Base.map_ok_iff.mp h
    trivial
  obtain ⟨address, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with hr | ⟨e, rfl⟩
  · obtain ⟨e1, h1, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨e2, h2, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨state, -, hr⟩ := Base.bind_ok_iff.mp hr
    split at hr
    · cases hr
      change e2.stack.val.length < _
      rw [stack_chargeGas h2, stack_chargeStateGas h1]
      change (accessAddress _ address).2.stack.val.length < _
      rw [stack_accessAddress]
      exact hlt
    · obtain ⟨e3, -, hr⟩ := Base.bind_ok_iff.mp hr
      cases hr
      trivial
  · trivial

/-- CREATE and CREATE2 send their message from a frame that holds fewer words. -/
private theorem shortCaller_createStep {create2 : Bool} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : createStep create2 evm = .ok result) :
    ShortCaller evm result := by
  unfold createStep createStepUsing at h
  by_cases hs : fork ≥ .glamsterdam ∧ evm.message.isStatic = true
  · simp [hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at h
  obtain ⟨⟨value, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨start, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨size, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨salt, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨paid, h5, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨word, -, s4⟩, -, -⟩ := popSalt_eq_ok h4
  obtain ⟨-, -, hlaunch⟩ := genericCreate_eq_ok h
  refine shortCaller_launchCreate ?_ hlaunch
  have s5 : paid.stack = e4.stack := by
    obtain ⟨e, he, hr⟩ := Base.bind_ok_iff.mp h5
    cases hr
    have := stack_chargeGas he
    exact this
  have l4 : e4.stack.val.length ≤ e3.stack.val.length := by
    rw [s4, List.length_append]
    exact Nat.le_add_left _ _
  have := length_popWord h1
  have := length_popWord h2
  have := length_popWord h3
  rw [s5]
  omega

/-- An instruction that may send a message sends it from a frame that holds fewer words. -/
private theorem shortCaller_messageInstruction {op : Op}
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (hrun : messageInstruction fork op = some run)
    (h : run evm = .ok result) : ShortCaller evm result := by
  unfold Evm.messageInstruction at hrun
  cases hc : callInstruction (Meter := Meter) fork op with
  | some call =>
    simp only [hc, HOrElse.hOrElse, OrElse.orElse, Option.orElse, Option.some.injEq] at hrun
    subst hrun
    cases op <;> simp only [callInstruction, callInstructionFor,
      Option.some.injEq, reduceCtorEq] at hc
    all_goals first
      | (subst hc; exact shortCaller_callStep h)
      | (split at hc
         · simp only [Option.some.injEq] at hc
           subst hc
           exact shortCaller_callStep h
         · cases hc)
  | none =>
    simp only [hc, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hrun
    cases op <;> simp only [createInstruction, Option.some.injEq, reduceCtorEq] at hrun
    all_goals first
      | (subst hrun; exact shortCaller_createStep h)
      | (split at hrun
         · simp only [Option.some.injEq] at hrun
           subst hrun
           exact shortCaller_createStep h
         · cases hrun)

/-- Every step sends its message from a frame that holds fewer words. -/
private theorem shortCaller_step {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) : ShortCaller evm result := by
  unfold Evm.step Evm.stepWith at h
  dsimp (config := { zeta := false }) only [id] at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      split at h
      · cases hr : ‹Evm fork Meter → Except EvmError (Evm fork Meter)› evm with
        | error => simp [hr, Functor.map, Except.map] at h
        | ok after =>
          simp only [hr, Functor.map, Except.map, Except.ok.injEq] at h
          subst h
          trivial
      · split at h
        · rename_i hcall
          exact shortCaller_messageInstruction hcall h
        · cases h
  · simp only [stopStep, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    trivial

omit [GasMeter Meter] in
/-- A push onto a stack with room never fails. -/
private theorem pushWord_ne_error {evm : Evm fork Meter} {x : U256} {e : EvmError}
    (hne : evm.stack.val.length ≠ STACK_LIMIT) : pushWord evm x ≠ .error e := by
  intro h
  rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
  · exact hne (Stack.push_eq_error_iff.mp h).1
  · cases h

/-- A caller resumes from every frame that ends the message it sends, with room on its stack. -/
private theorem resume_ne_error {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) (child : Evm fork Meter)
    (e : EvmError) : resume child ≠ .error e := by
  have hne : caller.stack.val.length ≠ STACK_LIMIT :=
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (shortCaller_step h) evm.stack.property)
  have hinc : (incorporateChild fork caller child).stack = caller.stack := by
    unfold incorporateChild
    split <;> rfl
  intro hres
  rcases step_eq_child_resume h with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · unfold resumeCall at hres
    rcases Base.bind_eq_error hres with hp | ⟨_, -, hk⟩
    · refine pushWord_ne_error ?_ hp
      split <;> exact hinc ▸ hne
    · cases hk
  · unfold resumeCreate at hres
    rcases Base.bind_eq_error hres with hp | ⟨_, -, hk⟩
    · refine pushWord_ne_error ?_ hp
      split <;> exact hinc ▸ hne
    · cases hk

end Room

/-! ## What the first run keeps -/

section Kept

/-- The second frame keeps the reads and the origin of the code hashes. -/
private def Kept (a b : Evm fork Meter) : Prop :=
  a.state.ReadsLe b.state ∧ KeepsCodeOrigin fork a.state b.state

/-- Each write of a step keeps the reads and the origin of the code hashes. -/
private theorem stepRules_kept : StepRules fork (Kept (fork := fork) (Meter := Meter)) :=
  stepRules_readsLe.and stepRules_keepsCodeOrigin

/-- A step keeps the reads, the origin of the code hashes and the message. -/
private def KeptStep (a b : Evm fork Meter) : Prop :=
  Kept a b ∧ b.message = a.message

/-- A step keeps what a run keeps, and its message, when each child keeps what its caller has. -/
private theorem step_keptStep {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) :
    result.Keeps KeptStep (fun caller _ child => Kept caller child) evm := by
  have r := (stepRules_kept.and stepRules_messageCode).step_of_approve (fun _ ha =>
    ⟨⟨readsLe_approveStep ha, keepsCodeOrigin_approveStep ha⟩, (approveStep_eq_ok ha).2.1,
      (approveStep_eq_ok ha).2.2.1⟩) h
  cases result with
  | next after => exact ⟨r.1, r.2.1⟩
  | child caller message resume =>
    refine ⟨⟨r.1.1, r.1.2.1⟩, fun child after hres hc => ?_⟩
    have same := sameContext_of_step_eq_child h hres
    have hk : Kept evm child := stepRules_kept.trans r.1.1 hc
    refine ⟨?_, ?_⟩
    · unfold Kept at hk ⊢
      rw [same.state, state_incorporateChild]
      exact hk
    · rw [same.message, message_incorporateChild]
      exact r.1.2.1

/-- By induction on gas, every call and creation ends with its own message. -/
private theorem processMessage_message [LawfulGasMeter Meter] (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        ended.val.message = message) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        ended.val.message = message) := by
  have T := stepRules_messageCode (fork := fork) (Meter := Meter)
  refine processMessage_rel_byKind
    (R := fun a b : Evm fork Meter => b.message = a.message ∧ b.code = a.code)
    (Inv := fun _ => True) (Mcall := fun message _ _ _ ended => ended.message = message)
    (Mcreate := fun message _ _ _ ended => ended.message = message) T.refl T.trans
    (fun _ _ => trivial) (fun _ _ _ => ⟨rfl, rfl⟩) ?_ (fun _ _ => ⟨rfl, rfl⟩)
    (fun h _ => ⟨(staticStep_runPrecompile h).message, (staticStep_runPrecompile h).code⟩)
    (fun _ hrun => (message_rollbackOnError _ _).trans (hrun trivial).1)
    (fun _ hm hd => (message_depositCode hd).trans hm) n
  intro evm result _ h
  have r := StepRules.step_keepsMessageCode h
  cases result with
  | next after => exact r
  | child caller message resume =>
    refine ⟨r.1, fun child after hres _ => ?_⟩
    have same := sameContext_of_step_eq_child h hres
    exact ⟨same.message.trans ((message_incorporateChild _ _).trans r.1.1),
      same.code.trans ((code_incorporateChild _ _).trans r.1.2)⟩

end Kept

/-! ## The parts of a message on two agreeing states -/

section Parts

open EthLib.Base (ExceptRel)
open EthLib.Execution.State.TransactionState (SameTracker)

variable {account : Address → Prop} {slot : Address → Bytes32 → Prop}
  {code : Hash32 → Prop}

/-- A state with fewer reads than one whose reads are in the sets has its reads in the sets. -/
theorem ReadsIn.of_readsLe {tx tx' : TransactionState} (h : tx.ReadsLe tx')
    (hr : ReadsIn account slot tx') : ReadsIn account slot tx :=
  ⟨fun a ha => hr.account a (h.accountReads a ha),
    fun a k hk => hr.slot a k (h.storageReads a k hk)⟩

/-- With code hashes from the block or writes, each covered account has its hash in the sets.

An adopted hash is that of an account the state read, so the reads must be in the sets. -/
private theorem codesIn_of_codeOrigin {block : BlockState}
    (covers : CoversBlock block account code) {tx : TransactionState}
    (h : CodeOrigin fork block tx) (hreads : ∀ a, a ∈ tx.accountReads → account a) :
    CodesIn account code tx := fun a ha => by
  rcases h a with he | hw | heq | ⟨-, source, hs, heq⟩
  · exact .inl he
  · exact .inr (.inl hw)
  · rw [heq]
    exact .inr (.inr (covers.code a ha))
  · rw [heq]
    exact .inr (.inr (covers.code source (hreads source hs)))

/-- Rollbacks to snapshots with the same tracker keep agreeing frames. -/
private theorem rollbackOnError_agrees {state other : TransactionState}
    (hs : SameTracker state other) {a b : Evm fork Meter}
    (h : FrameAgrees account slot code a b) :
    FrameAgrees account slot code (rollbackOnError state a)
      (rollbackOnError other b) := by
  obtain ⟨s, rfl⟩ : ∃ s, b = { a with state := s } := ⟨_, h.rest⟩
  unfold rollbackOnError
  dsimp only
  split
  · exact ⟨rfl, h.state.restoreTxState hs⟩
  · exact h

/-- The start states of a message agree on agreeing states, when its account is in the sets. -/
private theorem startState_agrees {message : Message fork} {state other : TransactionState}
    (h : AgreesOn account slot code state other)
    (hacc : account message.currentTarget) :
    AgreesOn account slot code (startState fork message state)
      (startState fork message other) := by
  unfold startState
  split
  · exact h.touchAccount (.inr hacc)
  · exact h

/-- A move of ether reads its sender. -/
private theorem mem_reads_moveEther {tx tx' : TransactionState} {sender recipient : Address}
    {amount : Base.U256} (h : tx.moveEther fork sender recipient amount = .ok tx') :
    sender ∈ tx'.accountReads := by
  obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, _, hacc1, -⟩ := TransactionState.reads_modifyState h1
  obtain ⟨_, _, hacc2, -⟩ := TransactionState.reads_modifyState h2
  rw [hacc2, hacc1]
  exact Std.ExtTreeSet.mem_insert.mpr (.inr Std.ExtTreeSet.mem_insert_self)

/-- The preparations of a creation agree on agreeing states, when its address is in the sets. -/
private theorem prepareCreation_agrees {state other : TransactionState}
    (h : AgreesOn account slot code state other) {address : Address}
    (ha : account address) :
    ExceptRel (AgreesOn account slot code) (prepareCreation fork state address)
      (prepareCreation fork other address) := by
  unfold prepareCreation
  dsimp only
  have hw := (h.destroyStorage address).markAccountCreated address
  split
  · exact (hw.incrementNonce fork (.inr ha)).mapError _
  · exact hw

/-- The deposits of code from agreeing frames agree, when the new address is in the sets.

An adopted code hash of the new address must be in the sets too.

The deposit reads its code. -/
private theorem depositCode_agrees {state other : TransactionState}
    (hs : SameTracker state other) {a b after : Evm fork Meter}
    (h : FrameAgrees account slot code a b) (ha : account a.message.currentTarget)
    (hcodes : CodesIn account code a.state)
    (hd : depositCode fork state a = .ok after) :
    ∃ after', depositCode fork other b = .ok after' ∧
      FrameAgrees account slot code after after' := by
  obtain ⟨s, rfl⟩ : ∃ s, b = { a with state := s } := ⟨_, h.rest⟩
  have hst : AgreesOn account slot code a.state s := h.state
  unfold depositCode at hd ⊢
  dsimp only at hd ⊢
  split at hd
  · cases hd
    rw [ite_eq_left_of_eq_true _ _ (eq_true ‹_›)]
    exact ⟨_, rfl, rfl, hst.restoreTxState hs⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false ‹_›)]
  -- Both frames see the code hash of the new address, which is in the sets.
  have hacc : s.getAccount a.message.currentTarget = a.state.getAccount a.message.currentTarget :=
    hst.getAccount_eq (.inr ha)
  -- An account whose init code adopted code keeps the state, by EIP-8298.
  split at hd
  · rename_i hadopt
    obtain ⟨c, hc, hd⟩ := Base.bind_ok_iff.mp hd
    cases hd
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show fork ≥ .hegota ∧
      (s.getAccount a.message.currentTarget).codeHash ≠ State.EMPTY_CODE_HASH by
        rw [hacc]; exact hadopt))]
    -- Both read the adopted code under one hash in the sets.
    have hsame : s.getCode (s.getAccount a.message.currentTarget).codeHash =
        a.state.getCode (a.state.getAccount a.message.currentTarget).codeHash := by
      rw [hacc]
      exact hst.getCode_eq (hcodes _ ha)
    refine ⟨{ a with state := s, output := c }, ?_, rfl, hst⟩
    rw [hsame, hc]
    rfl
  rename_i hadopt
  rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬(fork ≥ .hegota ∧
    (s.getAccount a.message.currentTarget).codeHash ≠ State.EMPTY_CODE_HASH) by
      rw [hacc]; exact hadopt))]
  split at hd
  · cases hd
    rw [ite_eq_left_of_eq_true _ _ (eq_true ‹_›)]
    exact ⟨_, rfl, rfl, hst.restoreTxState hs⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false ‹_›)]
  split at hd
  · cases hd
    rw [ite_eq_left_of_eq_true _ _ (eq_true ‹_›)]
    exact ⟨_, rfl, rfl, hst.restoreTxState hs⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false ‹_›)]
  split at hd
  · cases hd
    refine ⟨_, rfl, ?_⟩
    split
    · exact ⟨rfl, hst.restoreTxState hs⟩
    · exact ⟨rfl, hst⟩
  · split at hd
    · cases hd
      rw [ite_eq_left_of_eq_true _ _ (eq_true ‹_›)]
      exact ⟨_, rfl, rfl, hst.restoreTxState hs⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false ‹_›)]
    obtain ⟨st, hset, hd⟩ := Base.bind_ok_iff.mp hd
    cases hd
    have hrel := (hst.setCode fork (.inr ha) a.output).mapError EvmError.state
    rw [hset] at hrel
    cases hset' : (s.setCode fork a.message.currentTarget a.output).mapError EvmError.state with
    | error e =>
      rw [hset'] at hrel
      exact absurd hrel id
    | ok st' =>
      rw [hset'] at hrel
      exact ⟨_, rfl, rfl, hrel⟩

/-! ## Two runs of a frame -/

/-- A frame with code hashes from the block or writes, and its account read.

In an assertion frame, every write of its state is read. -/
private def Fit (block : BlockState) (evm : Evm fork Meter) : Prop :=
  CodeOrigin fork block evm.state ∧ evm.message.currentTarget ∈ evm.state.accountReads ∧
    (AssertFrame evm.message.txEnv → WritesRead fork evm.message.txEnv.frame evm.state)

omit [GasMeter Meter] in
/-- A step that keeps what a run keeps, the message and every write read keeps a fit frame fit. -/
private theorem Fit.of_keptStep {block : BlockState} {a b : Evm fork Meter} (h : Fit block a)
    (k : KeptStep a b)
    (hw : WritesRead fork a.message.txEnv.frame a.state →
      WritesRead fork a.message.txEnv.frame b.state) : Fit block b :=
  ⟨h.1.of_keepsCodeOrigin k.1.2, by rw [k.2]; exact k.1.1.accountReads _ h.2.1,
    fun ha => by
      rw [k.2] at ha ⊢
      exact hw (h.2.2 ha)⟩

/-- In an assertion frame from Hegotá, the sets hold every write, when they hold every read. -/
private theorem writesIn_of_writesRead {account : Address → Prop}
    {slot : Address → Bytes32 → Prop} {txEnv : TransactionEnvironment fork}
    {tx : TransactionState} (hfork : .hegota ≤ fork) (w : WritesRead fork txEnv.frame tx)
    (hreads : ReadsIn account slot tx) (hframe : FrameReadsIn account slot txEnv) :
    WritesIn account slot tx := by
  have hp : .paris ≤ fork := Nat.le_trans (by decide) hfork
  refine ⟨fun a ha => hreads.account a (w.account hp a ha), fun a k hk => ?_⟩
  rcases w.slot hp a k hk with hr | ⟨view, hview, rfl, key, hkey, rfl⟩
  · exact hreads.slot a k hr
  · exact (hframe view hview).2.1 key hkey

section Unfold

variable [LawfulGasMeter Meter] {step : Evm fork Meter → Except EvmError (StepResult fork Meter)}
  {decreases : ∀ {evm result}, evm.running = true → step evm = .ok result →
    result.Decreases evm}
  {bound : Nat} {runChild : MessageRunner fork Meter bound} {evm : Evm fork Meter}
  {within : GasMeter.gasHeld evm.gas ≤ bound}

/-- A run whose step fails without aborting halts the frame. -/
private theorem runFrame_of_halt (running : evm.running = true) {e : EvmError}
    (hstep : step evm = .error e) (aborts : e.aborts = false) :
    runFrame step decreases bound runChild evm within = .ok (exceptionalHalt evm e) := by
  rw [runFrame_unfold, dite_eq_left_of_eq_true (eq_true running)]
  split
  · rename_i heq
    rw [hstep] at heq
    cases heq
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [aborts]))]
  all_goals
    rename_i heq
    rw [hstep] at heq
    cases heq

/-- A run whose step gives the next frame goes on from that frame. -/
private theorem runFrame_of_next (running : evm.running = true) {after : Evm fork Meter}
    (hstep : step evm = .ok (.next after)) (within' : GasMeter.gasHeld after.gas ≤ bound) :
    runFrame step decreases bound runChild evm within =
      runFrame step decreases bound runChild after within' := by
  rw [runFrame_unfold, dite_eq_left_of_eq_true (eq_true running)]
  split
  all_goals
    rename_i heq
    rw [hstep] at heq
    cases heq
  rfl

/-- A run whose step sends a message goes on from the frame that resumes after it. -/
private theorem runFrame_of_child (running : evm.running = true) {caller after : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : step evm = .ok (.child caller message resume)) (lt : message.gas < bound)
    {ended : { child : Evm fork Meter // GasMeter.gasHeld child.gas ≤ message.gas }}
    (hran : runChild caller message lt = .ok ended) (resumed : resume ended.val = .ok after)
    (within' : GasMeter.gasHeld after.gas ≤ bound) :
    runFrame step decreases bound runChild evm within =
      runFrame step decreases bound runChild after within' := by
  rw [runFrame_unfold, dite_eq_left_of_eq_true (eq_true running)]
  split
  all_goals
    rename_i heq
    rw [hstep] at heq
    cases heq
  dsimp only
  split
  · rename_i heq
    rw [hran] at heq
    cases heq
  · rename_i heq
    rw [hran] at heq
    cases heq
    split
    · rename_i heq
      rw [resumed] at heq
      cases heq
    · rename_i heq
      rw [resumed] at heq
      cases heq
      rfl

end Unfold

/-- Runs of a frame from agreeing fit frames agree.

The first run must end with its reads in the sets.

In a frame transaction, the sets must hold what APPROVE reads.

In an assertion frame, every write of the state must be read. -/
private theorem runFrame_agrees [LawfulGasMeter Meter] {block : BlockState}
    (covers : CoversBlock block account code) {bound : Nat}
    {runChild : MessageRunner fork Meter bound}
    (ens : RunnerEnsures (fun caller message child => Kept caller child ∧ child.message = message ∧
      (WritesRead fork message.txEnv.frame caller.state →
        WritesRead fork message.txEnv.frame child.state)) runChild)
    (sim : ∀ c1 c2 message lt ended, FrameReadsIn account slot message.txEnv →
      FrameAgrees account slot code c1 c2 →
      CodeOrigin fork block c1.state → message.currentTarget ∈ c1.state.accountReads →
      (AssertFrame message.txEnv → WritesRead fork message.txEnv.frame c1.state) →
      runChild c1 message lt = .ok ended →
      ReadsIn account slot ended.val.state →
      ∃ ended', runChild c2 message lt = .ok ended' ∧
        FrameAgrees account slot code ended.val ended'.val)
    {e1 after : Evm fork Meter} {within : GasMeter.gasHeld e1.gas ≤ bound}
    (h : runFrame (step fork) (step_decreases fork) bound runChild e1 within = .ok after)
    (hframe : FrameReadsIn account slot e1.message.txEnv) :
    ∀ e2 (within' : GasMeter.gasHeld e2.gas ≤ bound),
      FrameAgrees account slot code e1 e2 → Fit block e1 →
      ReadsIn account slot after.state →
      ∃ after', runFrame (step fork) (step_decreases fork) bound runChild e2 within' = .ok after' ∧
        FrameAgrees account slot code after after' := by
  -- Each step of the first run reads only what it records, and a run never drops a read.
  --
  -- So every step of the first run has its reads in the sets, and the two runs move together.
  have kept : ∀ {a b : Evm fork Meter} {w : GasMeter.gasHeld a.gas ≤ bound},
      runFrame (step fork) (step_decreases fork) bound runChild a w = .ok b → Kept a b :=
    fun hrun => stepRules_kept.runFrame_of_approve
      (fun ha => ⟨readsLe_approveStep ha, keepsCodeOrigin_approveStep ha⟩)
      (fun c m lt ended hr => (ens c m lt ended hr).1) hrun
  revert hframe
  revert h
  refine runFrame_induct (motive := fun e1 _ r => r = .ok after →
    FrameReadsIn account slot e1.message.txEnv → ∀ e2 (within' : GasMeter.gasHeld e2.gas ≤ bound),
      FrameAgrees account slot code e1 e2 → Fit block e1 →
      ReadsIn account slot after.state →
      ∃ after', runFrame (step fork) (step_decreases fork) bound runChild e2 within' = .ok after' ∧
        FrameAgrees account slot code after after')
    ?case1 ?case2 ?case3 ?case4 ?case5 ?case6 ?case7 ?case8 e1 within
  all_goals (intros; rename_i h hframe e2 w hagree hfit hreads; revert e2 w hagree hfit hreads)
  case case1 => cases h
  case case4 => cases h
  case case5 => cases h
  case case8 _ _ running =>
    cases h
    intro e2 w hagree _ _
    obtain ⟨s, rfl⟩ : ∃ s, e2 = { after with state := s } := ⟨_, hagree.rest⟩
    refine ⟨_, ?_, hagree⟩
    rw [runFrame_unfold]
    exact dite_eq_right_of_eq_false (eq_false running)
  case case2 evm _ running e hstep aborts =>
    cases h
    intro e2 w hagree hfit hreads
    obtain ⟨s, rfl⟩ : ∃ s, e2 = { evm with state := s } := ⟨_, hagree.rest⟩
    have aborts' : e.aborts = false := Bool.eq_false_iff.mpr aborts
    obtain ⟨herr, -⟩ := step_agrees hframe
      (fun ha hh => writesIn_of_writesRead hh (hfit.2.2 ha) hreads hframe) hagree
      (codesIn_of_codeOrigin covers hfit.1 fun _ ha => hreads.account _ ha)
      (hreads.account _ hfit.2.1)
    exact ⟨_, runFrame_of_halt (by exact running) (herr _ hstep aborts') aborts', rfl,
      hagree.state⟩
  case case3 evm _ running a1 hstep lower ih =>
    intro e2 w hagree hfit hreads
    obtain ⟨s, rfl⟩ : ∃ s, e2 = { evm with state := s } := ⟨_, hagree.rest⟩
    have ks : KeptStep evm a1 := step_keptStep hstep
    have kr : Kept a1 after := kept h
    have hcur : account evm.message.currentTarget :=
      hreads.account _ (kr.1.accountReads _ (ks.1.1.accountReads _ hfit.2.1))
    obtain ⟨-, hok⟩ := step_agrees hframe (fun ha hh => writesIn_of_writesRead hh (hfit.2.2 ha)
        (.of_readsLe (ks.1.1.trans kr.1) hreads) hframe) hagree
      (codesIn_of_codeOrigin covers hfit.1
        fun _ ha => hreads.account _ (kr.1.accountReads _ (ks.1.1.accountReads _ ha))) hcur
    obtain ⟨r2, hr2, hsa⟩ := hok _ hstep (ReadsIn.of_readsLe kr.1 hreads)
    cases r2 with
    | child => exact hsa.elim
    | next a2 =>
      have hg : a2.gas = a1.gas := by rw [hsa.rest]
      have w2 : GasMeter.gasHeld a2.gas ≤ bound := by
        rw [hg]
        exact Nat.le_trans (gasHeld_le_of_measure_lt lower) (by assumption)
      have hframeA : FrameReadsIn account slot a1.message.txEnv := by
        rw [ks.2]
        exact hframe
      obtain ⟨after', hrun', hfa⟩ := ih h hframeA a2 w2 hsa
        (hfit.of_keptStep ks (writesRead_step hstep)) hreads
      exact ⟨after', (runFrame_of_next (by exact running) hr2 w2).trans hrun', hfa⟩
  case case6 _ _ _ _ _ _ hstep _ _ _ _ _ resumed _ =>
    exact absurd resumed (resume_ne_error hstep _ _)
  case case7 evm _ running c1 m k1 hstep _ child1 used hran a1 resumed lower ih =>
    intro e2 w hagree hfit hreads
    obtain ⟨s, rfl⟩ : ∃ s, e2 = { evm with state := s } := ⟨_, hagree.rest⟩
    have ks := step_keptStep hstep
    have hens := ens c1 m _ ⟨child1, used⟩ hran
    have ka1 : KeptStep evm a1 := ks.2 child1 a1 resumed hens.1
    have kr : Kept a1 after := kept h
    have same := sameContext_of_step_eq_child hstep resumed
    have hreadsA : ReadsIn account slot a1.state := .of_readsLe kr.1 hreads
    have hreadsChild : ReadsIn account slot child1.state := by
      rw [same.state, state_incorporateChild] at hreadsA
      exact hreadsA
    have hreadsC1 : ReadsIn account slot c1.state := .of_readsLe hens.1.1 hreadsChild
    have hcur : account evm.message.currentTarget :=
      hreads.account _ (kr.1.accountReads _ (ka1.1.1.accountReads _ hfit.2.1))
    obtain ⟨-, hok⟩ := step_agrees hframe (fun ha hh => writesIn_of_writesRead hh (hfit.2.2 ha)
        (.of_readsLe (ka1.1.1.trans kr.1) hreads) hframe) hagree
      (codesIn_of_codeOrigin covers hfit.1
        fun _ ha => hreads.account _ (kr.1.accountReads _ (ka1.1.1.accountReads _ ha))) hcur
    obtain ⟨r2, hr2, hsa⟩ := hok _ hstep hreadsC1
    cases r2 with
    | next => exact hsa.elim
    | child c2 m2 k2 =>
      obtain ⟨hfc, hm, hres⟩ := hsa
      subst m2
      have fitC1 := hfit.of_keptStep ks.1 (writesRead_step hstep).1
      have hmcur : m.currentTarget ∈ c1.state.accountReads := step_eq_child_currentRead hstep
      obtain ⟨ended2, hran2, hfe⟩ :=
        sim c1 c2 m _ ⟨child1, used⟩ (by rw [(env_of_step_eq_child hstep).2]; exact hframe) hfc
          fitC1.1 hmcur (by rw [(env_of_step_eq_child hstep).2, ← ks.1.2]; exact fitC1.2.2) hran
          hreadsChild
      have haccChild : account child1.message.currentTarget := by
        rw [hens.2.1]
        exact hreadsC1.account _ hmcur
      obtain ⟨-, hk⟩ := hres child1 ended2.val hfe haccChild
      obtain ⟨a2, hk2, hfa⟩ := hk a1 resumed hreadsA
      have hg : a2.gas = a1.gas := by rw [hfa.rest]
      have w2 : GasMeter.gasHeld a2.gas ≤ bound := by
        rw [hg]
        exact Nat.le_trans (gasHeld_le_of_measure_lt lower) (by assumption)
      have hframeA : FrameReadsIn account slot a1.message.txEnv := by
        rw [ka1.2]
        exact hframe
      -- The child keeps every write read, for the nonce domain of the frame of the run.
      have hwChild : WritesRead fork evm.message.txEnv.frame c1.state →
          WritesRead fork evm.message.txEnv.frame child1.state := by
        rw [← (env_of_step_eq_child hstep).2]
        exact hens.2.2
      obtain ⟨after', hrun', hfa'⟩ := ih h hframeA a2 w2 hfa
        (hfit.of_keptStep ka1 fun w => (writesRead_step hstep).2 child1 a1 resumed hwChild w)
        hreads
      exact ⟨after', (runFrame_of_child (by exact running) hr2 _ hran2 hk2 w2).trans hrun', hfa'⟩

/-! ## Two runs of a message -/

/-- The runner of the messages that a frame sends: a call or a creation, as a message runs them. -/
private def runner [LawfulGasMeter Meter] (fork : Base.Fork) (bound : Nat) :
    MessageRunner fork Meter bound := fun caller child _ =>
  match child.target with
  | some _ => processMessage fork child caller.state caller.substate.child
  | none => processCreateMessage fork child caller.state caller.substate.child

/-- The runner keeps what a run keeps, and ends each message with that message. -/
private theorem runner_ensures [LawfulGasMeter Meter] (bound : Nat) :
    RunnerEnsures (fun caller message child => Kept caller child ∧ child.message = message ∧
      (WritesRead fork message.txEnv.frame caller.state →
        WritesRead fork message.txEnv.frame child.state))
      (runner (Meter := Meter) fork bound) := by
  intro caller message lt ended h
  unfold runner at h
  split at h
  · exact ⟨⟨readsLe_processMessage h, keepsCodeOrigin_processMessage h⟩,
      (processMessage_message _).1 _ _ _ _ _ rfl _ h, writesRead_processMessage h⟩
  · exact ⟨⟨readsLe_processCreateMessage h, keepsCodeOrigin_processCreateMessage h⟩,
      (processMessage_message _).2 _ _ _ _ _ rfl _ h, writesRead_processCreateMessage h⟩

/-- The state that a message enters, before or after the move of its value. -/
private def enterState (fork : Base.Fork) (message : Message fork) (state : TransactionState) :
    Except EvmError TransactionState :=
  if message.shouldTransferValue = true ∧ message.value ≠ 0 then
    ((startState fork message state).moveEther fork message.caller message.currentTarget
      message.value).mapError .state
  else pure (startState fork message state)

/-- The substate that a message enters, with the log of the move of its value if any. -/
private def enterSubstate (fork : Base.Fork) (message : Message fork) (substate : Substate) :
    Substate :=
  if message.shouldTransferValue = true ∧ message.value ≠ 0 then
    { substate with
      logs := pushTransferLog fork substate.logs message.caller message.currentTarget
        message.value
      simulatedLogs := pushSimulatedTransferLog fork substate.simulatedLogs message.caller
        message.currentTarget message.value message.isCallCode }
  else substate

/-- A message runs its code or its precompile from the state it enters. -/
private def runBody [LawfulGasMeter Meter] (fork : Base.Fork) (message : Message fork)
    (substate : Substate) (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas)
    (state : TransactionState) :
    Except EvmError { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } :=
  let evm : Evm fork Meter := startFrame message state (enterSubstate fork message substate) meter
  match message.codeAddress.filter (isProtocolVerifier fork) with
  | some address =>
    if message.disablePrecompiles then pure ⟨{ evm with running := false }, held⟩
    else
      pure ⟨exceptionalHalt evm (.protocolVerifierCall address), by
        simp only [exceptionalHalt, LawfulGasMeter.gasHeld_exhaust]
        exact Nat.zero_le _⟩
  | none =>
  match precompileAddress fork message with
  | some address =>
    if message.disablePrecompiles then
      pure ⟨{ evm with running := false }, held⟩
    else
      match h : runPrecompile fork address evm with
      | .ok (some after) => pure ⟨after, Nat.le_trans (gasHeld_runPrecompile_le h) held⟩
      | .ok none => pure ⟨{ evm with running := false }, held⟩
      | .error e => throw e
  | none =>
    match h : runFrame (step fork) (step_decreases fork) message.gas (runner fork message.gas)
        evm held with
    | .error e => throw e
    | .ok after => pure ⟨after, Nat.le_trans (gasHeld_runFrame_le h) held⟩

omit [GasMeter Meter] in
/-- A success followed by a success with a property is a success with that property. -/
private theorem exists_bind_ok {α β : Type} {x : Except EvmError α} {a : α}
    {k : α → Except EvmError β} {P : β → Prop} (hx : x = .ok a) (hk : ∃ b, k a = .ok b ∧ P b) :
    ∃ b, x >>= k = .ok b ∧ P b := by
  rw [hx]
  exact hk

/-- A rollback leaves at most the gas of the message. -/
private theorem gasHeld_rollbackOnError_le [LawfulGasMeter Meter] {message : Message fork}
    (state : TransactionState)
    (ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }) :
    GasMeter.gasHeld (rollbackOnError state ended.val).gas ≤ message.gas := by
  unfold rollbackOnError
  split
  · dsimp only
    split
    · exact Nat.le_trans (LawfulGasMeter.gasHeld_rollback _) ended.property
    · exact ended.property
  · exact ended.property

/-- A call enters its state, runs its body, and rolls back on an error. -/
private theorem processMessage_eq [LawfulGasMeter Meter] (message : Message fork)
    (state : TransactionState) (substate : Substate) (meter : Meter)
    (held : GasMeter.gasHeld meter ≤ message.gas) :
    processMessage fork message state substate meter held =
      Except.map (fun ended => ⟨rollbackOnError state ended.val,
        gasHeld_rollbackOnError_le state ended⟩)
        (enterState fork message state >>= runBody fork message substate meter held) := by
  rw [processMessage_unfold]
  unfold enterState runBody enterSubstate
  dsimp only
  split <;> rfl

/-- A message enters the state and the substate that its start describes. -/
private theorem entered_of_enterState {message : Message fork} {state entry : TransactionState}
    (substate : Substate) (h : enterState fork message state = .ok entry) :
    Entered fork message state substate entry (enterSubstate fork message substate) := by
  unfold enterState at h
  unfold enterSubstate
  split at h
  · exact .inr ⟨‹_›, Base.mapError_ok_iff.mp h, by rw [ite_eq_left_of_eq_true _ _ (eq_true ‹_›)]⟩
  · cases h
    exact .inl ⟨‹_›, rfl, by rw [ite_eq_right_of_eq_false _ _ (eq_false ‹_›)]⟩

/-- Agreeing states enter agreeing states, when the accounts the move reads are in the sets. -/
private theorem enterState_agrees {message : Message fork} {state other entry : TransactionState}
    (h : AgreesOn account slot code state other) (hacc : account message.currentTarget)
    (hreads : ∀ address, address ∈ entry.accountReads → account address)
    (hent : enterState fork message state = .ok entry) :
    ∃ entry', enterState fork message other = .ok entry' ∧
      AgreesOn account slot code entry entry' := by
  have hstart := startState_agrees (fork := fork) (message := message) h hacc
  unfold enterState at hent ⊢
  split at hent
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ‹_›)]
    have hmoved := Base.mapError_ok_iff.mp hent
    have rel := (hstart.moveEther fork (.inr (hreads _ (mem_reads_moveEther hmoved))) (.inr hacc)
      message.value).mapError EvmError.state
    rw [hent] at rel
    cases hent' : ((startState fork message other).moveEther fork message.caller
        message.currentTarget message.value).mapError EvmError.state with
    | error e =>
      rw [hent'] at rel
      exact absurd rel id
    | ok entry' =>
      rw [hent'] at rel
      exact ⟨entry', rfl, rel⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ‹_›)]
    cases hent
    exact ⟨_, rfl, hstart⟩

/-- The body of a message keeps every read of the state it starts from. -/
private theorem readsLe_runBody [LawfulGasMeter Meter] {message : Message fork}
    {substate : Substate} {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas}
    {state : TransactionState} {ended}
    (h : runBody fork message substate meter held state = .ok ended) :
    state.ReadsLe ended.val.state := by
  unfold runBody at h
  dsimp only at h
  split at h
  · split at h
    · cases h
      exact .refl _
    · cases h
      exact .refl _
  split at h
  · split at h
    · cases h
      exact .refl _
    · split at h
      · rename_i hp
        cases h
        exact (staticStep_runPrecompile hp).tracker.readsLe
      · cases h
        exact .refl _
      · cases h
  · split at h
    · cases h
    · rename_i hrun
      cases h
      exact readsLe_runFrame (fun c m lt e hr => (runner_ensures _ c m lt e hr).1.1) hrun

/-- A check of the code of the account that signed agrees on agreeing frames.

The account must be in the account set, whose code hashes the code set holds. -/
private theorem checkSignerCode_agrees {signer : Address} {b1 b2 : Evm fork Meter}
    (hrel : FrameAgrees account slot code b1 b2) (hcodes : CodesIn account code b1.state)
    {after : Evm fork Meter} (h : checkSignerCode signer b1 = .ok after)
    (hreads : ∀ a, a ∈ after.state.accountReads → account a) :
    ∃ after', checkSignerCode signer b2 = .ok after' ∧
      FrameAgrees account slot code after after' := by
  obtain ⟨s, rfl⟩ : ∃ s, b2 = { b1 with state := s } := ⟨_, hrel.rest⟩
  -- The access, the charge and the read of the account read no state.
  have hacc : ∀ e : Evm fork Meter, accessAddress { e with state := s } signer =
      ((accessAddress e signer).1, { (accessAddress e signer).2 with state := s }) := by
    intro e
    unfold accessAddress
    split <;> rfl
  have hstate : (accessAddress b1 signer).2.state = b1.state := by
    unfold accessAddress
    split <;> rfl
  have hcharge : ∀ (e : Evm fork Meter) (amount : Nat),
      chargeGas { e with state := s } amount = (fun x => { x with state := s }) <$>
        chargeGas e amount := by
    intro e amount
    unfold chargeGas
    cases GasMeter.charge e.gas amount <;> rfl
  unfold checkSignerCode at h ⊢
  rw [hacc]
  dsimp only at h ⊢
  rw [hcharge]
  cases hc : chargeGas (accessAddress b1 signer).2
      (externalBaseCost fork (accessAddress b1 signer).1) with
  | error e =>
    rw [hc] at h
    cases h
    exact ⟨_, rfl, ⟨rfl, hrel.state⟩⟩
  | ok paid =>
    rw [hc] at h
    have hpaid : paid.state = b1.state := (chargeGas_sameContext hc).state.trans hstate
    -- The frame that ends records the read of the account, so the sets hold it.
    have hsigner : account signer := by
      cases hk : accountCode (recordAccountRead paid signer) signer with
      | error e => simp [hk, bind, Except.bind] at h
      | ok bytes =>
        simp only [hk, bind, Except.bind] at h
        split at h <;> cases h <;> exact hreads signer (by
          simp [recordAccountRead, State.TransactionState.recordAccountRead,
            Std.ExtTreeSet.mem_insert])
    -- The code of the account is the same in both states, since the sets hold it.
    have hcode : accountCode (recordAccountRead { paid with state := s } signer) signer =
        accountCode (recordAccountRead paid signer) signer := by
      simp only [accountCode, recordAccountRead,
        State.TransactionState.getAccount_recordAccountRead,
        State.TransactionState.getCode_recordAccountRead, hpaid]
      rw [hrel.state.getAccount_eq (.inr hsigner), hrel.state.getCode_eq (hcodes _ hsigner)]
    simp only [Functor.map, Except.map]
    rw [hcode]
    cases hk : accountCode (recordAccountRead paid signer) signer with
    | error e =>
      simp [hk, bind, Except.bind] at h
    | ok bytes =>
      simp only [hk, bind, Except.bind] at h ⊢
      have hagree : AgreesOn account slot code (paid.state.recordAccountRead signer)
          (s.recordAccountRead signer) := by
        rw [hpaid]
        exact hrel.state.recordAccountRead signer
      split at h <;> cases h <;> rename_i hd <;> simp only [hd, ↓reduceIte] <;>
        exact ⟨_, rfl, ⟨rfl, hagree⟩⟩

/-- A precompile that gives no frame gives none from a frame with another state. -/
private theorem runPrecompile_none_withState {address : Nat} {g : Evm fork Meter}
    (h : runPrecompile fork address g = .ok none) (s : TransactionState) :
    runPrecompile fork address { g with state := s } = .ok none := by
  unfold runPrecompile at h ⊢
  dsimp only at h ⊢
  revert h
  cases Precompiles.run fork address g.message.data (GasMeter.gasLeft g.gas) with
  | none => intro _; rfl
  | some r =>
    cases r with
    | error _ => intro h; cases h
    | ok output =>
      dsimp only
      cases GasMeter.charge g.gas ((Precompiles.price fork address g.message.data).getD 0) with
      | error _ => intro h; cases h
      | ok gas =>
        dsimp only
        intro h
        split at h
        · split at h
          · simp only [Functor.map, Except.map] at h
            split at h <;> cases h
          · cases h
        · cases h

/-- A precompile on agreeing fit frames agrees, when the first ends with its reads in the sets.

From Hegotá, ECRECOVER reads the code of the account that signed, and records the read. -/
private theorem runPrecompile_agrees {block : BlockState} (covers : CoversBlock block account code)
    {address : Nat} {g1 g2 : Evm fork Meter} (hrel : FrameAgrees account slot code g1 g2)
    (horigin : CodeOrigin fork block g1.state) {after : Evm fork Meter}
    (h : runPrecompile fork address g1 = .ok (some after))
    (hreads : ∀ a, a ∈ after.state.accountReads → account a) :
    ∃ after', runPrecompile fork address g2 = .ok (some after') ∧
      FrameAgrees account slot code after after' := by
  obtain ⟨s, rfl⟩ : ∃ s, g2 = { g1 with state := s } := ⟨_, hrel.rest⟩
  unfold runPrecompile at h ⊢
  dsimp only at h ⊢
  revert h
  cases Precompiles.run fork address g1.message.data (GasMeter.gasLeft g1.gas) with
  | none => intro h; cases h
  | some r =>
    cases r with
    | error _ =>
      intro h
      cases h
      exact ⟨_, rfl, ⟨rfl, hrel.state⟩⟩
    | ok output =>
      dsimp only
      cases GasMeter.charge g1.gas ((Precompiles.price fork address g1.message.data).getD 0) with
      | error _ =>
        intro h
        cases h
        exact ⟨_, rfl, ⟨rfl, hrel.state⟩⟩
      | ok gas =>
        dsimp only
        intro h
        split at h
        · rename_i hcond
          simp only [hcond, and_self, ↓reduceIte]
          split at h
          · rename_i signer hsig
            simp only [Functor.map, Except.map] at h ⊢
            split at h
            · cases h
            · rename_i after1 hk
              cases h
              -- The check keeps every read of the frame, and may add that of the signer.
              have hcodes : CodesIn account code g1.state := by
                refine codesIn_of_codeOrigin covers horigin fun a ha => hreads a ?_
                rcases checkSignerCode_eq_ok hk with ⟨_, -, rfl⟩ | ⟨_, _, _, -, rfl⟩
                · exact ha
                · exact (TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inr ha)
              obtain ⟨after', hk', hfa⟩ := checkSignerCode_agrees (account := account)
                (slot := slot) (code := code) (b1 := { g1 with gas, output, running := false })
                (b2 := { g1 with gas, output, running := false, state := s })
                ⟨rfl, hrel.state⟩ hcodes hk hreads
              refine ⟨after', ?_, hfa⟩
              simp only [hk']
          · rename_i hsig
            cases h
            exact ⟨_, rfl, ⟨rfl, hrel.state⟩⟩
        · rename_i hcond
          simp only [hcond, ↓reduceIte]
          cases h
          exact ⟨_, rfl, ⟨rfl, hrel.state⟩⟩

/-- A message body from agreeing fit states agrees when the first ends with reads in the sets. -/
private theorem runBody_agrees [LawfulGasMeter Meter] {block : BlockState}
    (covers : CoversBlock block account code) {message : Message fork}
    {substate : Substate} {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas}
    (hframe : FrameReadsIn account slot message.txEnv)
    (sim : ∀ c1 c2 m lt ended, FrameReadsIn account slot m.txEnv →
      FrameAgrees account slot code c1 c2 → CodeOrigin fork block c1.state →
      m.currentTarget ∈ c1.state.accountReads →
      (AssertFrame m.txEnv → WritesRead fork m.txEnv.frame c1.state) →
      runner (Meter := Meter) fork message.gas c1 m lt = .ok ended →
      ReadsIn account slot ended.val.state →
      ∃ ended', runner (Meter := Meter) fork message.gas c2 m lt = .ok ended' ∧
        FrameAgrees account slot code ended.val ended'.val)
    {state other : TransactionState} (hagree : AgreesOn account slot code state other)
    (hfit : Fit block (startFrame message state (enterSubstate fork message substate) meter))
    {ended} (h : runBody fork message substate meter held state = .ok ended)
    (hreads : ReadsIn account slot ended.val.state) :
    ∃ ended', runBody fork message substate meter held other = .ok ended' ∧
      FrameAgrees account slot code ended.val ended'.val := by
  unfold runBody at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i address hv
    split at h
    · cases h
      rw [ite_eq_left_of_eq_true _ _ (eq_true ‹_›)]
      exact ⟨_, rfl, rfl, hagree⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ‹_›)]
      cases h
      exact ⟨_, rfl, rfl, hagree⟩
  rename_i hv
  split at h
  · rename_i address _
    split at h
    · cases h
      rw [ite_eq_left_of_eq_true _ _ (eq_true ‹_›)]
      exact ⟨_, rfl, rfl, hagree⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ‹_›)]
      split at h
      · rename_i after hp
        cases h
        -- A precompile reads only what its frame records, all in the sets.
        obtain ⟨after', hp', hfa⟩ := runPrecompile_agrees covers
          (g2 := startFrame message other (enterSubstate fork message substate) meter)
          ⟨rfl, hagree⟩ hfit.1 hp hreads.account
        split
        · rename_i heq
          rw [hp'] at heq
          cases heq
          exact ⟨_, rfl, hfa⟩
        · rename_i heq
          rw [hp'] at heq
          cases heq
        · rename_i heq
          rw [hp'] at heq
          cases heq
      · rename_i hp
        cases h
        have hp' : runPrecompile fork address
            (startFrame message other (enterSubstate fork message substate) meter) = .ok none :=
          runPrecompile_none_withState hp other
        split
        · rename_i heq
          rw [hp'] at heq
          cases heq
        · exact ⟨_, rfl, rfl, hagree⟩
        · rename_i heq
          rw [hp'] at heq
          cases heq
      · cases h
  · split at h
    · cases h
    · rename_i after hrun
      cases h
      obtain ⟨after', hrun', hfa⟩ := runFrame_agrees covers (runner_ensures _) sim hrun hframe
        (startFrame message other (enterSubstate fork message substate) meter) held
        ⟨rfl, hagree⟩ hfit hreads
      split
      · rename_i heq
        rw [hrun'] at heq
        cases heq
      · rename_i heq
        rw [hrun'] at heq
        cases heq
        exact ⟨_, rfl, hfa⟩

/-- By induction on gas, a call or creation from agreeing fit states agrees.

The first run must end with its reads in the sets.

In a frame transaction, the sets must hold what APPROVE reads.

In an assertion frame, every write of the state must be read. -/
private theorem agrees_induction [LawfulGasMeter Meter] {block : BlockState}
    (covers : CoversBlock block account code) (n : Nat) :
    (∀ (message : Message fork) (state other : TransactionState) (substate : Substate)
      (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      FrameReadsIn account slot message.txEnv →
      AgreesOn account slot code state other → CodeOrigin fork block state →
      message.currentTarget ∈ state.accountReads →
      (AssertFrame message.txEnv → WritesRead fork message.txEnv.frame state) →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
      ReadsIn account slot ended.val.state →
      ∃ ended', processMessage fork message other substate meter held = .ok ended' ∧
        FrameAgrees account slot code ended.val ended'.val) ∧
    (∀ (message : Message fork) (state other : TransactionState) (substate : Substate)
      (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      FrameReadsIn account slot message.txEnv →
      AgreesOn account slot code state other → CodeOrigin fork block state →
      message.currentTarget ∈ state.accountReads →
      (AssertFrame message.txEnv → WritesRead fork message.txEnv.frame state) →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
      ReadsIn account slot ended.val.state →
      ∃ ended', processCreateMessage fork message other substate meter held = .ok ended' ∧
        FrameAgrees account slot code ended.val ended'.val) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have callCase :
      ∀ (message : Message fork) (state other : TransactionState) (substate : Substate)
      (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      FrameReadsIn account slot message.txEnv →
      AgreesOn account slot code state other → CodeOrigin fork block state →
      message.currentTarget ∈ state.accountReads →
      (AssertFrame message.txEnv → WritesRead fork message.txEnv.frame state) →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
      ReadsIn account slot ended.val.state →
      ∃ ended', processMessage fork message other substate meter held = .ok ended' ∧
        FrameAgrees account slot code ended.val ended'.val := by
      intro message state other substate meter held hn hframe hagree horigin hcurrent hwrites
        ended h hreads
      try dsimp only at h ⊢
      have hacc : account message.currentTarget :=
        hreads.account _ ((readsLe_processMessage h).accountReads _ hcurrent)
      rw [processMessage_eq] at h ⊢
      obtain ⟨ended0, hdo, rfl⟩ := Base.map_ok_iff.mp h
      obtain ⟨entry, hent, hbody⟩ := Base.bind_ok_iff.mp hdo
      have hreads0 : ReadsIn account slot ended0.val.state :=
        .of_readsLe (readsLe_rollbackOnError state ended0.val) hreads
      have hreadsEntry : ReadsIn account slot entry := .of_readsLe (readsLe_runBody hbody) hreads0
      obtain ⟨entry', hent', hagree'⟩ := enterState_agrees hagree hacc hreadsEntry.account hent
      have hentered := entered_of_enterState substate hent
      have sim : ∀ c1 c2 m lt ended, FrameReadsIn account slot m.txEnv →
          FrameAgrees account slot code c1 c2 →
          CodeOrigin fork block c1.state → m.currentTarget ∈ c1.state.accountReads →
          (AssertFrame m.txEnv → WritesRead fork m.txEnv.frame c1.state) →
          runner (Meter := Meter) fork message.gas c1 m lt = .ok ended →
          ReadsIn account slot ended.val.state →
          ∃ ended', runner (Meter := Meter) fork message.gas c2 m lt = .ok ended' ∧
            FrameAgrees account slot code ended.val ended'.val := by
        intro c1 c2 m lt ended1 hpl hfc ho hm hw hr hri
        obtain ⟨s, rfl⟩ : ∃ s, c2 = { c1 with state := s } := ⟨_, hfc.rest⟩
        unfold runner at hr ⊢
        split at hr
        · exact (ih m.gas (hn ▸ lt)).1 m c1.state s c1.substate.child _ _ rfl hpl hfc.state ho
            hm hw ended1 hr hri
        · exact (ih m.gas (hn ▸ lt)).2 m c1.state s c1.substate.child _ _ rfl hpl hfc.state ho
            hm hw ended1 hr hri
      obtain ⟨ended0', hbody', hfa⟩ := runBody_agrees covers hframe sim hagree'
        ⟨horigin.of_keepsCodeOrigin (keepsCodeOrigin_entered hentered),
          (readsLe_entered hentered).accountReads _ hcurrent,
          fun ha => writesRead_entered hentered (hwrites ha)⟩ hbody hreads0
      have hdo' : (enterState fork message other >>= runBody fork message substate meter held) =
          .ok ended0' := by
        rw [hent']
        exact hbody'
      rw [hdo']
      exact ⟨_, rfl, rollbackOnError_agrees hagree.tracker hfa⟩
    refine ⟨callCase, ?_⟩
    intro message state other substate meter held hn hframe hagree horigin hcurrent hwrites ended h
      hreads
    try dsimp only at h ⊢
    have hacc : account message.currentTarget :=
      hreads.account _ ((readsLe_processCreateMessage h).accountReads _ hcurrent)
    rw [processCreateMessage_unfold] at h ⊢
    obtain ⟨prepared, hp, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := Base.bind_ok_iff.mp h
    dsimp only at h
    split at h
    · cases h
    rename_i after hd
    cases h
    have rel := prepareCreation_agrees (fork := fork) hagree hacc
    rw [hp] at rel
    cases hp' : prepareCreation fork other message.currentTarget with
    | error e =>
      rw [hp'] at rel
      exact absurd rel id
    | ok prepared' =>
      rw [hp'] at rel
      have hmsg : evm.message = message :=
        (processMessage_message _).1 _ _ _ _ _ rfl ⟨evm, used⟩ hrun
      obtain ⟨⟨evm', used'⟩, hrun', hfa⟩ := callCase message prepared prepared' substate meter held
        hn hframe rel (horigin.of_keepsCodeOrigin (keepsCodeOrigin_prepareCreation hp))
        ((readsLe_prepareCreation hp).accountReads _ hcurrent)
        (fun ha => writesRead_prepareCreation hp (hwrites ha)) ⟨evm, used⟩ hrun
        (.of_readsLe (readsLe_depositCode hd) hreads)
      -- The code hashes of the frame come from the block or its writes, and its reads are covered.
      have horigin' : CodeOrigin fork block evm.state :=
        (horigin.of_keepsCodeOrigin (keepsCodeOrigin_prepareCreation hp)).of_keepsCodeOrigin
          (keepsCodeOrigin_processMessage hrun)
      have hcodes := codesIn_of_codeOrigin covers horigin' fun a ha =>
        hreads.account a ((readsLe_depositCode hd).accountReads a ha)
      obtain ⟨after', hd', hfa'⟩ := depositCode_agrees hagree.tracker hfa
        (by rw [hmsg]; exact hacc) hcodes hd
      refine exists_bind_ok rfl (exists_bind_ok hrun' ?_)
      dsimp only
      split
      · rename_i heq
        rw [hd'] at heq
        cases heq
      · rename_i heq
        rw [hd'] at heq
        cases heq
        exact ⟨_, rfl, hfa'⟩

end Parts

/-- A call that ends with its reads in the sets gives agreeing frames on agreeing states.

The sets must cover the block.

The first state must have read the account that the message runs at.

Its code hashes must come from the block or from writes.

In a frame transaction, the sets must hold what APPROVE reads.

In an assertion frame, every write of the state must be read. -/
theorem processMessage_agrees [LawfulGasMeter Meter] {block : BlockState}
    {account : Address → Prop} {slot : Address → Bytes32 → Prop} {code : Hash32 → Prop}
    (covers : CoversBlock block account code) {message : Message fork}
    {state other : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} (hframe : FrameReadsIn account slot message.txEnv)
    (hagree : AgreesOn account slot code state other)
    (horigin : CodeOrigin fork block state)
    (hcurrent : message.currentTarget ∈ state.accountReads)
    -- In an assertion frame, TXTRACE reads the value before the transaction of each write.
    --
    -- Every step, message and rollback keeps every write read.
    --
    -- So it holds when an assertion frame starts.
    (hwrites : AssertFrame message.txEnv → WritesRead fork message.txEnv.frame state)
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- A first run that fails with an error that aborts the execution is not covered.
    (h : processMessage fork message state substate meter held = .ok ended)
    (hreads : ReadsIn account slot ended.val.state) :
    ∃ ended', processMessage fork message other substate meter held = .ok ended' ∧
      FrameAgrees account slot code ended.val ended'.val :=
  (agrees_induction covers message.gas).1 message state other substate meter held rfl hframe hagree
    horigin hcurrent hwrites ended h hreads

/-- A creation that ends with its reads in the sets gives agreeing frames on agreeing states.

The sets must cover the block.

The first state must have read the address of the creation.

Its code hashes must come from the block or from writes.

In a frame transaction, the sets must hold what APPROVE reads.

In an assertion frame, every write of the state must be read. -/
theorem processCreateMessage_agrees [LawfulGasMeter Meter] {block : BlockState}
    {account : Address → Prop} {slot : Address → Bytes32 → Prop} {code : Hash32 → Prop}
    (covers : CoversBlock block account code) {message : Message fork}
    {state other : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} (hframe : FrameReadsIn account slot message.txEnv)
    (hagree : AgreesOn account slot code state other)
    (horigin : CodeOrigin fork block state)
    (hcurrent : message.currentTarget ∈ state.accountReads)
    -- In an assertion frame, TXTRACE reads the value before the transaction of each write.
    --
    -- Every step, message and rollback keeps every write read.
    --
    -- So it holds when an assertion frame starts.
    (hwrites : AssertFrame message.txEnv → WritesRead fork message.txEnv.frame state)
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- A first run that fails with an error that aborts the execution is not covered.
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (hreads : ReadsIn account slot ended.val.state) :
    ∃ ended', processCreateMessage fork message other substate meter held = .ok ended' ∧
      FrameAgrees account slot code ended.val ended'.val :=
  (agrees_induction covers message.gas).2 message state other substate meter held rfl hframe hagree
    horigin hcurrent hwrites ended h hreads

end EthLib.Execution.Evm
