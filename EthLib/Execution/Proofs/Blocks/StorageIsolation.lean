module

public import EthLib.Execution.Proofs.Blocks.Replay
public import EthLib.Execution.Proofs.Transactions.Replay
import EthLib.Execution.Proofs.Blocks.StorageInvariant
import EthLib.Execution.Proofs.Evm.Call.LogsPaidSteps
import EthLib.Execution.Proofs.Evm.Call.TransferLog
public import EthLib.Execution.Proofs.Transactions.StorageAt

/-!
# Proofs: contract storage isolation across a block chain

Over any accepted chain from Dencun on, a contract's storage changes only by SSTORE at it.

Without CALLCODE or DELEGATECALL in the code, that frame runs the contract's own code.
-/

@[expose] public section

namespace EthLib.Execution.Proofs.Blocks.StorageIsolation


open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- A step runs an instruction, or may send a message, or stops at the end of the code. -/
private theorem step_shape {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) :
    (∃ (within : evm.pc < evm.code.size) (op : Op), Op.ofByte fork evm.code[evm.pc] = some op ∧
      ((∃ run after, instruction (Meter := Meter) fork op = some run ∧ run evm = .ok after ∧
          result = .next after) ∨
        ∃ run, messageInstruction (Meter := Meter) fork op = some run ∧ run evm = .ok result)) ∨
      result = .next (advance { evm with running := false }) := by
  unfold EthLib.Execution.Evm.step EthLib.Execution.Evm.stepWith at h
  by_cases within : evm.pc < evm.code.size
  · rw [dite_eq_left within] at h
    refine .inl ⟨within, ?_⟩
    cases decoded : Op.ofByte fork evm.code[evm.pc] with
    | none => simp [decoded, throw, throwThe, MonadExceptOf.throw] at h
    | some op =>
      refine ⟨op, rfl, ?_⟩
      simp only [decoded, id] at h
      cases hi : instruction (Meter := Meter) fork op with
      | some run =>
        simp only [hi] at h
        obtain ⟨after, hr, rfl⟩ := map_ok_iff.mp h
        exact .inl ⟨run, after, rfl, hr, rfl⟩
      | none =>
        simp only [hi] at h
        cases hm : messageInstruction (Meter := Meter) fork op with
        | none => simp [hm, throw, throwThe, MonadExceptOf.throw] at h
        | some run =>
          simp only [hm] at h
          exact .inr ⟨run, rfl, h⟩
  · rw [dite_eq_right within] at h
    obtain ⟨after, hr, rfl⟩ := map_ok_iff.mp h
    cases hr
    exact .inr rfl

/-! ## A contract keeps its code during a run -/

section Code

open EthLib.Execution.State.TransactionState

variable {address : Address}

/-- An account with code keeps that code. -/
private def Coded (address : Address) (a b : TransactionState) : Prop :=
  (a.getAccount address).codeHash ≠ EMPTY_CODE_HASH →
    (b.getAccount address).codeHash = (a.getAccount address).codeHash

private theorem Coded.trans {a b c : TransactionState} (one : Coded address a b)
    (two : Coded address b c) : Coded address a c := fun coded => by
  have h := one coded
  exact (two (h.symm ▸ coded)).trans h

private theorem Coded.of_eq {a b : TransactionState} (h :
    b.getAccount address = a.getAccount address) :
    Coded address a b := fun _ => by rw [h]

private theorem Coded.of_same {l : List Address} {a b : TransactionState} (h : SameOutside l a b)
    (out : address ∉ l) : Coded address a b := .of_eq (h.getAccount_eq out)

private theorem coded_modifyState {tx tx' : TransactionState} {other : Address}
    {f : Account → Except StateError Account} (h : tx.modifyState fork other f = .ok tx')
    (hf : ∀ a b, f a = .ok b → b.codeHash = a.codeHash) : Coded address tx tx' := fun _ => by
  obtain ⟨account, ok, self, rest⟩ := TransactionState.modifyState_eq_ok h
  by_cases same : address = other
  · subst same
    rw [self]
    exact hf _ _ ok
  · rw [rest address same]

private theorem coded_credit {tx tx' : TransactionState} {other : Address} {amount : U256}
    (h : tx.modifyState fork other (Account.credit other amount) = .ok tx') :
    Coded address tx tx' :=
  coded_modifyState h fun _ _ hc => by rw [Account.credit_frame hc]

private theorem coded_moveEther {tx tx' : TransactionState} {sender recipient :
    Address} {amount : U256}
    (h : tx.moveEther fork sender recipient amount = .ok tx') : Coded address tx tx' := by
  unfold TransactionState.moveEther at h
  obtain ⟨mid, one, two⟩ := bind_ok_iff.mp h
  exact (coded_modifyState one fun _ _ hd => by rw [Account.debit_frame hd]).trans
    (coded_credit two)

private theorem coded_setBalance {tx tx' : TransactionState} {other : Address} {amount : U256}
    (h : tx.setAccountBalance fork other amount = .ok tx') : Coded address tx tx' :=
  coded_modifyState h fun _ _ hs => by cases hs; rfl

private theorem coded_incrementNonce {tx tx' : TransactionState} {other : Address}
    (h : tx.incrementNonce fork other = .ok tx') : Coded address tx tx' :=
  coded_modifyState h fun _ _ hs => by cases hs; rfl

private theorem coded_selfdestruct {tx tx' : TransactionState} {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') :
    Coded address tx tx' := by
  rcases selfdestructTransfer_eq_ok h with ⟨-, mid, one, ⟨-, two⟩ | ⟨-, rfl⟩⟩ | ⟨-, mid, one, two⟩
  · exact (coded_moveEther one).trans (coded_setBalance two)
  · exact coded_moveEther one
  · exact (coded_credit one).trans (coded_setBalance two)

/-- No step of a frame changes the code of an account that holds code. -/
private theorem stepRules_coded (address : Address) :
    StepRules fork (fun a b : Evm fork Meter => Coded address a.state b.state) where
  trans := Coded.trans
  static h := .of_same h.state List.not_mem_nil
  sstore evm _ _ state h := by
    have same : state.getAccount address = evm.state.getAccount address := by
      unfold TransactionState.getAccount
      rw [TransactionState.getAccountOptional_setStorage h]
    exact .of_eq same
  tstore _ _ _ _ := .of_eq rfl
  log _ hs _ _ _ := .of_eq (by rw [hs])
  selfdestruct _ _ h := by
    obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
    exact coded_selfdestruct run.stateOk
  incrementNonce _ _ _ h := coded_incrementNonce h
  incorporate h := by rw [state_incorporateChild]; exact h

private theorem coded_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate) :
    Coded address state entry := by
  have start : Coded address state (startState fork message state) := .of_eq (by
    rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    by_cases ht : address = message.currentTarget
    · rw [ht, TransactionState.getAccount_touchAccount_self]
    · rw [TransactionState.getAccount_touchAccount ht])
  rcases h with ⟨-, rfl, -⟩ | ⟨-, moved, -⟩
  · exact start
  · exact start.trans (coded_moveEther moved)

private def Held (H : Hash32) (C : ByteArray) (s : TransactionState) : Prop :=
  s.getCode H = .ok C

private theorem held_of_getCode {H : Hash32} {C : ByteArray} {s t : TransactionState}
    (h : t.getCode = s.getCode) (hs : Held H C s) : Held H C t := by
  unfold Held; rw [h]; exact hs

private theorem held_selfdestructTransfer {H : Hash32} {C :
    ByteArray} {originator beneficiary : Address}
    {tx tx' : TransactionState} (h : selfdestructTransfer fork tx originator beneficiary = .ok tx')
    (hs : Held H C tx) : Held H C tx' := by
  unfold selfdestructTransfer at h
  split at h
  · obtain ⟨mid, h1, h⟩ := EthLib.Base.bind_ok_iff.mp h
    have hm := held_of_getCode (getCode_moveEther h1) hs
    split at h
    · exact held_of_getCode (getCode_modifyState h) hm
    · cases h; exact hm
  · obtain ⟨mid, h1, h⟩ := EthLib.Base.bind_ok_iff.mp h
    exact held_of_getCode (getCode_modifyState h) (held_of_getCode (getCode_modifyState h1) hs)

omit [GasMeter Meter] in
private theorem held_of_staticStep {H : Hash32} {C : ByteArray} {a b : Evm fork Meter}
    (h : StaticStep a b) (hs : Held H C a.state) : Held H C b.state := by
  unfold Held at hs ⊢
  rw [h.tracker.rest]
  exact hs

/-- No step of a frame writes code, so each keeps the code under `H`. -/
private theorem stepRules_held (H : Hash32) (C : ByteArray)
    (_inj : ∀ other : ByteArray, EthLib.Cryptography.Hash.Keccak.keccak256 other = H → other = C) :
    StepRules fork (fun a b : Evm fork Meter => Held H C a.state → Held H C b.state) where
  trans hab hbc h := hbc (hab h)
  static h hs := held_of_staticStep h hs
  sstore _ _ _ _ h hs := by
    unfold Held at hs ⊢
    simp only [advance]
    rw [TransactionState.getCode_setStorage h]; exact hs
  tstore _ _ _ _ hs := by
    unfold Held at hs ⊢
    simpa [advance, TransactionState.setTransientStorage, TransactionState.getCode] using hs
  log _ hst _ _ _ hs := by rw [hst]; exact hs
  selfdestruct _ _ h hs := by
    obtain ⟨⟨-, st, hst⟩, rfl⟩ := finishSelfdestruct_steps h
    exact held_selfdestructTransfer hst hs
  incrementNonce _ _ _ h hs := held_of_getCode (getCode_modifyState h) hs
  incorporate h hs := by rw [state_incorporateChild]; exact h hs

private theorem held_prepareCreation {H : Hash32} {C : ByteArray} {tx tx' : TransactionState}
    {address : Address} (h : prepareCreation fork tx address = .ok tx') (hs : Held H C tx) :
    Held H C tx' := by
  unfold prepareCreation at h
  split at h
  · have h' := EthLib.Base.mapError_ok_iff.mp h
    refine held_of_getCode (getCode_modifyState h') ?_
    unfold Held at hs ⊢
    simpa [TransactionState.markAccountCreated, TransactionState.destroyStorage,
      TransactionState.getCode] using hs
  · cases h
    unfold Held at hs ⊢
    simpa [TransactionState.markAccountCreated, TransactionState.destroyStorage,
      TransactionState.getCode] using hs

private theorem held_setCode {H : Hash32} {C : ByteArray} (hH : H ≠ EMPTY_CODE_HASH)
    (inj : ∀ other : ByteArray, EthLib.Cryptography.Hash.Keccak.keccak256 other = H → other = C)
    {s s' : TransactionState} {a : Address} {c : ByteArray} (h : s.setCode fork a c = .ok s')
    (hs : Held H C s) : Held H C s' := by
  by_cases he : H = EthLib.Cryptography.Hash.Keccak.keccak256 c
  · have hc : c = C := inj _ he.symm
    unfold Held
    rw [he, getCode_setCode_self h (by rw [← he]; exact hH), hc]
  · unfold Held at hs ⊢
    rw [getCode_setCode_of_ne h he]; exact hs

private theorem isValidDelegation_false {C : ByteArray}
    (nodeleg : delegatedAddress C = none) :
    isValidDelegation C = false := by
  unfold delegatedAddress at nodeleg
  split at nodeleg
  · cases nodeleg
  · simpa using ‹¬isValidDelegation C = true›


/-- The account has the code hash `H`, and the store holds the code `C` under that hash. -/
private def Home (address : Address) (H : Hash32) (C : ByteArray) (tx : TransactionState) : Prop :=
  (tx.getAccount address).codeHash = H ∧ Held H C tx

variable {H : Hash32} {C : ByteArray}

private theorem Home.keep (hH : H ≠ EMPTY_CODE_HASH) {a b : TransactionState} (h :
    Home address H C a)
    (coded : Coded address a b) (held : Held H C a → Held H C b) : Home address H C b :=
  ⟨(coded (h.1 ▸ hH)).trans h.1, held h.2⟩

/-- A creation of the run does not go to the address. -/
private def Clear (address : Address) : BurnStart fork Meter → Prop
  | .frame _ | .body _ | .call _ _ _ _ => True
  | .create message _ _ _ => message.currentTarget ≠ address

private theorem home_step (hH : H ≠ EMPTY_CODE_HASH)
    (inj : ∀ other : ByteArray, EthLib.Cryptography.Hash.Keccak.keccak256 other = H → other = C)
    {evm after : Evm fork Meter} (h : step fork evm = .ok (.next after))
    (home : Home address H C evm.state) : Home address H C after.state :=
  home.keep hH
    ((stepRules_coded address).step h)
    ((stepRules_held H C inj).step h)

private theorem home_caller (hH : H ≠ EMPTY_CODE_HASH)
    (inj : ∀ other : ByteArray, EthLib.Cryptography.Hash.Keccak.keccak256 other = H → other = C)
    {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume))
    (home : Home address H C evm.state) : Home address H C caller.state :=
  home.keep hH
    ((stepRules_coded address).step h).1
    ((stepRules_held H C inj).step h).1

/-- No step creates an account at an address that holds code. -/
private theorem clear_child (hH : H ≠ EMPTY_CODE_HASH) {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume))
    (home : Home address H C evm.state) : Clear address (BurnStart.child caller message) := by
  cases htarget : message.target with
  | some target => simp only [BurnStart.child, htarget, Clear]
  | none =>
    simp only [BurnStart.child, htarget, Clear]
    intro hA
    have deployable := step_eq_child_deployable h htarget
    rw [hA] at deployable
    exact hH (home.1.symm.trans (accountDeployable_eq_true_iff.mp deployable).2)

private theorem home_entered (hH : H ≠ EMPTY_CODE_HASH) {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate}
    (h : Entered fork message state substate entry entrySubstate)
    (home : Home address H C state) : Home address H C entry := by
  refine home.keep hH (coded_entered h) fun held => ?_
  have start : Held H C (startState fork message state) := by
    unfold startState
    split
    · unfold Held at held ⊢
      rw [getCode_touchAccount]
      exact held
    · exact held
  rcases h with ⟨-, rfl, -⟩ | ⟨-, moved, -⟩
  · exact start
  · exact held_of_getCode (getCode_moveEther moved) start

private theorem home_prepareCreation (hH : H ≠ EMPTY_CODE_HASH) {tx tx' : TransactionState}
    {other : Address} (h : prepareCreation fork tx other = .ok tx') (ne : other ≠ address)
    (home : Home address H C tx) : Home address H C tx' :=
  home.keep hH (.of_same (sameOutside_prepareCreation h) (by simpa using Ne.symm ne))
    (held_prepareCreation h)

private theorem home_restore (hH : H ≠ EMPTY_CODE_HASH) {tx snapshot : TransactionState}
    (h : tx.blockState = snapshot.blockState) (home : Home address H C snapshot) :
    Home address H C (tx.restoreTxState snapshot) :=
  home.keep hH (.of_same (sameOutside_restoreTxState h) List.not_mem_nil) fun held => by
    unfold Held at held ⊢
    rw [getCode_restoreTxState h]
    exact held

omit [GasMeter Meter] in
private theorem home_static (hH : H ≠ EMPTY_CODE_HASH) {a b : Evm fork Meter} (h : StaticStep a b)
    (home : Home address H C a.state) : Home address H C b.state :=
  home.keep hH (.of_same h.state List.not_mem_nil) (held_of_staticStep h)

/-- A run keeps the code of an account that holds code. -/
private theorem home_run (hH : H ≠ EMPTY_CODE_HASH)
    (inj : ∀ other : ByteArray, EthLib.Cryptography.Hash.Keccak.keccak256 other = H → other = C)
    {start : BurnStart fork Meter} {ended : Evm fork Meter} {burns : BurnLog}
    (h : RunBurns fork Meter start ended burns) (clear : Clear address start)
    (home : Home address H C start.state) :
    Home address H C ended.state := by
  induction h with
  | stopped | skipPrecompile => exact home
  | halt | failedResume =>
    exact home_static hH (staticStep_exceptionalHalt _ _) home
  | precompile _ _ hrun => exact home_static hH (staticStep_runPrecompile hrun) home
  | next _ hstep _ ih => exact ih trivial (home_step hH inj hstep home)
  | @child evm caller child after ended message resume middle rest running hstep run resumed _
      ihRun ihTail =>
    have there := ihRun (clear_child hH hstep home)
      (by rw [BurnStart.state_child]; exact home_caller hH inj hstep home)
    have same : after.state = child.state := by
      rw [(sameContext_of_step_eq_child hstep resumed).state, state_incorporateChild]
    exact ihTail trivial (by simp only [BurnStart.state]; rw [same]; exact there)
  | bodyFrame _ _ ih => exact ih trivial home
  | @call message state entry substate entrySubstate meter ended burns entered run parent ih =>
    have inside := ih trivial (home_entered hH entered home)
    rcases rollbackOnError_cases state ended with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    · exact home_restore hH parent home
    · exact inside
  | createRollback _ _ _ rolled parent _ =>
    rw [rolled]
    exact home_restore hH parent home
  | @createKeep message state prepared substate meter evm after burns preparation run _ kept ih =>
    have inside := ih trivial (home_prepareCreation hH preparation clear home)
    have ne : evm.message.currentTarget ≠ address := by rw [run.message_eq]; exact clear
    have out : address ∉ [evm.message.currentTarget] := by simpa using Ne.symm ne
    rcases kept with hk | hk
    · rw [hk]
      exact inside
    · exact inside.keep hH (.of_same (sameOutside_setCode hk) out) (held_setCode hH inj hk)

/-! ## A frame at the contract runs the code of the contract -/

/-- No byte of the code is CALLCODE or DELEGATECALL, at any fork. -/
private def NoBorrow (C : ByteArray) : Prop :=
  ∀ (f : Fork) (i : Nat) (hi : i < C.size),
    Op.ofByte f C[i] ≠ some .callcode ∧ Op.ofByte f C[i] ≠ some .delegatecall

private theorem callsCode_finishCall {kind : CallKind} {call : CallOperands} {callee : Callee}
    -- Premises and conclusion of this step.
    {subCall newAccount expandBy : Nat} {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- Hypothesis for this step.
    (hk : kind = .call ∨ kind = .staticcall)
    -- Hypothesis for this step.
    (hcode : ∀ code, evm.state.getCode (evm.state.getAccount call.address).codeHash = .ok code →
      delegateOf evm.message.txEnv call.address code = none → callee.code = code)
    -- Hypothesis for this step.
    (h : finishCall kind call callee subCall newAccount expandBy evm =
      .ok (.child caller message resume)) : CallsCode evm.state message := by
  unfold finishCall finishCallUsing at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · obtain ⟨after, -, hc⟩ := map_ok_iff.mp h
    cases hc
  · unfold genericCall at h
    split at h
    · obtain ⟨after, -, hc⟩ := map_ok_iff.mp h
      cases hc
    · cases h
      intro code hc none
      simp only [code_callMessage, currentTarget_callMessage, txEnv_callMessage, hk,
          ↓reduceIte] at hc none ⊢
      exact hcode code hc none

/-- CALL and STATICCALL run the code of the address that they call, their own one too. -/
private theorem callsCode_callStep {kind : CallKind} {evm caller : Evm fork Meter} {message :
    Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hk : kind = .call ∨ kind = .staticcall)
    (h : callStep kind evm = .ok (.child caller message resume)) :
    CallsCode evm.state message := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  have c1 := (staticStep_popCallOperands h1).1
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  have s3 := (c1.trans (staticStep_accessAddress e1 call.address)).trans
    (staticStep_recordAccountRead _ call.address)
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, hc⟩
  · obtain ⟨⟨callee, e4⟩, h4, h⟩ := bind_ok_iff.mp h
    have s4 : StaticStep evm e4 := s3.trans (staticStep_accessDelegation h4)
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨e, hc⟩
    · obtain ⟨⟨subCall, e5⟩, h5, h⟩ := bind_ok_iff.mp h
      refine .of_staticStep (s4.trans (staticStep_payCall h5))
        (callsCode_finishCall hk (fun code hc none => ?_) h)
      have p5 := (staticStep_accessDelegation h4).trans (staticStep_payCall h5)
      rw [getAccount_of_staticStep p5, p5.tracker.rest] at hc
      rw [p5.message] at none
      exact accessDelegation_code h4 hc none
    · cases hc
  · cases hc

/-- A creation sends a message without a target. -/
private theorem target_createStep {createKind : CreateKind} {evm caller : Evm fork Meter}
    {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : createStep createKind evm = .ok (.child caller message resume)) :
        message.target = none := by
  obtain ⟨_, _, _, _, _, _, _, _, e5, _, -, -, -, -, -, h⟩ := createStepUsing_steps h
  have h := (genericCreateUsing_eq_ok h).2.2
  unfold launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨after, -, hc⟩ := map_ok_iff.mp h
    cases hc
  obtain ⟨address, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok h with hr | ⟨err, hc⟩
  · obtain ⟨e1, -, hr⟩ := bind_ok_iff.mp hr
    obtain ⟨e2, -, hr⟩ := bind_ok_iff.mp hr
    obtain ⟨state, -, hr⟩ := bind_ok_iff.mp hr
    split at hr
    · cases hr
      rfl
    · obtain ⟨e3, -, hr⟩ := bind_ok_iff.mp hr
      cases hr
  · cases hc

/-- A message instruction other than CALLCODE and DELEGATECALL calls the code of its address. -/
private theorem callsCode_message {op : Op} {run :
    -- Premises and conclusion of this step.
    Evm fork Meter → Except EvmError (StepResult fork Meter)}
    {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- Hypothesis for this step.
    (hrun : messageInstruction fork op = some run)
    -- Hypothesis for this step.
    (one : some op ≠ some .callcode) (two : some op ≠ some .delegatecall)
    -- Hypothesis for this step.
    (h : run evm = .ok (.child caller message resume)) (call : message.target ≠ none) :
    -- Conclusion part for this step.
    CallsCode evm.state message := by
  cases op with
  | call =>
    obtain rfl : callStep .call = run := Option.some.inj hrun
    exact callsCode_callStep (.inl rfl) h
  | staticcall =>
    by_cases late : .byzantium ≤ fork
    · have hrun : ((if .byzantium ≤ fork then some (callStep .staticcall) else none) <|>
          (none : Option (Evm fork Meter → Except EvmError (StepResult fork Meter)))) =
            some run := hrun
      rw [ite_eq_left late] at hrun
      obtain rfl : callStep .staticcall = run := Option.some.inj hrun
      exact callsCode_callStep (.inr rfl) h
    · have hrun : ((if .byzantium ≤ fork then some (callStep .staticcall) else none) <|>
          (none : Option (Evm fork Meter → Except EvmError (StepResult fork Meter)))) =
            some run := hrun
      rw [ite_eq_right late] at hrun
      cases hrun
  | callcode => exact absurd rfl one
  | delegatecall => exact absurd rfl two
  | create =>
    obtain rfl : createStep .create = run := Option.some.inj hrun
    exact absurd (target_createStep h) call
  | create2 =>
    have hrun : ((none : Option (Evm fork Meter → Except EvmError (StepResult fork Meter))) <|>
        (if .constantinople ≤ fork then some (createStep .create2) else none)) = some run := hrun
    by_cases late : .constantinople ≤ fork
    · rw [ite_eq_left late] at hrun
      obtain rfl : createStep .create2 = run := Option.some.inj hrun
      exact absurd (target_createStep h) call
    · rw [ite_eq_right late] at hrun
      cases hrun
  | _ => cases hrun

/-- A frame whose code borrows no code calls only the code of the address that it calls. -/
private theorem callsCode_step {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)} (own : NoBorrow evm.code)
    (h : step fork evm = .ok (.child caller message resume)) (call : message.target ≠ none) :
    CallsCode evm.state message := by
  rcases step_shape h with ⟨within, op, decoded, ⟨_, _, -, -, hc⟩ | ⟨run, hrun, hr⟩⟩ | hc
  · cases hc
  · have no := own fork evm.pc within
    rw [decoded] at no
    exact callsCode_message hrun no.1 no.2 hr call
  · cases hc

/-- What a start asks: a frame at the address runs `C`, and no creation goes there. -/
private def Runs (address : Address) (C : ByteArray) : BurnStart fork Meter → Prop
  | .frame evm | .body evm => evm.message.currentTarget = address → evm.code = C
  | .call message _ _ _ => message.currentTarget = address → message.code = C
  | .create message _ _ _ => message.currentTarget ≠ address

private theorem runs_child (hH : H ≠ EMPTY_CODE_HASH) (own : NoBorrow C)
    (real : delegatedAddress C = none)
    {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume))
    (runs : evm.message.currentTarget = address → evm.code = C)
    (home : Home address H C evm.state) : Runs address C (BurnStart.child caller message) := by
  have clear := clear_child hH h home
  cases htarget : message.target with
  | none =>
    simp only [BurnStart.child, htarget, Clear, Runs] at clear ⊢
    exact clear
  | some target =>
    simp only [BurnStart.child, htarget, Runs]
    intro hA
    have call : message.target ≠ none := by rw [htarget]; exact Option.some_ne_none _
    have calls : CallsCode evm.state message := by
      by_cases at_ : evm.message.currentTarget = address
      · exact callsCode_step (by rw [runs at_]; exact own) h call
      · exact step_eq_child_callsCode h call (by rw [hA]; exact Ne.symm at_)
    refine calls C (by rw [hA, home.1]; exact home.2) ?_
    simp only [delegateOf, real, ite_self]

/-- Each frame that a run reaches at the address runs the code of the contract there. -/
private theorem reached_code (hH : H ≠ EMPTY_CODE_HASH)
    (inj : ∀ other : ByteArray, EthLib.Cryptography.Hash.Keccak.keccak256 other = H → other = C)
    (own : NoBorrow C) (real : delegatedAddress C = none)
    {start : BurnStart fork Meter} {reached : Evm fork Meter}
    (h : RunReaches fork Meter start reached) (runs : Runs address C start)
    (home : Home address H C start.state) :
    reached.message.currentTarget = address → reached.code = C := by
  induction h with
  | here _ => exact runs
  | next _ hstep _ ih =>
    have same := stepRules_messageCode.step hstep
    exact ih (fun at_ => by rw [same.2]; exact runs (by rw [← same.1]; exact at_))
      (home_step hH inj hstep home)
  | childRun _ hstep _ ih =>
    exact ih (runs_child hH own real hstep runs home)
      (by rw [BurnStart.state_child]; exact home_caller hH inj hstep home)
  | @childTail evm caller child after reached message resume middle _ hstep run resumed _ ih =>
    have there := home_run hH inj run (clear_child hH hstep home)
      (by rw [BurnStart.state_child]; exact home_caller hH inj hstep home)
    have same := sameContext_of_step_eq_child hstep resumed
    have kept := stepRules_messageCode.step hstep
    refine ih (fun at_ => ?_) ?_
    · rw [same.code, code_incorporateChild, kept.1.2]
      exact runs (by rw [← kept.1.1, ← message_incorporateChild caller child, ← same.message]
                     exact at_)
    · simp only [BurnStart.state]
      rw [same.state, state_incorporateChild]
      exact there
  | body _ _ ih => exact ih runs home
  | call entered _ ih => exact ih runs (home_entered hH entered home)
  | create preparation _ ih =>
    exact ih (fun at_ => absurd at_ runs) (home_prepareCreation hH preparation runs home)

/-! ## The slot of a contract -/

variable {key : Bytes32}

/-- A contract that holds the code still holds it, and its slot holds the same word. -/
private def Stay (address : Address) (C : ByteArray) (key : Bytes32) (a b : TransactionState) :
    Prop :=
  HoldsCode address C a →
    HoldsCode address C b ∧ b.getStorage address key = a.getStorage address key

private theorem Stay.refl (tx : TransactionState) : Stay address C key tx tx := fun h => ⟨h, rfl⟩

private theorem Stay.trans {a b c : TransactionState} (one : Stay address C key a b)
    (two : Stay address C key b c) : Stay address C key a c := fun h =>
  ⟨(two (one h).1).1, (two (one h).1).2.trans (one h).2⟩

private theorem Stay.of_keeps {a b : TransactionState} (h : KeepsAt address C a b) :
    Stay address C key a b := fun x => ⟨(h x).1, congrFun (h x).2 key⟩

omit [GasMeter Meter] in
private theorem stay_static {a b : Evm fork Meter} (h : StaticStep a b) :
    Stay address C key a.state b.state := .of_keeps (keepsAt_staticStep h)

omit [GasMeter Meter] in
private theorem stay_context {a b : Evm fork Meter} (h : SameContext a b) :
    Stay address C key a.state b.state := stay_static (.of_sameContext h)

/-- What a message instruction does to the slot: nothing. -/
private def Calm (address : Address) (C : ByteArray) (key : Bytes32) (evm : Evm fork Meter) :
    StepResult fork Meter → Prop
  | .next after => Stay address C key evm.state after.state
  | .child caller _ _ => Stay address C key evm.state caller.state

omit [GasMeter Meter] in
private theorem Calm.lift {evm e : Evm fork Meter} {result : StepResult fork Meter}
    (one : Stay address C key evm.state e.state) (h : Calm address C key e result) :
    Calm address C key evm result := by
  cases result with
  | next _ => exact one.trans h
  | child _ _ _ => exact one.trans h

private theorem calm_finishCall {kind : CallKind} {call : CallOperands}
    {callee : Callee} {subCall newAccount expandBy : Nat} {evm : Evm fork Meter}
    {result : StepResult fork Meter}
    (h : finishCall kind call callee subCall newAccount expandBy evm = .ok result) :
    Calm address C key evm result := by
  unfold finishCall finishCallUsing at h
  split at h
  · cases h
  dsimp only at h
  have pre : StaticStep evm (callerFrame evm expandBy) :=
    ⟨.recordAccountRead _ _, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, rfl⟩
  split at h
  · obtain ⟨after, hs, rfl⟩ := map_ok_iff.mp h
    exact stay_static ((pre.trans (.of_sameContext (sameContext_refillStateGas _ _))).trans
      (staticStep_skipCall hs))
  · unfold genericCall at h
    split at h
    · obtain ⟨after, hs, rfl⟩ := map_ok_iff.mp h
      exact stay_static ((pre.trans (.of_sameContext (sameContext_refillStateGas _ _))).trans
        (staticStep_skipCall hs))
    · cases h
      exact stay_static pre

private theorem calm_callStep {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : callStep kind evm = .ok result) :
    Calm address C key evm result := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  have c1 := (staticStep_popCallOperands h1).1
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  have s3 := (c1.trans (staticStep_accessAddress e1 call.address)).trans
    (staticStep_recordAccountRead _ call.address)
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨⟨callee, e4⟩, h4, h⟩ := bind_ok_iff.mp h
    have s4 : StaticStep evm e4 := s3.trans (staticStep_accessDelegation h4)
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    · obtain ⟨⟨subCall, e5⟩, h5, h⟩ := bind_ok_iff.mp h
      exact (calm_finishCall h).lift (stay_static (s4.trans (staticStep_payCall h5)))
    · exact stay_static (s4.trans (staticStep_exceptionalHalt _ _))
  · exact stay_static (s3.trans (staticStep_exceptionalHalt _ _))

private theorem calm_launchCreate (hyp : CodeHyp C) {evm : Evm fork Meter} {value : U256}
    {initCode : ByteArray} {salt : CreateScheme} {result : StepResult fork Meter}
    (h : launchCreate evm value initCode salt = .ok result) : Calm address C key evm result := by
  unfold launchCreate launchCreateUsing at h
  dsimp only at h
  have pre : StaticStep evm
      (recordAccountRead { evm with returnData := .empty } evm.message.currentTarget) :=
    (StaticStep.of_sameContext (sameContext_returnData evm .empty)).trans
      (staticStep_recordAccountRead _ _)
  split at h
  · obtain ⟨after, hs, rfl⟩ := map_ok_iff.mp h
    exact stay_static (pre.trans (staticStep_skipCall hs))
  obtain ⟨target, -, h⟩ := bind_ok_iff.mp h
  have c0 : StaticStep evm (recordAccountRead (accessAddress (recordAccountRead
      { evm with returnData := .empty } evm.message.currentTarget) target).2 target) :=
    (pre.trans (staticStep_accessAddress _ target)).trans (staticStep_recordAccountRead _ target)
  rcases keepReads_eq_ok h with hr | ⟨e, rfl⟩
  · obtain ⟨e1, h1, hr⟩ := bind_ok_iff.mp hr
    obtain ⟨e2, h2, hr⟩ := bind_ok_iff.mp hr
    obtain ⟨state, hst, hr⟩ := bind_ok_iff.mp hr
    have c2 : StaticStep evm e2 := c0.trans (.of_sameContext
      ((chargeStateGas_sameContext h1).trans (chargeGas_sameContext h2)))
    have ms : Stay address C key evm.state state :=
      (stay_static c2).trans (.of_keeps (keepsAt_incrementNonce hyp (mapError_ok_iff.mp hst)))
    split at hr
    · cases hr
      exact ms
    · obtain ⟨e3, h3, hr⟩ := bind_ok_iff.mp hr
      cases hr
      exact ms.trans (stay_context ((sameContext_refillStateGas { e2 with state } _).trans
        ((pushWord_sameContext h3).trans ⟨rfl, rfl, rfl, rfl⟩)))
  · exact stay_static (c0.trans (staticStep_exceptionalHalt _ _))

private theorem calm_createStep (hyp : CodeHyp C) {createKind : CreateKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (h : createStep createKind evm = .ok result) :
    Calm address C key evm result := by
  obtain ⟨run, launched⟩ := createStepUsing_run h
  exact (calm_launchCreate hyp launched).lift (stay_context run.sameContext)

/-- An instruction other than SSTORE leaves the slot as it is. -/
private theorem stay_instruction (hyp : CodeHyp C) {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (since : op.since ≤ fork) (other : op ≠ .sstore)
    (hrun : instruction fork op = some run) (h : run evm = .ok after) :
    Stay address C key evm.state after.state := by
  apply instruction_cases hrun <;> intro hf
  · exact stay_context (stackOnlyStep_sameContext hf h)
  · exact stay_context (controlFlowStep_sameContext hf h)
  · exact stay_context (memoryDataStep_sameContext hf h)
  · exact stay_static (staticStep_returnOpStep hf h)
  · exact stay_context (environmentStep_sameContext hf h)
  · exact stay_static (staticStep_accountStep hf h)
  · cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hf
    case sload => subst hf; exact stay_static (staticStep_sloadStep h)
    case sstore => exact absurd rfl other
  · cases op <;> simp only [transientStorageStep, reduceCtorEq] at hf <;> split at hf <;>
      simp only [Option.some.injEq, reduceCtorEq] at hf <;> subst hf
    · exact stay_context (tloadStep_sameContext h)
    · obtain ⟨⟨_, e1⟩, h1, h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨_, e2⟩, h2, h⟩ := bind_ok_iff.mp h
      obtain ⟨e3, h3, h⟩ := bind_ok_iff.mp h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · cases h
        exact (stay_context ((popWord_sameContext h1).trans ((popWord_sameContext h2).trans
          (chargeGas_sameContext h3)))).trans (.of_keeps (.of_eq rfl (fun _ => rfl) rfl))
  · cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    obtain ⟨log, -, -, -, -, hs, -⟩ := logStep_eq_ok h
    rw [hs]
    exact .refl _
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    obtain ⟨word, -, paid, -, hpaid, -, -, ⟨refund, finished⟩ | halted⟩ :=
      selfdestructStep_eq_ok h
    · obtain ⟨ran, rfl⟩ := finishSelfdestruct_steps finished
      exact (stay_static hpaid).trans (.of_keeps (keepsAt_selfdestructTransfer hyp ran.stateOk))
    · obtain ⟨error, rfl⟩ := halted
      exact stay_static (hpaid.trans (staticStep_exceptionalHalt _ _))


/-! ## A step changes the slot only by an SSTORE of the contract -/

/-- The frame runs at the address, and its next step is an SSTORE that changes the slot. -/
private def Writes (address : Address) (key : Bytes32) (frame : Evm fork Meter) : Prop :=
  frame.message.currentTarget = address ∧
    (∃ within : frame.pc < frame.code.size,
      Op.ofByte fork frame.code[frame.pc] = some .sstore) ∧
    ∃ after, step fork frame = .ok (.next after) ∧
      after.state.getStorage address key ≠ frame.state.getStorage address key

private theorem step_eq_child_cases {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) :
    (∃ kind, callStep kind evm = .ok (.child caller message resume)) ∨
      ∃ kind, createStep kind evm = .ok (.child caller message resume) := by
  rcases step_eq_ok_iff.mp h with ⟨-, hc⟩ | ⟨_, _, _, ⟨_, _, -, -, hc⟩ | ⟨_, -, hrun, h⟩⟩
  · cases hc
  · cases hc
  · rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact .inl ⟨_, h⟩
    · exact .inr ⟨_, h⟩

private theorem next_stay (hyp : CodeHyp C)
    (inj : ∀ other : ByteArray, EthLib.Cryptography.Hash.Keccak.keccak256 other =
      EthLib.Cryptography.Hash.Keccak.keccak256 C → other = C) {evm after : Evm fork Meter}
    (h : step fork evm = .ok (.next after)) (none : ¬Writes address key evm) :
    Stay address C key evm.state after.state := by
  by_cases at_ : evm.message.currentTarget = address
  · rcases step_shape h with ⟨within, op, decoded, ⟨run, _, hrun, hr, same⟩ | ⟨run, hrun, hr⟩⟩ |
        same
    · cases same
      by_cases writes : op = .sstore
      · subst writes
        refine fun hold => ⟨home_step hyp.hash_ne inj h hold, ?_⟩
        exact Classical.byContradiction fun changed =>
          none ⟨at_, ⟨within, decoded⟩, after, h, changed⟩
      · have since : op.since ≤ fork := by
          simp only [Op.ofByte, Option.filter_eq_some_iff] at decoded
          simpa using decoded.2
        exact stay_instruction hyp since writes hrun hr
    · rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact calm_callStep hr
      · exact calm_createStep hyp hr
    · cases same
      exact .refl _
  · exact .of_keeps (((stepRules_keepsAt (fork := fork) (Meter := Meter) (address :=
      address) hyp).step h).2 at_)

private theorem caller_stay (hyp : CodeHyp C) {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) :
    Stay address C key evm.state caller.state := by
  rcases step_eq_child_cases h with ⟨_, h⟩ | ⟨_, h⟩
  · exact calm_callStep (address := address) (C := C) (key := key) h
  · exact calm_createStep (address := address) (key := key) hyp h

/-- A run in which no frame of the contract writes the slot leaves the slot as it is. -/
private theorem run_stay (hyp : CodeHyp C)
    -- Premises and conclusion of this step.
    (inj : ∀ other : ByteArray, EthLib.Cryptography.Hash.Keccak.keccak256 other =
      EthLib.Cryptography.Hash.Keccak.keccak256 C → other = C)
    {start : BurnStart fork Meter} {ended : Evm fork Meter} {burns : BurnLog}
    (h : RunBurns fork Meter start ended burns)
    -- Hypothesis for this step.
    (none : ∀ reached, RunReaches fork Meter start reached → ¬Writes address key reached)
    (clear : Clear address start)
    (home : HoldsCode address C start.state) : Stay address C key start.state ended.state := by
  have hH := hyp.hash_ne
  induction h with
  | stopped | skipPrecompile => exact Stay.refl _
  | halt | failedResume => exact stay_static (staticStep_exceptionalHalt _ _)
  | precompile _ _ hrun => exact stay_static (staticStep_runPrecompile hrun)
  | next running hstep _ ih =>
    exact (next_stay hyp inj hstep (none _ (.here _))).trans
      (ih (fun r hr => none r (.next running hstep hr)) trivial
        (home_step hH inj hstep home))
  | @child evm caller child after ended message resume middle rest running hstep run resumed _
      ihRun ihTail =>
    have clearChild := clear_child hH hstep home
    have homeChild : HoldsCode address C (BurnStart.child caller message).state := by
      rw [BurnStart.state_child]
      exact home_caller hH inj hstep home
    have there := home_run hH inj run clearChild homeChild
    have inside := ihRun (fun r hr => none r (.childRun running hstep hr)) clearChild homeChild
    rw [BurnStart.state_child] at inside
    have same : after.state = child.state := by
      rw [(sameContext_of_step_eq_child hstep resumed).state, state_incorporateChild]
    have tail := ihTail (fun r hr => none r (.childTail running hstep run resumed hr)) trivial
      (by simp only [BurnStart.state]; rw [same]; exact there)
    simp only [BurnStart.state] at tail
    rw [same] at tail
    exact (caller_stay hyp hstep).trans (inside.trans tail)
  | bodyFrame selected _ ih =>
    exact ih (fun r hr => none r (.body selected hr)) trivial home
  | @call message state entry substate entrySubstate meter ended burns entered run parent ih =>
    have inside := ih (fun r hr => none r (.call entered hr)) trivial
      (home_entered hH entered home)
    rcases rollbackOnError_cases state ended with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
    · exact .of_keeps (keepsAt_restoreTxState parent)
    · exact (Stay.of_keeps (keepsAt_entered hyp entered)).trans inside
  | createRollback _ _ _ rolled parent _ =>
    rw [rolled]
    exact .of_keeps (keepsAt_restoreTxState parent)
  | @createKeep message state prepared substate meter evm after burns preparation run _ kept ih =>
    have inside := ih (fun r hr => none r (.create preparation hr)) trivial
      (home_prepareCreation hH preparation clear home)
    have all := (Stay.of_keeps (key := key)
      (keepsAt_prepareCreation hyp preparation (Ne.symm clear))).trans inside
    have ne : address ≠ evm.message.currentTarget := by rw [run.message_eq]; exact Ne.symm clear
    rcases kept with hk | hk
    · rw [hk]
      exact all
    · exact all.trans (.of_keeps (keepsAt_setCode hyp hk ne fun bad => bad.1 (inj _ bad.2)))

/-! ## One message, one transaction -/

/-- What the proof needs to know of a code and its hash. -/
private def Known (H : Hash32) (C : ByteArray) : Prop :=
  H ≠ EMPTY_CODE_HASH ∧
    (∀ other : ByteArray, EthLib.Cryptography.Hash.Keccak.keccak256 other = H → other = C) ∧
    C.size ≠ 0 ∧ delegatedAddress C = none

/-- An authorization keeps the code of a contract, whoever signs it. -/
private theorem home_authorization (known : Known H C) {chainId : Nat} {done done' :
    Delegations Meter}
    {auth : Authorization} (h : applyAuthorization fork chainId done auth = .ok done')
    (home : Home address H C done.state) : Home address H C done'.state := by
  obtain ⟨hH, inj, size, real⟩ := known
  rcases applyAuthorization_cases h with rfl | ⟨other, -, -, ⟨-, rfl⟩ |
    ⟨accepts, paid, st, refund, pay, delegated, rfl⟩⟩
  · exact home
  · refine home.keep hH (.of_eq (getAccount_recordAccountRead _ _ _)) fun held => ?_
    unfold Held at held ⊢
    simpa using held
  · by_cases same : other = address
    · subst same
      have refuse := authorityAccepts_of_code (auth := auth) (by rw [home.1]; exact home.2) size
        (isValidDelegation_false real)
      rw [refuse] at accepts
      cases accepts
    · obtain ⟨paidState, -, -⟩ := state_payAuthorization pay
      obtain ⟨out, -⟩ := sameOutside_delegate delegated
      refine home.keep hH (.of_eq ?_) fun held => ?_
      · dsimp only
        rw [out.getAccount_eq (by simpa using Ne.symm same), paidState,
          getAccount_recordAccountRead]
      · obtain ⟨coded, hc, hd⟩ := bind_ok_iff.mp delegated
        obtain ⟨bumped, hn, hd⟩ := bind_ok_iff.mp hd
        cases hd
        refine held_of_getCode (getCode_modifyState hn) (held_setCode hH inj hc ?_)
        rw [paidState]
        unfold Held at held ⊢
        simpa using held

private theorem home_authorizations (known : Known H C) {chainId : Nat} :
    ∀ (auths : List Authorization) {start done : Delegations Meter},
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      Home address H C start.state → Home address H C done.state
  | [], _, _, h, home => by
    cases h
    exact home
  | auth :: rest, _, _, h, home => by
    obtain ⟨next, one, h⟩ := bind_ok_iff.mp h
    exact home_authorizations known rest h (home_authorization known one home)

/-- The first frame keeps the code of the contract, and runs it when it calls the contract. -/
private theorem home_firstFrame (known : Known H C) {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid = .ok first)
    (home : Home address H C state) :
    Home address H C first.state ∧ (message.target = some address → first.message.code = C) := by
  have hH := known.1
  have read : ∀ {s : TransactionState} (a : Address), Home address H C s →
      Home address H C (s.recordAccountRead a) := fun a hs =>
    hs.keep hH (.of_eq (getAccount_recordAccountRead _ _ _)) fun held => by
      unfold Held at held ⊢
      simpa using held
  cases htarget : message.target with
  | none =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htarget h
    exact ⟨read _ home, fun hc => by cases hc⟩
  | some target =>
    obtain ⟨done, hdone, seen, meter, code, hseen, -, hc, hframe⟩ :=
      prepareFirstFrame_call_eq_ok htarget h
    have home1 : Home address H C done.state := home_authorizations known auths hdone home
    have home2 : Home address H C seen := by
      rw [hseen]
      split
      · exact read _ home1
      · exact home1
    have home3 := read target home2
    have runs : target = address → code = C := by
      intro at_
      subst at_
      rw [home3.1, home3.2] at hc
      exact (Except.ok.inj hc).symm
    rcases hframe with ⟨-, rfl⟩ | ⟨delegate, meter, code, hd, -, -, rfl⟩
    · exact ⟨home3, fun at_ => runs (Option.some.inj at_)⟩
    · refine ⟨read _ home3, fun at_ => ?_⟩
      rw [runs (Option.some.inj at_)] at hd
      simp [delegateOf, known.2.2.2] at hd

variable [LawfulGasMeter Meter]

private theorem messageCall_home (cancun : .dencun ≤ fork)
    -- Premises and conclusion of this step.
    (known : Known H C) {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- Hypothesis for this step.
    (fresh : address ∉ state.createdAccounts)
    -- Hypothesis for this step.
    (unmarked : ∀ marked, marked ∉ substate.accountsToDelete)
    -- Hypothesis for this step.
    (_target : ∀ t, message.target = some t → message.currentTarget = t)
    (home : Home address H C state) :
    -- Conclusion part for this step.
    Home address H C output.state ∧ address ∉ output.accountsToDelete := by
  have hH := known.1
  have marks := accountsToDelete_processMessageCall cancun h unmarked
  rw [processMessageCall_unfold] at h
  rcases hfirst : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid with
    ⟨e, read⟩ | first
  · rw [hfirst] at h
    dsimp only at h
    split at h
    · cases h
    · cases h
      exact ⟨home, by simp [CallOutput.ofHalt]⟩
  rw [hfirst] at h
  dsimp only at h
  obtain ⟨-, -, -, hcur⟩ := substate_prepareFirstFrame hfirst
  have home1 := (home_firstFrame known hfirst home).1
  have coded1 : (first.state.getAccount address).codeHash ≠ EMPTY_CODE_HASH := home1.1 ▸ hH
  have fresh1 : address ∉ first.state.createdAccounts := by
    rw [createdAccounts_prepareFirstFrame hfirst]
    exact fresh
  rcases hsome : message.target with _ | t
  · have hnone := hsome
    rw [hsome] at h
    dsimp only at h
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    have ne : first.message.currentTarget ≠ address := by
      rw [hcur]
      intro heq
      obtain ⟨run, -⟩ := prepareFirstFrame_create_steps hnone hfirst
      have empty : (state.getAccount message.currentTarget).codeHash = EMPTY_CODE_HASH := by
        simpa using (accountDeployable_eq_true_iff.mp run.deployable).2
      rw [heq] at empty
      exact hH (home.1.symm.trans empty)
    obtain ⟨log, burns⟩ := (processMessage_runBurns first.message.gas).2 _ _ _ _ _ rfl _ hrun
    refine ⟨?_, fun mem => ?_⟩
    · rw [state_ofFrame]
      exact home_run hH known.2.1 burns ne home1
    · have created := marks address mem
      rw [state_ofFrame] at created
      have guard : (first.state.getAccount first.message.currentTarget).nonce ≠
          EthLib.Execution.State.MAX_NONCE := by
        rw [prepareFirstFrame_create_nonce hnone hfirst]
        decide
      rcases (createsFresh_processCreateMessage guard hrun).fresh address created fresh1 with
        h0 | h0
      · exact coded1 h0.2
      · exact ne h0.symm
  · rw [hsome] at h
    dsimp only at h
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨log, burns⟩ := (processMessage_runBurns first.message.gas).1 _ _ _ _ _ rfl _ hrun
    refine ⟨?_, fun mem => ?_⟩
    · rw [state_ofFrame]
      exact home_run hH known.2.1 burns trivial home1
    · have created := marks address mem
      rw [state_ofFrame] at created
      rcases (createsFresh_processMessage hrun).fresh address created fresh1 with h0 | h0
      · exact coded1 h0.2
      · exact h0.elim

/-- The removal of the empty touched accounts keeps a contract with code and its slot. -/
private theorem same_destroyTouched (tx : TransactionState) (touched : List Address)
    (coded : (tx.getAccount address).codeHash ≠ EMPTY_CODE_HASH) :
    (tx.destroyTouchedEmptyAccounts fork touched).getAccount address = tx.getAccount address ∧
      (tx.destroyTouchedEmptyAccounts fork touched).getStorage address key =
        tx.getStorage address key := by
  unfold TransactionState.destroyTouchedEmptyAccounts
  split
  · exact ⟨rfl, rfl⟩
  · induction touched generalizing tx with
    | nil => exact ⟨rfl, rfl⟩
    | cons other rest ih =>
      rw [List.foldl_cons]
      by_cases hempty : tx.accountExistsAndIsEmpty other = true
      · have ne : address ≠ other := fun same => by
          subst same
          refine absurd ?_ coded
          unfold TransactionState.getAccount
          rw [(accountExistsAndIsEmpty_iff_eq_some tx address).mp hempty]
          rfl
        have kept : (tx.destroyAccount other).getAccount address = tx.getAccount address := by
          simp [TransactionState.getAccount_destroyAccount, ne]
        have slot : (tx.destroyAccount other).getStorage address key =
            tx.getStorage address key := by
          simp [TransactionState.getStorage_destroyAccount, ne]
        simp only [hempty, ↓reduceIte]
        have tail := ih _ (by rw [kept]; exact coded)
        rw [kept, slot] at tail
        exact tail
      · simp only [hempty, Bool.false_eq_true, ↓reduceIte]
        exact ih _ coded

private theorem held_creditEther {other : Address} {amount : Nat} {s t : TransactionState}
    (h : creditEther fork s other amount = .ok t) (hs : Held H C s) : Held H C t := by
  unfold creditEther at h
  split at h
  · exact held_of_getCode (getCode_modifyState h) hs
  · cases h

private theorem held_settleGas {sender : Address} {env : BlockEnvironment fork}
    {tx : Transaction} {gasLeft refund used : Nat} {state state' : TransactionState}
    (hfork : .paris ≤ fork) (h : settleGas env state sender tx gasLeft refund = .ok (state', used))
    (hs : Held H C state) : Held H C state' := by
  unfold settleGas at h
  obtain ⟨refunded, hrefund, h⟩ := bind_ok_iff.mp h
  obtain ⟨paid, hpay, h⟩ := bind_ok_iff.mp h
  cases h
  have h1 := held_creditEther hrefund hs
  unfold payBeneficiary at hpay
  split at hpay
  · rename_i hc
    exact absurd hfork (Nat.not_le_of_lt hc.2.1)
  · exact held_creditEther hpay h1

private theorem home_buyGas (hH : H ≠ EMPTY_CODE_HASH) {env : BlockEnvironment fork}
    {state bought : TransactionState} {sender : Address} {tx : Transaction}
    (away : sender ≠ address) (h : buyGas env state sender tx = .ok bought)
    (home : Home address H C state) :
    Home address H C bought := by
  refine home.keep hH ?_ (held_of_getCode (by
    unfold buyGas at h
    obtain ⟨s1, h1, h2⟩ := bind_ok_iff.mp h
    exact (getCode_modifyState h2).trans (getCode_modifyState h1)))
  exact .of_eq ((sameOutside_buyGas h).getAccount_eq (by simpa using away.symm))

/-- The frame writes the slot, with the code of the contract if it borrows none. -/
private def Takes (address : Address) (key : Bytes32) (C : ByteArray) (frame :
    Evm fork Meter) : Prop :=
  Writes address key frame ∧ (NoBorrow C → frame.code = C)

private theorem hyp_of_known (known : Known (EthLib.Cryptography.Hash.Keccak.keccak256 C) C) :
    CodeHyp C := ⟨known.1, known.2.2.2⟩

private theorem messageCall_stay
    -- Premises and conclusion of this step.
    (known : Known (EthLib.Cryptography.Hash.Keccak.keccak256 C) C) {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- Hypothesis for this step.
    (target : ∀ t, message.target = some t → message.currentTarget = t)
    (quiet : CallAll (Meter := Meter) (fun reached => ¬Takes address key C reached) chainId
      message state substate auths paid)
    (home : HoldsCode address C state) : Stay address C key state output.state := by
  have hyp := hyp_of_known known
  have hH := known.1
  rw [processMessageCall_unfold] at h
  rcases hfirst : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid with
    ⟨e, read⟩ | first
  · rw [hfirst] at h
    dsimp only at h
    split at h
    · cases h
    · cases h
      exact .of_keeps (.of_eq rfl (fun _ => rfl) rfl)
  rw [hfirst] at h
  dsimp only at h
  obtain ⟨-, -, htarget, hcur⟩ := substate_prepareFirstFrame hfirst
  obtain ⟨home1, code1⟩ := home_firstFrame known hfirst home
  have stay1 : Stay address C key state first.state :=
    .of_keeps (prepareFirstFrame_keepsAt hyp (fun t ht => (target t ht).symm)
      (fun _ _ bad => bad.1 (known.2.1 _ bad.2)) hfirst).1
  have clear1 : message.target = none → first.message.currentTarget ≠ address := fun hnone => by
    rw [hcur]
    intro heq
    obtain ⟨made, -⟩ := prepareFirstFrame_create_steps hnone hfirst
    have empty : (state.getAccount message.currentTarget).codeHash = EMPTY_CODE_HASH := by
      simpa using (accountDeployable_eq_true_iff.mp made.deployable).2
    rw [heq] at empty
    exact hH (home.1.symm.trans empty)
  have none1 : ∀ reached, RunReaches fork Meter first.start reached →
      ¬Writes address key reached := by
    intro reached reach writes
    refine quiet first hfirst reached reach ⟨writes, fun own => ?_⟩
    refine reached_code hH known.2.1 own known.2.2.2 reach ?_ ?_ writes.1
    · unfold FirstFrame.start
      rcases hsome : message.target with _ | t
      · rw [htarget, hsome]
        exact clear1 hsome
      · rw [htarget, hsome]
        intro at_
        exact code1 (by rw [hsome, ← target t hsome, ← hcur, at_])
    · unfold FirstFrame.start
      cases first.message.target <;> exact home1
  unfold FirstFrame.start at none1
  rw [htarget] at none1
  rcases hsome : message.target with _ | t
  · rw [hsome] at h none1
    dsimp only at h
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨burnt, burns⟩ := (processMessage_runBurns first.message.gas).2 _ _ _ _ _ rfl _ hrun
    rw [state_ofFrame]
    exact stay1.trans (run_stay hyp known.2.1 burns none1 (clear1 hsome) home1)
  · rw [hsome] at h none1
    dsimp only at h
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    obtain ⟨burnt, burns⟩ := (processMessage_runBurns first.message.gas).1 _ _ _ _ _ rfl _ hrun
    rw [state_ofFrame]
    exact stay1.trans (run_stay hyp known.2.1 burns none1 trivial home1)

/-- The contract keeps its code, and its slot holds the same word in both states. -/
private def Safe (address : Address) (key : Bytes32) (C : ByteArray) (a b : TransactionState) :
    Prop :=
  HoldsCode address C b ∧ Stay address C key a b

private theorem run_safe (cancun : .dencun ≤ fork)
    -- Premises and conclusion of this step.
    (known : Known (EthLib.Cryptography.Hash.Keccak.keccak256 C) C)
    {env : BlockEnvironment fork} {block : BlockState} {included : Included}
    {tx : Transaction} {out : TransactionOutput}
    -- Hypothesis for this step.
    (h : runTransaction Meter env block included tx = .ok out)
    -- Hypothesis for this step.
    (sender : included.sender ≠ address)
    -- Hypothesis for this step.
    (quiet : TransactionAll Meter (fun reached => ¬Takes address key C reached)
      env block included tx out)
    (home : HoldsCode address C (.ofBlock block)) :
    -- Conclusion part for this step.
    Safe address key C (.ofBlock block) out.state := by
  obtain ⟨target, bought, message, output, settled, run⟩ := runTransaction_eq_ok h
  have quiet1 := quiet run
  obtain ⟨htarget, hbought, hmessage, houtput, -, hsettle, hdelete⟩ := run
  have created : bought.createdAccounts = ∅ := by
    obtain ⟨mid, hmid, hfee⟩ := bind_ok_iff.mp hbought
    rw [createdAccounts_modifyState hfee, createdAccounts_modifyState hmid]
    rfl
  have paris : Fork.paris ≤ fork := Nat.le_trans (by decide) cancun
  have home1 := home_buyGas known.1 sender hbought home
  have hyp := hyp_of_known known
  have stay1 : Stay address C key (.ofBlock block) bought := .of_keeps (keepsAt_buyGas hyp hbought)
  have place : ∀ t, message.target = some t → message.currentTarget = t :=
    fun t ht => (recipient_of_transactionMessage htarget hmessage t ht).symm
  obtain ⟨home2, unmarked⟩ := messageCall_home cancun known houtput
    (by simp [created]) (by simp) place home1
  have stay2 := messageCall_stay known houtput place quiet1 home1
  have home3 : HoldsCode address C settled :=
    Home.keep known.1 home2 (fun _ => (settleGas_accounts hsettle address).2.2.1)
      (held_settleGas paris hsettle)
  have stay3 : Stay address C key output.state settled := .of_keeps (keepsAt_settleGas hyp hsettle)
  obtain ⟨deleted, same, final⟩ := deleteAccounts_eq_ok hdelete
  have last : out.state.getAccount address = settled.getAccount address ∧
      out.state.getStorage address key = settled.getStorage address key := by
    have out0 : address ∉ output.accountsToDelete.toList := by simpa using unmarked
    have first := same.getAccount_eq (address := address) out0
    have slot := (same address out0).2.1 key
    have tail := same_destroyTouched (fork := fork) (key := key) deleted
      output.touchedAccounts.toList (by rw [first, home3.1]; exact known.1)
    rw [first, slot, ← final] at tail
    exact tail
  have home4 : HoldsCode address C out.state :=
    Home.keep known.1 home3 (.of_eq last.1)
      (held_of_getCode (funext fun c => getCode_deleteAccounts hdelete (codeHash := c)))
  exact ⟨home4, stay1.trans (stay2.trans (stay3.trans fun _ => ⟨home4, last.2⟩))⟩

/-- No frame of the run of the transaction, with the meter of the fork, writes the slot. -/
private def TxQuiet (address : Address) (key : Bytes32) (C : ByteArray)
    (env : BlockEnvironment fork) (block : BlockState)
    (included : Included) (tx : Transaction) (out : TransactionOutput) : Prop :=
  (fork < .glamsterdam →
    TransactionAll Nat (fun reached => ¬Takes address key C reached) env block included tx out) ∧
  (.glamsterdam ≤ fork → TransactionAll StateGasMeter (fun reached => ¬Takes address key C reached)
    env block included tx out)

private theorem transaction_safe (cancun : .dencun ≤ fork)
    -- Premises and conclusion of this step.
    (known : Known (EthLib.Cryptography.Hash.Keccak.keccak256 C) C)
    {env : BlockEnvironment fork} {block : BlockState} {included : Included}
    {tx : Transaction} {out : TransactionOutput}
    -- Hypothesis for this step.
    (h : processTransaction env block included tx = .ok out)
    -- Hypothesis for this step.
    (sender : included.sender ≠ address) (quiet : TxQuiet address key C env block included tx out)
    (home : HoldsCode address C (.ofBlock block)) :
    -- Conclusion part for this step.
    Safe address key C (.ofBlock block) out.state := by
  by_cases late : .glamsterdam ≤ fork
  · rw [processTransaction_of_glamsterdam late] at h
    exact run_safe cancun known h sender (quiet.2 late) home
  · rw [processTransaction_of_lt_glamsterdam (Nat.lt_of_not_le late)] at h
    exact run_safe cancun known h sender (quiet.1 (Nat.lt_of_not_le late)) home

open EthLib.Execution.Blocks

/-- No frame of the system call, with the meter of the fork, writes the slot. -/
private def SysQuiet (address : Address) (key : Bytes32) (C : ByteArray)
    (env : BlockEnvironment fork) (block : BlockState)
    (target : Address) (data : ByteArray) : Prop :=
  (fork < .glamsterdam → CallAll (Meter := Nat) (fun reached => ¬Takes address key C reached)
    env.chainId.toNat (systemMessage env target data) (.ofBlock block)
    (systemSubstate env target) [] ∅) ∧
  (.glamsterdam ≤ fork → CallAll (Meter := StateGasMeter)
    (fun reached => ¬Takes address key C reached)
    env.chainId.toNat (systemMessage env target data) (.ofBlock block)
    (systemSubstate env target) [] ∅)

private theorem systemCall_safe (cancun : .dencun ≤ fork)
    (known : Known (EthLib.Cryptography.Hash.Keccak.keccak256 C) C) {env : BlockEnvironment fork}
    {block : BlockState} {target : Address} {data : ByteArray} {out : SystemCallOutput}
    (h : systemCall env block target data = .ok out)
    (quiet : SysQuiet address key C env block target data)
    (home : HoldsCode address C (.ofBlock block)) :
    Safe address key C (.ofBlock block) out.postState := by
  rw [systemCall_unfold] at h
  dsimp only at h
  split at h
  · rename_i late
    obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact ⟨(messageCall_home cancun known hcall (by simp [TransactionState.ofBlock])
        (by simp [systemSubstate, Substate.empty]) (fun t ht => Option.some.inj ht) home).1,
      messageCall_stay known hcall (fun t ht => Option.some.inj ht) (quiet.2 late) home⟩
  · rename_i late
    obtain ⟨call, hcall, h⟩ := bind_ok_iff.mp h
    cases h
    exact ⟨(messageCall_home cancun known hcall (by simp [TransactionState.ofBlock])
        (by simp [systemSubstate, Substate.empty]) (fun t ht => Option.some.inj ht) home).1,
      messageCall_stay known hcall (fun t ht => Option.some.inj ht)
        (quiet.1 (Nat.lt_of_not_le late)) home⟩

private theorem home_join {body body' : BodyState} {tx : TransactionState}
    (h : body.joinCall tx = .ok body') (home : HoldsCode address C tx) :
    HoldsCode address C (.ofBlock body'.blockState) := by
  refine ⟨by rw [BodyState.getAccount_joinCall h address]; exact home.1, ?_⟩
  unfold BodyState.joinCall at h
  obtain ⟨builder, -, h⟩ := bind_ok_iff.mp h
  cases h
  exact (getCode_incorporateTxIntoBlock tx _).trans home.2

private theorem stay_join {body body' : BodyState} {tx : TransactionState}
    (h : body.joinCall tx = .ok body') : Stay address C key tx (.ofBlock body'.blockState) := by
  intro hold
  refine ⟨home_join h hold, ?_⟩
  unfold BodyState.joinCall at h
  obtain ⟨builder, -, h⟩ := bind_ok_iff.mp h
  cases h
  exact getStorage_incorporateTxIntoBlock tx address key

/-- A body in which no frame writes the slot, where the body runs it. -/
private structure BodyQuiet (address : Address) (key : Bytes32) (C : ByteArray)
    (env : BlockEnvironment fork)
    (block : Block fork Transaction) (start : BlockState) : Prop where
  roots : ∀ hDencun : .dencun ≤ fork, SysQuiet address key C env start BEACON_ROOTS_ADDRESS
    ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩
  history : ∀ (hDencun : .dencun ≤ fork) out mid,
    systemCall env start BEACON_ROOTS_ADDRESS
      ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ = .ok out →
    (BodyState.init start).joinCall out.postState = .ok mid → .pectra ≤ fork →
    SysQuiet address key C env mid.blockState HISTORY_STORAGE_ADDRESS
      ⟨block.header.parentHash.toArray⟩
  transactions : ∀ body before tx index included out,
    startSystemCalls env block.header.parentHash (.init start) = .ok body →
    FoldVisits (fun before item => applyTransaction env item.2 before item.1)
      ⟨body, .zero, 0, [], [], []⟩ block.transactions.zipIdx before (tx, index) →
    checkInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included →
    processTransaction env before.block included tx = .ok out →
    TxQuiet address key C env before.block included tx out
  requests : ∀ body txs state withdrawn before contract,
    startSystemCalls env block.header.parentHash (.init start) = .ok body →
    applyTransactions env body block.transactions = .ok txs →
    (∀ hShapella : .shapella ≤ fork,
      withdrawalState fork txs.body.blockState (block.withdrawals hShapella) = .ok state) →
    (txs.body.beginBlockAccessIndex
      (UInt32.ofNat (block.transactions.length + 1))).joinCall state = .ok withdrawn →
    .pectra ≤ fork →
    FoldVisits (readRequest env) { body := withdrawn, requestLists := [] }
      (requestContracts fork) before contract →
    SysQuiet address key C env before.body.blockState contract.address .empty

private theorem body_safe (cancun : .dencun ≤ fork)
    -- Premises and conclusion of this step.
    (known : Known (EthLib.Cryptography.Hash.Keccak.keccak256 C) C)
    {config : ChainConfig} {env : BlockEnvironment fork} {block : Block fork Transaction}
    {start : BlockState} {output : BlockOutput fork}
    -- Hypothesis for this step.
    (h : applyBody config env block start = .ok output)
    (quiet : BodyQuiet address key C env block start)
    (home : HoldsCode address C (.ofBlock start)) :
    -- Conclusion part for this step.
    Safe address key C (.ofBlock start) (.ofBlock output.block) := by
  let P : BlockState → Prop := fun b => Safe address key C (.ofBlock start) (.ofBlock b)
  have paris : Fork.paris ≤ fork := Nat.le_trans (by decide) cancun
  have hShapella : Fork.shapella ≤ fork := Nat.le_trans (by decide) cancun
  have join : ∀ {b : BlockState} {body body' : BodyState} {tx : TransactionState}, P b →
      Safe address key C (.ofBlock b) tx → body.joinCall tx = .ok body' → P body'.blockState :=
    fun hb hs hj => ⟨home_join hj hs.1,
      hb.2.trans (hs.2.trans (stay_join hj))⟩
  obtain ⟨state, body, txs, withdrawn, requested, hState, hBody, hTxs, hW, hNotW, hRequests,
    hRewards, -⟩ := applyBody_eq_ok h
  rw [daoTransfer_of_paris_le paris] at hState
  cases hState
  obtain ⟨mid, hFirst, hNoFirst, hSecond, hNoSecond⟩ := startSystemCalls_eq_ok hBody
  have h₀ : P start := ⟨home, Stay.refl _⟩
  have h₁ : P body.blockState := by
    obtain ⟨one, hOne, hJoinOne⟩ := hFirst cancun
    have hmid : P mid.blockState :=
      join h₀ (systemCall_safe cancun known hOne (quiet.roots cancun) h₀.1) hJoinOne
    by_cases hPectra : .pectra ≤ fork
    · obtain ⟨out, hOut, hJoin⟩ := hSecond hPectra
      exact join hmid (systemCall_safe cancun known hOut
        (quiet.history cancun one mid hOne hJoinOne hPectra) hmid.1) hJoin
    · rw [hNoSecond hPectra]
      exact hmid
  have h₂ : P txs.body.blockState := by
    have hTxs' := hTxs
    rw [applyTransactions_unfold] at hTxs'
    refine foldlM_ok_invariant_of_visits (fun b : BodyOutput fork => P b.body.blockState)
      (fun b item after visits hb hstep => ?_) h₁ hTxs'
    obtain ⟨tx, index⟩ := item
    obtain ⟨run, rfl⟩ := applyTransaction_steps hstep
    have sender : run.included.sender ≠ address := fun heq => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, code, hgc, hcond⟩ :=
        checkInclusion_eq_ok_iff.mp run.includedOk
      have there : HoldsCode address C (.ofBlock b.block) := hb.1
      rw [heq] at hgc hcond
      rw [there.1] at hgc hcond
      have same : code = C := Except.ok.inj (hgc.symm.trans there.2)
      rcases hcond with empty | ⟨-, valid⟩
      · exact known.1 empty
      · rw [same, isValidDelegation_false known.2.2.2] at valid
        cases valid
    exact join hb (transaction_safe cancun known run.outOk sender
      (quiet.transactions body b tx index _ _ hBody visits run.includedOk run.outOk) hb.1)
      run.bodyOk
  obtain ⟨tx, hTx, hJoin⟩ := hW hShapella
  have h₃ : P withdrawn.blockState :=
    join h₂ (foldlM_ok_invariant (Safe address key C (.ofBlock txs.body.blockState))
      (fun _ _ _ hs step => ⟨(keepsAt_createEther (hyp_of_known known) step hs.1).1,
        hs.2.trans (.of_keeps (keepsAt_createEther (hyp_of_known known) step))⟩)
      ⟨h₂.1, Stay.refl _⟩ hTx) hJoin
  have h₄ : P requested.blockState := by
    obtain ⟨hNoPectra, hPectra⟩ := blockRequests_eq_ok hRequests
    by_cases hp : .pectra ≤ fork
    · obtain ⟨_, read, -, hRead, hResult⟩ := hPectra hp
      rw [(RequestsOutput.mk.inj hResult).1]
      refine foldlM_ok_invariant_of_visits (fun s : RequestsOutput => P s.body.blockState)
        (fun s contract s' visits hs hstep => ?_) h₃ hRead
      obtain ⟨out, hOut, hJoin', -⟩ := readRequest_eq_ok hstep
      exact join hs (systemCall_safe cancun known (checkedSystemCall_ok hOut).2.1
        (quiet.requests body txs tx withdrawn s contract hBody hTxs (fun _ => hTx) hJoin hp
          visits) hs.1) hJoin'
    · rw [(RequestsOutput.mk.inj (hNoPectra hp)).1]
      exact h₃
  obtain ⟨last, htx, hblock⟩ := runAsTransaction_eq_ok hRewards
  rw [hblock]
  rw [payRewards_of_paris_le paris] at htx
  cases htx
  have same := TransactionState.getAccount_ofBlock_incorporateTxIntoBlock
    (.ofBlock requested.blockState) address
  have home5 : HoldsCode address C
      (.ofBlock
        (TransactionState.ofBlock requested.blockState).incorporateTxIntoBlock.blockState) :=
    ⟨by rw [same]; exact h₄.1.1, (getCode_incorporateTxIntoBlock _ _).trans h₄.1.2⟩
  exact ⟨home5, h₄.2.trans fun _ =>
    ⟨home5, getStorage_incorporateTxIntoBlock (.ofBlock requested.blockState) address key⟩⟩

private theorem getStorage_start {s : State} :
    (TransactionState.ofBlock ⟨s, ∅, ∅, ∅, ∅⟩).getStorage address key =
      s.getStorage address key := by
  simp [TransactionState.getStorage, TransactionState.ofBlock, State.getStorage, StorageMap.slot]

private theorem getCode_start {s : State} (hH : H ≠ EMPTY_CODE_HASH) :
    (TransactionState.ofBlock ⟨s, ∅, ∅, ∅, ∅⟩).getCode H = s.getCode H := by
  simp only [TransactionState.getCode, TransactionState.ofBlock]
  split
  · rename_i empty
    exact absurd empty hH
  · rfl

private theorem safe_applyChanges (hH :
    EthLib.Cryptography.Hash.Keccak.keccak256 C ≠ EMPTY_CODE_HASH)
    {start : TransactionState} {block : BlockState}
    (safe : Safe address key C start (.ofBlock block)) :
    Safe address key C start (.ofBlock ⟨block.applyChanges, ∅, ∅, ∅, ∅⟩) := by
  have same := BlockState.getAccount_applyChanges block address
  have home : HoldsCode address C (.ofBlock ⟨block.applyChanges, ∅, ∅, ∅, ∅⟩) := by
    refine ⟨by rw [same]; exact safe.1.1, ?_⟩
    rw [getCode_start hH]
    exact (BlockState.getCode_applyChanges block _).trans safe.1.2
  exact ⟨home, safe.2.trans fun _ =>
    ⟨home, getStorage_start.trans (BlockState.getStorage_applyChanges block address key)⟩⟩

/-- The first block that is not quiet starts from a chain where the slot is as it was. -/
private theorem chain_safe (known : Known (EthLib.Cryptography.Hash.Keccak.keccak256 C) C)
    -- Premises and conclusion of this step.
    {chain last : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)}
    (run : ChainRunTo chain blocks last)
    -- Hypothesis for this step.
    (forks : ∀ entry ∈ blocks, .dencun ≤ entry.1)
    {start : TransactionState}
    (safe : Safe address key C start (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩)) :
    -- Conclusion part for this step.
    Safe address key C start (.ofBlock ⟨last.state, ∅, ∅, ∅, ∅⟩) ∨
    -- Conclusion part for this step.
    ∃ earlier fork block later mid hashes, blocks = earlier ++ ⟨fork, block⟩ :: later ∧
      -- Conclusion part for this step.
      ChainRunTo chain earlier mid ∧
      -- Conclusion part for this step.
      Safe address key C start (.ofBlock ⟨mid.state, ∅, ∅, ∅, ∅⟩) ∧
      -- Conclusion part for this step.
      recentHashes mid.recent = .ok hashes ∧
      -- Conclusion part for this step.
      (∃ body, startSystemCalls
        (blockEnvironment mid.config hashes block.header none)
        block.header.parentHash (.init ⟨mid.state, ∅, ∅, ∅, ∅⟩) = .ok body) ∧
      -- Conclusion part for this step.
      ¬BodyQuiet address key C (blockEnvironment mid.config hashes block.header none)
        block ⟨mid.state, ∅, ∅, ∅, ∅⟩ := by
  induction run with
  | nil => exact .inl safe
  | @cons chain last fork block post rest checkSeal transition _ ih =>
    have cancun := forks _ List.mem_cons_self
    obtain ⟨-, -, hashes, output, _, there, hbody, -, -, rfl⟩ := stateTransition_eq_ok transition
    by_cases quiet : BodyQuiet address key C
        (blockEnvironment chain.config hashes block.header none) block
        ⟨chain.state, ∅, ∅, ∅, ∅⟩
    · have one := body_safe cancun known hbody quiet safe.1
      rcases ih (fun e he => forks e (List.mem_cons_of_mem _ he))
          (safe_applyChanges known.1 ⟨one.1, safe.2.trans one.2⟩) with
        done | ⟨earlier, f, b, later, mid, known', split, reach, rest'⟩
      · exact .inl done
      · exact .inr ⟨⟨fork, block⟩ :: earlier, f, b, later, mid, known', by rw [split]; rfl,
          .cons checkSeal transition reach, rest'⟩
    · obtain ⟨state, body, _, _, _, hState, hBody, -⟩ := applyBody_eq_ok hbody
      rw [daoTransfer_of_paris_le (Nat.le_trans (by decide) cancun)] at hState
      cases hState
      exact .inr ⟨[], fork, block, rest, chain, hashes, rfl, .nil _, safe, there, ⟨body, hBody⟩,
        quiet⟩

end Code

open EthLib.Execution.Blocks

/-- The storage of a contract changes only by an SSTORE of a run of that contract. -/
theorem storage_change_of_sstore
    -- A chain run of accepted blocks from Dencun onward.
    {chain last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
    -- The blocks take `chain` to `last`.
    (run : ChainRunTo chain blocks last)
    -- Every block in the run is from Dencun or later.
    (forks : ∀ entry ∈ blocks, .dencun ≤ entry.1)
    -- Before the blocks, the contract holds nonempty non-delegated code with a unique hash.
    {contract : Address} {code : ByteArray}
    -- The contract has a nonempty code hash.
    (hasCode : (chain.account contract).codeHash ≠ EMPTY_CODE_HASH)
    -- The state stores the contract code under its hash.
    (stored : chain.state.getCode (chain.account contract).codeHash = .ok code)
    -- The account code hash is the Keccak-256 hash of the code.
    (hashed : (chain.account contract).codeHash =
      EthLib.Cryptography.Hash.Keccak.keccak256 code)
    -- The contract code is nonempty.
    (nonempty : code.size ≠ 0)
    -- The contract code is not an EIP-7702 delegation.
    (real : delegatedAddress code = none)
    -- No other bytecode shares the contract's Keccak-256 hash.
    (unique : ∀ other : ByteArray, EthLib.Cryptography.Hash.Keccak.keccak256 other =
      (chain.account contract).codeHash → other = code)
    -- Take any slot of its storage, such as the balance of an account in a token.
    (key : Bytes32) :
    -- A frame writes the slot when it runs an SSTORE at the contract that changes the slot.
    let writes : ∀ {fork : Fork} {Meter : Type} [GasMeter Meter], Evm fork Meter → Prop :=
      fun {fork _} _ frame => frame.message.currentTarget = contract ∧
        (∃ within : frame.pc < frame.code.size,
          Op.ofByte fork frame.code[frame.pc] = some .sstore) ∧
        (∃ after, step fork frame = .ok (.next after) ∧
          after.state.getStorage contract key ≠ frame.state.getStorage contract key) ∧
        ((∀ (f : Fork) (i : Nat) (hi : i < code.size),
            Op.ofByte f code[i] ≠ some .callcode ∧ Op.ofByte f code[i] ≠ some .delegatecall) →
          frame.code = code)
    -- Either the slot holds the same word after all the blocks,
    last.state.getStorage contract key = chain.state.getStorage contract key ∨
    -- or there is a block before which it still does, and in that block a frame writes it.
    ∃ earlier fork block later mid hashes,
      blocks = earlier ++ ⟨fork, block⟩ :: later ∧ ChainRunTo chain earlier mid ∧
      mid.state.getStorage contract key = chain.state.getStorage contract key ∧
      recentHashes mid.recent = .ok hashes ∧
      let env := blockEnvironment mid.config hashes block.header none
      let first : BlockState := ⟨mid.state, ∅, ∅, ∅, ∅⟩
      ∃ body, startSystemCalls env block.header.parentHash (.init first) = .ok body ∧
        -- The frame belongs to a transaction, run where the block runs it,
        ((∃ before tx index included out,
          FoldVisits (fun before item => applyTransaction env item.2 before item.1)
            ⟨body, .zero, 0, [], [], []⟩ block.transactions.zipIdx before (tx, index) ∧
          checkInclusion env.chainId env before.gas (.ofBlock before.block) tx = .ok included ∧
          processTransaction env before.block included tx = .ok out ∧
          ((fork < .glamsterdam ∧
              ¬TransactionAll Nat (fun frame => ¬writes frame) env before.block included tx out) ∨
            (.glamsterdam ≤ fork ∧ ¬TransactionAll StateGasMeter (fun frame => ¬writes frame)
              env before.block included tx out))) ∨
        -- Or a frame of a system call of the block writes it.
        ∃ start target data,
          ((start = first ∧ target = BEACON_ROOTS_ADDRESS ∧
              ∃ hDencun : .dencun ≤ fork,
                data = ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩) ∨
            (∃ (hDencun : .dencun ≤ fork) (out : SystemCallOutput) (between : BodyState),
              systemCall env first BEACON_ROOTS_ADDRESS
                ⟨(env.parentBeaconBlockRoot hDencun).toArray⟩ = .ok out ∧
              (BodyState.init first).joinCall out.postState = .ok between ∧
              start = between.blockState ∧ target = HISTORY_STORAGE_ADDRESS ∧
              data = ⟨block.header.parentHash.toArray⟩) ∨
            ∃ txs state withdrawn before contract,
              applyTransactions env body block.transactions = .ok txs ∧
              (∀ hShapella : .shapella ≤ fork, withdrawalState fork txs.body.blockState
                (block.withdrawals hShapella) = .ok state) ∧
              (txs.body.beginBlockAccessIndex
                (UInt32.ofNat (block.transactions.length + 1))).joinCall state = .ok withdrawn ∧
              FoldVisits (readRequest env) { body := withdrawn, requestLists := [] }
                (requestContracts fork) before contract ∧
              start = before.body.blockState ∧ target = contract.address ∧ data = .empty) ∧
          ((fork < .glamsterdam ∧ ¬CallAll (Meter := Nat) (fun frame => ¬writes frame)
              env.chainId.toNat (systemMessage env target data) (.ofBlock start)
              (systemSubstate env target) [] ∅) ∨
            (.glamsterdam ≤ fork ∧ ¬CallAll (Meter := StateGasMeter) (fun frame => ¬writes frame)
              env.chainId.toNat (systemMessage env target data) (.ofBlock start)
              (systemSubstate env target) [] ∅))) := by
  intro writes
  rw [hashed] at hasCode stored unique
  have known : Known (EthLib.Cryptography.Hash.Keccak.keccak256 code) code :=
    ⟨hasCode, unique, nonempty, real⟩
  have takes : ∀ {fork : Fork} {Meter : Type} [GasMeter Meter] {frame : Evm fork Meter},
      ¬writes frame → ¬Takes contract key code frame :=
      fun no yes => no ⟨yes.1.1, yes.1.2.1, yes.1.2.2, yes.2⟩
  have start : HoldsCode contract code (.ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩) :=
    ⟨hashed, by rw [getCode_start hasCode]; exact stored⟩
  rcases chain_safe known run forks (address := contract) (key := key)
    (start := .ofBlock ⟨chain.state, ∅, ∅, ∅, ∅⟩)
    ⟨start, Stay.refl _⟩ with
    done | ⟨earlier, fork, block, later, mid, hashes, split, reach, safe, there, ⟨body, hBody⟩,
      loud⟩
  · exact .inl (getStorage_start.symm.trans ((done.2 start).2.trans getStorage_start))
  refine .inr ⟨earlier, fork, block, later, mid, hashes, split, reach,
    getStorage_start.symm.trans ((safe.2 start).2.trans getStorage_start), there, ?_⟩
  intro env first
  refine ⟨body, hBody, ?_⟩
  apply Classical.byContradiction
  intro none
  have noTx := fun h => none (.inl h)
  have noSys := fun h => none (.inr h)
  have sys : ∀ start target data, _ → SysQuiet contract key code env start target data :=
    fun start target data place =>
      ⟨fun early => Classical.byContradiction fun bad => noSys ⟨start, target, data, place,
          .inl ⟨early, fun all => bad fun one hf r hr => takes (all one hf r hr)⟩⟩,
        fun late => Classical.byContradiction fun bad => noSys ⟨start, target, data, place,
          .inr ⟨late, fun all => bad fun one hf r hr => takes (all one hf r hr)⟩⟩⟩
  refine loud ⟨fun hDencun => sys _ _ _ (.inl ⟨rfl, rfl, hDencun, rfl⟩),
    fun hDencun out between hOut hJoin _ =>
      sys _ _ _ (.inr (.inl ⟨hDencun, out, between, hOut, hJoin, rfl, rfl, rfl⟩)),
    fun body' before tx index included out hBody' visits hIn hOut => ?_,
    fun body' txs state withdrawn before request hBody' hTxs hState hJoin _ visits => ?_⟩
  · cases hBody.symm.trans hBody'
    refine ⟨fun early => Classical.byContradiction fun bad => ?_,
      fun late => Classical.byContradiction fun bad => ?_⟩
    · exact noTx ⟨before, tx, index, included, out, visits, hIn, hOut, .inl ⟨early,
        fun all => bad fun run one hf r hr => takes (all run one hf r hr)⟩⟩
    · exact noTx ⟨before, tx, index, included, out, visits, hIn, hOut, .inr ⟨late,
        fun all => bad fun run one hf r hr => takes (all run one hf r hr)⟩⟩
  · cases hBody.symm.trans hBody'
    exact sys _ _ _ (.inr (.inr ⟨txs, state, withdrawn, before, request, hTxs, hState, hJoin,
      visits, rfl, rfl, rfl⟩))

end EthLib.Execution.Proofs.Blocks.StorageIsolation
