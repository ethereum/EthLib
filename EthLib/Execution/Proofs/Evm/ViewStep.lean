module

public import EthLib.Execution.Proofs.Evm.ViewInstruction
import EthLib.Base.Proofs.Except

/-!
# Frame views and recorded reads across calls and creations

The caller passes the view to the child and keeps its own view when it resumes.

The child starts with the caller's reads, and the caller keeps the child's reads.

Source: [EIP-8141, Introspection][view].

[view]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#introspection
-/

@[expose] public section

namespace EthLib.Execution.Evm.ExecutionMap

open EthLib.Execution.State
open EthLib.Base (Address Fork U256)

variable (v : ExecutionMap) {fork : Fork} {Meter : Type}

private theorem pure_eq (e : Evm fork Meter) :
    (v.evm e).message.txEnv.pure = e.message.txEnv.pure := by
  simp only [evm, message, ViewMap.message, TransactionEnvironment.pure]
  cases e.message.txEnv.frame with
  | none => rfl
  | some w =>
    rcases v.mode_target_map w with ⟨h, h'⟩ | ⟨f, g, h, h', hm, _⟩
    · simp only [Option.map_some, Option.any_some, h, h']
    · simp only [Option.map_some, Option.any_some, h, h', hm]

private theorem bindSteps {α : Type} {x : Except EvmError α}
    {k k' : α → Except EvmError (StepResult fork Meter)}
    (h : ∀ a, v.Steps (k a) (k' a)) : v.Steps (x >>= k) (x >>= k') := by
  cases x with
  | error => exact Eq.refl _
  | ok a => exact h a

private theorem iteSteps {p : Prop} [Decidable p]
    {a b a' b' : Except EvmError (StepResult fork Meter)}
    (ha : v.Steps a a') (hb : v.Steps b b') :
    v.Steps (if p then a else b) (if p then a' else b') := by
  by_cases h : p
  · simpa only [h, ↓reduceIte] using ha
  · simpa only [h, ↓reduceIte] using hb

private theorem next {x y : Except EvmError (Evm fork Meter)} (h : y = v.evm <$> x) :
    v.Steps (.next <$> x) (.next <$> y) := by
  subst y
  cases x with
  | error => exact Eq.refl _
  | ok a => exact Step.next a

private theorem operands_eq (k : CallKind) (e : Evm fork Meter) :
    popCallOperands k (v.evm e) =
      (fun p => (p.1, v.evm p.2)) <$> popCallOperands k e := by
  by_cases h : k.sendsValue <;>
    simp only [popCallOperands, popCallValue, h, ↓reduceIte, Bool.false_eq_true,
      popWord_evm, bind_map_left, Base.ok_bind, map_bind, map_pure]

private theorem scheme_eq (k : CreateKind) (e : Evm fork Meter) :
    k.popScheme (v.evm e) = (fun p => (p.1, v.evm p.2)) <$> k.popScheme e := by
  cases k
  · rfl
  · simp only [CreateKind.popScheme, popWord_evm, bind_map_left, map_bind, map_pure]

variable [GasMeter Meter]

private theorem keep (e : Evm fork Meter) {x y : Except EvmError (StepResult fork Meter)}
    (h : v.Steps x y) :
    v.Steps (keepReads e .next x) (keepReads (v.evm e) .next y) := by
  cases x <;> cases y <;> simp only [Steps, Base.ExceptRel] at h
  · cases h
    simp only [keepReads]
    split
    · exact Eq.refl _
    · exact Step.next _
  · exact h

private theorem delegation_eq (e : Evm fork Meter) (a : Address) (gas : Nat) :
    accessDelegation (v.evm e) a gas =
      (fun p => (p.1, v.evm p.2)) <$> accessDelegation e a gas := by
  simp only [accessDelegation, bindDelegation, map_bind, accessAddress_evm, recordAccountRead_evm]
  refine congrArg (fun k => _ >>= k) (funext fun code => ?_)
  split
  · simp only [map_bind, map_pure]
    rfl
  · rfl

private theorem pay_eq (k : CallKind) (c : CallOperands) (m g n : Nat) (e : Evm fork Meter) :
    payCall k c m g n (v.evm e) = (fun p => (p.1, v.evm p.2)) <$> payCall k c m g n e := by
  simp only [payCall_eq]
  split <;> simp only [chargeGas_evm, chargeStateGas_evm, bind_map_left, map_bind, map_pure] <;> rfl

private theorem skip_eq (e : Evm fork Meter) (g r : Nat) :
    skipCall (v.evm e) g r = v.evm <$> skipCall e g r := by
  simp only [skipCall, pushWord, evm, bind_assoc, pure_bind, map_bind, map_pure]
  rfl

private theorem incorporate_eq (e c : Evm fork Meter) :
    incorporateChild fork (v.evm e) (v.evm c) = v.evm (incorporateChild fork e c) := by
  by_cases h : c.error.isNone <;>
    simp only [incorporateChild, evm, h, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem resumeCall_eq (e : Evm fork Meter) (n : Nat) (i j : U256) (c : Evm fork Meter) :
    resumeCall fork (v.evm e) n i j (v.evm c) = v.evm <$> resumeCall fork e n i j c := by
  simp only [resumeCall, incorporate_eq]
  by_cases h : c.error.isNone <;>
    simp only [pushWord, evm, h, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind,
      map_bind, map_pure] <;> rfl

private theorem resumeCreate_eq (e : Evm fork Meter) (n : Nat) (a : Address) (c : Evm fork Meter) :
    resumeCreate fork (v.evm e) n a (v.evm c) = v.evm <$> resumeCreate fork e n a c := by
  simp only [resumeCreate, incorporate_eq]
  by_cases h : c.error.isNone <;>
    simp only [pushWord, evm, h, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind,
      map_bind, map_pure] <;> rfl

private theorem finish (k : CallKind) (c : CallOperands) (callee : Callee) (g n m : Nat)
    (e : Evm fork Meter) :
    v.Steps (finishCall k c callee g n m e) (finishCall k c callee g n m (v.evm e)) := by
  have caller : callerFrame (v.evm e) m = v.evm (callerFrame e m) := by
    simp only [callerFrame, recordAccountRead, evm, ReadMap.recordAccountRead]
    rfl
  have refill (a : Evm fork Meter) : refillStateGas (v.evm a) n = v.evm (refillStateGas a n) := rfl
  simp only [finishCall, finishCallUsing, genericCall, caller, refill]
  apply v.iteSteps
  · exact Eq.refl _
  apply v.iteSteps
  · exact v.next (v.skip_eq _ _ _)
  apply v.iteSteps
  · exact v.next (v.skip_eq _ _ _)
  · exact Step.child _ _ _ _ (v.resumeCall_eq _ _ _ _)

private theorem call (k : CallKind) (e : Evm fork Meter) :
    v.Steps (callStep k e) (callStep k (v.evm e)) := by
  -- Check the static and pure restrictions before charging for the target and its delegate.
  simp only [callStep_eq, operands_eq, bind_map_left, pure_eq, accessAddress_evm,
    recordAccountRead_evm, delegation_eq, pay_eq]
  apply v.bindSteps
  rintro ⟨c, e⟩
  apply v.iteSteps
  · exact Eq.refl _
  apply v.iteSteps
  · exact Eq.refl _
  apply v.bindSteps
  intro
  -- A halt keeps reads up to the same point in both calls.
  apply v.keep
  apply v.bindSteps
  rintro ⟨callee, e⟩
  apply v.keep
  apply v.bindSteps
  rintro ⟨g, e⟩
  exact v.finish _ _ _ _ _ _ _

omit [GasMeter Meter] in
private theorem collision (e : Evm fork Meter) :
    v.Steps (do let a ← pushWord e 0; return .next (advance a))
      (do let a ← pushWord (v.evm e) 0; return .next (advance a)) := by
  rw [v.pushWord_evm, bind_map_left]
  apply v.bindSteps
  intro after
  exact Step.next _

private theorem launch (e : Evm fork Meter) (value : U256) (code : ByteArray)
    (scheme : CreateScheme) :
    v.Steps (launchCreate e value code scheme) (launchCreate (v.evm e) value code scheme) := by
  have empty : { v.evm e with returnData := .empty } =
      v.evm { e with returnData := .empty } := rfl
  simp only [launchCreate, launchCreateUsing, empty, recordAccountRead_evm, accessAddress_evm,
    chargeStateGas_evm, chargeGas_evm, bind_map_left]
  simp only [state_evm, ReadMap.incrementNonce, mapError_state, bind_map_left]
  apply v.iteSteps
  · exact v.next (v.skip_eq _ _ _)
  apply v.bindSteps
  intro a
  apply v.keep
  apply v.bindSteps
  intro paid
  apply v.bindSteps
  intro charged
  apply v.bindSteps
  intro state
  apply v.iteSteps
  -- A deployable address starts a child with the changed view.
  --
  -- A collision pushes zero.
  · let caller := { charged with gas := GasMeter.drain charged.gas, state }
    exact Step.child caller _ _ _ (v.resumeCreate_eq caller _ a)
  · exact v.collision _

private theorem create (k : CreateKind) (e : Evm fork Meter) :
    v.Steps (createStep k e) (createStep k (v.evm e)) := by
  simp only [createStep, createStepUsing, genericCreateUsing, popWord_evm, scheme_eq,
    chargeGasAndMemory_evm, bind_map_left]
  apply v.iteSteps
  · exact Eq.refl _
  apply v.bindSteps
  rintro ⟨value, e⟩
  apply v.bindSteps
  rintro ⟨start, e⟩
  apply v.bindSteps
  rintro ⟨size, e⟩
  apply v.bindSteps
  rintro ⟨scheme, e⟩
  apply v.bindSteps
  intro paid
  apply v.iteSteps
  · exact Eq.refl _
  apply v.iteSteps
  · exact Eq.refl _
  exact v.launch paid value _ scheme

/-- Every step respects the changes to the view and reads, including the pure context check. -/
theorem step_related (e : Evm fork Meter) :
    v.Steps (step fork e) (step fork (v.evm e)) := by
  unfold step stepWith
  have pc : (v.evm e).pc = e.pc := rfl
  have code : (v.evm e).code = e.code := rfl
  by_cases h : e.pc < e.code.size
  · simp only [pc, code, h, dite_true, pure_eq, id]
    cases Op.ofByte fork e.code[e.pc] with
    | none => exact Eq.refl _
    | some op =>
      dsimp only
      apply v.iteSteps
      · exact Eq.refl _
      cases hi : instruction (Meter := Meter) fork op with
      | some run => exact v.next (v.instruction_evm hi e)
      | none =>
        dsimp only
        cases hm : messageInstruction (Meter := Meter) fork op with
        | none => exact Eq.refl _
        | some run =>
          rcases messageInstruction_eq_some hm with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact v.call k e
          · exact v.create k e
  · simp only [pc, code, h, dite_false, id]
    exact v.next rfl

end EthLib.Execution.Evm.ExecutionMap

namespace EthLib.Execution.Evm.ViewMap

open EthLib.Base (Fork)

variable (v : ViewMap) {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- Every step respects the view change, including the pure context check before dispatch. -/
theorem step_related (e : Evm fork Meter) :
    v.Steps (step fork e) (step fork (v.evm e)) := by
  have h : v.execution.Steps (step fork e) (step fork (v.evm e)) := v.execution.step_related e
  generalize step fork e = x at h ⊢
  generalize step fork (v.evm e) = y at h ⊢
  cases x <;> cases y <;>
    simp only [Steps, ExecutionMap.Steps, Base.ExceptRel] at h ⊢ <;> try exact h
  cases h with
  | next => exact .next _
  | child _ _ _ _ commutes => exact .child _ _ _ _ commutes

end EthLib.Execution.Evm.ViewMap
