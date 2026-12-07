module

import EthLib.Execution.Proofs.Evm.Instructions.Return
public import EthLib.Execution.Proofs.Evm.Call.ChargeSteps
public import EthLib.Execution.Proofs.Evm.Call.Run

/-!
# Proofs: each instruction changes the meter of its frame only through the meter operations

A relation of two meters may hold of each operation that a frame applies to its meter.

Then it holds from the meter of a frame before each successful instruction to the meter after it.

A pop, a push, an access and a record of a read keep the meter.

The instructions that charge only execution gas follow from the rules for such charges.

The meter operations are a charge, a refill, a halt, a revert, a drain, a credit and an absorb.

Each section below covers instructions that change the meter other than by such a charge.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256 toAddressMasked)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The rules for a relation `Q` of two meters to hold from a frame to every frame after it.

It must be reflexive and transitive.

It must hold of each operation that a frame applies to its meter. -/
structure MeterRules (Q : Meter → Meter → Prop) : Prop where
  /-- Every meter is related to itself. -/
  refl : ∀ meter, Q meter meter
  /-- The relation is transitive. -/
  trans : ∀ {a b c}, Q a b → Q b c → Q a c
  -- A frame charges execution gas or state gas, refills state gas, exhausts and rolls back.
  /-- A charge of execution gas keeps the relation. -/
  charge : ∀ {meter after : Meter} {amount : Nat}, GasMeter.charge meter amount = .ok after →
    Q meter after
  /-- A charge of state gas keeps the relation. -/
  chargeState : ∀ {meter after : Meter} {amount : Nat},
    GasMeter.chargeState meter amount = .ok after → Q meter after
  /-- A refill of state gas keeps the relation. -/
  refill : ∀ (meter : Meter) (amount : Nat), Q meter (GasMeter.refill meter amount)
  /-- An exceptional halt keeps the relation. -/
  exhaust : ∀ meter : Meter, Q meter (GasMeter.exhaust meter)
  /-- A revert keeps the relation. -/
  rollback : ∀ meter : Meter, Q meter (GasMeter.rollback meter)
  -- A call or a creation drains the reservoir and credits back a message that never ran.
  --
  -- It also absorbs the meter of a message.
  /-- Passing on the reservoir keeps the relation. -/
  drain : ∀ meter : Meter, Q meter (GasMeter.drain meter)
  /-- Taking back a message that never ran keeps the relation. -/
  credit : ∀ (meter : Meter) (gas reservoir : Nat), Q meter (GasMeter.credit meter gas reservoir)
  -- The child of an absorb may be any meter.
  /-- Taking in the meter of any message that ran keeps the relation. -/
  absorb : ∀ (meter child : Meter) (succeeded : Bool),
    Q meter (GasMeter.absorb meter child succeeded)

namespace MeterRules

variable {Q : Meter → Meter → Prop}

/-- The meter rules, read on the meters of two frames, give the rules of execution gas. -/
theorem toChargeRules (rules : MeterRules Q) :
    ChargeRules (fork := fork) (fun a b : Evm fork Meter => Q a.gas b.gas) where
  trans := rules.trans
  static _ gas _ := gas ▸ rules.refl _
  charge h := rules.charge h
  tstore _ _ _ _ := rules.refl _
  log _ _ := rules.refl _

/-! ## The parts of an instruction -/

/-- A pop keeps the meter. -/
theorem popWord_keeps (rules : MeterRules Q) {evm after : Evm fork Meter} {x : U256}
    (h : popWord evm = .ok (x, after)) : Q evm.gas after.gas :=
  rules.toChargeRules.popWord_keeps h

/-- A push keeps the meter. -/
theorem pushWord_keeps (rules : MeterRules Q) {evm after : Evm fork Meter} {x : U256}
    (h : pushWord evm x = .ok after) : Q evm.gas after.gas :=
  rules.toChargeRules.pushWord_keeps h

/-- A charge of execution gas keeps the relation. -/
theorem chargeGas_keeps (rules : MeterRules Q) {evm after : Evm fork Meter} {amount : Nat}
    (h : chargeGas evm amount = .ok after) : Q evm.gas after.gas :=
  rules.toChargeRules.chargeGas_keeps h

/-- A charge of state gas keeps the relation. -/
theorem chargeStateGas_keeps (rules : MeterRules Q) {evm after : Evm fork Meter} {amount : Nat}
    (h : chargeStateGas evm amount = .ok after) : Q evm.gas after.gas := by
  obtain ⟨_, hc, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact rules.chargeState hc

/-- A refill of state gas keeps the relation. -/
theorem refillStateGas_keeps (rules : MeterRules Q) (evm : Evm fork Meter) (amount : Nat) :
    Q evm.gas (refillStateGas evm amount).gas :=
  rules.refill _ _

/-- A refill of the state gas of a slot keeps the relation. -/
theorem refillSlotStateGas_keeps (rules : MeterRules Q) (evm : Evm fork Meter) (address : Address)
    (key : Bytes32) (amount : Nat) : Q evm.gas (refillSlotStateGas evm address key amount).gas := by
  unfold refillSlotStateGas
  split
  · exact rules.refill _ _
  · dsimp only
    split
    · exact rules.refl _
    · split
      · exact rules.refill _ _
      · exact rules.refl _

/-- A charge of the state gas of a slot keeps the relation. -/
theorem chargeSlotStateGas_keeps (rules : MeterRules Q) {evm after : Evm fork Meter}
    {address : Address} {key : Bytes32} {amount : Nat}
    (h : chargeSlotStateGas evm address key amount = .ok after) : Q evm.gas after.gas := by
  obtain ⟨_, _, hc, rfl⟩ := chargeSlotStateGas_eq_ok h
  exact (rules.chargeStateGas_keeps hc :)

/-- A charge of a price and of the growth of memory keeps the relation. -/
theorem chargeGasAndMemory_keeps (rules : MeterRules Q) {evm after : Evm fork Meter}
    {cost : Nat} {ranges : List (U256 × U256)}
    (h : chargeGasAndMemory evm cost ranges = .ok after) : Q evm.gas after.gas :=
  rules.toChargeRules.chargeGasAndMemory_keeps h

/-- An access to an address keeps the meter. -/
theorem accessAddress_keeps (rules : MeterRules Q) (evm : Evm fork Meter) (address : Address) :
    Q evm.gas (accessAddress evm address).2.gas :=
  rules.toChargeRules.accessAddress_keeps evm address

/-- An access to a slot keeps the meter. -/
theorem accessStorageKey_keeps (rules : MeterRules Q) (evm : Evm fork Meter) (address : Address)
    (key : Bytes32) : Q evm.gas (accessStorageKey evm address key).2.gas :=
  rules.toChargeRules.accessStorageKey_keeps evm address key

/-- An exceptional halt keeps the relation. -/
theorem exceptionalHalt_keeps (rules : MeterRules Q) (evm : Evm fork Meter) (e : EvmError) :
    Q evm.gas (exceptionalHalt evm e).gas :=
  rules.exhaust _

/-! ## SSTORE -/

/-- SSTORE keeps the relation, when it pays and when it halts once it has read the slot. -/
theorem sstoreStep_keeps (rules : MeterRules Q) {evm after : Evm fork Meter}
    (h : sstoreStep evm = .ok after) : Q evm.gas after.gas := by
  unfold sstoreStep at h
  split at h
  · cases h
  obtain ⟨⟨word, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨new, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
  have pre := rules.trans (rules.trans (rules.popWord_keeps h1) (rules.popWord_keeps h2))
    (rules.accessStorageKey_keeps e2 e2.message.currentTarget (U256.toBeBytes word))
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · cases h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    have r3 := rules.chargeGas_keeps h3
    have r4 := rules.chargeSlotStateGas_keeps h4
    have r2 := rules.refillSlotStateGas_keeps (recordStorageRead
      (accessStorageKey e2 e2.message.currentTarget (U256.toBeBytes word)).2
      e2.message.currentTarget (U256.toBeBytes word)) e2.message.currentTarget
      (U256.toBeBytes word) (sstoreStateRefill fork
        (e2.state.getStorageOriginal e2.message.currentTarget (U256.toBeBytes word))
        (e2.state.getStorage e2.message.currentTarget (U256.toBeBytes word)) new)
    have r := rules.trans r2 (rules.trans r3 r4)
    exact (rules.trans pre r :)
  · exact (rules.trans pre (rules.exhaust _) :)

/-- SLOAD and SSTORE keep the relation. -/
theorem storageStep_keeps (rules : MeterRules Q) {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hf : storageStep op = some f) (h : f evm = .ok after) : Q evm.gas after.gas := by
  cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hf <;> subst hf
  case sload => exact rules.toChargeRules.sloadStep_keeps h
  case sstore => exact rules.sstoreStep_keeps h

/-! ## SELFDESTRUCT and SETCODEFROM -/

/-- SELFDESTRUCT keeps the relation. -/
theorem selfdestructOpStep_keeps (rules : MeterRules Q) {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hf : selfdestructOpStep fork op = some f) (h : f evm = .ok after) :
    Q evm.gas after.gas := by
  cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
  subst hf
  unfold selfdestructStep at h
  by_cases hs : fork ≥ .glamsterdam ∧ evm.message.isStatic = true
  · simp only [hs, and_self, ↓reduceIte] at h
    cases h
  simp only [hs, ↓reduceIte] at h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  have pre := rules.trans (rules.popWord_keeps h1)
    (rules.accessAddress_keeps e1 (toAddressMasked w))
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    unfold finishSelfdestruct at h
    split at h
    · cases h
    · obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact (rules.trans pre (rules.trans (rules.chargeGas_keeps h2 :)
        (rules.chargeStateGas_keeps h3)) :)
  · exact (rules.trans pre (rules.exhaust _) :)

/-- SETCODEFROM keeps the relation. -/
theorem setcodefromOpStep_keeps (rules : MeterRules Q) {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hf : setcodefromOpStep fork op = some f) (h : f evm = .ok after) :
    Q evm.gas after.gas := by
  cases op <;> simp only [setcodefromOpStep, Option.some.injEq, reduceCtorEq] at hf
  subst hf
  unfold setcodefromStep at h
  by_cases hs : evm.message.isStatic = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at h
    cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at h
  by_cases hc : Blocks.isSystemContract fork evm.message.currentTarget = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  obtain ⟨⟨own, e1'⟩, ho, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  -- The check of the own code keeps the meter.
  have p1 : Q e1.gas e1'.gas := by
    rcases runsOwnCode_frame ho with rfl | ⟨d, rfl⟩
    · exact rules.refl _
    · exact rules.refl _
  -- A halt from here keeps the frame of the check.
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  rotate_left
  · exact rules.trans (rules.popWord_keeps h1) (rules.trans p1 (rules.exhaust _))
  cases own
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [↓reduceIte] at h
  obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
  have pre : Q evm.gas e2.gas :=
    rules.trans (rules.trans (rules.trans (rules.popWord_keeps h1) p1)
      (rules.accessAddress_keeps e1' (toAddressMasked w))) (rules.chargeGas_keeps h2)
  replace pre : Q evm.gas (recordAccountRead e2 (toAddressMasked w)).gas := pre
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨valid, -, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact (rules.trans pre (rules.pushWord_keeps h3) :)
    · obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
      have p4 : Q evm.gas e4.gas := rules.trans pre (rules.chargeGas_keeps h4)
      replace p4 : Q evm.gas (recordAccountRead e4 e4.message.currentTarget).gas := p4
      split at h
      · obtain ⟨e7, h7, h⟩ := Base.bind_ok_iff.mp h
        obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
        cases h
        have p7 : Q evm.gas e7.gas := rules.trans p4 (rules.chargeGas_keeps h7)
        have q := rules.pushWord_keeps h6
        exact (rules.trans p7 q :)
      · obtain ⟨e8, h8, h⟩ := Base.bind_ok_iff.mp h
        cases h8
        obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
        cases h
        have q := rules.pushWord_keeps h6
        exact (rules.trans p4 q :)
  · exact (rules.trans pre (rules.exhaust _) :)

/-! ## The instructions of a frame transaction -/

/-- APPROVE keeps the relation, whether it approves or reverts. -/
theorem approveStep_keeps (rules : MeterRules Q) {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) : Q evm.gas after.gas := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
  have pre := rules.trans (rules.popWord_keeps h1) (rules.trans (rules.popWord_keeps h2)
    (rules.trans (rules.popWord_keeps h3) (rules.chargeGasAndMemory_keeps h4)))
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
    exact pre
  split at h
  · cases h
    exact pre
  split at h
  · cases h
    exact pre
  · cases h
  · cases h
  · obtain ⟨_, h5, h⟩ := Base.bind_ok_iff.mp h
    cases h
    have r5 := rules.chargeStateGas_keeps h5
    exact (rules.trans pre r5 :)

/-- Each instruction of a frame transaction keeps the relation. -/
theorem frameStep_keeps (rules : MeterRules Q) {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hf : frameStep fork op = some f) (h : f evm = .ok after) : Q evm.gas after.gas := by
  by_cases hop : op = .approve
  · subst hop
    unfold frameStep at hf
    split at hf
    · simp only [Option.some.injEq] at hf
      subst hf
      exact rules.approveStep_keeps h
    · cases hf
  · exact rules.toChargeRules.frameStep_keeps_of_ne_approve hf hop h

/-- Each instruction that gives the next frame keeps the relation. -/
theorem instruction_keeps (rules : MeterRules Q) {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hrun : instruction fork op = some run) (h : run evm = .ok after) : Q evm.gas after.gas := by
  unfold instruction at hrun
  rcases orElse_eq_some hrun with hf | hrun
  · exact rules.toChargeRules.stackOnlyStep_keeps hf h
  rcases orElse_eq_some hrun with hf | hrun
  · exact rules.toChargeRules.controlFlowStep_keeps hf h
  rcases orElse_eq_some hrun with hf | hrun
  · exact rules.toChargeRules.memoryDataStep_keeps hf h
  rcases orElse_eq_some hrun with hf | hrun
  -- REVERT keeps the meter of the step before it.
  · rcases rules.toChargeRules.returnOpStep_keeps hf h with r | ⟨_, r, -, rfl⟩ <;> exact r
  rcases orElse_eq_some hrun with hf | hrun
  · exact rules.toChargeRules.environmentStep_keeps hf h
  rcases orElse_eq_some hrun with hf | hrun
  · exact rules.toChargeRules.accountStep_keeps hf h
  rcases orElse_eq_some hrun with hf | hrun
  · exact rules.storageStep_keeps hf h
  rcases orElse_eq_some hrun with hf | hrun
  · exact rules.toChargeRules.transientStorageStep_keeps hf h
  rcases orElse_eq_some hrun with hf | hrun
  · exact rules.toChargeRules.logOpStep_keeps hf h
  rcases orElse_eq_some hrun with hf | hrun
  · exact rules.selfdestructOpStep_keeps hf h
  rcases orElse_eq_some hrun with hf | hf
  · exact rules.frameStep_keeps hf h
  · exact rules.setcodefromOpStep_keeps hf h

/-! ## The calls and the creations -/

/-- A caller that takes in the frame of any child keeps the relation. -/
theorem incorporateChild_keeps (rules : MeterRules Q) (caller child : Evm fork Meter) :
    Q caller.gas (incorporateChild fork caller child).gas := by
  unfold incorporateChild
  split <;> exact rules.absorb _ _ _

/-- A call that runs no message keeps the relation. -/
theorem skipCall_keeps (rules : MeterRules Q) {evm after : Evm fork Meter} {gas reservoir : Nat}
    (h : skipCall evm gas reservoir = .ok after) : Q evm.gas after.gas := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (rules.trans (rules.credit evm.gas gas reservoir) (rules.pushWord_keeps h1 :) :)

/-- A caller that resumes after a call keeps the relation, whatever its child. -/
theorem resumeCall_keeps (rules : MeterRules Q) {caller child after : Evm fork Meter}
    {newAccount : Nat} {outputStart outputSize : U256}
    (h : resumeCall fork caller newAccount outputStart outputSize child = .ok after) :
    Q caller.gas after.gas := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  refine rules.trans ?_ (rules.pushWord_keeps h1 :)
  dsimp only
  split
  · exact rules.incorporateChild_keeps _ _
  · exact rules.trans (rules.incorporateChild_keeps _ _) (rules.refill _ _)

/-- A creator that resumes after a creation keeps the relation, whatever its child. -/
theorem resumeCreate_keeps (rules : MeterRules Q) {caller child after : Evm fork Meter}
    {newAccount : Nat} {address : Address}
    (h : resumeCreate fork caller newAccount address child = .ok after) :
    Q caller.gas after.gas := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  refine rules.trans ?_ (rules.pushWord_keeps h1 :)
  dsimp only
  split
  · exact rules.incorporateChild_keeps _ _
  · exact rules.trans (rules.incorporateChild_keeps _ _) (rules.refill _ _)

/-- A result that keeps the relation from a frame keeps it from any frame before that one. -/
theorem lift (rules : MeterRules Q) {C : Evm fork Meter → Message fork → Evm fork Meter → Prop}
    {evm evm' : Evm fork Meter} {result : StepResult fork Meter}
    (r : result.Keeps (fun a b => Q a.gas b.gas) C evm') (h : Q evm.gas evm'.gas) :
    result.Keeps (fun a b => Q a.gas b.gas) C evm :=
  StepResult.Keeps.lift (R := fun a b => Q a.gas b.gas) (fun hab hbc => rules.trans hab hbc) h r

/-- A successful send of a message keeps the relation. -/
theorem genericCall_keeps (rules : MeterRules Q)
    {C : Evm fork Meter → Message fork → Evm fork Meter → Prop} {evm : Evm fork Meter}
    {message : Message fork} {newAccount : Nat} {outputStart outputSize : U256}
    {result : StepResult fork Meter}
    (h : genericCall evm message newAccount outputStart outputSize = .ok result) :
    result.Keeps (fun a b => Q a.gas b.gas) C evm := by
  unfold genericCall at h
  split at h
  · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
    exact (rules.trans (rules.refill evm.gas newAccount) (rules.skipCall_keeps hs :) :)
  · cases h
    exact ⟨rules.refl _, fun _ _ hres _ => (rules.resumeCall_keeps hres :)⟩

/-- The successful end of a call instruction keeps the relation. -/
theorem finishCall_keeps (rules : MeterRules Q)
    {C : Evm fork Meter → Message fork → Evm fork Meter → Prop} {kind : CallKind}
    {call : CallOperands} {callee : Callee} {subCall newAccount expandBy : Nat}
    {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : finishCall kind call callee subCall newAccount expandBy evm = .ok result) :
    result.Keeps (fun a b => Q a.gas b.gas) C evm := by
  unfold finishCall finishCallUsing at h
  split at h
  · cases h
  dsimp only at h
  have pre := rules.drain evm.gas
  split at h
  · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
    exact (rules.trans pre (rules.trans (rules.refill _ newAccount) (rules.skipCall_keeps hs :)) :)
  · exact rules.lift (rules.genericCall_keeps h) pre

/-- The pops of the operands of a call keep the meter. -/
theorem popCallOperands_keeps (rules : MeterRules Q) {kind : CallKind}
    {evm after : Evm fork Meter} {call : CallOperands}
    (h : popCallOperands kind evm = .ok (call, after)) : Q evm.gas after.gas := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e6⟩, h6, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e7⟩, h7, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have p3 : Q e2.gas e3.gas := by
    unfold popCallValue at h3
    split at h3
    · exact rules.popWord_keeps h3
    · cases h3
      exact rules.refl _
  exact rules.trans (rules.popWord_keeps h1) (rules.trans (rules.popWord_keeps h2)
    (rules.trans p3 (rules.trans (rules.popWord_keeps h4) (rules.trans (rules.popWord_keeps h5)
      (rules.trans (rules.popWord_keeps h6) (rules.popWord_keeps h7))))))

/-- The access to a delegate keeps the meter. -/
theorem accessDelegation_keeps (rules : MeterRules Q) {evm after : Evm fork Meter}
    {address : Address} {known : Nat} {callee : Callee}
    (h : accessDelegation evm address known = .ok (callee, after)) : Q evm.gas after.gas := by
  obtain ⟨code, -, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact (rules.accessAddress_keeps _ _ :)
  · cases h
    exact rules.refl _

/-- The payment of a call keeps the relation. -/
theorem payCall_keeps (rules : MeterRules Q) {kind : CallKind} {call : CallOperands}
    {memoryCost extraGas newAccount subCall : Nat} {evm after : Evm fork Meter}
    (h : payCall kind call memoryCost extraGas newAccount evm = .ok (subCall, after)) :
    Q evm.gas after.gas := by
  rw [payCall_eq] at h
  split at h
  · obtain ⟨e1, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact rules.trans (rules.chargeGas_keeps h1)
      (rules.trans (rules.chargeStateGas_keeps h2) (rules.chargeGas_keeps h3))
  · obtain ⟨e1, h1, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact rules.chargeGas_keeps h1

/-- A successful step of a call instruction keeps the relation. -/
theorem callStep_keeps (rules : MeterRules Q)
    {C : Evm fork Meter → Message fork → Evm fork Meter → Prop} {kind : CallKind}
    {evm : Evm fork Meter} {result : StepResult fork Meter} (h : callStep kind evm = .ok result) :
    result.Keeps (fun a b => Q a.gas b.gas) C evm := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  let e2 := (accessAddress e1 call.address).2
  have ha := rules.accessAddress_keeps e1 call.address
  have s3 : Q evm.gas (recordAccountRead e2 call.address).gas :=
    rules.trans (rules.popCallOperands_keeps h1) ha
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨⟨callee, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
    have s4 := rules.trans s3 (rules.accessDelegation_keeps h4)
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    · obtain ⟨⟨subCall, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
      exact rules.lift (rules.finishCall_keeps h) (rules.trans s4 (rules.payCall_keeps h5))
    · exact (rules.trans s4 (rules.exhaust _) :)
  · exact (rules.trans s3 (rules.exhaust _) :)

/-- A successful launch of a creation keeps the relation. -/
theorem launchCreate_keeps (rules : MeterRules Q)
    {C : Evm fork Meter → Message fork → Evm fork Meter → Prop} {evm : Evm fork Meter}
    {value : U256} {initCode : ByteArray} {salt : Option U256} {result : StepResult fork Meter}
    (h : launchCreate evm value initCode salt = .ok result) :
    result.Keeps (fun a b => Q a.gas b.gas) C evm := by
  unfold launchCreate launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
    exact (rules.skipCall_keeps hs :)
  obtain ⟨address, -, h⟩ := Base.bind_ok_iff.mp h
  have access := rules.accessAddress_keeps
    (recordAccountRead { evm with returnData := .empty } evm.message.currentTarget) address
  rcases keepReads_eq_ok h with hr | ⟨e, rfl⟩
  · obtain ⟨e1, h1, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨e2, h2, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨state, -, hr⟩ := Base.bind_ok_iff.mp hr
    have ms : Q evm.gas e2.gas :=
      rules.trans access (rules.trans (rules.chargeStateGas_keeps h1 :) (rules.chargeGas_keeps h2))
    split at hr
    · cases hr
      have md := rules.trans ms (rules.drain e2.gas)
      exact ⟨md, fun _ _ hres _ => rules.trans md (rules.resumeCreate_keeps hres)⟩
    · obtain ⟨e3, h3, hr⟩ := Base.bind_ok_iff.mp hr
      cases hr
      exact (rules.trans ms (rules.trans (refillStateGas_keeps rules _ _ :)
        (rules.pushWord_keeps h3 :)) :)
  · exact (rules.trans access (rules.exhaust _) :)

/-- A successful step of CREATE or CREATE2 keeps the relation. -/
theorem createStep_keeps (rules : MeterRules Q)
    {C : Evm fork Meter → Message fork → Evm fork Meter → Prop} {create2 : Bool}
    {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : createStep create2 evm = .ok result) :
    result.Keeps (fun a b => Q a.gas b.gas) C evm := by
  unfold createStep createStepUsing at h
  by_cases hs : fork ≥ .glamsterdam ∧ evm.message.isStatic = true
  · simp only [hs, and_self, ↓reduceIte] at h
    cases h
  simp only [hs, ↓reduceIte] at h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨salt, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e5, h5, h⟩ := Base.bind_ok_iff.mp h
  have m4 : Q e3.gas e4.gas := by
    unfold popSalt at h4
    split at h4
    · obtain ⟨⟨_, e⟩, he, h4⟩ := Base.bind_ok_iff.mp h4
      cases h4
      exact rules.popWord_keeps he
    · cases h4
      exact rules.refl _
  have m5 : Q evm.gas e5.gas := rules.trans (rules.popWord_keeps h1)
    (rules.trans (rules.popWord_keeps h2) (rules.trans (rules.popWord_keeps h3)
      (rules.trans m4 (rules.chargeGasAndMemory_keeps h5))))
  unfold genericCreateUsing at h
  split at h
  · cases h
  split at h
  · cases h
  exact rules.lift (rules.launchCreate_keeps h) m5

/-- A successful instruction that may send a message keeps the relation. -/
theorem messageInstruction_keeps (rules : MeterRules Q)
    {C : Evm fork Meter → Message fork → Evm fork Meter → Prop} {op : Op}
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (hrun : messageInstruction fork op = some run)
    (h : run evm = .ok result) : result.Keeps (fun a b => Q a.gas b.gas) C evm := by
  unfold messageInstruction at hrun
  cases hc : callInstruction (Meter := Meter) fork op with
  | some call =>
    simp only [hc, HOrElse.hOrElse, OrElse.orElse, Option.orElse, Option.some.injEq] at hrun
    subst hrun
    cases op <;> simp only [callInstruction, callInstructionFor,
      Option.some.injEq, reduceCtorEq] at hc
    all_goals first
      | (subst hc; exact rules.callStep_keeps h)
      | (split at hc
         · simp only [Option.some.injEq] at hc
           subst hc
           exact rules.callStep_keeps h
         · cases hc)
  | none =>
    simp only [hc, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hrun
    cases op <;> simp only [createInstruction, Option.some.injEq, reduceCtorEq] at hrun
    all_goals first
      | (subst hrun; exact rules.createStep_keeps h)
      | (split at hrun
         · simp only [Option.some.injEq] at hrun
           subst hrun
           exact rules.createStep_keeps h
         · cases hrun)

end MeterRules

end EthLib.Execution.Evm
