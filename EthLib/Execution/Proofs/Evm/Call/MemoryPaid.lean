module

public import EthLib.Execution.Proofs.Evm.Call.ChargeSteps
public import EthLib.Execution.Proofs.Evm.Call.Run
public import EthLib.Execution.Proofs.Evm.Gas.Memory
public import EthLib.Execution.Proofs.Evm.MemorySize

/-!
# Proofs: the gas of a frame and the price of its memory stay within the gas of its message

The rules are the price `C_mem` and growth `M` of memory, Appendix H.1 of the [Yellow Paper][yp].

A call or a creation pays the gas it passes on, as [EIP-150][eip150] specifies.

Memory is aligned when its size is a multiple of 32.

Derived here: from aligned memory, no step raises the gas held plus the price of memory.

So a message ends with at most the gas of its meter, with the price of its memory.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[eip150]: https://eips.ethereum.org/EIPS/eip-150#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256)
open EthLib.Execution.State (TransactionState)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The potential of a frame: the gas it holds, plus the price of its memory. -/
def framePotential (evm : Evm fork Meter) : Nat :=
  GasMeter.gasHeld evm.gas + memoryGasCost evm.memory.size

/-- A frame holds at most its potential. -/
theorem gasHeld_le_framePotential (evm : Evm fork Meter) :
    GasMeter.gasHeld evm.gas ≤ framePotential evm :=
  Nat.le_add_right _ _

/-- The price of the memory of a frame is at most its potential. -/
theorem memoryGasCost_le_framePotential (evm : Evm fork Meter) :
    memoryGasCost evm.memory.size ≤ framePotential evm :=
  Nat.le_add_left _ _

/-- A message starts with empty memory, so its potential is the gas of its meter. -/
theorem framePotential_startFrame (message : Message fork) (state : TransactionState)
    (substate : Substate) (meter : Meter) :
    framePotential (startFrame message state substate meter) = GasMeter.gasHeld meter := by
  have empty : memoryGasCost 0 = 0 := rfl
  simp only [framePotential, startFrame, ByteArray.size_empty, empty, Nat.add_zero]

/-- When the first frame has aligned memory, so does the second, with no more potential. -/
def PotentialKept (a b : Evm fork Meter) : Prop :=
  a.memory.size % 32 = 0 → b.memory.size % 32 = 0 ∧ framePotential b ≤ framePotential a

/-- The frame that ends a message has a potential of at most the gas of the message. -/
def ChildPotential (_caller : Evm fork Meter) (message : Message fork)
    (child : Evm fork Meter) : Prop :=
  framePotential child ≤ message.gas

/-! ## The parts of an instruction -/

/-- Two steps that each keep the potential keep it together. -/
theorem PotentialKept.trans {a b c : Evm fork Meter} (hab : PotentialKept a b)
    (hbc : PotentialKept b c) : PotentialKept a c := fun ha =>
  have ab := hab ha
  have bc := hbc ab.1
  ⟨bc.1, Nat.le_trans bc.2 ab.2⟩

/-- A frame with the memory of another and no more gas keeps the potential. -/
theorem potentialKept_of_memory {a b : Evm fork Meter} (memory : b.memory = a.memory)
    (gas : GasMeter.gasHeld b.gas ≤ GasMeter.gasHeld a.gas) : PotentialKept a b := fun ha =>
  ⟨memory ▸ ha, by unfold framePotential; rw [memory]; omega⟩

/-- An exceptional halt of a frame with the memory of another keeps the potential. -/
theorem potentialKept_exceptionalHalt [LawfulGasMeter Meter] {evm e : Evm fork Meter}
    (memory : e.memory = evm.memory) (error : EvmError) :
    PotentialKept evm (exceptionalHalt e error) :=
  potentialKept_of_memory memory (by rw [gasHeld_exceptionalHalt]; exact Nat.zero_le _)

/-- Each part of an instruction that charges only execution gas and memory keeps the potential.

The growth of memory charges the rise in the price of memory. -/
theorem potentialKept_chargeRules [LawfulGasMeter Meter] :
    ChargeRules (fork := fork) (PotentialKept (Meter := Meter)) where
  trans := PotentialKept.trans
  static _ gas _ size ha := by
    have hs := size ha
    refine ⟨hs ▸ ha, ?_⟩
    unfold framePotential
    rw [gas, hs]
    exact Nat.le_refl _
  charge h := potentialKept_of_memory rfl
    (Nat.le_trans (Nat.le_add_right _ _) (LawfulGasMeter.gasHeld_charge h))
  chargeMemory {a _ _ ranges} h ha := by
    obtain ⟨_, hg, rfl⟩ := chargeGasAndMemory_eq_ok_iff.mp h
    have paid := LawfulGasMeter.gasHeld_charge hg
    have grow := memoryGasCost_add_expandBy a.memory.size ranges
    refine ⟨size_memoryExtend_mod ha ranges, ?_⟩
    simp only [framePotential, size_memoryExtend]
    omega
  tstore _ _ _ _ := potentialKept_of_memory rfl (Nat.le_refl _)
  log _ _ := potentialKept_of_memory rfl (Nat.le_refl _)

/-- APPROVE pays the growth of memory, then holds no more gas, whether it approves or reverts. -/
private theorem potentialKept_approveStep [LawfulGasMeter Meter] {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) : PotentialKept evm after := by
  have rules := potentialKept_chargeRules (fork := fork) (Meter := Meter)
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  refine rules.trans (rules.trans (rules.popWord_keeps h1) (rules.trans (rules.popWord_keeps h2)
    (rules.trans (rules.popWord_keeps h3) (rules.chargeGasAndMemory_keeps h4)))) ?_
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  -- A revert keeps the memory and the meter, and an approval only charges state gas.
  split at h
  · cases h
    exact potentialKept_of_memory rfl (Nat.le_refl _)
  split at h
  · cases h
    exact potentialKept_of_memory rfl (Nat.le_refl _)
  split at h
  · cases h
    exact potentialKept_of_memory rfl (Nat.le_refl _)
  · cases h
  · cases h
  · obtain ⟨_, h5, h⟩ := Base.bind_ok_iff.mp h
    cases h
    have memory := memory_chargeStateGas h5
    have gas := (chargeStateGas_pays h5).gasHeld
    exact potentialKept_of_memory memory gas

/-- Each instruction that gives the next frame keeps the potential of a running frame. -/
private theorem potentialKept_instruction [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hrun : instruction fork op = some run) (h : run evm = .ok after)
    (running : evm.running = true) : PotentialKept evm after := by
  have rules := potentialKept_chargeRules (fork := fork) (Meter := Meter)
  apply instruction_cases hrun <;> intro hf
  · exact rules.stackOnlyStep_keeps hf h
  · exact rules.controlFlowStep_keeps hf h
  · exact rules.memoryDataStep_keeps hf h
  -- REVERT keeps the memory and the meter of the step before it.
  · rcases rules.returnOpStep_keeps hf h with r | ⟨_, r, -, rfl⟩ <;> exact r
  · exact rules.environmentStep_keeps hf h
  · exact rules.accountStep_keeps hf h
  -- SLOAD and SSTORE keep memory and hold no more gas.
  · exact potentialKept_of_memory (memory_storageStep hf h)
      (gasHeld_le_of_measure_lt (storageStep_measure_lt hf h running))
  · exact rules.transientStorageStep_keeps hf h
  · exact rules.logOpStep_keeps hf h
  -- SELFDESTRUCT keeps memory and holds no more gas.
  · exact potentialKept_of_memory (memory_selfdestructOpStep hf h)
      (gasHeld_le_of_measure_lt (selfdestructOpStep_measure_lt hf h running))
  -- APPROVE grows memory as RETURN does, and the others charge only execution gas and memory.
  · by_cases hop : op = .approve
    · subst hop
      unfold frameStep at hf
      split at hf
      · simp only [Option.some.injEq] at hf
        subst hf
        exact potentialKept_approveStep h
      · cases hf
    · exact rules.frameStep_keeps_of_ne_approve hf hop h
  -- SETSELFDELEGATE keeps memory and holds no more gas.
  · exact potentialKept_of_memory (memory_setselfdelegateOpStep hf h)
      (gasHeld_le_of_measure_lt (setselfdelegateOpStep_measure_lt hf h running))

/-! ## The calls and the creations -/

/-- A message sent from a frame keeps the potential, when the caller has paid the gas of it. -/
private theorem keeps_child {evm caller : Evm fork Meter} {message : Message fork}
    -- The function that resumes the caller after the message.
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- The memory size of the caller is a multiple of 32.
    (aligned : caller.memory.size % 32 = 0)
    -- The caller's potential plus the gas of the message is at most the potential of the frame.
    (paid : framePotential caller + message.gas ≤ framePotential evm)
    -- Each frame that resumes has the following two properties.
    (resumes : ∀ child after, resume child = .ok after →
      -- It keeps the memory size of the caller.
      after.memory.size = caller.memory.size ∧
        -- It holds at most the gas of the caller and the child together.
        GasMeter.gasHeld after.gas ≤ GasMeter.gasHeld caller.gas + GasMeter.gasHeld child.gas) :
    -- The caller and each frame resuming after a child of potential at most its gas keep it.
    StepResult.Keeps PotentialKept ChildPotential evm (.child caller message resume) := by
  refine ⟨fun _ => ⟨aligned, by omega⟩, fun child after hres hc _ => ?_⟩
  obtain ⟨size, gas⟩ := resumes child after hres
  refine ⟨by rw [size]; exact aligned, ?_⟩
  unfold ChildPotential framePotential at hc
  unfold framePotential at paid ⊢
  rw [size]
  omega

/-- A call that runs no message keeps the potential, when it has paid the gas it passes on.

The potential after the charge plus that gas must be at most the potential of the frame.

It may first refill its state gas. -/
private theorem potentialKept_skipCall [LawfulGasMeter Meter] {evm x after : Evm fork Meter}
    {gas reservoir newAccount : Nat} (aligned : x.memory.size % 32 = 0)
    (paid : framePotential x + gas ≤ framePotential evm)
    (h : skipCall (refillStateGas x newAccount) gas reservoir = .ok after) :
    PotentialKept evm after := fun _ => by
  have g := (skipCall_gasHeld h).1
  have r := LawfulGasMeter.gasHeld_refill x.gas newAccount
  obtain ⟨stack, -, rfl⟩ := skipCall_eq_ok h
  refine ⟨aligned, ?_⟩
  simp only [framePotential, advance, refillStateGas] at g r paid ⊢
  omega

/-- The end of a call keeps the potential, when it paid the gas it passes on and the growth. -/
private theorem keeps_finishCall [LawfulGasMeter Meter] {kind : CallKind} {call : CallOperands}
    -- The callee, the gas passed on, the state gas of a new account and the ranges of the call.
    {callee : Callee} {subCall newAccount : Nat} {ranges : List (U256 × U256)}
    -- The frame before the payment, the frame `e` after it, and the result of the step.
    {evm e : Evm fork Meter} {result : StepResult fork Meter}
    -- Memory grows from a size that is a multiple of 32.
    (hmod : evm.memory.size % 32 = 0)
    -- The output range is one of the ranges.
    (output : (call.outputStart, call.outputSize) ∈ ranges)
    -- The payment keeps the memory.
    (memory : e.memory = evm.memory)
    -- The gas held after, the gas passed on and the growth sum to at most the gas held before.
    (gas : GasMeter.gasHeld e.gas + subCall + (extendMemory evm.memory.size ranges).cost ≤
      GasMeter.gasHeld evm.gas)
    -- The end of the call, with memory grown for the ranges, succeeds with `result`.
    (h : finishCall kind call callee subCall newAccount
      (extendMemory evm.memory.size ranges).expandBy e = .ok result) :
    -- The result, and each frame resuming after a child of potential at most its gas, keep it.
    StepResult.Keeps PotentialKept ChildPotential evm result := by
  -- The calling frame holds the grown memory, and it has paid for the growth and the message.
  have size : (callerFrame e (extendMemory evm.memory.size ranges).expandBy).memory.size =
      evm.memory.size + (extendMemory evm.memory.size ranges).expandBy := by
    rw [memory_callerFrame, size_memoryExtend, memory]
  have aligned :
      (callerFrame e (extendMemory evm.memory.size ranges).expandBy).memory.size % 32 = 0 := by
    have := size_memoryExtend_mod hmod ranges
    rwa [size_memoryExtend, ← size] at this
  have paid : framePotential (callerFrame e (extendMemory evm.memory.size ranges).expandBy) +
      subCall ≤ framePotential evm := by
    have grow := memoryGasCost_add_expandBy evm.memory.size ranges
    unfold framePotential
    rw [size, gas_callerFrame, LawfulGasMeter.gasHeld_drain]
    omega
  unfold finishCall finishCallUsing at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
    exact potentialKept_skipCall aligned paid hs
  · unfold genericCall at h
    split at h
    · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
      exact potentialKept_skipCall aligned (by simpa only [gas_callMessage] using paid) hs
    · cases h
      refine keeps_child aligned (by simpa only [gas_callMessage] using paid)
        fun child after hres => ⟨?_, (resumeCall_gasHeld hres).1⟩
      -- The output range fits in the grown memory, so the copy of the output keeps its size.
      refine size_resumeCall (fun hnz => ?_) hres
      rw [size]
      exact le_add_expandBy_of_mod hmod ranges _ output hnz

/-- A step of a call instruction keeps the potential of a frame with aligned memory.

That holds when its child ends with a potential of at most the gas of its message. -/
private theorem keeps_callStep [LawfulGasMeter Meter] {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (hmod : evm.memory.size % 32 = 0)
    (h : callStep kind evm = .ok result) :
    StepResult.Keeps PotentialKept ChildPotential evm result := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  have m1 : e1.memory = evm.memory := by rw [popCallOperands_eq_ok h1]
  have g1 := (popCallOperands_pays h1).gasHeld
  dsimp only at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  have m2 := memory_accessAddress e1 call.address
  have g2 := (accessAddress_pays e1 call.address).gasHeld
  rcases hacc : accessAddress e1 call.address with ⟨cold, e2⟩
  rw [hacc] at m2 g2
  dsimp only at m2 g2
  simp only [hacc] at h
  -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨⟨callee, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
    have m4 : e4.memory = evm.memory := (memory_accessDelegation h4).trans (m2.trans m1)
    have g4 := (accessDelegation_pays h4).gasHeld
    dsimp only at h
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    · obtain ⟨⟨subCall, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
      have above : callValueCost fork call.value ≤
          callExtraGas fork kind e4.state call cold callee := by
        unfold callExtraGas
        omega
      have g5 := payCall_gasHeld_le above h5
      rw [m1] at h g5
      refine keeps_finishCall hmod (by simp) ((memory_payCall h5).trans m4) ?_ h
      simp only [recordAccountRead] at g4
      split at g5 <;> omega
    · exact potentialKept_exceptionalHalt m4 e
  · exact potentialKept_exceptionalHalt (m2.trans m1) e

/-- A launch of a creation keeps the potential of a frame with aligned memory.

That holds when its child ends with a potential of at most the gas of its message. -/
private theorem keeps_launchCreate [LawfulGasMeter Meter] {e : Evm fork Meter} {value : U256}
    {initCode : ByteArray} {salt : Option U256} {result : StepResult fork Meter}
    (hmod : e.memory.size % 32 = 0) (h : launchCreate e value initCode salt = .ok result) :
    StepResult.Keeps PotentialKept ChildPotential e result := by
  unfold launchCreate launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
    have g := (skipCall_gasHeld hs).1
    obtain ⟨stack, -, rfl⟩ := skipCall_eq_ok hs
    exact potentialKept_of_memory rfl (by simp only [advance, recordAccountRead] at g ⊢; omega)
  obtain ⟨address, -, h⟩ := Base.bind_ok_iff.mp h
  have m0 := memory_accessAddress (recordAccountRead { e with returnData := .empty }
    e.message.currentTarget) address
  have g0 : GasMeter.gasHeld (recordAccountRead (accessAddress (recordAccountRead
      { e with returnData := .empty } e.message.currentTarget) address).2 address).gas ≤
      GasMeter.gasHeld e.gas :=
    Nat.le_trans (Nat.le_add_right _ _) (accessAddress_pays (recordAccountRead
      { e with returnData := .empty } e.message.currentTarget) address).gasHeld
  rcases keepReads_eq_ok h with hr | ⟨err, rfl⟩
  · obtain ⟨e1, h1, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨e2, h2, hr⟩ := Base.bind_ok_iff.mp hr
    obtain ⟨state, -, hr⟩ := Base.bind_ok_iff.mp hr
    have m2 : e2.memory = e.memory := by
      rw [memory_chargeGas h2, memory_chargeStateGas h1]
      exact m0
    have g2 := ((chargeStateGas_pays h1).trans (chargeGas_pays h2)).gasHeld
    split at hr
    · cases hr
      -- The creator pays the gas of the message, and keeps its memory once the message ends.
      refine keeps_child (by dsimp only; rw [m2]; exact hmod) ?_
        fun child after hres => ⟨by rw [memory_resumeCreate hres], (resumeCreate_gasHeld hres).1⟩
      unfold framePotential
      dsimp only
      rw [LawfulGasMeter.gasHeld_drain, m2]
      omega
    · obtain ⟨e3, h3, hr⟩ := Base.bind_ok_iff.mp hr
      cases hr
      have g3 := (pushWord_pays h3).gasHeld
      have r := LawfulGasMeter.gasHeld_refill e2.gas (createNewAccountStateGas fork
        (recordAccountRead (accessAddress (recordAccountRead { e with returnData := .empty }
          e.message.currentTarget) address).2 address).state address)
      refine potentialKept_of_memory ?_ ?_
      · show e3.memory = e.memory
        rw [memory_pushWord h3]
        exact m2
      · simp only [advance, refillStateGas] at g3 r ⊢
        omega
  · exact potentialKept_exceptionalHalt m0 err

/-- A step of CREATE or CREATE2 keeps the potential of a frame with aligned memory.

That holds when its child ends with a potential of at most the gas of its message. -/
private theorem keeps_createStep [LawfulGasMeter Meter] {create2 : Bool} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (hmod : evm.memory.size % 32 = 0)
    (h : createStep create2 evm = .ok result) :
    StepResult.Keeps PotentialKept ChildPotential evm result := by
  obtain ⟨_, _, _, _, _, _, _, e4, e5, _, h1, h2, h3, h4, h5, h⟩ := createStepUsing_steps h
  have m4 : e4.memory = evm.memory := by
    rw [(popSalt_eq_ok h4).2.2, (popWord_eq_ok h3).2.1, (popWord_eq_ok h2).2.1,
      (popWord_eq_ok h1).2.1]
  have g4 := ((((popWord_pays h1).trans (popWord_pays h2)).trans (popWord_pays h3)).trans
    (popSalt_pays h4)).gasHeld
  -- The creation pays its price and the growth of memory for its init code first.
  have paid : PotentialKept evm e5 := (potentialKept_of_memory m4 (by omega)).trans
    (potentialKept_chargeRules.chargeMemory h5)
  exact StepResult.Keeps.lift (R := PotentialKept) (C := ChildPotential) PotentialKept.trans paid
    (keeps_launchCreate (paid hmod).1 (genericCreateUsing_eq_ok h).2.2)

/-- Each step of a running frame with aligned memory keeps its potential.

That holds when each child ends with a potential of at most the gas of its message. -/
private theorem keeps_step_of_mod [LawfulGasMeter Meter] {evm : Evm fork Meter}
    {result : StepResult fork Meter} (hmod : evm.memory.size % 32 = 0)
    (running : evm.running = true) (h : step fork evm = .ok result) :
    StepResult.Keeps PotentialKept ChildPotential evm result := by
  unfold Evm.step Evm.stepWith at h
  dsimp (config := { zeta := false }) only [id] at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      -- A pure frame halts on an opcode that it does not admit, by EIP-8141.
      · cases h
      split at h
      · rename_i hrun
        obtain ⟨after, hr, rfl⟩ := Base.map_ok_iff.mp h
        exact potentialKept_instruction hrun hr running
      · split at h
        · rcases messageInstruction_eq_some ‹_› with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact keeps_callStep hmod h
          · exact keeps_createStep hmod h
        · cases h
  · obtain ⟨after, hr, rfl⟩ := Base.map_ok_iff.mp h
    cases hr
    exact fun ha => ⟨ha, Nat.le_refl _⟩

/-- Each step of a running frame keeps its potential, from aligned memory.

That holds when each child ends with a potential of at most the gas of its message. -/
theorem potentialKept_step [LawfulGasMeter Meter] {evm : Evm fork Meter}
    {result : StepResult fork Meter} (running : evm.running = true)
    (h : step fork evm = .ok result) :
    StepResult.Keeps PotentialKept ChildPotential evm result := by
  by_cases hmod : evm.memory.size % 32 = 0
  · exact keeps_step_of_mod hmod running h
  -- From memory that is not aligned, the relation assumes what does not hold.
  · cases result with
    | next after => exact fun ha => absurd ha hmod
    | child caller message resume =>
      exact ⟨fun ha => absurd ha hmod, fun _ _ _ _ ha => absurd ha hmod⟩

/-! ## A run and a message -/

/-- The frame that ends a message has a potential of at most the gas of its starting meter. -/
private def MessageHeld (_message : Message fork) (_state : TransactionState)
    (_substate : Substate) (meter : Meter) (ended : Evm fork Meter) : Prop :=
  framePotential ended ≤ GasMeter.gasHeld meter

/-- A precompile keeps memory and holds no more gas, so it raises no potential. -/
private theorem framePotential_runPrecompile [LawfulGasMeter Meter] {address : Nat}
    {evm after : Evm fork Meter} (h : runPrecompile fork address evm = .ok (some after)) :
    framePotential after ≤ framePotential evm := by
  have := gasHeld_runPrecompile_le h
  unfold framePotential
  rw [memory_runPrecompile h]
  omega

/-- The end of a message keeps memory and holds no more gas, after a revert or a halt. -/
private theorem framePotential_rollbackOnError [LawfulGasMeter Meter]
    (snapshot : TransactionState) (evm : Evm fork Meter) :
    framePotential (rollbackOnError snapshot evm) ≤ framePotential evm := by
  unfold rollbackOnError
  split
  · unfold framePotential
    dsimp only
    split
    · have := LawfulGasMeter.gasHeld_rollback evm.gas
      omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- The deposit of code keeps memory and holds no more gas, so it raises no potential. -/
private theorem framePotential_depositCode [LawfulGasMeter Meter] {snapshot : TransactionState}
    {evm after : Evm fork Meter} (h : depositCode fork snapshot evm = .ok after) :
    framePotential after ≤ framePotential evm := by
  have := gasHeld_depositCode_le h
  unfold framePotential
  rw [memory_depositCode h]
  omega

/-- Every call and creation that returns a frame ends with a potential of at most its meter. -/
private theorem processMessage_framePotential_induction [LawfulGasMeter Meter]
    -- The gas of the messages, for a strong induction on calls and creations together.
    (n : Nat) :
    -- First, take a call with any state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message, and the message has `n` gas.
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call returns the frame `ended`.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- The gas held by `ended` plus its memory price is at most the gas held by the meter.
        framePotential ended.val ≤ GasMeter.gasHeld meter) ∧
    -- Second, take a creation with any state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message, and the message has `n` gas.
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation returns the frame `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- The gas held by `ended` plus its memory price is at most the gas held by the meter.
        framePotential ended.val ≤ GasMeter.gasHeld meter) :=
  -- Strong induction on the gas of the message, for calls and creations together.
  processMessage_frame_byKind
    (F := fun a b => a.memory.size % 32 = 0 → framePotential b ≤ framePotential a)
    (Mcall := MessageHeld) (Mcreate := MessageHeld)
    (fun runs _ _ h start => (rel_runFrame (R := PotentialKept) (C := ChildPotential)
      (Inv := fun evm => evm.memory.size % 32 = 0)
      (fun _ ha => ⟨ha, Nat.le_refl _⟩) PotentialKept.trans (fun ha r => (r ha).1)
      (fun _ _ _ => potentialKept_exceptionalHalt rfl _)
      (fun _ running h => potentialKept_step running h)
      (fun caller message lt ended _ hran => by
        have r := runs caller message lt ended hran
        rw [childRelByKind_self] at r
        unfold ChildRel MessageHeld at r
        rw [LawfulGasMeter.gasHeld_start] at r
        exact r) start h start).2)
    (fun _ _ _ _ _ => Nat.le_refl _)
    (fun _ _ _ h _ => framePotential_runPrecompile h)
    -- A message to a protocol verifier stops, or halts with no gas, and keeps its memory.
    (fun _ _ _ _ => Nat.le_refl _)
    (fun _ _ _ ha => (potentialKept_exceptionalHalt rfl _ ha).2)
    (fun {_ state _ _ _ _ ended} _ frame => by
      -- A message starts with empty memory, so its potential is the gas of its meter.
      have f := frame rfl
      rw [framePotential_startFrame] at f
      exact Nat.le_trans (framePotential_rollbackOnError state ended) f)
    (fun _ hm hd => Nat.le_trans (framePotential_depositCode hd) hm)
    n

/-- A call that returns a frame ends with at most the gas held by the meter it starts with.

The gas counts what the frame holds plus the price of its memory.

That holds at every fork and for every lawful meter, whether or not the frame ends with an error. -/
theorem processMessage_framePotential [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended) :
    framePotential ended.val ≤ GasMeter.gasHeld meter :=
  (processMessage_framePotential_induction message.gas).1 message state substate meter held rfl
    ended h

/-- A creation that returns a frame ends with at most the gas held by the meter it starts with.

The gas counts what the frame holds plus the price of its memory.

That holds at every fork and for every lawful meter, whether or not the frame ends with an error. -/
theorem processCreateMessage_framePotential [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    framePotential ended.val ≤ GasMeter.gasHeld meter :=
  (processMessage_framePotential_induction message.gas).2 message state substate meter held rfl
    ended h

end EthLib.Execution.Evm
