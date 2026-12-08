module

public import EthLib.Execution.Proofs.Evm.Logic.MeterStorage
public import EthLib.Execution.Proofs.Evm.Logic.MeterCall
public import EthLib.Base.Proofs.Except
import EthLib.Execution.Proofs.Evm.Instructions.FrameData

/-!
# Proofs: contract runs under the state gas meter

A successful run of supported instructions can use the state gas meter instead of one counter.

A run that ends in a revert carries too.

The execution gas of the state gas meter must initially cover the counter.

The execution gas that it holds must fit a word.

The supported instructions are all but the creations, and GAS only right before a call.

TXPARAM is supported right after a PUSH of its parameter, for every parameter but 0x0B.

A call that sends a message ends such a run.

The code check reads only opcode positions, skipping the data of PUSH instructions.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256 byteAtOrZero)
open GasCosts

variable {fork : Fork}

/-- The instructions whose runs under one counter carry to the state gas meter. -/
def meterSupported : Op → Bool
  -- GAS pushes the execution gas left, which the state gas meter can make larger.
  --
  -- The code check accepts it right before a call, which only passes that gas on.
  | .gas => false
  -- The creations send a message.
  --
  -- A call is supported: in a run of steps without a message, it sends none or halts.
  | .create | .create2 => false
  -- TXPARAM takes its parameter from the stack, so no table of opcodes can tell its cases apart.
  --
  -- The code check accepts it right after a PUSH of a parameter other than 0x0B.
  --
  -- Parameter 0x0B is the one case left out: it pushes the state gas pool of EIP-8141.
  --
  -- That pool is zero under one counter, and it is the reservoir under the state gas meter.
  --
  -- For example, PUSH1 0x0B, TXPARAM, PUSH1 d, JUMPI jumps to `d` only with a nonzero reservoir.
  --
  -- Every other parameter reads the frame view alone, alike under each meter.
  | .txparam => false
  | _ => true

/-- The kind of a call opcode, or none for any other opcode. -/
def callKindOf : Op → Option CallKind
  | .call => some .call
  | .callcode => some .callcode
  | .delegatecall => some .delegatecall
  | .staticcall => some .staticcall
  | _ => none

/-- A step on a call opcode that exists at the fork runs the step of that call. -/
theorem step_of_callKindOf {Meter : Type} [GasMeter Meter] {evm : Evm fork Meter} {op : Op}
    {kind : CallKind} (inside : evm.pc < evm.code.size)
    (decoded : Op.ofByte fork evm.code[evm.pc] = some op) (call : callKindOf op = some kind)
    (admitted : evm.message.txEnv.pure = true → op.pureAdmitted = true) :
    step fork evm = callStep kind evm := by
  have since := since_le_of_ofByte_eq_some decoded
  cases op <;> simp only [callKindOf, reduceCtorEq, Option.some.injEq] at call <;> subst call <;>
    simp only [Op.since] at since <;>
    exact step_of_messageInstruction inside decoded
      (by simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
        environmentStep, accountStep, storageStep, transientStorageStep, logOpStep,
        selfdestructOpStep, frameStep, setcodefromOpStep, HOrElse.hOrElse, OrElse.orElse,
        Option.orElse])
      (by simp [messageInstruction, callInstruction, callInstructionFor, HOrElse.hOrElse,
        OrElse.orElse, Option.orElse, since]) admitted

/-- The bytes that an instruction takes: its own, the data of a PUSH, or an immediate byte. -/
def opWidth : Op → Nat
  | .push n => 1 + n.val
  -- From Glamsterdam, DUPN, SWAPN and EXCHANGE read the byte after them and move two bytes on.
  | .dupn | .swapn | .exchange => 2
  | _ => 1

/-- TXPARAM does not follow the opcode at `pc`, or that opcode is a PUSH of a word other than 0x0B.
-/
def FixesParam (code : ByteArray) (pc : Nat) (op : Op) : Bool :=
  -- A frame that neither jumps nor halts moves on by the width of the opcode.
  --
  -- It lands on an opcode position, so a byte of data there is no TXPARAM that runs.
  Op.decode (byteAtOrZero code (pc + opWidth op)) != some .txparam ||
    !(opcodePositions code).contains (pc + opWidth op) ||
    match op with
    | .push n => pushData code pc n != 11
    | _ => false

/-- Every opcode position contains a supported instruction, GAS right before a call, or TXPARAM.

A position with no opcode is also allowed.

TXPARAM follows only a PUSH of a parameter other than 0x0B, and the code does not start with it. -/
def SupportedCode (code : ByteArray) : Bool :=
  -- A frame that starts the code finds no parameter pushed before a TXPARAM there.
  Op.decode (byteAtOrZero code 0) != some .txparam &&
  -- EIP-8024 keeps the jump analysis, so the immediate byte of DUPN, SWAPN or EXCHANGE is read too.
  --
  -- So a byte of a creation there fails the check, and so does a byte of GAS before no call.
  (opcodePositions code).all fun pc => (Op.decode (byteAtOrZero code pc)).all fun op =>
    -- GAS takes one byte, so the next opcode is right after it.
    (meterSupported op || op == .txparam || op == .gas &&
      (Op.decode (byteAtOrZero code (pc + 1))).any fun next => (callKindOf next).isSome) &&
    FixesParam code pc op

/-- The next opcode starts past the bytes that an opcode with no immediate byte takes. -/
theorem nextOpcode_eq {code : ByteArray} {pc : Nat} {op : Op}
    (decoded : Op.decode (byteAtOrZero code pc) = some op)
    (plain : op ≠ .dupn ∧ op ≠ .swapn ∧ op ≠ .exchange) :
    nextOpcode code pc = pc + opWidth op := by
  cases op <;> simp only [nextOpcode, decoded, opWidth] at plain ⊢
  all_goals first | omega | simp at plain

/-- An immediate byte outside 91 to 127 is no PUSH, so an opcode follows it. -/
theorem nextOpcode_succ_of_immediate {code : ByteArray} {pc : Nat}
    (depth : ¬(90 < (immediateByte code pc).toNat ∧ (immediateByte code pc).toNat < 128)) :
    nextOpcode code (pc + 1) = pc + 2 := by
  rw [EthLib.Execution.Evm.nextOpcode_eq]
  simp only [immediateByte] at depth
  split <;> omega

/-- A success of DUPN, SWAPN or EXCHANGE read an immediate byte outside 91 to 127. -/
theorem immediateByte_range_of_ok {op : Op} {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
    {evm after : Evm fork Nat} (reads : op = .dupn ∨ op = .swapn ∨ op = .exchange)
    (dispatch : instruction fork op = some run) (ok : run evm = .ok after) :
    ¬(90 < (immediateByte evm.code evm.pc).toNat ∧
      (immediateByte evm.code evm.pc).toNat < 128) := by
  intro depth
  rcases reads with rfl | rfl | rfl <;> by_cases glam : Fork.glamsterdam ≤ fork <;>
    simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
      environmentStep, accountStep, storageStep, transientStorageStep, logOpStep,
      selfdestructOpStep, frameStep, setcodefromOpStep, HOrElse.hOrElse, OrElse.orElse,
      Option.orElse, glam] at dispatch
  all_goals
    subst dispatch
    obtain ⟨charged, paid, rest⟩ := EthLib.Base.bind_ok_iff.mp ok
    obtain ⟨gas, -, rfl⟩ := chargeGas_eq_ok_iff_charge.mp paid
  · simp [decodeSingle, depth] at rest
  · simp [decodeSingle, depth] at rest
  · simp [decodePair, show 81 < (immediateByte evm.code evm.pc).toNat by omega, depth.2] at rest

/-- A supported opcode that exists at the fork, and is no call, has an instruction of the frame. -/
theorem instruction_isSome_of_meterSupported {op : Op}
    (supported : meterSupported op = true) (noCall : callKindOf op = none)
    (since : op.since ≤ fork) :
    (instruction (Meter := Nat) fork op).isSome := by
  cases op <;> simp only [meterSupported] at supported <;> try contradiction
  all_goals simp only [callKindOf] at noCall
  all_goals
    simp only [Op.since] at since
    -- The opcodes of the provisional fork run where those of Hegotá do.
    try have hegota : Fork.hegota ≤ fork := Nat.le_trans (by decide) since
    simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
      environmentStep, accountStep, storageStep, transientStorageStep, logOpStep,
      selfdestructOpStep, frameStep, setcodefromOpStep, HOrElse.hOrElse, OrElse.orElse,
      Option.orElse, *]
  all_goals by_cases paris : Fork.paris ≤ fork <;> simp [paris]

/-! ## The reads of a frame transaction -/

set_option hygiene false in
/-- Close a relation of two frames whose fields agree, from the relation that holds before. -/
local macro "keep" : tactic =>
  `(tactic| exact ⟨⟨meter, below, rfl⟩, keeps, hc, hf, hp, he⟩)

set_option hygiene false in
/-- Take the relation of two frames apart, so the second is the first with a state gas meter. -/
local macro "split_tracks" t:term : tactic =>
  `(tactic| obtain ⟨⟨meter, below, rfl⟩, keeps, hc, hf, hp, he⟩ := $t)

/-- A value of the transaction reads alike, and fails with no revert. -/
private theorem available_sim {α : Type} (x : Option α) :
    Sim (· = ·) (available x) (available x) :=
  Sim.refl (by cases x <;> simp [available])

/-- The view of an assertion frame reads alike under each meter. -/
private theorem assertView_sim (evm : Evm fork Nat) (meter : StateGasMeter) :
    Sim (· = ·) (assertView evm) (assertView (withStateGas evm meter)) :=
  Sim.refl fun h => by cases assertView_error h

/-- FRAMEDATALOAD runs alike under the state gas meter. -/
private theorem framedataloadStep_bridge :
    Bridge (fork := fork) 1 framedataloadStep framedataloadStep :=
  .of_sim fun _ _ below => by
  unfold framedataloadStep
  refine (Tracks.init below).popWord.bind ?_
  rintro ⟨x, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine t.popWord.bind ?_
  rintro ⟨y, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine (t.chargeGas _).bind fun _ _ t => ?_
  split_tracks t
  simp only [message_withStateGas]
  refine (available_sim _).bind ?_
  rintro _ _ rfl
  refine (available_sim _).bind ?_
  rintro _ _ rfl
  refine (Tracks.pushWord (by keep) _).bind fun _ _ t => ?_
  exact Sim.pure (t.advance 1)

/-- FRAMEPARAM runs alike under the state gas meter. -/
private theorem frameparamStep_bridge :
    Bridge (fork := fork) 1 frameparamStep frameparamStep :=
  .of_sim fun _ _ below => by
  unfold frameparamStep
  refine (Tracks.init below).popWord.bind ?_
  rintro ⟨x, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine t.popWord.bind ?_
  rintro ⟨y, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine (t.chargeGas _).bind fun _ _ t => ?_
  split_tracks t
  simp only [message_withStateGas, substate_withStateGas]
  refine (available_sim _).bind ?_
  rintro _ _ rfl
  refine (available_sim _).bind ?_
  rintro _ _ rfl
  refine (Tracks.pushWord (by keep) _).bind fun _ _ t => ?_
  exact Sim.pure (t.advance 1)

/-- HASCLAIM runs alike under the state gas meter. -/
private theorem hasclaimStep_bridge : Bridge (fork := fork) 1 hasclaimStep hasclaimStep :=
  .of_sim fun _ _ below => by
  unfold hasclaimStep
  refine (Tracks.init below).popWord.bind ?_
  rintro ⟨x, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine t.popWord.bind ?_
  rintro ⟨y, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine t.popWord.bind ?_
  rintro ⟨z, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine (t.chargeGas _).bind fun _ _ t => ?_
  split_tracks t
  simp only [message_withStateGas]
  refine (available_sim _).bind ?_
  rintro _ _ rfl
  refine (Tracks.pushWord (by keep) _).bind fun _ _ t => ?_
  exact Sim.pure (t.advance 1)

/-- TXTRACE runs alike under the state gas meter. -/
private theorem txtraceStep_bridge : Bridge (fork := fork) 1 txtraceStep txtraceStep :=
  .of_sim fun _ _ below => by
  unfold txtraceStep
  refine (Tracks.init below).popWord.bind ?_
  rintro ⟨x, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine t.popWord.bind ?_
  rintro ⟨y, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine (t.chargeGas _).bind fun _ _ t => ?_
  split_tracks t
  refine (assertView_sim _ _).bind ?_
  rintro _ _ rfl
  simp only [state_withStateGas, substate_withStateGas]
  refine (available_sim _).bind ?_
  rintro _ _ rfl
  refine (Tracks.pushWord (by keep) _).bind fun _ _ t => ?_
  exact Sim.pure (t.advance 1)

/-- A copy of the bytes of a frame transaction runs alike under the state gas meter. -/
private theorem frameCopy_bridge (base : Nat) (source : FrameView → U256 → Option ByteArray) :
    Bridge (fork := fork) 1 (frameCopy base source) (frameCopy base source) :=
  .of_sim fun _ _ below => by
  unfold frameCopy
  refine (Tracks.init below).popWord.bind ?_
  rintro ⟨x, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine t.popWord.bind ?_
  rintro ⟨y, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine t.popWord.bind ?_
  rintro ⟨z, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine t.popWord.bind ?_
  rintro ⟨w, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine (t.chargeGasAndMemory _ _).bind fun _ _ t => ?_
  split_tracks t
  simp only [message_withStateGas]
  refine (available_sim _).bind ?_
  rintro _ _ rfl
  refine (available_sim _).bind ?_
  rintro _ _ rfl
  exact Sim.pure (Tracks.advance (by keep) 1)

/-- EVENTDATACOPY runs alike under the state gas meter. -/
private theorem eventdatacopyStep_bridge :
    Bridge (fork := fork) 1 eventdatacopyStep eventdatacopyStep :=
  .of_sim fun _ _ below => by
  unfold eventdatacopyStep
  refine (Tracks.init below).popWord.bind ?_
  rintro ⟨x, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine t.popWord.bind ?_
  rintro ⟨y, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine t.popWord.bind ?_
  rintro ⟨z, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine t.popWord.bind ?_
  rintro ⟨w, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine (t.chargeGasAndMemory _ _).bind fun _ _ t => ?_
  split_tracks t
  refine (assertView_sim _ _).bind ?_
  rintro _ _ rfl
  simp only [state_withStateGas]
  refine (available_sim _).bind ?_
  rintro _ _ rfl
  exact Sim.pure (Tracks.advance (by keep) 1)

/-- The check of a source of SETCODEFROM fails only with an error of the state. -/
private theorem validSource_ne_revert {Meter : Type} [GasMeter Meter] (evm : Evm fork Meter)
    (source : Base.Address) :
    validSource evm source ≠ .error .revert := by
  unfold validSource
  split
  · simp [pure, Except.pure]
  · split
    · simp [pure, Except.pure]
    · cases evm.state.getCode _ <;> simp [Except.mapError, bind, Except.bind, pure, Except.pure]

/-- The check of the own code of a frame reads alike, and keeps the relation of the frames. -/
private theorem runsOwnCode_sim {start low : Evm fork Nat} {meter : StateGasMeter}
    {high : Evm fork StateGasMeter} (t : Tracks start meter low high) :
    Sim (fun p q => p.1 = q.1 ∧ Tracks start meter p.2 q.2) (runsOwnCode low)
      (runsOwnCode high) := by
  obtain ⟨⟨m, below, rfl⟩, keeps, hc, hf, hp, he⟩ := t
  have tr : ∀ e : Evm fork Nat, e.gas = low.gas → e.code = low.code →
      e.validJumpDestinations = low.validJumpDestinations → e.pc = low.pc →
      e.error = low.error → Tracks start meter e (withStateGas e m) := fun e hg hc' hf' hp' he' =>
    ⟨⟨m, hg ▸ below, rfl⟩, by simpa [Keeps, hg] using keeps, hc'.trans hc, hf'.trans hf,
      hp'.trans hp, he'.trans he⟩
  have hrec : ∀ d, recordAccountRead (withStateGas low m) d =
      withStateGas (recordAccountRead low d) m := fun _ => rfl
  unfold runsOwnCode
  simp only [state_withStateGas, message_withStateGas, code_withStateGas]
  by_cases h0 : (low.state.getAccount low.message.currentTarget).codeHash = State.EMPTY_CODE_HASH
  · simp only [h0, ↓reduceIte]
    exact Sim.pure ⟨rfl, tr low rfl rfl rfl rfl rfl⟩
  simp only [h0, ↓reduceIte]
  cases hg : low.state.getCode (low.state.getAccount low.message.currentTarget).codeHash with
  | error e =>
    exact Sim.error (by simp)
  | ok code =>
    simp only [Except.mapError, bind, Except.bind]
    cases hd : delegatedAddress code with
    | none => exact Sim.pure ⟨rfl, tr low rfl rfl rfl rfl rfl⟩
    | some d =>
      simp only [hrec]
      exact Sim.pure ⟨rfl, tr (recordAccountRead low d) rfl rfl rfl rfl rfl⟩

/-- A write of the pending code hash of an address keeps the relation of the frames. -/
private theorem tracks_setPendingCode {start low : Evm fork Nat} {meter m : StateGasMeter}
    (t : Tracks start meter low (withStateGas low m)) (address : Base.Address)
    (codeHash : Base.Hash32) :
    Tracks start meter { low with state := low.state.setPendingCode address codeHash }
      (withStateGas { low with state := low.state.setPendingCode address codeHash } m) := by
  obtain ⟨⟨m', below, heq⟩, keeps, hc, hf, hp, he⟩ := t
  have hm : m = m' := congrArg (fun e => e.gas) heq
  subst hm
  exact ⟨⟨m, below, rfl⟩, keeps, hc, hf, hp, he⟩

/-- SETCODEFROM runs alike under the state gas meter.

It pays only execution gas, and keeps its reads when it halts. -/
private theorem setcodefromStep_bridge :
    Bridge (fork := fork) 1 (setcodefromStep fork) (setcodefromStep fork) := by
  intro start startMeter below
  change KeptLifts start startMeter (start.pc + 1) _ _
  unfold setcodefromStep
  simp only [message_withStateGas]
  by_cases static : start.message.isStatic = true
  · simp only [static, ↓reduceIte]
    exact KeptLifts.error
  simp only [static, Bool.false_eq_true, ↓reduceIte]
  by_cases system : Blocks.isSystemContract fork start.message.currentTarget = true
  · simp only [system, ↓reduceIte]
    exact KeptLifts.error
  simp only [system, Bool.false_eq_true, ↓reduceIte]
  refine (Tracks.init below).popWord.bindKept ?_
  rintro ⟨w, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine (runsOwnCode_sim t).bindKept ?_
  rintro ⟨own, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  dsimp only
  -- A halt from here on keeps the reads, so the rest is the part that lifts.
  split_tracks t
  refine Tracks.keepReadsKept (by keep) ?_
  by_cases hown : own = true
  case neg =>
    -- A refusal throws an error that is not a revert.
    simp only [Bool.not_eq_true] at hown
    simp only [hown, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind,
      Except.bind]
    exact KeptLifts.error
  simp only [hown, ↓reduceIte]
  by_cases hb : fork ≥ .berlin <;> simp only [accessAddress, hb, ↓reduceIte] <;>
  · refine (Tracks.chargeGas (by keep) _).bindKept fun _ _ t => ?_
    split_tracks t
    refine Tracks.keepReadsKept (by keep) (Sim.kept ?_)
    -- The check of the source reads only the state, which both frames share.
    refine (Sim.refl (validSource_ne_revert _ _)).bind ?_
    rintro valid _ rfl
    refine Sim.ite (fun _ => ?_) fun _ => ?_
    · refine (Tracks.pushWord (by keep) _).bind fun _ _ t => ?_
      exact Sim.pure (t.advance 1)
    · refine (Tracks.chargeGas (by keep) _).bind fun _ _ t => ?_
      split_tracks t
      simp only [message_withStateGas]
      refine Sim.ite (fun _ => ?_) fun _ => ?_
      · -- The write of the pending code hash is the same change of the state in both frames.
        refine (Tracks.chargeGas (by keep) _).bind fun _ _ t => ?_
        split_tracks t
        refine ((tracks_setPendingCode (by keep) _ _).pushWord _).bind fun _ _ t => ?_
        exact Sim.pure (t.advance 1)
      · refine (Sim.pure (R := Tracks start startMeter) (by keep)).bind fun _ _ t => ?_
        split_tracks t
        refine ((tracks_setPendingCode (by keep) _ _).pushWord _).bind fun _ _ t => ?_
        exact Sim.pure (t.advance 1)

/-- An approval from an empty pool halts, or ends alike from any pool, which it then keeps. -/
private theorem attemptApproval_of_empty (state : State.TransactionState) (view : FrameView)
    (st : FrameTxState) (scope pool : Nat) :
    attemptApproval fork state view 0 st scope = .halted ∨
      attemptApproval fork state view pool st scope =
        match attemptApproval fork state view 0 st scope with
        | .approved state _ st => .approved state pool st
        | outcome => outcome := by
  unfold attemptApproval
  simp only [Id.run]
  split
  · repeat' split
    all_goals simp_all [pure]
    -- Equal approvals have equal states and equal contexts.
    all_goals
      obtain ⟨rfl, -, rfl⟩ := ApprovalOutcome.approved.inj ‹ApprovalOutcome.approved _ _ _ = _›
      exact ⟨rfl, rfl⟩
  · exact .inr rfl

/-- APPROVE runs alike under the state gas meter.

Under one counter its pool is empty, so it charges no state gas, or halts. -/
private theorem approveStep_bridge : Bridge (fork := fork) 1 approveStep approveStep :=
  .of_sim fun start startMeter below => by
  unfold approveStep
  refine (Tracks.init below).popWord.bind ?_
  rintro ⟨x, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine t.popWord.bind ?_
  rintro ⟨y, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine t.popWord.bind ?_
  rintro ⟨scope, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine (t.chargeGasAndMemory _ _).bind fun low _ t => ?_
  split_tracks t
  simp only [message_withStateGas]
  refine (available_sim _).bind ?_
  rintro view _ rfl
  refine (available_sim _).bind ?_
  rintro frame _ rfl
  -- A revert keeps the meter of each frame and halts.
  have reverted : Lands start startMeter (start.pc + 1)
      { low with running := false, error := some .revert }
      { withStateGas low meter with running := false, error := some .revert } :=
    ⟨⟨meter, below, rfl⟩, keeps, hc, hf, fun h => by simp at h, fun h => by simp at h,
      fun h => by simp at h⟩
  refine Sim.ite (fun _ => Sim.throw) fun _ => ?_
  refine Sim.ite (fun _ => Sim.pure reverted) fun _ => ?_
  refine Sim.ite (fun _ => Sim.pure reverted) fun _ => ?_
  simp only [state_withStateGas, substate_withStateGas, gas_withStateGas]
  rw [show GasMeter.reservoir low.gas = 0 from rfl,
    show GasMeter.reservoir meter = meter.reservoir from rfl]
  rcases attemptApproval_of_empty low.state view low.substate.frame scope.toNat meter.reservoir
    with h | h
  · -- The empty pool cannot pay, so the frame halts out of gas.
    rw [h]
    exact Sim.throw
  rw [h]
  generalize attemptApproval fork low.state view 0 low.substate.frame scope.toNat = outcome
  cases outcome with
  | refused => exact Sim.pure reverted
  | halted => exact Sim.throw
  | aborted e => exact Sim.throw
  | approved state pool st =>
    -- Neither pool pays state gas, so neither frame is charged.
    dsimp only
    rw [Nat.zero_sub, Nat.sub_self]
    refine (Tracks.chargeStateGas (low := { low with state })
      ⟨⟨meter, below, rfl⟩, keeps, hc, hf, hp, he⟩ 0).bind fun _ _ t => ?_
    split_tracks t
    exact Sim.pure ⟨⟨meter, below, rfl⟩, keeps, hc, hf, fun h => by simp at h, fun h => he ▸ h,
      fun h => by simp at h⟩

/-- A TXPARAM of a parameter other than 0x0B does not read the pool. -/
theorem txParam_pool (fork : Fork) (view : FrameView) {param : U256} (pool pool' : Nat)
    (other : param ≠ 11) :
    FrameTxEnv.txParam fork view pool param = FrameTxEnv.txParam fork view pool' param := by
  have other : param.toNat ≠ 0x0B := fun h => other (BitVec.eq_of_toNat_eq (by simpa using h))
  unfold FrameTxEnv.txParam
  split <;> simp_all

/-- A pop gives the word on top of the stack. -/
private theorem head_of_popWord {evm after : Evm fork Nat} {x : U256}
    (h : popWord evm = .ok (x, after)) : evm.stack.val.head? = some x := by
  obtain ⟨⟨y, st⟩, hp, h⟩ := EthLib.Base.bind_ok_iff.mp h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  rw [Stack.pop_eq_ok_iff.mp hp]
  rfl

/-- TXPARAM runs alike under the state gas meter, from a frame with no 0x0B on top of its stack. -/
private theorem txparamStep_sim {evm : Evm fork Nat} {startMeter : StateGasMeter}
    (below : evm.gas ≤ startMeter.gasLeft) (fixed : evm.stack.val.head? ≠ some 11) :
    Sim (Lands evm startMeter (evm.pc + 1)) (txparamStep evm)
      (txparamStep (withStateGas evm startMeter)) := by
  unfold txparamStep
  refine ((Tracks.init below).popWord.and (P := fun a => a.1 ≠ 11) (Q := fun _ => True)
    (fun ⟨x, _⟩ ha same => fixed (same ▸ head_of_popWord ha)) fun _ _ => trivial).bind ?_
  rintro ⟨x, _⟩ ⟨_, _⟩ ⟨⟨rfl, t⟩, other, -⟩
  refine (t.chargeGas _).bind fun low _ t => ?_
  split_tracks t
  simp only [message_withStateGas]
  refine (available_sim _).bind ?_
  rintro view _ rfl
  rw [txParam_pool fork view (GasMeter.reservoir (withStateGas low meter).gas)
    (GasMeter.reservoir low.gas) other]
  refine (available_sim _).bind ?_
  rintro _ _ rfl
  refine (Tracks.pushWord (by keep) _).bind fun _ _ t => ?_
  exact Sim.pure (t.advance 1)

/-- The instruction of TXPARAM, from Hegotá. -/
private theorem instruction_txparam {Meter : Type} [GasMeter Meter]
    (since : Op.txparam.since ≤ fork) :
    instruction (Meter := Meter) fork .txparam = some txparamStep := by
  simp only [Op.since] at since
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
    environmentStep, accountStep, storageStep, transientStorageStep, logOpStep,
    selfdestructOpStep, frameStep, HOrElse.hOrElse, OrElse.orElse, Option.orElse, since]

/-- The instruction of PUSHn is the push of `n` bytes. -/
private theorem run_of_push {n : Fin 33} {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
    (dispatch : instruction fork (.push n) = some run) : run = pushN n :=
  (Option.some.inj dispatch).symm

/-- PUSHn leaves the word that it reads on top of the stack. -/
private theorem pushN_head {n : Fin 33} {evm after : Evm fork Nat} (h : pushN n evm = .ok after) :
    after.stack.val.head? = some (pushData evm.code evm.pc n) := by
  obtain ⟨charged, paid, h⟩ := EthLib.Base.bind_ok_iff.mp h
  obtain ⟨gas, -, rfl⟩ := chargeGas_eq_ok_iff_charge.mp paid
  obtain ⟨pushed, hp, h⟩ := EthLib.Base.bind_ok_iff.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨st, hst, hx⟩ := EthLib.Base.bind_ok_iff.mp hp
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  simp [advance, (Stack.push_eq_ok_iff.mp hst).2]

/-- Two optional instructions that are both absent, or both present and a bridge. -/
def Bridges (width : Nat) :
    Option (Evm fork Nat → Except EvmError (Evm fork Nat)) →
      Option (Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)) → Prop
  | some low, some high => Bridge width low high
  | none, none => True
  | _, _ => False

/-- The first present instruction of two choices, under each meter. -/
theorem Bridges.orElse {width : Nat} {a a' : Option (Evm fork Nat → Except EvmError (Evm fork Nat))}
    {b b' : Option (Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter))}
    (first : Bridges width a b) (second : Bridges width a' b') :
    Bridges width (a <|> a') (b <|> b') := by
  cases a <;> cases b <;> simp_all [Bridges, HOrElse.hOrElse, OrElse.orElse, Option.orElse]

set_option hygiene false in
/-- Unfold one table of instructions on a supported opcode, one goal for each instruction. -/
local macro "table_bridges" table:ident : tactic => `(tactic| (
  cases op <;> simp only [meterSupported] at supported <;> try contradiction
  all_goals simp only [$table:ident, opWidth]
  all_goals (try split) <;> simp only [Bridges, *, dite_true, dite_false, ↓reduceIte,
    ↓reduceDIte]))

private theorem stackOnlyStep_bridges {op : Op} (supported : meterSupported op = true) :
    Bridges (opWidth op) (stackOnlyStep fork op) (stackOnlyStep fork op) := by
  table_bridges stackOnlyStep
  all_goals first
    | trivial
    | with_reducible exact unaryOp_bridge _ _
    | with_reducible exact binaryOp_bridge _ _
    | with_reducible exact ternaryOp_bridge _ _
    | with_reducible exact expStep_bridge
    | with_reducible exact keccak256Step_bridge
    | with_reducible exact popStep_bridge
    | with_reducible exact pushN_bridge _
    | with_reducible exact dupN_bridge _
    | with_reducible exact swapN_bridge _
    | with_reducible exact dupnStep_bridge
    | with_reducible exact swapnStep_bridge
    | with_reducible exact exchangeStep_bridge

private theorem controlFlowStep_bridges {op : Op} (supported : meterSupported op = true) :
    Bridges (fork := fork) (opWidth op) (controlFlowStep op) (controlFlowStep op) := by
  table_bridges controlFlowStep
  all_goals first
    | trivial
    | with_reducible exact stopStep_bridge
    | with_reducible exact jumpStep_bridge
    | with_reducible exact jumpiStep_bridge
    | with_reducible exact jumpdestStep_bridge
    | with_reducible exact readFrame_bridge fun _ _ => rfl

private theorem memoryDataStep_bridges {op : Op} (supported : meterSupported op = true) :
    Bridges (fork := fork) (opWidth op) (memoryDataStep op) (memoryDataStep op) := by
  table_bridges memoryDataStep
  all_goals first
    | trivial
    | with_reducible exact mloadStep_bridge
    | with_reducible exact mstoreStep_bridge
    | with_reducible exact mstore8Step_bridge
    | with_reducible exact mcopyStep_bridge
    | with_reducible exact calldataloadStep_bridge
    | with_reducible exact copyToMemory_bridge _ _ _ fun _ _ => rfl
    | with_reducible exact returndatacopyStep_bridge
    | with_reducible exact readFrame_bridge fun _ _ => rfl

private theorem returnOpStep_bridges {op : Op} (supported : meterSupported op = true) :
    Bridges (opWidth op) (returnOpStep fork op) (returnOpStep fork op) := by
  table_bridges returnOpStep
  all_goals first
    | trivial
    | with_reducible exact returnStep_bridge
    | with_reducible exact revertStep_bridge

private theorem environmentStep_bridges {op : Op} (supported : meterSupported op = true) :
    Bridges (opWidth op) (environmentStep fork op) (environmentStep fork op) := by
  table_bridges environmentStep
  all_goals first
    | trivial
    | with_reducible exact blockhashStep_bridge
    | with_reducible exact blobhashStep_bridge _
    | with_reducible exact readFrame_bridge fun _ _ => rfl
    | with_reducible exact readNumber_bridge fun _ _ => rfl

private theorem accountStep_bridges {op : Op} (supported : meterSupported op = true) :
    Bridges (opWidth op) (accountStep fork op) (accountStep fork op) := by
  table_bridges accountStep
  all_goals first
    | trivial
    | with_reducible exact balanceStep_bridge
    | with_reducible exact selfbalance_bridge
    | with_reducible exact extcodesizeStep_bridge
    | with_reducible exact extcodecopyStep_bridge
    | with_reducible exact extcodehashStep_bridge

private theorem storageStep_bridges {op : Op} (supported : meterSupported op = true) :
    Bridges (fork := fork) (opWidth op) (storageStep op) (storageStep op) := by
  table_bridges storageStep
  all_goals first
    | trivial
    | with_reducible exact sloadStep_bridge
    | with_reducible exact sstoreStep_bridge

private theorem transientStorageStep_bridges {op : Op} (supported : meterSupported op = true) :
    Bridges (opWidth op) (transientStorageStep fork op) (transientStorageStep fork op) := by
  table_bridges transientStorageStep
  all_goals first
    | trivial
    | with_reducible exact tloadStep_bridge
    | with_reducible exact tstoreStep_bridge

private theorem logOpStep_bridges {op : Op} (supported : meterSupported op = true) :
    Bridges (fork := fork) (opWidth op) (logOpStep op) (logOpStep op) := by
  table_bridges logOpStep
  all_goals first
    | trivial
    | with_reducible exact logStep_bridge _

private theorem selfdestructOpStep_bridges {op : Op} (supported : meterSupported op = true) :
    Bridges (opWidth op) (selfdestructOpStep fork op) (selfdestructOpStep fork op) := by
  table_bridges selfdestructOpStep
  all_goals first
    | trivial
    | with_reducible exact selfdestructStep_bridge

private theorem setcodefromOpStep_bridges {op : Op} (supported : meterSupported op = true) :
    Bridges (opWidth op) (setcodefromOpStep fork op) (setcodefromOpStep fork op) := by
  table_bridges setcodefromOpStep
  all_goals first
    | trivial
    | with_reducible exact setcodefromStep_bridge

private theorem frameStep_bridges {op : Op} (supported : meterSupported op = true) :
    Bridges (opWidth op) (frameStep fork op) (frameStep fork op) := by
  table_bridges frameStep
  all_goals first
    | trivial
    | with_reducible exact framedataloadStep_bridge
    | with_reducible exact frameparamStep_bridge
    | with_reducible exact hasclaimStep_bridge
    | with_reducible exact txtraceStep_bridge
    | with_reducible exact eventdatacopyStep_bridge
    | with_reducible exact frameCopy_bridge _ _
    | with_reducible exact approveStep_bridge
    -- TXTRACE and EVENTDATACOPY, from the provisional fork.
    | (by_cases hp : Fork.provisional ≤ fork <;> simp only [hp, ↓reduceIte] <;>
        first | trivial | exact txtraceStep_bridge | exact eventdatacopyStep_bridge)

/-- A supported instruction under one counter is the same instruction under the state gas meter. -/
theorem instruction_bridge {op : Op} {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
    (supported : meterSupported op = true) (dispatch : instruction fork op = some run) :
    ∃ highRun, instruction fork op = some highRun ∧ Bridge (opWidth op) run highRun := by
  have h : Bridges (opWidth op) (instruction fork op) (instruction fork op) :=
    (stackOnlyStep_bridges supported).orElse <| (controlFlowStep_bridges supported).orElse <|
      (memoryDataStep_bridges supported).orElse <| (returnOpStep_bridges supported).orElse <|
      (environmentStep_bridges supported).orElse <| (accountStep_bridges supported).orElse <|
      (storageStep_bridges supported).orElse <|
      (transientStorageStep_bridges supported).orElse <|
      (logOpStep_bridges supported).orElse <|
      (selfdestructOpStep_bridges supported).orElse <|
      (frameStep_bridges supported).orElse (setcodefromOpStep_bridges supported)
  rw [dispatch] at h
  cases high : instruction (Meter := StateGasMeter) fork op with
  | none => rw [high] at h; exact h.elim
  | some highRun => rw [high] at h; exact ⟨highRun, rfl, h⟩

/-- An opcode decoded at a listed position is supported, TXPARAM, or GAS right before a call. -/
theorem meterSupported_of_supportedCode {code : ByteArray} {pc : Nat} {op : Op}
    (supported : SupportedCode code = true) (boundary : pc ∈ opcodePositions code)
    (decoded : Op.ofByte fork (byteAtOrZero code pc) = some op) :
    meterSupported op = true ∨ op = .txparam ∨ op = .gas ∧ ∃ next kind,
      Op.decode (byteAtOrZero code (pc + 1)) = some next ∧ callKindOf next = some kind := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp supported).2 pc boundary
  have hd := (Option.filter_eq_some_iff.mp decoded).1
  simp only [hd, Option.all_some, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h.1 with (yes | rfl) | ⟨rfl, nextCall⟩
  · exact .inl yes
  · exact .inr (.inl rfl)
  · refine .inr (.inr ⟨rfl, ?_⟩)
    cases hn : Op.decode (byteAtOrZero code (pc + 1)) with
    | none => simp [hn] at nextCall
    | some next =>
      simp only [hn, Option.any_some, Option.isSome_iff_exists] at nextCall
      obtain ⟨kind, hk⟩ := nextCall
      exact ⟨next, kind, rfl, hk⟩

/-- TXPARAM right after an opcode at a listed position follows a PUSH of a word other than 0x0B. -/
theorem fixesParam_of_supportedCode {code : ByteArray} {pc : Nat} {op : Op}
    (supported : SupportedCode code = true) (boundary : pc ∈ opcodePositions code)
    (decoded : Op.decode (byteAtOrZero code pc) = some op)
    (landed : pc + opWidth op ∈ opcodePositions code)
    (next : Op.decode (byteAtOrZero code (pc + opWidth op)) = some .txparam) :
    ∃ n, op = .push n ∧ pushData code pc n ≠ 11 := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp supported).2 pc boundary
  simp only [decoded, Option.all_some, Bool.and_eq_true] at h
  have fixes := h.2
  simp only [FixesParam, next, bne_self_eq_false, Bool.false_or, List.contains_iff_mem.mpr landed,
    Bool.not_true] at fixes
  split at fixes
  · exact ⟨_, rfl, by simpa using fixes⟩
  · cases fixes

/-- Checked code does not start with TXPARAM. -/
theorem start_of_supportedCode {code : ByteArray} (supported : SupportedCode code = true) :
    Op.decode (byteAtOrZero code 0) ≠ some .txparam := by
  have h := (Bool.and_eq_true_iff.mp supported).1
  simpa using h

private theorem boundaryFrom_next {code : ByteArray} {start pc : Nat}
    (boundary : BoundaryFrom code start pc) (inside : nextOpcode code pc < code.size) :
    BoundaryFrom code start (nextOpcode code pc) := by
  induction boundary with
  | here h => exact .step h (.here inside)
  | step h _ ih => exact .step h (ih inside)

/-- The opcode after an opcode position starts in the code or past its end. -/
private theorem next_boundary {code : ByteArray} {pc : Nat} (boundary : pc ∈ opcodePositions code) :
    code.size ≤ nextOpcode code pc ∨ nextOpcode code pc ∈ opcodePositions code := by
  by_cases fits : nextOpcode code pc < code.size
  · exact .inr (mem_opcodePositions_iff.mpr
      (boundaryFrom_next (mem_opcodePositions_iff.mp boundary) fits))
  · exact .inl (Nat.le_of_not_gt fits)

/-- A success at an opcode position moves on to an opcode position, or past the end. -/
private theorem landing {low after : Evm fork Nat} {op : Op}
    {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
    (boundary : low.pc ∈ opcodePositions low.code)
    (decoded : Op.decode (byteAtOrZero low.code low.pc) = some op)
    (dispatch : instruction fork op = some run) (ok : run low = .ok after) :
    low.code.size ≤ low.pc + opWidth op ∨ low.pc + opWidth op ∈ opcodePositions low.code := by
  by_cases reads : op = .dupn ∨ op = .swapn ∨ op = .exchange
  · have first : nextOpcode low.code low.pc = low.pc + 1 := by
      rcases reads with rfl | rfl | rfl <;> simp [nextOpcode, decoded]
    have second := nextOpcode_succ_of_immediate (immediateByte_range_of_ok reads dispatch ok)
    have width : opWidth op = 2 := by rcases reads with rfl | rfl | rfl <;> rfl
    rw [width]
    rcases next_boundary boundary with h | h
    · rw [first] at h
      exact .inl (by omega)
    · rw [first] at h
      rw [← second]
      exact next_boundary h
  · rw [← nextOpcode_eq decoded (by simpa only [not_or] using reads)]
    exact next_boundary boundary

/-- A running frame at TXPARAM has no 0x0B on top of its stack, so it reads no state gas pool. -/
def PoolUnread (evm : Evm fork Nat) : Prop :=
  evm.running = true → Op.decode (byteAtOrZero evm.code evm.pc) = some .txparam →
    evm.stack.val.head? ≠ some 11

/-- A frame that moves on from an opcode of checked code reads no state gas pool next.

A PUSH must leave the word that it reads on top of the stack. -/
private theorem poolUnread_next {low after : Evm fork Nat} {op : Op}
    (supported : SupportedCode low.code = true)
    (flags : low.validJumpDestinations = validJumpDestinations low.code)
    (boundary : low.pc ∈ opcodePositions low.code)
    (decoded : Op.decode (byteAtOrZero low.code low.pc) = some op)
    (landed : low.code.size ≤ low.pc + opWidth op ∨ low.pc + opWidth op ∈ opcodePositions low.code)
    (fields : MeterFields low after (low.pc + opWidth op))
    (pushed : ∀ n, op = .push n → after.stack.val.head? = some (pushData low.code low.pc n)) :
    PoolUnread after := by
  obtain ⟨code, -, pc, -, -⟩ := fields
  intro runs next
  rw [code] at next
  rcases pc runs with hn | hj
  · rw [hn] at next
    -- Past the end of the code, the byte is STOP.
    have landed := landed.resolve_left fun past => by
      rw [EthLib.Base.byteAtOrZero_of_size_le past] at next
      exact absurd next (by decide)
    obtain ⟨n, rfl, other⟩ := fixesParam_of_supportedCode supported boundary decoded landed next
    rw [pushed n rfl]
    exact fun h => other (Option.some.inj h)
  · -- A jump lands on JUMPDEST, which is no TXPARAM.
    rw [flags] at hj
    rw [(isValidJumpDest_iff.mp hj).2] at next
    exact absurd next (by decide)

/-- Checked code with the flags of its scan, at an opcode position when the frame runs.

The frame reads no state gas pool. -/
def MeterReady (evm : Evm fork Nat) : Prop :=
  SupportedCode evm.code = true ∧
    evm.validJumpDestinations = validJumpDestinations evm.code ∧
    (evm.running = true → evm.code.size ≤ evm.pc ∨ evm.pc ∈ opcodePositions evm.code) ∧
    PoolUnread evm

/-- The frame under the state gas meter covers the frame under one counter.

It follows that frame, or GAS before a call has just pushed the execution gas left of each.

The execution gas that it holds fits a word. -/
def MeterCovers (low : Evm fork Nat) (high : Evm fork StateGasMeter) : Prop :=
  GasMeter.gasHeld high.gas < 2 ^ 256 ∧ (FollowsMeter low high ∨
    GasPending low high ∧ low.running = true ∧
      -- GAS is the opcode right before the frame, and a call is its opcode.
      0 < low.pc ∧ low.pc - 1 ∈ opcodePositions low.code ∧
      Op.decode (byteAtOrZero low.code (low.pc - 1)) = some .gas ∧ ∃ op kind,
        Op.decode (byteAtOrZero low.code low.pc) = some op ∧ callKindOf op = some kind)

/-- A covering frame asks for more gas, within its excess. -/
theorem MeterCovers.asksMore {low : Evm fork Nat} {high : Evm fork StateGasMeter}
    (h : MeterCovers low high) : AsksMore low high :=
  h.2.elim FollowsMeter.asksMore fun pending => pending.1.asksMore

/-- A covering frame follows, when the opcode of the frame under one counter is no call. -/
theorem MeterCovers.followsMeter {low : Evm fork Nat} {high : Evm fork StateGasMeter} {op : Op}
    (h : MeterCovers low high) (decoded : Op.decode (byteAtOrZero low.code low.pc) = some op)
    (noCall : callKindOf op = none) : FollowsMeter low high := by
  rcases h.2 with follows | ⟨-, -, -, -, -, op', kind, decoded', call⟩
  · exact follows
  · rw [decoded] at decoded'
    cases decoded'
    rw [noCall] at call
    cases call

/-- A covering frame follows, when the opcode right before it is no GAS. -/
theorem MeterCovers.followsMeter_of_prev {low : Evm fork Nat} {high : Evm fork StateGasMeter}
    (h : MeterCovers low high)
    (notGas : 0 < low.pc → low.pc - 1 ∈ opcodePositions low.code →
      Op.decode (byteAtOrZero low.code (low.pc - 1)) ≠ some .gas) :
    FollowsMeter low high := by
  rcases h.2 with follows | ⟨-, -, pos, position, prev, -⟩
  · exact follows
  · exact absurd prev (notGas pos position)

/-- A step of the state gas meter from a covering frame, to a frame that follows, covers it. -/
theorem MeterCovers.step {low after : Evm fork Nat} {high high' : Evm fork StateGasMeter}
    (h : MeterCovers low high) (hs : Step fork high high') (follows : FollowsMeter after high') :
    MeterCovers after high' :=
  ⟨Nat.lt_of_le_of_lt hs.gasHeld_le h.1, .inl follows⟩

/-- The frame under one counter holds at least `excess` less than the execution gas and reservoir.
-/
def Ledger (excess : Nat) (low : Evm fork Nat) (high : Evm fork StateGasMeter) : Prop :=
  low.gas + excess ≤ high.gas.gasLeft + high.gas.reservoir

/-- A read of the frame pays its price from the meter, and keeps that meter after. -/
private theorem charge_of_readFrame {Meter : Type} [GasMeter Meter] {cost : Nat}
    {value : Evm fork Meter → U256} {evm after : Evm fork Meter}
    (ok : readFrame cost value evm = .ok after) : GasMeter.charge evm.gas cost = .ok after.gas := by
  unfold readFrame at ok
  obtain ⟨charged, paid, ok⟩ := EthLib.Base.bind_ok_iff.mp ok
  obtain ⟨gas, hg, rfl⟩ := chargeGas_eq_ok_iff_charge.mp paid
  obtain ⟨pushed, hp, ok⟩ := EthLib.Base.bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  obtain ⟨stack, -, hx⟩ := EthLib.Base.bind_ok_iff.mp hp
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  exact hg

/-- A step of checked code keeps its scan, and a normal result can come only from a normal frame.

A running result keeps the error of the frame.

A result whose error is none or a revert has a step under a state gas meter that covers the counter.

That step keeps every ledger of the execution gas and the reservoir.
-/
theorem step_meterReady {low after : Evm fork Nat} (h : Step fork low after)
    (ready : MeterReady low) :
    MeterReady after ∧ (after.error = none → low.error = none) ∧
      (after.running = true → after.error = low.error) ∧
      (Carried after.error → ∀ high, MeterCovers low high → ∃ high',
        MeterCovers after high' ∧ Step fork high high' ∧
          ∀ excess, Ledger excess low high → Ledger excess after high') := by
  obtain ⟨supported, flags, boundary, pool⟩ := ready
  have running := h.running
  -- An exceptional halt stops the frame, and carries an error other than a revert.
  have halted : ∀ e : EvmError, e ≠ .revert →
      MeterReady (exceptionalHalt low e) ∧ ((exceptionalHalt low e).error = none →
        low.error = none) ∧ ((exceptionalHalt low e).running = true →
        (exceptionalHalt low e).error = low.error) ∧ (Carried (exceptionalHalt low e).error →
        ∀ high, MeterCovers low high → ∃ high',
          MeterCovers (exceptionalHalt low e) high' ∧ Step fork high high' ∧
            ∀ excess, Ledger excess low high → Ledger excess (exceptionalHalt low e) high') :=
    fun e other => ⟨⟨supported, flags, fun h => (by cases h), fun h => (by cases h)⟩,
      fun h => (by cases h),
      fun h => (by cases h), fun carried => by
        rcases carried with h | h <;> simp only [exceptionalHalt, reduceCtorEq,
          Option.some.injEq] at h
        exact absurd h other⟩
  by_cases inside : low.pc < low.code.size
  · have boundary := (boundary running).resolve_left (by omega)
    cases decoded : Op.ofByte fork low.code[low.pc] with
    | none =>
      have hs := step_of_ofByte_eq_none inside decoded
      cases h with
      | next _ hn => rw [hs] at hn; cases hn
      | halt _ failed _ => rw [hs] at failed; cases failed; exact halted _ (by intro h; cases h)
    | some op =>
      have decodedAt : Op.ofByte fork (byteAtOrZero low.code low.pc) = some op := by
        simpa only [byteAtOrZero, dite_eq_left inside] using decoded
      have hdecode := (Option.filter_eq_some_iff.mp decodedAt).1
      -- A pure context that does not admit the opcode halts the frame with an error.
      by_cases bad : ¬(low.message.txEnv.pure = true → op.pureAdmitted = true)
      · have admitted := bad
        have hpure : low.message.txEnv.pure = true := by
          cases hp : low.message.txEnv.pure <;> simp_all
        have hadm : op.pureAdmitted = false := by
          cases ha : op.pureAdmitted <;> simp_all
        have hs : step fork low = .error (.impureInstruction low.code[low.pc]) := by
          simp [step, stepWith, inside, decoded, hpure, hadm, throw, throwThe,
            MonadExceptOf.throw]
        cases h with
        | next _ hn => rw [hs] at hn; cases hn
        | halt _ failed _ =>
          rw [hs] at failed; cases failed
          exact halted _ (by intro h; cases h)
      have admitted : low.message.txEnv.pure = true → op.pureAdmitted = true :=
        Classical.not_not.mp bad
      cases kindOf : callKindOf op with
      | some kind =>
        -- A call that sends no message lifts by the bridge of its step.
        have hs := step_of_callKindOf inside decoded kindOf admitted
        have never := (callStep_bridge kind (evm := low) (meter := StateGasMeter.start low.gas 0)
          (Nat.le_refl _)).2
        have width : nextOpcode low.code low.pc = low.pc + 1 := by
          have plain : op ≠ .dupn ∧ op ≠ .swapn ∧ op ≠ .exchange := by
            cases op <;> simp_all [callKindOf]
          rw [nextOpcode_eq hdecode plain]
          cases op <;> simp_all [callKindOf, opWidth]
        cases h with
        | halt _ failed _ =>
          rw [hs] at failed
          exact halted _ fun h => never (h ▸ failed)
        | next _ hn =>
          rw [hs] at hn
          have lifted := (callStep_bridge kind (evm := low) (meter := StateGasMeter.start low.gas 0)
            (Nat.le_refl _)).1 _ hn
          have fields := lifted.1
          obtain ⟨code, sameFlags, pc, normal, keeps⟩ := lifted.1
          have one : opWidth op = 1 := by cases op <;> simp_all [callKindOf, opWidth]
          refine ⟨⟨by simpa only [code] using supported,
            by simpa only [code, sameFlags] using flags, ?_,
            poolUnread_next supported flags boundary hdecode
              (by rw [one, ← width]; exact next_boundary boundary) (by rw [one]; exact fields)
              fun n hn => by subst hn; simp [callKindOf] at kindOf⟩, normal, keeps, ?_⟩
          · intro runs
            rcases pc runs with hn | hj
            · rw [code, hn, ← width]
              exact next_boundary boundary
            · rw [flags] at hj
              exact .inr (by rw [code]; exact (isValidJumpDest_iff.mp hj).1)
          · intro carried high covers
            -- The frame under the state gas meter may ask for more gas, after GAS.
            obtain ⟨-, highNext⟩ := (callStep_asks kind covers.asksMore).1 _ hn
            obtain ⟨b, highOk, follows⟩ := highNext carried
            -- The frame under the state gas meter has the code and the counter of the other.
            obtain ⟨meter, same⟩ := covers.asksMore.eq
            have highStep : step fork high = callStep kind high := by
              rw [same]
              exact step_of_callKindOf (evm := { withStateGas low meter with stack := high.stack })
                inside decoded kindOf admitted
            have hb : Step fork high b :=
              .next (by rw [same]; exact running) (by rw [highStep]; exact highOk)
            -- The call gives back what it passes on, so it keeps every ledger.
            have keeps := callStep_keeps kind covers.asksMore hn highOk carried
            refine ⟨b, covers.step hb follows, hb, fun excess ledger => ?_⟩
            simp only [Ledger, Keeps] at ledger keeps ⊢
            omega
      | none =>
        have since := since_le_of_ofByte_eq_some decoded
        -- The instruction, the fields its successes keep, and the lift of each success.
        obtain ⟨run, dispatch, fields, never, lift⟩ : ∃ run, instruction fork op = some run ∧
            (∀ after, run low = .ok after → MeterFields low after (low.pc + opWidth op)) ∧
            run low ≠ .error .revert ∧
            ∀ after, run low = .ok after → Carried after.error → ∀ high, MeterCovers low high →
              ∃ high', MeterCovers after high' ∧ Step fork high high' ∧
                ∀ excess, Ledger excess low high → Ledger excess after high' := by
          rcases meterSupported_of_supportedCode supported boundary decodedAt with
            supportedOp | rfl | ⟨rfl, nextCall⟩
          · obtain ⟨run, dispatch⟩ := Option.isSome_iff_exists.mp
              (instruction_isSome_of_meterSupported supportedOp kindOf since)
            obtain ⟨highRun, dispatchHigh, bridge⟩ := instruction_bridge supportedOp dispatch
            refine ⟨run, dispatch, fun after ok =>
              ((bridge low (StateGasMeter.start low.gas 0) (Nat.le_refl _)).1.1 after ok).1,
              (bridge low (StateGasMeter.start low.gas 0) (Nat.le_refl _)).1.2,
              fun after ok carried high covers => ?_⟩
            obtain ⟨meter, below, rfl⟩ := covers.followsMeter hdecode kindOf
            obtain ⟨highNext, highOk, follows⟩ := ((bridge low meter below).1.1 after ok).2 carried
            have keeps := (bridge low meter below).2 after highNext ok highOk carried
            have hs : Step fork (withStateGas low meter) highNext := .next running (by
              rw [step_of_instruction (evm := withStateGas low meter) inside decoded
                dispatchHigh admitted, highOk]
              rfl)
            refine ⟨highNext, covers.step hs follows, hs, fun excess ledger => ?_⟩
            simp only [Ledger, Keeps, gas_withStateGas] at ledger keeps ⊢
            omega
          · -- TXPARAM of a parameter other than 0x0B runs alike under each meter.
            have fixed := pool running hdecode
            have kept : ∀ meter : StateGasMeter, low.gas ≤ meter.gasLeft →
                KeptLifts low meter (low.pc + 1) (txparamStep low)
                  (txparamStep (withStateGas low meter)) :=
              fun meter below => (txparamStep_sim below fixed).kept
            have start := kept (StateGasMeter.start low.gas 0) (Nat.le_refl _)
            refine ⟨txparamStep, instruction_txparam since, fun after ok => (start.1.1 after ok).1,
              start.1.2, fun after ok carried high covers => ?_⟩
            obtain ⟨meter, below, rfl⟩ := covers.followsMeter hdecode kindOf
            obtain ⟨highNext, highOk, follows⟩ := ((kept meter below).1.1 after ok).2 carried
            have keeps := (kept meter below).2 after highNext ok highOk carried
            have hs : Step fork (withStateGas low meter) highNext := .next running (by
              rw [step_of_instruction (evm := withStateGas low meter) inside decoded
                (instruction_txparam since) admitted, highOk]
              rfl)
            refine ⟨highNext, covers.step hs follows, hs, fun excess ledger => ?_⟩
            simp only [Ledger, Keeps, gas_withStateGas] at ledger keeps ⊢
            omega
          · -- GAS pushes the gas left of each frame, and a call comes next.
            obtain ⟨never, gas⟩ := gasStep instruction_gas low
            refine ⟨_, instruction_gas, fun after ok => (gas after ok).1, never,
              fun after ok _ high covers => ?_⟩
            obtain ⟨-, pc, sameRunning, highGas⟩ := gas after ok
            obtain ⟨meter, below, rfl⟩ := covers.followsMeter hdecode kindOf
            have fits : meter.gasLeft + meter.spill < 2 ^ 256 := covers.1
            obtain ⟨high', highOk, pending⟩ := highGas meter below (by omega)
            have hs : Step fork (withStateGas low meter) high' := .next running (by
              rw [step_of_instruction (evm := withStateGas low meter) inside decoded
                instruction_gas admitted, highOk]
              rfl)
            obtain ⟨next, kind, decodedNext, call⟩ := nextCall
            refine ⟨high', ⟨Nat.lt_of_le_of_lt hs.gasHeld_le covers.1,
              .inr ⟨pending, sameRunning.trans running, by omega, ?_, ?_, next, kind, ?_, call⟩⟩,
              hs, fun excess ledger => ?_⟩
            · rw [pc, ((gas after ok).1).1, Nat.add_sub_cancel]
              exact boundary
            · rw [pc, ((gas after ok).1).1, Nat.add_sub_cancel]
              exact hdecode
            · rw [pc, ((gas after ok).1).1]
              exact decodedNext
            · -- GAS pays the same price under each meter.
              have lowPaid := charge_of_readFrame ok
              have highPaid := charge_of_readFrame highOk
              simp only [GasMeter.charge] at lowPaid
              change StateGasMeter.charge meter OPCODE_GAS = .ok high'.gas at highPaid
              unfold StateGasMeter.charge at highPaid
              split at lowPaid
              · cases lowPaid
              split at highPaid
              · cases highPaid
              simp only [Except.ok.injEq] at lowPaid highPaid
              simp only [Ledger, gas_withStateGas, ← lowPaid, ← highPaid] at ledger ⊢
              omega
        have hs := step_of_instruction inside decoded dispatch admitted
        cases h with
        | halt _ failed _ =>
          rw [hs] at failed
          cases ok : run low with
          | ok _ => simp only [ok, Functor.map, Except.map] at failed; cases failed
          | error e =>
            simp only [ok, Functor.map, Except.map] at failed
            cases failed
            exact halted _ fun h => never (h ▸ ok)
        | next _ hn =>
          rw [hs] at hn
          cases ok : run low with
          | error e => simp only [ok, Functor.map, Except.map] at hn; cases hn
          | ok next =>
            simp only [ok, Functor.map, Except.map, Except.ok.injEq,
              StepResult.next.injEq] at hn
            subst next
            obtain ⟨code, sameFlags, pc, normal, keeps⟩ := fields after ok
            refine ⟨⟨by simpa only [code] using supported,
              by simpa only [code, sameFlags] using flags, ?_,
              poolUnread_next supported flags boundary hdecode
                (landing boundary hdecode dispatch ok)
                (fields after ok) fun n hn => by
                subst hn
                rw [run_of_push dispatch] at ok
                exact pushN_head ok⟩, normal, keeps, lift after ok⟩
            intro runs
            rcases pc runs with hn | hj
            · rw [code, hn]
              exact landing boundary hdecode dispatch ok
            · rw [flags] at hj
              exact .inr (by rw [code]; exact (isValidJumpDest_iff.mp hj).1)
  · have hs := step_of_size_le (evm := low) (by omega)
    cases h with
    | halt _ failed _ => rw [hs] at failed; cases failed
    | next _ hn =>
      rw [hs] at hn
      cases hn
      refine ⟨⟨supported, flags, fun h => by simp [advance] at h, fun h => by simp [advance] at h⟩,
        id, fun h => by
        simp [advance] at h, fun _ high covers => ?_⟩
      -- Past the end of the code, the byte is STOP, which is no call.
      have stop : Op.decode (byteAtOrZero low.code low.pc) = some .stop := by
        simp [byteAtOrZero, inside]
        rfl
      obtain ⟨meter, below, rfl⟩ := covers.followsMeter stop rfl
      have hs : Step fork (withStateGas low meter) _ := .next running
        (step_of_size_le (evm := withStateGas low meter) (by exact Nat.le_of_not_gt inside))
      exact ⟨_, covers.step hs ⟨meter, below, rfl⟩, hs, fun _ ledger => ledger⟩

/-- A step of checked code that sends a message is the step of a call.

Take a frame at the same position of the same code, in a context that is as pure.

Under any meter, it takes the step of that call.

A frame that resumes it, at the next opcode, is ready again. -/
theorem MeterReady.child {low caller : Evm fork Nat} {message : Message fork}
    {resume : Evm fork Nat → Except EvmError (Evm fork Nat)} (ready : MeterReady low)
    (running : low.running = true) (sent : step fork low = .ok (.child caller message resume)) :
    ∃ kind, (∀ {Meter : Type} [GasMeter Meter] (evm : Evm fork Meter), evm.pc = low.pc →
        evm.code = low.code → evm.message.txEnv.pure = low.message.txEnv.pure →
        step fork evm = callStep kind evm) ∧
      ∀ after, MeterFields low after (low.pc + 1) → MeterReady after := by
  obtain ⟨supported, flags, boundary, -⟩ := ready
  have inside : low.pc < low.code.size := Nat.lt_of_not_le fun outside => by
    rw [step_of_size_le outside] at sent
    cases sent
  have boundary := (boundary running).resolve_left (by omega)
  cases decoded : Op.ofByte fork low.code[low.pc] with
  | none =>
    rw [step_of_ofByte_eq_none inside decoded] at sent
    cases sent
  | some op =>
    have decodedAt : Op.ofByte fork (byteAtOrZero low.code low.pc) = some op := by
      simpa only [byteAtOrZero, dite_eq_left inside] using decoded
    have hdecode := (Option.filter_eq_some_iff.mp decodedAt).1
    -- A pure context that does not admit the opcode halts the frame, and sends no message.
    have admitted : low.message.txEnv.pure = true → op.pureAdmitted = true := by
      intro hpure
      refine Classical.byContradiction fun hadm' => ?_
      have hadm : op.pureAdmitted = false := by
        cases ha : op.pureAdmitted <;> simp_all
      rw [show step fork low = .error (.impureInstruction low.code[low.pc]) by
        simp [step, stepWith, inside, decoded, hpure, hadm, throw, throwThe,
          MonadExceptOf.throw]] at sent
      cases sent
    cases kindOf : callKindOf op with
    | none =>
      -- Any other supported opcode, GAS included, is an instruction, which sends no message.
      have since := since_le_of_ofByte_eq_some decoded
      obtain ⟨run, dispatch⟩ : ∃ run, instruction (Meter := Nat) fork op = some run := by
        rcases meterSupported_of_supportedCode supported boundary decodedAt with
          supportedOp | rfl | ⟨rfl, -⟩
        · exact Option.isSome_iff_exists.mp
            (instruction_isSome_of_meterSupported supportedOp kindOf since)
        · exact ⟨_, instruction_txparam since⟩
        · exact ⟨_, instruction_gas⟩
      rw [step_of_instruction inside decoded dispatch admitted] at sent
      cases hr : run low <;> simp [hr, Functor.map, Except.map] at sent
    | some kind =>
      refine ⟨kind, fun evm hpc hcode hp => ?_, fun after fields => ?_⟩
      · have inside' : evm.pc < evm.code.size := by rw [hpc, hcode]; exact inside
        have same : evm.code[evm.pc] = low.code[low.pc] := by
          have e1 : evm.code[evm.pc] = byteAtOrZero evm.code evm.pc := by
            simp only [byteAtOrZero, dite_eq_left inside']
          rw [e1, hpc, hcode, byteAtOrZero, dite_eq_left inside]
        exact step_of_callKindOf inside' (by rw [same]; exact decoded) kindOf (hp ▸ admitted)
      · -- A call takes one byte.
        have width : nextOpcode low.code low.pc = low.pc + 1 := by
          have plain : op ≠ .dupn ∧ op ≠ .swapn ∧ op ≠ .exchange := by
            cases op <;> simp_all [callKindOf]
          rw [nextOpcode_eq hdecode plain]
          cases op <;> simp_all [callKindOf, opWidth]
        have one : opWidth op = 1 := by cases op <;> simp_all [callKindOf, opWidth]
        have unread := poolUnread_next supported flags boundary hdecode
          (by rw [one, ← width]; exact next_boundary boundary) (by rw [one]; exact fields)
          fun n hn => by subst hn; simp [callKindOf] at kindOf
        obtain ⟨code, sameFlags, pc, -, -⟩ := fields
        refine ⟨by simpa only [code] using supported,
          by simpa only [code, sameFlags] using flags, fun runs => ?_, unread⟩
        rcases pc runs with hn | hj
        · rw [code, hn, ← width]
          exact next_boundary boundary
        · rw [flags] at hj
          exact .inr (by rw [code]; exact (isValidJumpDest_iff.mp hj).1)

/-- A normal end of a reach through checked code comes from a normal frame. -/
private theorem normal_of_meterReady {low after : Evm fork Nat}
    (r : Reaches (Step fork) low after) (ready : MeterReady low)
    (normal : after.error = none) : low.error = none := by
  induction r with
  | refl => exact normal
  | step hs _ ih =>
    obtain ⟨nextReady, back, -⟩ := step_meterReady hs ready
    exact back (ih nextReady normal)

/-- A running end of a reach through checked code keeps the error of the first frame. -/
private theorem error_of_meterReady {low after : Evm fork Nat}
    (r : Reaches (Step fork) low after) (ready : MeterReady low)
    (runs : after.running = true) : after.error = low.error := by
  induction r with
  | refl => rfl
  | @step _ next _ hs rest ih =>
    obtain ⟨nextReady, -, keeps, -⟩ := step_meterReady hs ready
    rw [ih nextReady runs]
    apply keeps
    cases rest with
    | refl => exact runs
    | step further _ => exact further.running

/-- A reach through checked code, from a frame that runs only with no error, to a carried frame.

Each frame under the state gas meter that covers the first reaches one that covers the last. -/
private theorem carried_of_meterReady {low after : Evm fork Nat}
    (r : Reaches (Step fork) low after) (ready : MeterReady low)
    (start : low.running = true → low.error = none) (ends : Carried after.error) :
    ∀ high, MeterCovers low high → ∃ high', MeterCovers after high' ∧
      Reaches (Step fork) high high' ∧
        ∀ excess, Ledger excess low high → Ledger excess after high' := by
  induction r with
  | refl => exact fun high covers => ⟨high, covers, .refl _, fun _ => id⟩
  | @step _ next _ hs rest ih =>
    obtain ⟨nextReady, -, keeps, lift⟩ := step_meterReady hs ready
    have nextStart : next.running = true → next.error = none := fun runs =>
      (keeps runs).trans (start hs.running)
    -- A frame that steps on runs, so it has no error.
    --
    -- Otherwise it is the last frame.
    have nextCarried : Carried next.error := by
      cases rest with
      | refl => exact ends
      | step further _ => exact .inl (nextStart further.running)
    intro high covers
    obtain ⟨m, hm, first, ledgerFirst⟩ := lift nextCarried high covers
    obtain ⟨last, hl, remaining, ledgerRest⟩ := ih nextReady nextStart ends m hm
    exact ⟨last, hl, .step first remaining, fun excess ledger =>
      ledgerRest excess (ledgerFirst excess ledger)⟩

/-- A reach through checked code to a frame with no error or a revert carries to a covering frame.

It starts from a frame that runs only with no error.

The execution gas and the reservoir drop by at most what the counter drops. -/
theorem Reaches.meterCovers {low after : Evm fork Nat} {high : Evm fork StateGasMeter}
    (r : Reaches (Step fork) low after) (supported : SupportedCode low.code = true)
    (flags : low.validJumpDestinations = validJumpDestinations low.code)
    (boundary : low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code)
    (pool : PoolUnread low) (start : low.running = true → low.error = none)
    (ends : Carried after.error) (covers : MeterCovers low high) :
    ∃ high', MeterCovers after high' ∧ Reaches (Step fork) high high' ∧
      ∀ excess, Ledger excess low high → Ledger excess after high' :=
  carried_of_meterReady r ⟨supported, flags, fun _ => boundary, pool⟩ start ends high covers

/-- A frame that covers a stopped frame follows it. -/
theorem MeterCovers.followsMeter_of_stopped {low : Evm fork Nat} {high : Evm fork StateGasMeter}
    (h : MeterCovers low high) (stopped : low.running = false) : FollowsMeter low high := by
  rcases h.2 with follows | ⟨-, runs, -⟩
  · exact follows
  · rw [stopped] at runs
    cases runs

/-- A normal reach through checked code to a stopped frame has the same effects.

It holds under a state gas meter whose execution gas covers the counter and fits a word. -/
theorem Reaches.followsMeter {low after : Evm fork Nat} {meter : StateGasMeter}
    (r : Reaches (Step fork) low after) (supported : SupportedCode low.code = true)
    (flags : low.validJumpDestinations = validJumpDestinations low.code)
    (boundary : low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code)
    (pool : PoolUnread low) (normal : after.error = none) (stopped : after.running = false)
    (below : low.gas ≤ meter.gasLeft) (fits : GasMeter.gasHeld meter < 2 ^ 256) :
    ∃ m, after.gas ≤ m.gasLeft ∧
      Reaches (Step fork) (withStateGas low meter) (withStateGas after m) := by
  obtain ⟨_, covers, reached, -⟩ := r.meterCovers supported flags boundary pool
    (fun _ => normal_of_meterReady r ⟨supported, flags, fun _ => boundary, pool⟩ normal)
    (.inl normal)
    ⟨fits, .inl ⟨meter, below, rfl⟩⟩
  obtain ⟨m, hm, rfl⟩ := covers.followsMeter_of_stopped stopped
  exact ⟨m, hm, reached⟩

/-- A reach through checked code from a normal frame to a revert has the same effects.

It holds under a state gas meter whose execution gas covers the counter and fits a word. -/
theorem Reaches.followsMeter_revert {low after : Evm fork Nat} {meter : StateGasMeter}
    (r : Reaches (Step fork) low after) (supported : SupportedCode low.code = true)
    (flags : low.validJumpDestinations = validJumpDestinations low.code)
    (boundary : low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code)
    (pool : PoolUnread low) (start : low.error = none) (reverted : after.error = some .revert)
    (below : low.gas ≤ meter.gasLeft) (fits : GasMeter.gasHeld meter < 2 ^ 256) :
    ∃ m, after.gas ≤ m.gasLeft ∧
      Reaches (Step fork) (withStateGas low meter) (withStateGas after m) := by
  obtain ⟨_, covers, reached, -⟩ := r.meterCovers supported flags boundary pool (fun _ => start)
    (.inr reverted) ⟨fits, .inl ⟨meter, below, rfl⟩⟩
  -- A running frame keeps the error of the first frame, so a frame that reverts has stopped.
  have stopped : after.running = false := by
    cases runs : after.running
    · rfl
    · have := error_of_meterReady r ⟨supported, flags, fun _ => boundary, pool⟩ runs
      rw [reverted, start] at this
      cases this
  obtain ⟨m, hm, rfl⟩ := covers.followsMeter_of_stopped stopped
  exact ⟨m, hm, reached⟩

/-- The start of a code is an opcode position, or past the end of an empty code. -/
theorem zero_boundary (code : ByteArray) : code.size ≤ 0 ∨ 0 ∈ opcodePositions code := by
  by_cases empty : code.size = 0
  · exact .inl (by omega)
  · exact .inr (mem_opcodePositions_iff.mpr (.here (by omega)))

/-- A position of a byte other than TXPARAM holds no TXPARAM. -/
theorem decode_ne_txparam {code : ByteArray} {pc : Nat} {byte : UInt8} (inside : pc < code.size)
    (hbyte : code[pc] = byte) (other : Op.decode byte ≠ some .txparam) :
    Op.decode (byteAtOrZero code pc) ≠ some .txparam := by
  simpa only [byteAtOrZero, inside, dite_true, hbyte] using other

/-- A frame of checked code is ready for the state gas meter.

It is at an opcode position other than TXPARAM. -/
theorem At.ready {code : ByteArray} {message : Message fork} {pc : Nat} {stack : List U256}
    {memory : ByteArray} {gas : Nat} {state : State.TransactionState} {substate : Substate}
    {returnData : ByteArray} {low : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData low)
    (supported : SupportedCode code = true)
    (boundary : code.size ≤ pc ∨ pc ∈ opcodePositions code)
    (other : Op.decode (byteAtOrZero code pc) ≠ some .txparam) :
    SupportedCode low.code = true ∧ low.validJumpDestinations = validJumpDestinations low.code ∧
      (low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code) ∧ low.error = none ∧
      PoolUnread low := by
  obtain ⟨hc, hf, -, hp, -, -, -, -, he, -⟩ := hat
  subst hc hp
  exact ⟨supported, hf, boundary, he, fun _ h => absurd h other⟩

/-- A frame under the state gas meter that follows a frame of `P` under one counter.

The execution gas that it holds fits a word. -/
def Covered (P : Evm fork Nat → Prop) (high : Evm fork StateGasMeter) : Prop :=
  ∃ low, P low ∧ FollowsMeter low high ∧ GasMeter.gasHeld high.gas < 2 ^ 256

/-- A specification over checked code holds under each state gas meter that covers the counter.

The execution gas held under that meter fits a word.

Each frame of the postcondition must stop with no error or with a revert. -/
theorem Spec.covered {P Q : Evm fork Nat → Prop} (h : Spec fork P Q)
    -- Each frame of the precondition has checked code, its flags, an opcode position and no error.
    --
    -- It reads no state gas pool.
    (ready : ∀ low, P low → SupportedCode low.code = true ∧
      low.validJumpDestinations = validJumpDestinations low.code ∧
      (low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code) ∧ low.error = none ∧
      PoolUnread low)
    (ends : ∀ low, Q low → Carried low.error) :
    Spec (Meter := StateGasMeter) fork (Covered P) (Covered Q) := by
  rintro _ ⟨low, hp, ⟨meter, below, rfl⟩, fits⟩
  obtain ⟨supported, flags, boundary, start, pool⟩ := ready low hp
  obtain ⟨stopped, reached, halted, hq⟩ := h low hp
  obtain ⟨high, covers, highReached, -⟩ := reached.meterCovers supported flags boundary pool
    (fun _ => start) (ends stopped hq) ⟨fits, .inl ⟨meter, below, rfl⟩⟩
  obtain ⟨m, hm, rfl⟩ := covers.followsMeter_of_stopped halted
  exact ⟨_, highReached, halted, stopped, hq, ⟨m, hm, rfl⟩, covers.1⟩

end EthLib.Execution.Evm.Logic
