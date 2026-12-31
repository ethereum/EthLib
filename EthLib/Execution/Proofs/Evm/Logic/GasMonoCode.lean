module

public import EthLib.Execution.Proofs.Evm.Logic.Code
public import EthLib.Execution.Proofs.Evm.Logic.MeterReach
public import EthLib.Execution.Proofs.Evm.Logic.LessGas
public import EthLib.Execution.Proofs.Evm.Logic.RunMono

/-!
# Proofs: codes whose every step is monotone in gas

On a code that passes a check, a triple over the steps is one over the steps monotone in gas.

The check reads the opcode positions of the code, which skip the data of PUSH instructions.

The facts here are for the meter of one counter of gas, the meter of every fork before Glamsterdam.

At a later fork they hold of that meter, not of the meter of the fork.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256 byteAtOrZero)

variable {fork : Fork}

/-- The opcodes whose instruction is proved monotone in gas at each fork that has them. -/
def gasMonoOp : Op → Bool
  -- The opcodes that read and write only the stack, and KECCAK256.
  | .add | .mul | .sub | .div | .sdiv | .mod | .smod | .addmod | .mulmod | .exp | .signextend
  | .lt | .gt | .slt | .sgt | .eq | .iszero | .and | .or | .xor | .not | .byte | .shl | .shr
  | .sar | .clz | .keccak256 | .pop | .push _ | .dup _ | .swap _ | .dupn | .swapn | .exchange
  -- STOP, the jumps, JUMPDEST and PC.
  --
  -- GAS is not here, since it pushes the gas left.
  | .stop | .jump | .jumpi | .jumpdest | .pc
  -- The opcodes that move bytes of memory, call data or code, or read the size of a buffer.
  | .mload | .mstore | .mstore8 | .msize | .calldataload | .calldatasize | .calldatacopy
  | .codesize | .codecopy | .returndatasize
  -- RETURN and REVERT.
  | .«return» | .revert
  -- The values of the message, the transaction and the block.
  --
  -- A number that fits no word fails with any gas.
  | .address | .origin | .caller | .callvalue | .gasprice | .coinbase | .timestamp | .number
  | .prevrandao | .gaslimit | .chainid | .basefee | .blobbasefee | .slotnum
  -- Storage, the LOG opcodes and EXTCODESIZE.
  | .sload | .sstore | .log _ | .extcodesize => true
  -- The calls and the creations send a message, and so are no steps of the logic.
  --
  -- The other opcodes have no proof here that their instruction is monotone in gas.
  | _ => false

/-- Every opcode position of `code` holds an opcode monotone in gas, or a byte of no opcode.

It reads the byte of each opcode position, whatever the fork. -/
def GasMonoCode (code : ByteArray) : Bool :=
  (opcodePositions code).all fun pc => (Op.decode (byteAtOrZero code pc)).all gasMonoOp

/-- An opcode monotone in gas runs under the state gas meter too. -/
theorem meterSupported_of_gasMonoOp {op : Op} (h : gasMonoOp op = true) :
    meterSupported op = true := by
  cases op <;> simp_all [gasMonoOp, meterSupported]

/-- An opcode monotone in gas is no call. -/
theorem callKindOf_of_gasMonoOp {op : Op} (h : gasMonoOp op = true) : callKindOf op = none := by
  cases op <;> simp_all [gasMonoOp, callKindOf]

/-- An opcode monotone in gas has no instruction of an EIP-8141 frame transaction. -/
theorem frameStep_of_gasMonoOp {Meter : Type} [GasMeter Meter] {op : Op}
    (h : gasMonoOp op = true) : frameStep (Meter := Meter) fork op = none := by
  unfold frameStep
  split
  · cases op <;> simp_all [gasMonoOp]
  · rfl

/-- No opcode position of the code holds an instruction of an EIP-8141 frame transaction.

Unlike the gas monotonicity check, it admits GAS and calls. -/
def NoFrameOps (fork : Fork) (code : ByteArray) : Bool :=
  (opcodePositions code).all fun pc =>
    (Op.decode (byteAtOrZero code pc)).all fun op => (frameStep (Meter := Nat) fork op).isNone

/-- Whether an opcode has a frame instruction does not depend on the meter. -/
theorem frameStep_isNone_meter {Meter : Type} [GasMeter Meter] {op : Op} :
    (frameStep (Meter := Meter) fork op).isNone = (frameStep (Meter := Nat) fork op).isNone := by
  unfold frameStep
  split <;> cases op <;> rfl

/-- Before Hegotá every code has no frame instruction, and from Hegotá the gas check implies it. -/
theorem NoFrameOps.of_gasMonoCode {code : ByteArray}
    (checked : .hegota ≤ fork → GasMonoCode code = true) : NoFrameOps fork code = true := by
  refine List.all_eq_true.mpr fun pc pos => ?_
  by_cases late : .hegota ≤ fork
  · have mono := List.all_eq_true.mp (checked late) pc pos
    cases hd : Op.decode (byteAtOrZero code pc) with
    | none => rfl
    | some op =>
      rw [hd, Option.all_some] at mono
      rw [Option.all_some, frameStep_of_gasMonoOp mono]
      rfl
  · cases Op.decode (byteAtOrZero code pc) <;> simp [frameStep, late]

/-- Past the end of a code, the byte reads as STOP, which is no TXPARAM. -/
theorem decode_ne_txparam_of_size_le {code : ByteArray} {pc : Nat} (past : code.size ≤ pc) :
    Op.decode (byteAtOrZero code pc) ≠ some .txparam := by
  rw [show byteAtOrZero code pc = 0 by simp [byteAtOrZero, show ¬pc < code.size by omega]]
  decide

/-- An opcode position of a code whose opcodes are monotone in gas holds no TXPARAM. -/
theorem decode_ne_txparam_of_gasMonoCode {code : ByteArray} (h : GasMonoCode code = true)
    {pc : Nat} (mem : pc ∈ opcodePositions code) :
    Op.decode (byteAtOrZero code pc) ≠ some .txparam := by
  intro decoded
  have hpc := List.all_eq_true.mp h pc mem
  rw [decoded, Option.all_some] at hpc
  simp [gasMonoOp] at hpc

/-- A code whose opcodes are monotone in gas passes the scan of the state gas meter. -/
theorem supportedCode_of_gasMonoCode {code : ByteArray} (h : GasMonoCode code = true) :
    SupportedCode code = true := by
  unfold SupportedCode
  refine Bool.and_eq_true_iff.mpr ⟨?_, List.all_eq_true.mpr fun pc mem => ?_⟩
  · -- The code starts with an opcode monotone in gas, or it is empty and reads STOP there.
    rcases zero_boundary code with empty | start
    · simpa using decode_ne_txparam_of_size_le empty
    · simpa using decode_ne_txparam_of_gasMonoCode h start
  · have hpc := List.all_eq_true.mp h pc mem
    cases hd : Op.decode (byteAtOrZero code pc) with
    | none => rfl
    | some op =>
      rw [hd, Option.all_some] at hpc
      -- The next opcode position, if any, holds no TXPARAM either.
      have fixes : FixesParam code pc op = true := by
        unfold FixesParam
        by_cases landed : pc + opWidth op ∈ opcodePositions code
        · simp [decode_ne_txparam_of_gasMonoCode h landed]
        · simp [landed]
      simp [meterSupported_of_gasMonoOp hpc, fixes]

/-- The instruction of an opcode monotone in gas is monotone in gas, at each fork. -/
theorem runMono_of_gasMonoOp {op : Op} {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
    (mono : gasMonoOp op = true) (dispatch : instruction fork op = some run) : RunMono run := by
  cases op <;> simp only [gasMonoOp, Bool.false_eq_true] at mono <;>
    simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
      environmentStep, accountStep, storageStep, transientStorageStep, logOpStep,
      selfdestructOpStep, frameStep, setselfdelegateOpStep, HOrElse.hOrElse,
      OrElse.orElse] at dispatch
  -- From Paris, the byte of DIFFICULTY reads the randomness of the beacon chain instead.
  case prevrandao =>
    split at dispatch <;> simp only [Option.some.injEq] at dispatch <;> subst dispatch
    · exact runMono_readFrame _ _ fun _ _ => rfl
    · exact runMono_readNumber _ _ fun _ _ => rfl
  -- An opcode that a fork adds has its instruction only from that fork.
  all_goals (try obtain ⟨_, dispatch⟩ := dispatch)
  all_goals (try subst dispatch)
  -- Each instruction matches its fact syntactically, so no alternative unfolds a definition.
  all_goals first
    | with_reducible exact runMono_binaryOp _ _
    | with_reducible exact runMono_unaryOp _ _
    | with_reducible exact runMono_ternaryOp _ _
    | with_reducible exact runMono_pushN _
    | with_reducible exact runMono_dupN _
    | with_reducible exact runMono_swapN _
    | with_reducible exact runMono_log _
    | with_reducible exact runMono_stop
    | with_reducible exact runMono_exp
    | with_reducible exact runMono_keccak256
    | with_reducible exact runMono_calldataload
    | with_reducible exact runMono_extcodesize
    | with_reducible exact runMono_pop
    | with_reducible exact runMono_mload
    | with_reducible exact runMono_mstore
    | with_reducible exact runMono_mstore8
    | with_reducible exact runMono_sload
    | with_reducible exact runMono_sstore
    | with_reducible exact runMono_jump
    | with_reducible exact runMono_jumpi
    | with_reducible exact runMono_jumpdest
    | with_reducible exact runMono_dupn
    | with_reducible exact runMono_swapn
    | with_reducible exact runMono_exchange
    | with_reducible exact runMono_return
    | with_reducible exact runMono_revert
    -- The word that each of these pushes does not read the gas.
    | with_reducible refine runMono_readFrame _ _ fun _ _ => ?_; rfl
    | with_reducible refine runMono_readNumber _ _ fun _ _ => ?_; rfl
    -- CALLDATACOPY and CODECOPY copy a buffer that the gas leaves alone.
    | exact fun evm k => runMono_copyToMemory _ _ evm k

/-- A frame of a code that passes the check, with the jump destinations of its code.

When it runs, its counter is at an opcode position or past the end of the code. -/
def GasMonoReady (evm : Evm fork Nat) : Prop :=
  GasMonoCode evm.code = true ∧ MeterReady evm

/-- A step from a ready frame leads to a ready frame. -/
theorem GasMonoReady.step {evm after : Evm fork Nat} (h : Step fork evm after)
    (ready : GasMonoReady evm) : GasMonoReady after := by
  obtain ⟨checked, meter⟩ := ready
  -- The step keeps the code, and the scan of the state gas meter keeps the rest.
  exact ⟨by rw [h.keepsCode.1]; exact checked, (step_meterReady h meter).1⟩

/-- A running frame that is ready is monotone in gas. -/
theorem GasMonoReady.gasMono {evm : Evm fork Nat} (ready : GasMonoReady evm)
    (running : evm.running = true) : GasMono evm := by
  obtain ⟨checked, -, -, boundary, -⟩ := ready
  by_cases inside : evm.pc < evm.code.size
  · have mem := (boundary running).resolve_left (by omega)
    cases decoded : Op.ofByte fork evm.code[evm.pc] with
    -- A byte of no opcode at the fork fails with any gas.
    | none => exact gasMono_of_none inside decoded
    | some op =>
      have decodedAt : Op.ofByte fork (byteAtOrZero evm.code evm.pc) = some op := by
        simpa only [byteAtOrZero, dite_eq_left inside] using decoded
      -- The check gives the opcode at that position, whatever the fork.
      have mono : gasMonoOp op = true := by
        have h := List.all_eq_true.mp checked _ mem
        rwa [(Option.filter_eq_some_iff.mp decodedAt).1, Option.all_some] at h
      obtain ⟨run, dispatch⟩ := Option.isSome_iff_exists.mp
        (instruction_isSome_of_meterSupported (meterSupported_of_gasMonoOp mono)
          (callKindOf_of_gasMonoOp mono) (since_le_of_ofByte_eq_some decoded))
      exact gasMono_of_run inside decoded dispatch (runMono_of_gasMonoOp mono dispatch)
  -- Past the end of the code, the step stops as STOP does.
  · exact gasMono_of_size_le (by omega)

/-- A triple over the steps from ready frames is a triple over the steps monotone in gas.

A ready frame has a checked code, and its counter at an opcode position or past the end. -/
theorem Hoare.toHoareG {P Q : Evm fork Nat → Prop} (h : Hoare fork P Q)
    (ready : ∀ evm, P evm → GasMonoReady evm) : HoareG fork P Q := by
  intro evm hp
  obtain ⟨after, reach, hq⟩ := h evm hp
  refine ⟨after, ?_, hq⟩
  have start := ready evm hp
  clear hp hq
  -- Each frame of the run is ready, so each of its steps is from a frame monotone in gas.
  induction reach with
  | refl => exact .refl _
  | step hs _ ih => exact .step ⟨hs, start.gasMono hs.running⟩ (ih (start.step hs))

/-- A specification from ready frames is a specification over the steps monotone in gas. -/
theorem Spec.toSpecG {P Q : Evm fork Nat → Prop} (h : Spec fork P Q)
    (ready : ∀ evm, P evm → GasMonoReady evm) : SpecG fork P Q :=
  Hoare.toHoareG h ready

variable {code : ByteArray} {message : Message fork} {pc : Nat} {stack : List U256}
  {memory : ByteArray} {gas : Nat} {state : State.TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- A frame of a checked code at an opcode position, or past its end, is ready. -/
theorem At.gasMonoReady {evm : Evm fork Nat}
    (hat : At code message pc stack memory gas state substate returnData evm)
    (checked : GasMonoCode code = true)
    (boundary : code.size ≤ pc ∨ pc ∈ opcodePositions code) : GasMonoReady evm := by
  -- The counter is past the end, where the byte reads as STOP, or at a position of no TXPARAM.
  have other : Op.decode (byteAtOrZero code pc) ≠ some .txparam := by
    rcases boundary with past | mem
    · exact decode_ne_txparam_of_size_le past
    · exact decode_ne_txparam_of_gasMonoCode checked mem
  obtain ⟨supported, flags, position, -, pool⟩ :=
    hat.ready (supportedCode_of_gasMonoCode checked) boundary other
  exact ⟨by rw [hat.1]; exact checked, supported, flags, fun _ => position, pool⟩

/-- A specification of a checked code from an opcode position holds over the steps monotone in gas.

At counter 0, the position hypothesis holds for every code. -/
theorem Spec.toSpecG_at {Q : Evm fork Nat → Prop}
    (checked : GasMonoCode code = true)
    (boundary : code.size ≤ pc ∨ pc ∈ opcodePositions code)
    (h : Spec fork (At code message pc stack memory gas state substate returnData) Q) :
    SpecG fork (At code message pc stack memory gas state substate returnData) Q :=
  h.toSpecG fun _ hat => hat.gasMonoReady checked boundary

/-- A specification of a checked code with any gas from `B` on, and a run with any gas.

When the run ends with no error, it ends as the specification says, with `B` less gas.

A run that reverts has an error, so this says nothing of it. -/
theorem low_of_spec_gasMonoCode {B : Nat} {Q : Evm fork Nat → Prop}
    {bound : Nat} {runChild : MessageRunner fork Nat bound}
    -- Every opcode position of the code holds an opcode monotone in gas, or no opcode.
    (checked : GasMonoCode code = true)
    -- The counter is past the end of the code or at an opcode position.
    (boundary : code.size ≤ pc ∨ pc ∈ opcodePositions code)
    -- With any gas `g` of at least `B`, the frame reaches a stopped frame of `Q`.
    (h : ∀ g, B ≤ g → Spec fork (At code message pc stack memory g state substate returnData) Q)
    -- The frame to run, and the frame `s` that the loop ends at.
    {evm s : Evm fork Nat}
    -- The frame `evm` is that frame with any gas `gas`.
    (start : At code message pc stack memory gas state substate returnData evm)
    -- The gas that `evm` holds is at most the bound of the loop.
    (within : GasMeter.gasHeld evm.gas ≤ bound)
    -- The loop runs `evm` to the frame `s`.
    (hs : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok s)
    -- The frame `s` has no error.
    (hok : s.error = none) :
    -- The frame `s` with `B` more gas meets `Q`.
    Q (addGas B s) :=
  SpecG.low (Spec.toSpecG_at checked boundary (h (gas + B) (Nat.le_add_left B gas)))
    (start.addGas B) within hs hok

end EthLib.Execution.Evm.Logic
