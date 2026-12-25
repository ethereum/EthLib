module

public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Base.Proofs.Address
public import EthLib.Execution.Proofs.Evm.Logic.Steps
public import EthLib.Execution.Proofs.Evm.Logic.Callee
public import EthLib.Execution.Proofs.Evm.Logic.Region
public import EthLib.Execution.Proofs.Evm.Logic.Keeps
public import EthLib.Execution.Proofs.Evm.Logic.MeterReach
public import EthLib.Execution.Proofs.Blocks.SystemCall
public import EthLib.Execution.Proofs.Transactions.Process

/-!
# Proofs: what the system contracts share

A system contract tells a call from the system address apart from any other call.

It reads a word of its input, and its storage, slot by slot.
-/

@[expose] public section

namespace EthLib.Execution.Blocks.SystemContract

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open GasCosts
open EthLib.Execution.Transactions (prepareFirstFrame_of_value_eq_zero processMessageCall
  processMessageCall_unfold)

/-! ## Words and storage -/

/-- The word of the first 32 bytes of `input`, read big-endian, with zero bytes past its end. -/
def inputWord (input : ByteArray) : U256 := loadWord input 0 32

/-- The storage of the account at `address` in the state `state`, slot by slot. -/
def storageOf (state : TransactionState) (address : Address) (slot : U256) : U256 :=
  state.getStorage address (U256.toBeBytes slot)

/-- The state `post` holds the storage `store` at `target`, and keeps the rest of `S`.

It keeps the storage of every other account, the accounts and the codes. -/
def WritesStorage (target : Address) (store : U256 → U256) (S post : TransactionState) : Prop :=
  (∀ slot, storageOf post target slot = store slot) ∧
    (∀ other key, other ≠ target → post.getStorage other key = S.getStorage other key) ∧
    (∀ other, post.getAccountOptional other = S.getAccountOptional other) ∧
    ∀ codeHash, post.getCode codeHash = S.getCode codeHash

/-- A state holds its own storage at an address, and keeps the rest of itself. -/
theorem WritesStorage.refl (target : Address) (S : TransactionState) :
    WritesStorage target (storageOf S target) S S :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Two writes in turn: the second gives the storage, and both keep the rest. -/
theorem WritesStorage.trans {target : Address} {f g : U256 → U256}
    {S S' S'' : TransactionState} (h : WritesStorage target f S S')
    (h' : WritesStorage target g S' S'') : WritesStorage target g S S'' :=
  ⟨h'.1, fun o k hne => (h'.2.1 o k hne).trans (h.2.1 o k hne),
    fun o => (h'.2.2.1 o).trans (h.2.2.1 o), fun c => (h'.2.2.2 c).trans (h.2.2.2 c)⟩

/-- A record of a read keeps the storage. -/
theorem storageOf_recordStorageRead (S : TransactionState) (target address : Address)
    (key : EthLib.Base.Bytes32) :
    storageOf (S.recordStorageRead address key) target = storageOf S target := rfl

/-- A record of a read keeps the storage and the rest of the state. -/
theorem WritesStorage.recordStorageRead (target : Address) (S : TransactionState)
    (address : Address) (key : EthLib.Base.Bytes32) :
    WritesStorage target (storageOf S target) S (S.recordStorageRead address key) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The word of the system address is `0xff…fe`. -/
private theorem toU256_SYSTEM_ADDRESS :
    SYSTEM_ADDRESS.toU256 = BitVec.ofNat 256 0xfffffffffffffffffffffffffffffffffffffffe := by
  apply BitVec.eq_of_toNat_eq
  rw [SYSTEM_ADDRESS, EthLib.Base.Address.toNat_toU256_ofNat]
  rfl

/-- The caller check gives 1 for the system address. -/
theorem equal_SYSTEM_ADDRESS_self :
    equal (BitVec.ofNat 256 0xfffffffffffffffffffffffffffffffffffffffe) SYSTEM_ADDRESS.toU256 = 1 :=
  ite_eq_left toU256_SYSTEM_ADDRESS.symm

/-- The caller check gives 0 for any other address. -/
theorem equal_SYSTEM_ADDRESS_of_ne {a : Address} (h : a ≠ SYSTEM_ADDRESS) :
    equal (BitVec.ofNat 256 0xfffffffffffffffffffffffffffffffffffffffe) a.toU256 = 0 :=
  ite_eq_right fun e =>
    h (EthLib.Base.Address.toU256_injective (toU256_SYSTEM_ADDRESS.trans e)).symm

/-- Each of the two prices of a read of storage from Berlin, 2100 and 100, is at most 2100. -/
theorem sloadPrice_le (access : AccessKind) :
    (if access = .cold then 2100 else 100) ≤ 2100 := by
  cases access <;> decide

/-- The growth of empty memory to one word costs 3 and adds 32 bytes. -/
theorem extendMemory_word : extendMemory 0 [(0, 32)] = ⟨3, 32⟩ := by decide

/-! ## The end of a call that reads

A call that reads returns one word of 32 bytes, or reverts with no output.

The code of such a return, and of such a revert, is the same in each contract.
-/

/-- What a stopped frame holds when a call gets the answer `result`, from the state `state`.

A word returns its 32 bytes, and no word reverts with no output.

The state reads as `state`: it has its storage, its accounts and its codes. -/
def Answer {fork : Fork} (state : TransactionState) (result : Option U256) (evm : Evm fork Nat) :
    Prop :=
  TransactionState.ReadsAs evm.state state ∧
    match result with
    | some word => evm.error = none ∧ evm.output = wordBytes word
    | none => evm.error = some .revert ∧ evm.output = .empty

variable {fork : Fork} {code : ByteArray} {message : Message fork} {pc : Nat} {gas : Nat}
  {state : TransactionState} {substate : Substate} {returnData : ByteArray}

/-- An answer from a state that reads as `state` is an answer from `state`. -/
theorem Answer.of_readsAs {after : TransactionState} {result : Option U256} {evm : Evm fork Nat}
    (reads : TransactionState.ReadsAs after state) (h : Answer after result evm) :
    Answer state result evm :=
  ⟨h.1.trans reads, h.2⟩

/-- From Shapella, PUSH0, PUSH0 and REVERT revert with no output, and keep the state.

It holds over the steps from frames that are monotone in gas. -/
theorem revertEmptyG {stack : List U256} (hfork : .shapella ≤ fork)
    (hlt : pc + 2 < code.size) (h0 : code[pc]'(by omega) = 0x5f)
    (h1 : code[pc + 1]'(by omega) = 0x5f) (h2 : code[pc + 2] = 0xfd)
    (hstack : stack.length + 2 < STACK_LIMIT) (hgas : 4 ≤ gas) :
    SpecG fork (At code message pc stack .empty gas state substate returnData)
      (Answer state none) := by
  refine SpecG.seq (push0G hfork (by omega) h0 (by omega) (by omega)) ?_
  refine SpecG.seq (push0G hfork (by omega) h1 (by omega) (by simp; omega)) ?_
  refine SpecG.consequence (revertG (Nat.le_trans (by decide) hfork) (by omega)
    (by simp only [show pc + 1 + 1 = pc + 2 by omega]; exact h2)
    (by rw [extendMemory_of_length_eq_zero]; exact Nat.zero_le _)) (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, -, hst, -⟩
  refine ⟨hst ▸ TransactionState.ReadsAs.refl _, by simpa using herr, ?_⟩
  rw [hout, extendMemory_of_length_eq_zero]
  rfl

/-- From Shapella, PUSH0, PUSH0 and REVERT revert with no output, and keep the state. -/
theorem revertEmpty {stack : List U256} (hfork : .shapella ≤ fork) (hlt : pc + 2 < code.size)
    (h0 : code[pc]'(by omega) = 0x5f) (h1 : code[pc + 1]'(by omega) = 0x5f)
    (h2 : code[pc + 2] = 0xfd) (hstack : stack.length + 2 < STACK_LIMIT) (hgas : 4 ≤ gas) :
    Spec fork (At code message pc stack .empty gas state substate returnData)
      (Answer state none) :=
  (revertEmptyG hfork hlt h0 h1 h2 hstack hgas).toSpec

/-- From Shapella, PUSH0, MSTORE, PUSH1 32, PUSH0 and RETURN return the word on the stack.

The memory starts empty, and the run keeps the state.

It holds over the steps from frames that are monotone in gas. -/
theorem returnWordG {word : U256} (hfork : .shapella ≤ fork) (hlt : pc + 5 < code.size)
    (h0 : code[pc]'(by omega) = 0x5f) (h1 : code[pc + 1]'(by omega) = 0x52)
    (h2 : code[pc + 2]'(by omega) = 0x60) (h3 : code[pc + 3]'(by omega) = 0x20)
    (h4 : code[pc + 4]'(by omega) = 0x5f) (h5 : code[pc + 5] = 0xf3) (hgas : 20 ≤ gas) :
    SpecG fork (At code message pc [word] .empty gas state substate returnData)
      (Answer state (some word)) := by
  refine SpecG.seq (push0G hfork (by omega) h0 (by omega) (by simp [STACK_LIMIT])) ?_
  refine SpecG.seq (mstoreG (by omega) h1
    (by simp only [ByteArray.size_empty, extendMemory_word]; omega)) ?_
  rw [ByteArray.size_empty, extendMemory_word]
  dsimp only
  rw [show BitVec.toNat (0 : U256) = 0 from rfl,
    memoryWrite_whole (by rw [size_memoryExtend, size_wordBytes]; rfl)]
  refine SpecG.seq (push1G (by omega) h2
    (by simp only [show pc + 1 + 1 + 1 = pc + 3 by omega]; exact h3) (by omega)
    (by simp [STACK_LIMIT])) ?_
  refine SpecG.seq (push0G hfork (by omega)
    (by simp only [show pc + 1 + 1 + 2 = pc + 4 by omega]; exact h4) (by omega)
    (by simp [STACK_LIMIT])) ?_
  have hle : extendMemory (wordBytes word).size [(0, BitVec.ofNat 256 (0x20 : UInt8).toNat)] =
      ⟨0, 0⟩ := extendMemory_of_le (by rw [size_wordBytes]; decide)
  refine SpecG.consequence (returnG (by omega)
    (by simp only [show pc + 1 + 1 + 2 + 1 = pc + 5 by omega]; exact h5)
    (by rw [hle]; exact Nat.zero_le _)) (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, -, hst, -⟩
  refine ⟨hst ▸ TransactionState.ReadsAs.refl _, by simpa using herr, ?_⟩
  rw [hout, hle]
  dsimp only
  rw [memoryExtend_zero]
  conv => rhs; rw [← memoryReadBytes_whole (memory := wordBytes word)]
  rw [size_wordBytes]
  rfl

/-- From Shapella, PUSH0, MSTORE, PUSH1 32, PUSH0 and RETURN return the word on the stack.

The memory starts empty, and the run keeps the state. -/
theorem returnWord {word : U256} (hfork : .shapella ≤ fork) (hlt : pc + 5 < code.size)
    (h0 : code[pc]'(by omega) = 0x5f) (h1 : code[pc + 1]'(by omega) = 0x52)
    (h2 : code[pc + 2]'(by omega) = 0x60) (h3 : code[pc + 3]'(by omega) = 0x20)
    (h4 : code[pc + 4]'(by omega) = 0x5f) (h5 : code[pc + 5] = 0xf3) (hgas : 20 ≤ gas) :
    Spec fork (At code message pc [word] .empty gas state substate returnData)
      (Answer state (some word)) :=
  (returnWordG hfork hlt h0 h1 h2 h3 h4 h5 hgas).toSpec

/-- A read returns one word as 32 bytes or reverts with no output. -/
def readResult (result : Option U256) : Option EvmError × ByteArray :=
  match result with
  | some word => (none, wordBytes word)
  | none => (some .revert, .empty)

/-- A direct call with one gas counter returns the answer of the code at its target. -/
theorem processMessageCall_answer
    -- The chain identifier, the target, the paid writes and the answer of the code.
    {chainId : Nat} {target : Address} {paid : Std.ExtTreeSet Address} {result : Option U256}
    -- From Paris, starting a message does not touch the recipient.
    (hfork : .paris ≤ fork)
    -- The call goes to the target.
    (hto : message.target = some target)
    -- The target holds this code.
    (hcode : state.getAccountCode target = .ok code)
    -- From Pectra the code must not delegate the call.
    (hdelegate : .pectra ≤ fork → delegatedAddress fork code = none)
    -- From Hegotá, the message must not go to a protocol verifier, which runs no code.
    (hplain : message.codeAddress.filter (isProtocolVerifier fork) = none)
    -- The message runs no precompile.
    (hpre : precompileAddress fork message = none)
    -- The call sends no value.
    (hvalue : message.value = 0)
    -- From the state that records the read of the target, the code reaches that answer.
    (hspec : Spec fork (At code { message with code } 0 [] .empty message.gas
        (state.recordAccountRead target) substate .empty)
      (Answer (state.recordAccountRead target) result)) :
    -- With no authorizations, the call reports the error and output of that answer.
    (processMessageCall (Meter := Nat) chainId message state substate [] paid).map
      (fun out => (out.error, out.output)) = .ok (readResult result) := by
  have hfirst := prepareFirstFrame_of_value_eq_zero (Meter := Nat)
    (chainId := chainId) (state := state) (substate := substate) (paid := paid)
    hto hvalue hcode hdelegate
  rw [Transactions.processMessageCall_error_output hto hfirst]
  let loaded := { message with code }
  let read := state.recordAccountRead target
  have hstart : startState fork loaded read = read :=
    ite_eq_right (show ¬ fork < .paris from Nat.not_lt.mpr hfork)
  obtain ⟨stopped, ⟨-, answer⟩, ran⟩ := processMessage_of_spec
    (message := loaded) (state := read) (substate := substate) hspec
    (by simp [loaded, hvalue]) hplain hpre (by rw [hstart]; exact at_startFrame rfl _ _)
  -- The one-counter meter starts with the gas of the message and keeps it on commit.
  change (processMessage (Meter := Nat) fork loaded read substate).map
    (fun ended => (ended.val.error, ended.val.output)) = _
  obtain ⟨ended, hrun, he⟩ := EthLib.Base.map_ok_iff.mp ran
  rw [hrun]
  -- Rollback on a revert keeps the error and output of the stopped frame.
  cases result <;> simp [Except.map, he, rollbackOnError, readResult, answer.1, answer.2]

/-- From Glamsterdam, a message gets the answer of its code with the state gas meter. -/
theorem processMessage_answer
    -- The answer: a word to return, or none to revert.
    {result : Option U256}
    -- The fork is Glamsterdam or later.
    (hfork : .glamsterdam ≤ fork)
    -- The code holds only instructions that both meters support.
    (hsupported : SupportedCode code = true)
    -- The message runs that code.
    (hcode : message.code = code)
    -- The message does not run a precompile.
    (hpre : precompileAddress fork message = none)
    (hplain : message.codeAddress.filter (isProtocolVerifier fork) = none)
    -- The message sends no value.
    (hvalue : message.value = 0)
    -- The gas of the message fits in a word.
    (hfits : message.gas < 2 ^ 256)
    -- With the one-counter meter, the code gives that answer from its start.
    (hspec : Spec fork (At code message 0 [] .empty message.gas state substate .empty)
      (Answer state result)) :
    -- The message, metered from its gas and reservoir, ends with a result `ended`.
    ∃ ended, processMessage fork message state substate
        (StateGasMeter.start message.gas message.reservoir) (Nat.le_refl _) = .ok ended ∧
      -- The state after the message reads as the state before it.
      TransactionState.ReadsAs ended.val.state state ∧
      -- The message ends as the answer says.
      match (generalizing := false) result with
      -- A word is returned as its 32 bytes, with no error.
      | some word => ended.val.error = none ∧ ended.val.output = wordBytes word
      -- With no word, the message reverts with no output.
      | none => ended.val.error = some .revert ∧ ended.val.output = .empty := by
  -- Both outcomes of the answer carry from the one-counter run.
  have hcovered := hspec.covered (fun _ hat =>
    hat.ready hsupported (zero_boundary code) (start_of_supportedCode hsupported)) (by
      intro low answer
      cases result with
      | none => exact .inr answer.2.1
      | some _ => exact .inl answer.2.1)
  let meter := StateGasMeter.start message.gas message.reservoir
  have hstart : Covered (At code message 0 [] .empty message.gas state substate .empty)
      (startFrame message state substate meter) :=
    ⟨_, at_startFrame hcode _ _, ⟨meter, Nat.le_refl _, rfl⟩, hfits⟩
  obtain ⟨stopped, hrun, low, answer, follows, -⟩ := hcovered.runFrame
    (bound := message.gas) (runChild := processRunner fork message.gas) hstart (Nat.le_refl _)
  have hparis : ¬ fork < .paris := Nat.not_lt.mpr (Nat.le_trans (by decide) hfork)
  have hstate : startState fork message state = state := by simp [startState, hparis]
  have hmap := processMessage_map_val (Meter := StateGasMeter) (state := state)
    (substate := substate) (meter := meter) (held := Nat.le_refl _)
    (by simp [hvalue]) hplain hpre (by simpa only [hstate] using hrun)
  change ∃ ended,
    processMessage fork message state substate meter (Nat.le_refl _) = .ok ended ∧ _
  cases hok : processMessage fork message state substate meter (Nat.le_refl _) with
  | error _ =>
    rw [hok] at hmap
    exact nomatch hmap
  | ok ended =>
    rw [hok] at hmap
    have heq : ended.val = rollbackOnError state stopped := Except.ok.inj hmap
    rcases follows with ⟨last, -, rfl⟩
    refine ⟨ended, rfl, ?_⟩
    obtain ⟨hreads, houtcome⟩ := answer
    cases result with
    | none =>
      have herr : ended.val.error = some .revert := by
        rw [heq]
        simp [rollbackOnError, houtcome.1]
      refine ⟨processMessage_reads_of_error hok (by simp [herr]), herr, ?_⟩
      rw [heq]
      simp [rollbackOnError, houtcome.1, houtcome.2]
    | some word =>
      have herr : low.error = none := houtcome.1
      have hrollback : rollbackOnError state (withStateGas low last) = withStateGas low last := by
        simp [rollbackOnError, herr]
      rw [heq, hrollback]
      exact ⟨hreads, houtcome⟩

/-! ## The system call

A successful conservative run of code that does not observe gas gives the same state and output.

From Glamsterdam, this lifts that run to the execution and state gas meter of EIP-8037.

The system call receives its reservoir for sixteen new slots, and 30,000,000 execution gas.

The conservative run pays both gas dimensions from its execution counter.
-/

/-- An account exists when its code hash maps to a code that is not empty. -/
theorem isSome_of_getCode {address : Address} (hsize : code.size ≠ 0)
    (h : state.getCode (state.getAccount address).codeHash = .ok code) :
    (state.getAccountOptional address).isSome = true := by
  cases hacc : state.getAccountOptional address with
  | some _ => rfl
  | none =>
    simp only [TransactionState.getAccount, hacc, Option.getD_none] at h
    simp only [TransactionState.getCode, State.EMPTY_ACCOUNT, ↓reduceIte, Except.ok.injEq] at h
    exact absurd (congrArg ByteArray.size h).symm hsize

/-- From Paris, a system message succeeds when its first frame stops with no error. -/
private theorem processSystemMessage_of_run
    -- Any lawful gas meter.
    (Meter : Type) [GasMeter Meter]
    [LawfulGasMeter Meter]
    -- The block, the target, the data and the relation `Q` of start state, state and output.
    {env : BlockEnvironment fork} {block : State.BlockState}
    {target : Address} {data : ByteArray}
    {Q : TransactionState → TransactionState → ByteArray → Prop}
    -- The fork is Paris or later.
    (hparis : .paris ≤ fork)
    -- The account at the target holds `code`.
    (hcode : (TransactionState.ofBlock block).getAccountCode target = .ok code)
    -- The target is not the address of a precompile.
    (hpre : Precompiles.addedAt target.toU256.toNat = none)
    (hverifier : isProtocolVerifier fork target = false)
    -- The code is not a delegation indicator.
    (hdelegate : delegatedAddress fork code = none)
    -- Every first frame of the system message stops with no error and meets `Q`.
    (hrun : ∀ (message : Message fork) (state : TransactionState) (substate : Substate)
      (meter : Meter) (held : GasMeter.gasHeld meter ≤ message.gas),
      -- The first frame comes from the system address, to the contract.
      message.caller = SYSTEM_ADDRESS → message.currentTarget = target →
      -- It may change the state, and it carries the block and the data.
      message.isStatic = false → message.blockEnv = env → message.calldata = data →
      -- It is no proof frame, so it runs outside the pure context.
      message.txEnv.pure = false →
      -- It runs the code of the contract.
      message.code = code →
      -- It starts from the state of the block, with the read of the contract recorded.
      state = (TransactionState.ofBlock block).recordAccountRead target →
      -- It has the fresh meter of a system call.
      meter = GasMeter.commit (GasMeter.start SYSTEM_TRANSACTION_GAS (systemReservoir fork)) →
      -- Its gas is the gas that the meter holds.
      message.gas = GasMeter.gasHeld meter →
      -- Its run stops in a frame `stopped`.
      ∃ stopped, runFrame (step fork) (step_decreases fork) message.gas
        (processRunner fork message.gas) (startFrame message state substate meter) held =
          .ok stopped ∧
        -- That frame has no error.
        stopped.error = none ∧
        -- Its state, with the pending code hashes of a top-level success, and output meet `Q`.
        Q state (stopped.state.writePendingCode fork) stopped.output) :
    -- The system message, with its output mapped to that of a system call, gives `out`.
    ∃ out, (processMessageCall (Meter := Meter) env.chainId.toNat
      (systemMessage env target data) (.ofBlock block) (systemSubstate env target)).map
        (fun out => SystemCallOutput.mk out.state out.output out.error) = .ok out ∧
      -- The message ends with no error.
      out.error = none ∧
      -- Its state and output meet `Q`, with the state of the block and the read recorded.
      Q ((TransactionState.ofBlock block).recordAccountRead target) out.postState
        out.returnData := by
  have hfirst := prepareFirstFrame_of_value_eq_zero (Meter := Meter)
    (chainId := env.chainId.toNat) (message := systemMessage env target data)
    (state := .ofBlock block) (substate := systemSubstate env target) (paid := ∅) rfl rfl
    hcode (fun _ => hdelegate)
  generalize hF : Transactions.FirstFrame.ofMeter (Meter := Meter) _ _ _ _ _ = first at hfirst
  have hstart : startState fork first.message first.state = first.state :=
    ((startState_cases first.message first.state).resolve_left
      fun h => absurd hparis (Nat.not_le.mpr h.1)).2
  have hpre' : precompileAddress fork first.message = none := by
    subst hF
    simp [Transactions.FirstFrame.ofMeter, precompileAddress, systemMessage,
      Precompiles.isPrecompile, hpre]
  obtain ⟨stopped, ran, herr, hq⟩ := hrun first.message first.state first.substate first.meter
    first.held (by subst hF; rfl) (by subst hF; rfl) (by subst hF; rfl) (by subst hF; rfl)
    (by subst hF; rfl)
    (by
      subst hF
      simp [Transactions.FirstFrame.ofMeter, systemMessage, TransactionEnvironment.pure])
    (by subst hF; rfl) (by subst hF; rfl) (by subst hF; rfl) (by subst hF; rfl)
  have hp := processMessage_map_val (result := .ok stopped)
    (by subst hF; simp [Transactions.FirstFrame.ofMeter, systemMessage]) (by
      subst hF
      simp [Transactions.FirstFrame.ofMeter, systemMessage, hverifier]) hpre'
    (by rw [hstart]; exact ran)
  have noRollback : rollbackOnError first.state stopped = stopped := by
    simp [rollbackOnError, herr]
  simp only [Except.map] at hp
  rw [noRollback] at hp
  cases hc : processMessage fork first.message first.state first.substate first.meter
      first.held with
  | error e => rw [hc] at hp; cases hp
  | ok ended =>
    rw [hc] at hp
    have hv : ended.val = stopped := Except.ok.inj hp
    have ht : (systemMessage env target data).target = some target := rfl
    simp only [processMessageCall_unfold, hfirst, ht, hc, bind, Except.bind, pure, Except.pure,
      Except.map]
    refine ⟨_, rfl, ?_⟩
    simp only [Transactions.CallOutput.ofFrame, hv, herr, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte]
    subst hF
    exact ⟨trivial, hq⟩

/-- A frame from the block that keeps the pending code hashes from Hegotá has none to write.

So their write at the end of a top-level success changes nothing. -/
private theorem writePendingCode_of_start {block : State.BlockState} {target : Address}
    {state post : TransactionState}
    (hstate : state = (TransactionState.ofBlock block).recordAccountRead target)
    (hpending : .hegota ≤ fork → post.pendingCode = state.pendingCode) :
    post.writePendingCode fork = post := by
  by_cases hfork : fork < .hegota
  · exact TransactionState.writePendingCode_of_lt post hfork
  · refine TransactionState.writePendingCode_of_pendingCode_eq_empty fork ?_
    rw [hpending (Nat.le_of_not_gt hfork), hstate]
    rfl

/-- From Paris, a system call to a contract with code runs that code to its end. -/
theorem systemCall_of_spec
    -- The block, the target, the data and the relation `Q` of start state, state and output.
    {env : BlockEnvironment fork} {block : State.BlockState}
    {target : Address} {data : ByteArray}
    {Q : TransactionState → TransactionState → ByteArray → Prop}
    -- The fork is Paris or later.
    (hparis : .paris ≤ fork)
    -- From Glamsterdam, the code passes the opcode check.
    (supported : .glamsterdam ≤ fork → SupportedCode code = true)
    -- The account at the target holds `code`.
    (hcode : (TransactionState.ofBlock block).getAccountCode target = .ok code)
    -- The code is not empty.
    (hsize : code.size ≠ 0)
    -- The target is not the address of a precompile.
    (hpre : Precompiles.addedAt target.toU256.toNat = none)
    -- From Hegotá, the address is not a protocol verifier, whose message runs no code.
    (hverifier : isProtocolVerifier fork target = false)
    -- The code is not a delegation indicator.
    (hdelegate : delegatedAddress fork code = none)
    -- The code must stop with no error, from every frame that a system call starts.
    (hspec : ∀ (message : Message fork) (state : TransactionState) (substate : Substate),
      -- Such a frame comes from the system address, to the contract.
      message.caller = SYSTEM_ADDRESS → message.currentTarget = target →
      -- It may change the state, and it carries the block and the data.
      message.isStatic = false → message.blockEnv = env → message.calldata = data →
      -- It is no proof frame, so it runs outside the pure context.
      message.txEnv.pure = false →
      -- It has the gas of a system call, and the account of the contract exists.
      message.gas = SYSTEM_TRANSACTION_GAS → (state.getAccountOptional target).isSome = true →
      -- It starts from the state of the block, with the read of the contract recorded.
      state = (TransactionState.ofBlock block).recordAccountRead target →
      -- Such a frame counts its gas with one counter, at every fork.
      Spec fork (At code message 0 [] .empty message.gas state substate .empty)
        -- Its state and output must meet `Q`, with the state that the frame starts from.
          -- From Hegotá, it keeps the pending code hashes, so the call adopts no code.
        fun evm => evm.error = none ∧ Q state evm.state evm.output ∧
          (.hegota ≤ fork → evm.state.pendingCode = state.pendingCode)) :
    -- The system call, with the gas meter of each fork, succeeds with an output `out`.
    ∃ out, systemCall env block target data = .ok out ∧
      -- The call ends with no error.
      out.error = none ∧
      -- Its state and output meet `Q`, with the state that the frame starts from.
      Q ((TransactionState.ofBlock block).recordAccountRead target) out.postState
        out.returnData := by
  have hacc : ∀ state : TransactionState,
      state = (TransactionState.ofBlock block).recordAccountRead target →
      (state.getAccountOptional target).isSome = true := by
    rintro _ rfl
    exact isSome_of_getCode hsize hcode
  by_cases hglam : fork < .glamsterdam
  · rw [systemCall_of_lt_glamsterdam hglam,
      ← systemSubstate_of_lt_glamsterdam (env := env) (target := target) hglam]
    refine processSystemMessage_of_run Nat hparis hcode hpre hverifier hdelegate
      fun message state substate meter held hcaller htarget hstatic henv hdata hpure hcodeM
        hstate hmeter hheld => ?_
    change message.gas = meter at hheld
    subst hheld
    have hgas : message.gas = SYSTEM_TRANSACTION_GAS := hmeter
    obtain ⟨stopped, ran, herr, hq, hpending⟩ := (hspec message state substate hcaller htarget
      hstatic henv hdata hpure hgas (hacc state hstate) hstate).runFrame
      (at_startFrame hcodeM state substate) held
    exact ⟨stopped, ran, herr, by rw [writePendingCode_of_start hstate hpending]; exact hq⟩
  · rw [systemCall_of_glamsterdam (Nat.le_of_not_gt hglam)]
    refine processSystemMessage_of_run StateGasMeter hparis hcode hpre hverifier hdelegate
      fun message state substate meter held hcaller htarget hstatic henv hdata hpure hcodeM
        hstate hmeter hheld => ?_
    subst hmeter
    have hgas : message.gas = SYSTEM_TRANSACTION_GAS := hheld
    let low : Evm fork Nat := startFrame message state substate message.gas
    obtain ⟨stopped, reached, halted, herr, hq, hpending⟩ := hspec message state substate hcaller
      htarget hstatic henv hdata hpure hgas (hacc state hstate) hstate low
      (at_startFrame hcodeM _ _)
    have hbound : low.pc ∈ opcodePositions low.code :=
      mem_opcodePositions_iff.mpr (.here (by change 0 < message.code.size; rw [hcodeM]; omega))
    have hsupported : SupportedCode low.code = true := by
      change SupportedCode message.code = true
      rw [hcodeM]
      exact supported (Nat.le_of_not_gt hglam)
    obtain ⟨after, _, highReached⟩ := reached.followsMeter hsupported rfl (.inr hbound)
      (fun _ h => absurd h (start_of_supportedCode hsupported)) herr halted (Nat.le_of_eq hheld)
      (Nat.lt_of_le_of_lt held (by rw [hgas]; decide))
    refine ⟨_, runFrame_of_reaches highReached halted held, herr, ?_⟩
    change Q state (stopped.state.writePendingCode fork) stopped.output
    rw [writePendingCode_of_start hstate hpending]
    exact hq

/-- From Paris, a system call to a contract whose code writes its storage. -/
theorem systemCall_of_writesStorage
    -- The block, the target, the data and a property `P` of the storage of the contract.
    {env : BlockEnvironment fork} {block : State.BlockState}
    {target : Address} {data : ByteArray} {P : (U256 → U256) → Prop}
    -- The output and the new storage, each a function of the storage before the call.
    (output : (U256 → U256) → ByteArray) (store : (U256 → U256) → U256 → U256)
    -- The fork is Paris or later.
    (hparis : .paris ≤ fork)
    -- From Glamsterdam, the code passes the opcode check.
    (supported : .glamsterdam ≤ fork → SupportedCode code = true)
    -- The account at the target holds `code`.
    (hcode : (TransactionState.ofBlock block).getAccountCode target = .ok code)
    -- The code is not empty.
    (hsize : code.size ≠ 0)
    -- The target is not the address of a precompile.
    (hpre : Precompiles.addedAt target.toU256.toNat = none)
    -- From Hegotá, the address is not a protocol verifier, whose message runs no code.
    (hverifier : isProtocolVerifier fork target = false)
    -- The code is not a delegation indicator.
    (hdelegate : delegatedAddress fork code = none)
    -- The storage of the contract in the block meets `P`.
    (hread : P (storageOf (.ofBlock block) target))
    -- From every frame that a system call starts on a storage that meets `P`, the code stops.
    (hspec : ∀ (message : Message fork) (state : TransactionState) (substate : Substate),
      -- Such a frame comes from the system address, to the contract.
      message.caller = SYSTEM_ADDRESS → message.currentTarget = target →
      -- It may change the state, and it carries the block and the data.
      message.isStatic = false → message.blockEnv = env → message.calldata = data →
      message.txEnv.pure = false →
      -- It has the gas of a system call, and the account of the contract exists.
      message.gas = SYSTEM_TRANSACTION_GAS → (state.getAccountOptional target).isSome = true →
      -- The storage of the contract meets `P`.
      P (storageOf state target) →
      -- Such a frame counts its gas with one counter, at every fork.
      Spec fork (At code message 0 [] .empty message.gas state substate .empty) fun evm =>
        -- It stops with no error, and returns `output` of that storage.
        evm.error = none ∧ evm.output = output (storageOf state target) ∧
        -- Its state holds `store` of that storage at the contract, and keeps the rest.
        -- From Hegotá, it keeps the pending code hashes, so the call adopts no code.
        WritesStorage target (store (storageOf state target)) state evm.state ∧
        (.hegota ≤ fork → evm.state.pendingCode = state.pendingCode)) :
    -- The system call, with the gas meter of each fork, succeeds with an output `out`.
    ∃ out, systemCall env block target data = .ok out ∧
      -- The call ends with no error.
      out.error = none ∧
      -- It returns `output` of the storage in the block.
      out.returnData = output (storageOf (.ofBlock block) target) ∧
      -- Its state holds `store` of the storage in the block at the contract, and keeps the rest.
      WritesStorage target (store (storageOf (.ofBlock block) target)) (.ofBlock block)
        out.postState :=
  systemCall_of_spec (Q := fun S post out => out = output (storageOf S target) ∧
      WritesStorage target (store (storageOf S target)) S post)
    hparis supported hcode hsize hpre hverifier hdelegate
    fun message state substate hcaller htarget hstatic henv hdata hpure hgas hacc hstate =>
      Spec.consequence (hspec message state substate hcaller htarget hstatic henv hdata hpure
        hgas hacc (by subst hstate; exact hread)) (fun _ h => h)
        fun _ ⟨herr, hout, hw, hpending⟩ => ⟨herr, ⟨hout, hw⟩, hpending⟩

/-! ## The system contracts of a fork -/

/-- A block calls a system contract from Dencun at the earliest, so from Paris. -/
theorem paris_le_of_mem_systemContracts {contract : SystemContract}
    (h : contract ∈ systemContracts fork) : .paris ≤ fork := by
  simp only [systemContracts, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨hmem, hsince⟩ := h
  simp only [SYSTEM_CONTRACTS, List.mem_cons, List.not_mem_nil, or_false] at hmem
  refine Nat.le_trans ?_ hsince
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- No system contract sits at the address of a precompile. -/
theorem addedAt_of_mem_SYSTEM_CONTRACTS {contract : SystemContract}
    (h : contract ∈ SYSTEM_CONTRACTS) :
    Precompiles.addedAt contract.address.toU256.toNat = none := by
  simp only [SYSTEM_CONTRACTS, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [BEACON_ROOTS_CONTRACT, HISTORY_STORAGE_CONTRACT, WITHDRAWAL_REQUEST_CONTRACT,
      CONSOLIDATION_REQUEST_CONTRACT, BUILDER_DEPOSIT_CONTRACT, BUILDER_EXIT_CONTRACT,
      BEACON_ROOTS_ADDRESS, HISTORY_STORAGE_ADDRESS, WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS,
      CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS, BUILDER_DEPOSIT_CONTRACT_ADDRESS,
      BUILDER_EXIT_CONTRACT_ADDRESS, VALIDATOR_PQ_REGISTRATION_CONTRACT,
      BUILDER_PQ_REGISTRATION_CONTRACT, VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS,
      BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS,
      EthLib.Base.Address.toNat_toU256_ofNat] <;> rfl

/-- No system contract sits at the address of a protocol verifier. -/
theorem isProtocolVerifier_of_mem_SYSTEM_CONTRACTS {contract : SystemContract}
    (h : contract ∈ SYSTEM_CONTRACTS) : isProtocolVerifier fork contract.address = false := by
  simp only [SYSTEM_CONTRACTS, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [isProtocolVerifier, protocolVerifierAddresses, BEACON_ROOTS_CONTRACT,
      HISTORY_STORAGE_CONTRACT, WITHDRAWAL_REQUEST_CONTRACT, CONSOLIDATION_REQUEST_CONTRACT,
      BUILDER_DEPOSIT_CONTRACT, BUILDER_EXIT_CONTRACT, BEACON_ROOTS_ADDRESS,
      HISTORY_STORAGE_ADDRESS, WITHDRAWAL_REQUEST_PREDEPLOY_ADDRESS,
      CONSOLIDATION_REQUEST_PREDEPLOY_ADDRESS, BUILDER_DEPOSIT_CONTRACT_ADDRESS,
      BUILDER_EXIT_CONTRACT_ADDRESS, VALIDATOR_PQ_REGISTRATION_CONTRACT,
      BUILDER_PQ_REGISTRATION_CONTRACT, VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS,
      BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS, FrameTransactions.SECP256K1_VERIFIER,
      FrameTransactions.LEANSPHINCS_VERIFIER] <;>
    intro _ <;> refine ⟨?_, ?_⟩ <;> decide

/-- No system contract sits at the system address, the caller of every system call. -/
theorem address_ne_SYSTEM_ADDRESS_of_mem_SYSTEM_CONTRACTS {contract : SystemContract}
    (h : contract ∈ SYSTEM_CONTRACTS) : contract.address ≠ SYSTEM_ADDRESS := by
  simp only [SYSTEM_CONTRACTS, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The system contracts have distinct addresses. -/
theorem SYSTEM_CONTRACTS_addresses_nodup : (SYSTEM_CONTRACTS.map (·.address)).Nodup := by
  decide

/-- The system contracts have distinct names, the keys of the contracts in the chain config. -/
theorem SYSTEM_CONTRACTS_names_nodup : (SYSTEM_CONTRACTS.map (·.name)).Nodup := by
  decide

/-- The system contracts of a fork have distinct addresses. -/
theorem systemContracts_addresses_nodup (fork : Fork) :
    ((systemContracts fork).map (·.address)).Nodup :=
  (List.filter_sublist.map _).nodup SYSTEM_CONTRACTS_addresses_nodup

/-- A system call to a system contract of the fork runs the code at its address to its end. -/
theorem systemCall_of_mem_systemContracts
    -- The block, the contract, the data and the relation `Q` of start state, state and output.
    {env : BlockEnvironment fork}
    {block : State.BlockState} {contract : SystemContract} {data : ByteArray}
    {Q : TransactionState → TransactionState → ByteArray → Prop}
    -- The contract is one of the system contracts of the fork.
    (hmem : contract ∈ systemContracts fork)
    -- The account at the address of the contract holds `code`.
    (hcode : (TransactionState.ofBlock block).getAccountCode contract.address = .ok code)
    -- The code is not empty.
    (hsize : code.size ≠ 0)
    -- From Glamsterdam, the code passes the opcode check.
    (supported : .glamsterdam ≤ fork → SupportedCode code = true)
    -- The code is not a delegation indicator.
    (hdelegate : delegatedAddress fork code = none)
    -- The code must stop with no error and meet `Q`, from every frame that a system call starts.
    (hspec : ∀ (message : Message fork) (state : TransactionState) (substate : Substate),
      -- Such a frame comes from the system address, to the contract.
      message.caller = SYSTEM_ADDRESS → message.currentTarget = contract.address →
      -- It may change the state, and it carries the block and the data.
      message.isStatic = false → message.blockEnv = env → message.calldata = data →
      message.txEnv.pure = false →
      -- It has the gas of a system call.
      message.gas = SYSTEM_TRANSACTION_GAS →
      -- The account of the contract exists.
      (state.getAccountOptional contract.address).isSome = true →
      -- It starts from the state of the block, with the read of the contract recorded.
      state = (TransactionState.ofBlock block).recordAccountRead contract.address →
      -- Such a frame counts its gas with one counter, at every fork.
      Spec fork (At code message 0 [] .empty message.gas state substate .empty)
        fun evm => evm.error = none ∧ Q state evm.state evm.output ∧
          (.hegota ≤ fork → evm.state.pendingCode = state.pendingCode)) :
    -- The system call succeeds with an output `out`.
    ∃ out, systemCall env block contract.address data = .ok out ∧
      -- The call ends with no error.
      out.error = none ∧
      -- Its state and output meet `Q`, with the state that the frame starts from.
      Q ((TransactionState.ofBlock block).recordAccountRead contract.address) out.postState
        out.returnData :=
  systemCall_of_spec (paris_le_of_mem_systemContracts hmem) supported hcode hsize
    (addedAt_of_mem_SYSTEM_CONTRACTS (List.mem_filter.mp hmem).1)
    (isProtocolVerifier_of_mem_SYSTEM_CONTRACTS (List.mem_filter.mp hmem).1) hdelegate hspec

/-! ## A system call to no code -/

private theorem processSystemMessage_empty
    -- Any lawful gas meter.
    (Meter : Type) [GasMeter Meter] [LawfulGasMeter Meter]
    -- The block, the target and the data.
    {env : BlockEnvironment fork} {block : State.BlockState} {target : Address}
    {data : ByteArray}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The account at the target holds the empty code.
    (hcode : (TransactionState.ofBlock block).getAccountCode target = .ok .empty)
    -- The target is not the address of a precompile.
    (hpre : Precompiles.addedAt target.toU256.toNat = none)
    (hverifier : isProtocolVerifier fork target = false) :
    -- The system message, with its output mapped to that of a system call, succeeds.
    (processMessageCall (Meter := Meter) env.chainId.toNat (systemMessage env target data)
      (.ofBlock block) (systemSubstate env target)).map (fun out =>
        SystemCallOutput.mk out.state out.output out.error) =
      -- Its state is the state of the block with the read recorded, with no output and no error.
      .ok ⟨(TransactionState.ofBlock block).recordAccountRead target, .empty, none⟩ := by
  obtain ⟨⟨_, _, _⟩, h, rfl, rfl, rfl⟩ := processSystemMessage_of_run Meter
    (Q := fun start post out => post = start ∧ out = .empty) hfork hcode hpre hverifier
    delegatedAddress_empty fun _ _ _ _ _ _ _ _ _ _ _ hcodeM hstate _ _ =>
      ⟨_, runFrame_startFrame_of_code_empty hcodeM, rfl,
        by subst hstate; exact TransactionState.writePendingCode_of_pendingCode_eq_empty _ rfl,
        rfl⟩
  exact h

/-- From Paris, an unchecked call to empty code outside the precompiles succeeds without writes.

It returns no output and records only the read of its target, with either gas meter.

The code lookup must succeed: unavailable code is not empty code. -/
theorem systemCall_of_empty {env : BlockEnvironment fork} {block : State.BlockState}
    {target : Address} {data : ByteArray}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The code at the target is empty.
    (hcode : (TransactionState.ofBlock block).getAccountCode target = .ok .empty)
    -- The target is not the address of a precompile.
    (hpre : Precompiles.addedAt target.toU256.toNat = none)
    -- From Hegotá, the address is not a protocol verifier, whose message runs no code.
    (hverifier : isProtocolVerifier fork target = false) :
    -- The call returns no output and records only the read of its target.
    systemCall env block target data =
      .ok ⟨(TransactionState.ofBlock block).recordAccountRead target, .empty, none⟩ := by
  by_cases hglam : .glamsterdam ≤ fork
  · rw [systemCall_of_glamsterdam hglam]
    exact processSystemMessage_empty StateGasMeter hfork hcode hpre hverifier
  · rw [systemCall_of_lt_glamsterdam (Nat.lt_of_not_le hglam),
      ← systemSubstate_of_lt_glamsterdam (env := env) (target := target) (Nat.lt_of_not_le hglam)]
    exact processSystemMessage_empty Nat hfork hcode hpre hverifier

end EthLib.Execution.Blocks.SystemContract
