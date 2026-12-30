module

public import EthLib.Execution.Proofs.Transactions.Process
import EthLib.Execution.Proofs.Evm.Call.Observe
import EthLib.Execution.Proofs.Evm.Interpreter
import EthLib.Execution.Proofs.Evm.Instructions.StackOnly
import EthLib.Execution.Proofs.Evm.Logic.MeterRun
import EthLib.Execution.Proofs.Evm.OpTables.Stack
import EthLib.Execution.Proofs.Transactions.LogsPaid
import EthLib.Execution.Proofs.Transactions.Settlement
import EthLib.Execution.Proofs.Transactions.Unfold

/-!
# Proofs: gas bounds the Keccak-256 blocks that KECCAK256 instructions absorb

Each KECCAK256 pays at least 25.5 gas per block of 136 bytes that it absorbs, plus 4.5 gas.

So the gas of a call or creation bounds the Keccak-f permutations of its KECCAK256 instructions.

The same holds of a transaction before Glamsterdam, against its gas used before its refund.

The price is in Appendices G and H.1 of the [Yellow Paper][yp], the rate in [FIPS 202][fips], §5.2.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[fips]: https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State EthLib.Execution.Evm.GasCosts
open EthLib.Execution.Blocks
open EthLib.Cryptography.Hash.Keccak (blockCount RATE_256)

/-- The work of the KECCAK256 instructions that an observer of a run has counted. -/
structure KeccakWork where
  /-- The Keccak-256 blocks of 136 bytes that the instructions absorbed. -/
  blocks : Nat
  /-- The KECCAK256 instructions that completed. -/
  instructions : Nat

/-- The count before a run: no block and no instruction. -/
def KeccakWork.zero : KeccakWork := { blocks := 0, instructions := 0 }

/-- The record of an observer that counts each KECCAK256 that completes, and its blocks.

It counts no other hash, such as that of the init code of CREATE2. -/
def keccakWorkStep {fork : Fork} {Meter : Type} [GasMeter Meter]
    (event : RunEvent fork Meter) (work : KeccakWork) : KeccakWork :=
  match event with
  | .step evm (.ok (.next _)) =>
    if (evm.code[evm.pc]? >>= Op.ofByte fork) = some .keccak256 then
      -- The second word of the stack is the size of the input in bytes.
      { blocks := work.blocks + blockCount RATE_256 (evm.stack.val.getD 1 0).toNat
        instructions := work.instructions + 1 }
    else work
  | _ => work

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- The monad of a run that counts KECCAK256 work. -/
private abbrev CountRun := StateT KeccakWork (Except EvmError)

/-- The observer that counts KECCAK256 work. -/
private abbrev countKeccak : RunObserver CountRun fork Meter :=
  fun event => modify (keccakWorkStep event)

/-- Twice the counted work and the gas that a frame holds. -/
private def potential (work : KeccakWork) (evm : Evm fork Meter) : Nat :=
  51 * work.blocks + 9 * work.instructions + 2 * GasMeter.gasHeld evm.gas

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- Twice the price of KECCAK256 on `n` bytes is at least 51 per block plus 9. -/
private theorem blocks_le_keccakPrice (n : Nat) :
    51 * blockCount RATE_256 n + 9 ≤
      2 * (OPCODE_KECCAK256_BASE + OPCODE_KECCAK256_PER_WORD * wordCount n) := by
  -- The price is `30 + 6 * ⌈n / 32⌉`; the padding pad10*1 of FIPS 202, §5.1, adds at least a byte.
  --
  -- So `n` bytes take `⌊n / 136⌋ + 1` blocks; the 4.25 words of a block cost `6 * 4.25 = 25.5`.
  --
  -- The base price of 30 pays for the block that the padding may add, with 4.5 to spare.
  unfold blockCount RATE_256 OPCODE_KECCAK256_BASE OPCODE_KECCAK256_PER_WORD wordCount WORD_BYTES
    Nat.ceilDiv
  omega

/-- KECCAK256 pays its price, and the growth of memory, out of the gas held. -/
private theorem gasHeld_keccak256Step {evm after : Evm fork Meter} {start size : U256}
    {rest : List U256} (hs : evm.stack.val = start :: size :: rest)
    (h : keccak256Step evm = .ok after) :
    GasMeter.gasHeld after.gas + keccak256Cost size ≤ GasMeter.gasHeld evm.gas := by
  rw [keccak256Step_cons hs] at h
  cases hc : GasMeter.charge evm.gas (keccak256Cost size +
      (extendMemory evm.memory.size [(start, size)]).cost) with
  | error e => rw [hc] at h; cases h
  | ok gas =>
    rw [hc] at h
    injection h with h
    subst h
    have := LawfulGasMeter.gasHeld_charge hc
    dsimp only
    omega

/-- A step at a KECCAK256 opcode that gives the next frame runs KECCAK256. -/
private theorem keccak256Step_of_step {M' : Type} [GasMeter M'] {evm after : Evm fork M'}
    (hk : (evm.code[evm.pc]? >>= Op.ofByte fork) = some .keccak256)
    (h : step fork evm = .ok (.next after)) : keccak256Step evm = .ok after := by
  rcases hb : evm.code[evm.pc]? with _ | b
  · rw [hb] at hk; cases hk
  rw [hb] at hk
  have hpc : evm.pc < evm.code.size := by
    rcases Nat.lt_or_ge evm.pc evm.code.size with h' | h'
    · exact h'
    · simp [h'] at hb
  have hbyte : evm.code[evm.pc] = b := by
    simp [hpc] at hb; exact hb
  have dec : Op.ofByte fork evm.code[evm.pc] = some .keccak256 := by rw [hbyte]; exact hk
  rw [step_of_instruction (run := keccak256Step) hpc dec rfl] at h
  obtain ⟨a, ha, he⟩ := Base.map_ok_iff.mp h
  injection he with he
  subst he
  exact ha

/-- A step that gives the next frame raises no potential. -/
private theorem potential_next {evm after : Evm fork Meter} (running : evm.running = true)
    (h : step fork evm = .ok (.next after)) (work : KeccakWork) :
    potential (keccakWorkStep (.step evm (.ok (.next after))) work) after ≤
      potential work evm := by
  have lower : Evm.measure after < Evm.measure evm := step_decreases fork running h
  have gle : GasMeter.gasHeld after.gas ≤ GasMeter.gasHeld evm.gas := by
    unfold Evm.measure at lower; simp only [running, Bool.toNat_true] at lower; omega
  unfold potential
  dsimp only [keccakWorkStep]
  by_cases hk : (evm.code[evm.pc]? >>= Op.ofByte fork) = some .keccak256
  · rw [ite_eq_left hk]
    have ha := keccak256Step_of_step hk h
    have mv := keccak256Step_moves ha
    rcases hst : evm.stack.val with _ | ⟨start, _ | ⟨size, rest⟩⟩
    · have := mv.enough; rw [hst] at this; simp at this
    · have := mv.enough; rw [hst] at this; simp at this
    have hg : (start :: size :: rest).getD 1 0 = size := rfl
    rw [hg]
    dsimp only
    have := gasHeld_keccak256Step hst ha
    have law := blocks_le_keccakPrice size.toNat
    simp only [keccak256Cost] at this
    omega
  · rw [ite_eq_right hk]; omega

/-- An observed run of a frame raises no potential, when the messages it sends raise none. -/
private theorem potential_runFrameWith {bound : Nat}
    {runChild : MessageRunnerIn CountRun fork Meter bound}
    -- Each message that a running frame sends raises no potential above its gas.
    (children : ∀ evm caller (message : Message fork) resume lt work r,
      evm.running = true → step fork evm = .ok (.child caller message resume) →
      runChild caller message lt work = .ok r →
      51 * r.2.blocks + 9 * r.2.instructions + 2 * GasMeter.gasHeld r.1.val.gas ≤
        51 * work.blocks + 9 * work.instructions + 2 * message.gas)
    -- The frame, within the gas bound, and the count at its start.
    (evm : Evm fork Meter) (within : GasMeter.gasHeld evm.gas ≤ bound) {work : KeccakWork}
    {r : { after : Evm fork Meter // GasMeter.gasHeld after.gas ≤ bound } × KeccakWork}
    -- The observed run of the frame succeeds with `r`.
    (run : runFrameWith countKeccak (step fork) (step_decreases fork) bound runChild evm within
      work = .ok r) :
    -- The potential at the end is at most the potential at the start.
    potential r.2 r.1.val ≤ potential work evm := by
  induction h : Evm.measure evm using Nat.strongRecOn generalizing evm work r with
  | _ n ih =>
  subst h
  generalize hm : runFrameWith countKeccak (step fork) (step_decreases fork) bound runChild evm
    within = m at run
  rw [runFrameWith] at hm
  by_cases running : evm.running
  · simp only [running, dite_true] at hm
    split at hm <;> rename_i hs <;> subst hm
    · rename_i e
      by_cases aborts : e.aborts <;>
        simp [aborts, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, modify,
          modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, throw, throwThe,
          MonadExceptOf.throw, StateT.lift] at run
      subst run
      unfold potential keccakWorkStep
      dsimp only
      rw [gasHeld_exceptionalHalt]
      omega
    · rename_i after
      simp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure] at run
      exact Nat.le_trans (ih _ (step_decreases fork running hs) _ _ run rfl)
        (potential_next running hs work)
    · rename_i caller message resume
      simp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure] at run
      generalize Nat.lt_of_lt_of_le (step_decreases fork running hs).1 within = lt at run
      have sent := Logic.step_child_lt hs
      cases hr : runChild caller message lt
        (keccakWorkStep (.step evm (.ok (.child caller message resume))) work)
      all_goals rw [hr] at run
      · cases run
      rename_i a
      obtain ⟨⟨child, used⟩, work'⟩ := a
      have hc := children _ _ _ _ _ _ _ running hs hr
      dsimp only [keccakWorkStep] at hc run
      cases hres : resume child with
      | error e =>
        rw [runFrameWith_match_error hres] at run
        by_cases aborts : e.aborts <;>
          simp [aborts, pure, StateT.pure, throw, throwThe, MonadExceptOf.throw,
            StateT.lift, Except.pure, bind, Except.bind] at run
        subst run
        unfold potential
        dsimp only
        rw [gasHeld_exceptionalHalt]
        have := sent.1
        omega
      | ok after =>
        rw [runFrameWith_match_ok hres] at run
        have ih' := ih _ ((step_decreases fork running hs).2 child _ used hres) _ _ run rfl
        have := sent.1
        have g := (sent.2 child after hres).1
        unfold potential at ih' ⊢
        omega
  · simp only [running] at hm
    subst hm
    cases run
    exact Nat.le_refl _

-- The match is the one of the precompile run in the definition of a message call.
set_option linter.auxLemma false in
omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- The match on the run of a precompile counts nothing, and gives one of its two values. -/
private theorem precompile_match {α : Type} {x : Option (Evm fork Meter)}
    {g : (after : Evm fork Meter) → x = some after → α} {b : x = none → α} {work : KeccakWork}
    {r : α × KeccakWork}
    (h : processMessageWith.match_1 fork (fun _ => CountRun α) x
      (fun after h => StateT.pure (g after h)) (fun h => StateT.pure (b h)) work = .ok r) :
    r.2 = work ∧ ((∃ after hx, r.1 = g after hx) ∨ ∃ hx, r.1 = b hx) := by
  cases x with
  | none => cases h; exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | some after => cases h; exact ⟨rfl, .inl ⟨after, rfl, rfl⟩⟩

/-- Calls and creations raise no potential: an induction on the gas of the message. -/
private theorem potential_processMessageWith (n : Nat) :
    -- Take a message with `n` gas.
    ∀ message : Message fork, message.gas = n →
      -- Its observed call raises no potential,
      (∀ state substate (meter : Meter) held work r,
        processMessageWith (M := CountRun) fork countKeccak message state substate meter held
          work = .ok r →
        51 * r.2.blocks + 9 * r.2.instructions + 2 * GasMeter.gasHeld r.1.val.gas ≤
          51 * work.blocks + 9 * work.instructions + 2 * GasMeter.gasHeld meter) ∧
      -- and nor does its observed creation.
      (∀ state substate (meter : Meter) held work r,
        processCreateMessageWith (M := CountRun) fork countKeccak message state substate meter
          held work = .ok r →
        51 * r.2.blocks + 9 * r.2.instructions + 2 * GasMeter.gasHeld r.1.val.gas ≤
          51 * work.blocks + 9 * work.instructions + 2 * GasMeter.gasHeld meter) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro message gas
  have call : ∀ state substate (meter : Meter) held work r,
      processMessageWith (M := CountRun) fork countKeccak message state substate meter held
        work = .ok r →
      51 * r.2.blocks + 9 * r.2.instructions + 2 * GasMeter.gasHeld r.1.val.gas ≤
        51 * work.blocks + 9 * work.instructions + 2 * GasMeter.gasHeld meter := by
    intro state substate meter held work r run
    rw [processMessageWith] at run
    obtain ⟨r', inner, rfl⟩ := Base.stateT_map_eq_ok_value run
    clear run
    revert inner
    intro run
    -- The rollback after a revert or a halt never raises the gas held.
    suffices hs : 51 * r'.2.blocks + 9 * r'.2.instructions + 2 * GasMeter.gasHeld r'.1.val.gas ≤
        51 * work.blocks + 9 * work.instructions + 2 * GasMeter.gasHeld meter by
      have := gasHeld_rollbackOnError_le (snapshot := state) (evm := r'.1.val)
      dsimp only
      omega
    dsimp only at run
    split at run
    case' isTrue =>
      cases hmv : (startState fork message state).moveEther fork message.caller
        message.currentTarget message.value
      case' error =>
        rw [hmv] at run
        dsimp only [liftExcept, Except.mapError, bind, StateT.bind, throw, throwThe,
          MonadExceptOf.throw, StateT.lift, Except.bind] at run
        cases run
      rw [hmv] at run
      dsimp only [liftExcept, Except.mapError, pure, bind, StateT.bind,
        StateT.pure, Except.bind, Except.pure] at run
    case' isFalse =>
      dsimp only [pure, bind, StateT.bind, StateT.pure, Except.bind, Except.pure] at run
    -- Either way, a precompile counts nothing, and a frame of code runs the observed loop.
    all_goals
      rcases hp : precompileAddress fork message with _ | address
      · rw [hp] at run
        dsimp only at run
        refine Nat.le_trans (potential_runFrameWith (bound := message.gas)
          (fun evm caller child resume lt work' r'' running hs h => ?_) _ held run) ?_
        · have lt' : child.gas < n := gas ▸ lt
          cases ht : child.target <;> rw [ht] at h <;> dsimp only at h
          · have := (ih _ lt' child rfl).2 _ _ _ _ _ _ h
            rw [LawfulGasMeter.gasHeld_start] at this
            exact this
          · have := (ih _ lt' child rfl).1 _ _ _ _ _ _ h
            rw [LawfulGasMeter.gasHeld_start] at this
            exact this
        · simp [potential, startFrame]
      · rw [hp] at run
        dsimp only at run
        by_cases hd : message.disablePrecompiles = true
        · rw [ite_eq_left hd] at run
          cases run
          simp [startFrame]
        · rw [ite_eq_right hd] at run
          obtain ⟨h2, h1⟩ := precompile_match run
          rw [h2]
          rcases h1 with ⟨after, hx, h1⟩ | ⟨hx, h1⟩ <;> rw [h1]
          · have := gasHeld_runPrecompile_le hx
            simp only [startFrame] at this
            dsimp only
            omega
          · simp [startFrame]
  refine ⟨call, ?_⟩
  intro state substate meter held work r run
  rw [processCreateMessageWith] at run
  cases hpc : prepareCreation fork state message.currentTarget
  · rw [hpc] at run
    dsimp only [liftExcept, bind, StateT.bind, throw, throwThe, MonadExceptOf.throw,
      StateT.lift, Except.bind] at run
    cases run
  rename_i prepared
  rw [hpc] at run
  dsimp only [liftExcept, pure, bind, StateT.bind, StateT.pure, Except.bind,
    Except.pure] at run
  cases hpm : processMessageWith (M := CountRun) fork countKeccak message prepared substate meter
    held work
  · rw [hpm] at run
    cases run
  rename_i ended
  obtain ⟨⟨evm, used⟩, work'⟩ := ended
  rw [hpm] at run
  have back := call _ _ _ _ _ _ hpm
  dsimp only at run back
  cases hd : depositCode fork state evm with
  | error e =>
    rw [processCreateMessageWith_match_error hd] at run
    cases run
  | ok after =>
    rw [processCreateMessageWith_match_ok hd] at run
    cases run
    have := gasHeld_depositCode_le hd
    dsimp only
    omega

/-- Every observed call pays 25.5 gas per block that KECCAK256 absorbs, and 4.5 per instruction. -/
theorem processMessageWith_keccak_gas_bound {message : Message fork} {state : TransactionState}
    {substate : Substate} {meter : Meter}
    -- The starting meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {r : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } × KeccakWork}
    -- The call runs, from no count, under the observer that counts KECCAK256 work.
    (h : processMessageWith (M := StateT KeccakWork (Except EvmError)) fork
      (fun event => modify (keccakWorkStep event)) message state substate meter held
        .zero = .ok r) :
    -- Then 51 per block, 9 per instruction and twice the gas left take at most twice the gas.
    51 * r.2.blocks + 9 * r.2.instructions + 2 * GasMeter.gasHeld r.1.val.gas ≤
      2 * GasMeter.gasHeld meter := by
  have := (potential_processMessageWith message.gas message rfl).1 state substate meter held
    .zero r h
  simpa [KeccakWork.zero] using this

/-- Every observed creation pays 25.5 gas per block that KECCAK256 absorbs, and 4.5 per instruction.
-/
theorem processCreateMessageWith_keccak_gas_bound {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The starting meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {r : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } × KeccakWork}
    -- The creation runs, from no count, under the observer that counts KECCAK256 work.
    (h : processCreateMessageWith (M := StateT KeccakWork (Except EvmError)) fork
      (fun event => modify (keccakWorkStep event)) message state substate meter held
        .zero = .ok r) :
    -- Then 51 per block, 9 per instruction and twice the gas left take at most twice the gas.
    51 * r.2.blocks + 9 * r.2.instructions + 2 * GasMeter.gasHeld r.1.val.gas ≤
      2 * GasMeter.gasHeld meter := by
  have := (potential_processMessageWith message.gas message rfl).2 state substate meter held
    .zero r h
  simpa [KeccakWork.zero] using this

/-! ## The bound is exact at multiples of 544 bytes -/

omit [GasMeter Meter] [LawfulGasMeter Meter] in
/-- Twice the price of KECCAK256 is 51 per block plus 9 exactly at multiples of 544 bytes. -/
private theorem keccakPrice_eq_iff (n : Nat) :
    2 * (OPCODE_KECCAK256_BASE + OPCODE_KECCAK256_PER_WORD * wordCount n) =
        51 * blockCount RATE_256 n + 9 ↔
      n % 544 = 0 := by
  -- Equality needs `n` to be a multiple of both 136 and 32, so of their lcm 544.
  unfold blockCount RATE_256 OPCODE_KECCAK256_BASE OPCODE_KECCAK256_PER_WORD wordCount WORD_BYTES
    Nat.ceilDiv
  omega

/-- Under one counter of gas, KECCAK256 with no growth of memory charges exactly its price. -/
private theorem step_keccak256_gas_eq {evm after : Evm fork Nat} {start size : U256}
    {rest : List U256}
    -- The current instruction is KECCAK256.
    (hk : (evm.code[evm.pc]? >>= Op.ofByte fork) = some .keccak256)
    -- The top two words of the stack are `start` and `size`.
    (hs : evm.stack.val = start :: size :: rest)
    -- The memory does not grow.
    (hm : extendMemory evm.memory.size [(start, size)] = { cost := 0, expandBy := 0 })
    -- The step gives the next frame `after`.
    (h : step fork evm = .ok (.next after)) :
    -- The gas falls by the price of KECCAK256 on `size` bytes.
    evm.gas = after.gas + keccak256Cost size := by
  have h2 := keccak256Step_of_step hk h
  rw [keccak256Step_of_extendMemory_eq_zero hs hm] at h2
  simp only [GasMeter.charge] at h2
  split at h2
  · cases h2
  · injection h2 with h2
    subst h2
    dsimp only
    omega

/-- Under one counter of gas, as before Glamsterdam, KECCAK256 with no memory growth is exact.

It meets the bound exactly at multiples of 544 bytes, so the rate of 25.5 per block cannot rise. -/
theorem step_keccak256_gas_eq_iff {evm after : Evm fork Nat} {start size : U256}
    {rest : List U256}
    -- The current instruction is KECCAK256.
    (hk : (evm.code[evm.pc]? >>= Op.ofByte fork) = some .keccak256)
    -- The top two words of the stack are `start` and `size`.
    (hs : evm.stack.val = start :: size :: rest)
    -- The memory does not grow.
    (hm : extendMemory evm.memory.size [(start, size)] = { cost := 0, expandBy := 0 })
    -- The step gives the next frame `after`.
    (h : step fork evm = .ok (.next after)) :
    -- Twice the gas it uses is 51 per block plus 9 exactly at multiples of 544 bytes.
    2 * (evm.gas - after.gas) = 51 * blockCount RATE_256 size.toNat + 9 ↔
      size.toNat % 544 = 0 := by
  have e := step_keccak256_gas_eq hk hs hm h
  simp only [keccak256Cost] at e
  rw [e, Nat.add_sub_cancel_left]
  exact keccakPrice_eq_iff size.toNat

/-! ## The message of a transaction, and the transaction, before Glamsterdam -/

/-- The observed message of a transaction raises no potential, under one counter of gas. -/
private theorem potential_processMessageCallWith {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {work : KeccakWork} {r : CallOutput × KeccakWork}
    (h : processMessageCallWith (Meter := Nat) (M := CountRun) countKeccak chainId message state
      substate auths paid (fun _ => pure ()) work = .ok r) :
    51 * r.2.blocks + 9 * r.2.instructions + 2 * (r.1.gasLeft + r.1.reservoir) ≤
      51 * work.blocks + 9 * work.instructions + 2 * (message.gas + message.reservoir) := by
  rw [processMessageCallWith] at h
  cases hp : prepareFirstFrame (Meter := Nat) chainId message state substate auths paid with
  | error er =>
    obtain ⟨e, read⟩ := er
    rw [hp] at h
    dsimp only at h
    by_cases aborts : e.aborts = true
    · rw [ite_eq_left aborts] at h
      cases h
    · rw [ite_eq_right aborts] at h
      injection h with h
      subst h
      show 51 * work.blocks + 9 * work.instructions + 2 * (0 + message.reservoir) ≤ _
      omega
  | ok first =>
    rw [hp] at h
    dsimp only at h
    have hg := gasHeld_prepareFirstFrame (fun _ => Nat.le_refl _) hp
    obtain ⟨⟨u, work0⟩, hu, h⟩ := Base.stateT_bind_eq_ok h
    cases hu
    dsimp only at h
    cases ht : message.target with
    | none =>
      rw [ht] at h
      dsimp only at h
      obtain ⟨⟨⟨evm, used⟩, work'⟩, hrun, h⟩ := Base.stateT_bind_eq_ok h
      dsimp only at h
      injection h with h
      subst h
      have := (potential_processMessageWith first.message.gas first.message rfl).2 _ _ _ _ _ _ hrun
      dsimp only at this ⊢
      rw [gasLeft_ofFrame, reservoir_ofFrame]
      change 51 * work'.blocks + 9 * work'.instructions + 2 * evm.gas ≤
        51 * work.blocks + 9 * work.instructions + 2 * first.meter at this
      change first.meter ≤ message.gas at hg
      change 51 * work'.blocks + 9 * work'.instructions + 2 * (evm.gas + 0) ≤ _
      omega
    | some target =>
      rw [ht] at h
      dsimp only at h
      obtain ⟨⟨⟨evm, used⟩, work'⟩, hrun, h⟩ := Base.stateT_bind_eq_ok h
      dsimp only at h
      injection h with h
      subst h
      have := (potential_processMessageWith first.message.gas first.message rfl).1 _ _ _ _ _ _ hrun
      dsimp only at this ⊢
      rw [gasLeft_ofFrame, reservoir_ofFrame]
      change 51 * work'.blocks + 9 * work'.instructions + 2 * evm.gas ≤
        51 * work.blocks + 9 * work.instructions + 2 * first.meter at this
      change first.meter ≤ message.gas at hg
      change 51 * work'.blocks + 9 * work'.instructions + 2 * (evm.gas + 0) ≤ _
      omega

/-- The gas used before the refund is at least the gas limit less the gas left. -/
private theorem sub_le_gasUsed (fork : Fork) (sender : Address) (tx : Transaction) (gasLeft : Nat) :
    tx.gas.toNat - gasLeft ≤ gasUsed fork sender tx gasLeft 0 := by
  have h0 : gasRefund fork (tx.gas.toNat - gasLeft) 0 = 0 := rfl
  unfold gasUsed
  dsimp only
  rw [h0]
  by_cases hp : fork ≥ .pectra
  · rw [ite_eq_left hp]; omega
  · rw [ite_eq_right hp]; omega

/-- Before Glamsterdam, every observed transaction pays 25.5 gas per block that KECCAK256 absorbs.

It also pays 4.5 gas per instruction, out of its gas used before its refund, past its intrinsic gas.

From Pectra that gas used is at least the call data floor of EIP-7623. -/
theorem processTransactionWith_keccak_gas_bound {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction}
    {precompiles : Address → Option Address} {lifted : LiftedRules}
    {r : TransactionOutput × KeccakWork}
    -- The fork is before Glamsterdam, so the meter counts one number of gas.
    --
    -- From Glamsterdam the gas used also counts the state gas of EIP-8037, not handled here.
    (hf : fork < .glamsterdam)
    -- The transaction runs, from no count, under the observer that counts KECCAK256 work.
    (h : processTransactionWith (M := StateT KeccakWork (Except EvmError))
      (fun event => modify (keccakWorkStep event)) env block included tx precompiles lifted
      (fun _ => pure ()) .zero = .ok r) :
    -- Then 51 per block and 9 per instruction take at most twice its gas used past intrinsic gas.
    51 * r.2.blocks + 9 * r.2.instructions ≤ 2 * (r.1.gasBeforeRefund - included.intrinsicGas) := by
  rw [processTransactionWith, withForkMeter,
    ite_eq_right (fun h' : fork ≥ .glamsterdam => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hf h'))] at h
  rw [runTransactionWith] at h
  dsimp only at h
  obtain ⟨target, -, h⟩ := liftExcept_bind_eq_ok h
  obtain ⟨state1, -, h⟩ := liftExcept_bind_eq_ok h
  obtain ⟨message, hm, h⟩ := liftExcept_bind_eq_ok h
  obtain ⟨⟨output, work1⟩, hc, h⟩ := Base.stateT_bind_eq_ok h
  dsimp only at h
  obtain ⟨⟨st, gu⟩, -, h⟩ := liftExcept_bind_eq_ok h
  obtain ⟨st2, -, h⟩ := liftExcept_bind_eq_ok h
  injection h with h
  subst h
  have hp := potential_processMessageCallWith hc
  have hgas := gas_transactionMessage hm
  have hadd := allocateGas_add fork tx included.intrinsicGas lifted
  have hge := sub_le_gasUsed fork included.sender tx (output.gasLeft + output.reservoir)
  dsimp only [KeccakWork.zero] at hp hgas ⊢
  rw [hgas] at hp
  omega

end EthLib.Execution.Transactions
