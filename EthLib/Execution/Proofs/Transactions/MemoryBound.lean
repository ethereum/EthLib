module

public import EthLib.Execution.Proofs.Evm.Gas.MemoryBound
public import EthLib.Execution.Proofs.Transactions.Depth
import EthLib.Execution.Proofs.Evm.Logic.Callee
import EthLib.Execution.Proofs.Evm.Logic.Region
import EthLib.Execution.Proofs.Evm.Logic.Stack

/-!
# Proofs: a frame of a transaction steps with memory bounded in bytes by the gas of its message

The rules are the cap of `2^24` gas of [EIP-7825][eip7825] and the price `C_mem` of memory.

That price is in Appendix H.1 of the [Yellow Paper][yp].

Derived here: from Fusaka, before each step, a frame has at most 2,941,344 bytes of memory.

A frame with `2^24` gas reaches that size, and a frame of a valid transaction holds a little less.

At every fork, with at most `G` execution gas, a frame steps with at most `32 * ⌊√(512 * G)⌋` bytes.

[eip7825]: https://eips.ethereum.org/EIPS/eip-7825#specification
[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState)
open EthLib.Execution.Evm.GasCosts (TX_BASE TX_BASE_COST TX_MAX_GAS_LIMIT)

variable {σ : Type}

/-- From Fusaka, a run keeps an invariant that steps keep with memory of at most 2,941,344 bytes. -/
theorem processTransactionWith_inv_of_fusaka_memory {fork : Fork}
    -- The fork is Fusaka or later.
    (hfork : .fusaka ≤ fork)
    -- An invariant of the state that the run records.
    (inv : σ → Prop)
    -- The change that each event of the run makes to that state.
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    -- A step keeps `inv` from a frame at depth at most 501 with at most 2,941,344 bytes of memory.
    (keeps : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (evm : Evm fork Meter)
      result s, evm.message.depth ≤ 501 → evm.memory.size ≤ 2941344 →
      -- There, a charge of gas and memory for a range past that, not empty, runs out of gas.
      (∀ cost ranges r, r ∈ ranges → r.2 ≠ 0 → 2941344 < r.1.toNat + r.2.toNat →
        chargeGasAndMemory evm cost ranges = .error .outOfGas) →
      inv s → inv (f (.step evm result) s))
    -- The end of each child frame keeps `inv`.
    (ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
      inv (f (.ended child) s))
    -- The inputs of the run of the transaction.
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules)
    -- The change that the refund of the authorizations makes to the recorded state.
    (authorize : Nat → σ → σ)
    -- That change keeps `inv` at any refund.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- The message gets at most `2^24` execution gas, as in each valid transaction.
    (gas : (allocateGas fork tx included.intrinsicGas lifted).execution ≤ TX_MAX_GAS_LIMIT)
    -- The invariant holds at the state `s` where the run starts.
    {s : σ} (start : inv s)
    -- The output of the run and the recorded state at its end.
    {r : TransactionOutput × σ}
    -- The run that records each event and each refund succeeds from `s` with `r`.
    (run : processTransactionWith (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The invariant holds at the end.
    inv r.2 :=
  processTransactionWith_inv_of_fusaka hfork inv f
    (fun evm result s depth held start => keeps evm result s depth
      -- The price of the memory of the frame is at most its potential, which is at most `2^24`.
      (size_le_of_memoryGasCost_le_txMax (Nat.le_trans (memoryGasCost_le_framePotential evm) held))
      (fun _ _ _ hr hne past => chargeGasAndMemory_eq_error_of_txMax hr hne held past) start)
    ends env block included tx precompiles lifted authorize authorizes gas start run

/-- At every fork, a run keeps an invariant that steps keep with at most `32 * ⌊√(512 * G)⌋` bytes.

Here `G` bounds the execution gas of the message, and the bound grows with `G`.

It serves where no cap applies: before Fusaka, and in runs that lift the cap of `2^24` gas. -/
theorem processTransactionWith_inv_of_gas_le_memory {fork : Fork}
    -- The bound `G` on the execution gas, and an invariant of the state that the run records.
    {G : Nat} (inv : σ → Prop)
    -- The change that each event of the run makes to that state.
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    -- A step keeps `inv` from a frame with at most `32 * ⌊√(512 * G)⌋` bytes of memory.
    (keeps : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (evm : Evm fork Meter)
      result s, evm.memory.size ≤ 32 * Nat.sqrt (512 * G) →
      -- There, a charge of gas and memory for a range past that, not empty, runs out of gas.
      (∀ cost ranges r, r ∈ ranges → r.2 ≠ 0 → 32 * Nat.sqrt (512 * G) < r.1.toNat + r.2.toNat →
        chargeGasAndMemory evm cost ranges = .error .outOfGas) →
      inv s → inv (f (.step evm result) s))
    -- The end of each child frame keeps `inv`.
    (ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
      inv (f (.ended child) s))
    -- The inputs of the run of the transaction.
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules)
    -- The change that the refund of the authorizations makes to the recorded state.
    (authorize : Nat → σ → σ)
    -- That change keeps `inv` at any refund.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- The message gets at most `G` execution gas.
    (gas : (allocateGas fork tx included.intrinsicGas lifted).execution ≤ G)
    -- The invariant holds at the state `s` where the run starts.
    {s : σ} (start : inv s)
    -- The output of the run and the recorded state at its end.
    {r : TransactionOutput × σ}
    -- The run that records each event and each refund succeeds from `s` with `r`.
    (run : processTransactionWith (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The invariant holds at the end.
    inv r.2 :=
  processTransactionWith_inv_of_gas_le inv f
    (fun evm result s held start => keeps evm result s
      -- The price of the memory of the frame is at most its potential, which is at most `G`.
      (size_le_of_memoryGasCost_le (Nat.le_trans (memoryGasCost_le_framePotential evm) held))
      -- The bound at the potential of the frame is at most the bound at `G`.
      (fun _ _ _ hr hne past => chargeGasAndMemory_eq_error_of_lt hr hne (Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_left 32 (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 512 held))) past))
      start)
    ends env block included tx precompiles lifted authorize authorizes gas start run

/-! ## A frame that reaches the bound -/

/-- A frame of `PUSH0 PUSH3 MSTORE STOP` stops cleanly with memory up to the word it writes.

The last step uses the instruction of `STOP`, since the rule of `STOP` drops the memory. -/
private theorem runFrame_mstore_stop {fork : Fork}
    -- The fork is Shapella or later, so `PUSH0` is an opcode.
    (hfork : .shapella ≤ fork)
    -- The message runs the code `code`.
    (message : Message fork) {code : ByteArray} (hcode : message.code = code)
    -- The code has seven bytes.
    (hsize : code.size = 7)
    -- Byte 0 is `PUSH0` and byte 1 is `PUSH3`.
    (push0Byte : code[0] = 0x5f) (push3Byte : code[1] = 0x62)
    -- Byte 5 is `MSTORE` and byte 6 is `STOP`.
    (mstoreByte : code[5] = 0x52) (stopByte : code[6] = 0x00)
    -- The three bytes after `PUSH3` hold the offset `word`.
    {word : U256} (pushed : Evm.pushData code 1 3 = word)
    -- The growth of empty memory to cover the 32 bytes at `word` costs `price`.
    {price size : Nat} (cost : (extendMemory (ByteArray.empty).size [(word, 32)]).cost = price)
    -- The end of that word, rounded up to a multiple of 32, is `size`.
    (rounded : ceil32 (word.toNat + 32) = size)
    -- The message has the price and 8 gas for the four opcodes.
    (enough : price + 8 ≤ message.gas)
    -- The state, the substate, the step bound and the runner of child frames.
    (state : State.TransactionState) (substate : Substate) (bound : Nat)
    (runChild : MessageRunner fork Nat bound)
    -- The gas that the frame starts with is within the step bound.
    (within : GasMeter.gasHeld
      (startFrame message state substate (GasMeter.start message.gas message.reservoir)).gas ≤
        bound) :
    -- The frame stops without error, with `size` bytes of memory.
    ∃ after, runFrame (step fork) (step_decreases fork) bound runChild
        (startFrame message state substate (GasMeter.start message.gas message.reservoir))
        within = .ok after ∧
      after.running = false ∧ after.error = none ∧ after.memory.size = size := by
  have reach : Evm.Logic.Hoare fork
      (Evm.Logic.At code message 0 [] .empty message.gas state substate .empty)
      fun evm => evm.running = false ∧ evm.error = none ∧ evm.memory.size = size := by
    refine Evm.Logic.Triple.seq (Evm.Logic.push0 hfork (by omega) push0Byte (by omega)
      (by decide)) ?_
    refine Evm.Logic.Triple.seq (Evm.Logic.push (n := 3) (word := word) (by decide) (by omega)
      push3Byte (by rfl) pushed (by omega) (by decide)) ?_
    refine Evm.Logic.Triple.seq (Evm.Logic.mstore (by show 5 < _; omega) mstoreByte
      (by rw [cost]; omega)) ?_
    refine Evm.Logic.At.rule (byte := 0x00) (op := .stop) (run := stopStep)
      (by show 6 < _; omega) stopByte
      (Evm.Logic.ofByte_of_decode (op := .stop) rfl (Fork.frontier_le _)) rfl (fun _ => rfl) ?_
    rintro evm ⟨-, -, -, -, -, written, -, -, noError, -, -, -, -⟩
    refine ⟨_, stopStep_eq evm, rfl, noError, ?_⟩
    show evm.memory.size = _
    -- The growth reaches `size`, and the word of 32 bytes ends within it.
    have grown : (memoryExtend .empty (extendMemory (ByteArray.empty).size
        [(word, 32)]).expandBy).size = size := by
      rw [Evm.Logic.size_memoryExtend_extendMemory rfl (by decide)]
      show max 0 (ceil32 (word.toNat + 32)) = size
      omega
    have wordSize : (wordBytes 0).size = 32 := by decide +kernel
    have fits : word.toNat + 32 ≤ size := rounded ▸ le_ceil32 _
    rw [written, size_memoryWrite (by rw [grown, wordSize]; exact fits), grown]
  obtain ⟨after, reaches, stopped, rest⟩ :=
    reach _ (Evm.Logic.at_startFrame hcode state substate)
  exact ⟨after, Evm.Logic.runFrame_of_reaches reaches stopped within, stopped, rest⟩

/-- A frame with `2^24` gas can reach 2,941,344 bytes of memory, so no smaller bound holds there.

Its code is `PUSH0 PUSH3 2941312 MSTORE STOP`.

It runs with the meter of the forks before Glamsterdam. -/
theorem runFrame_reaches_txMax_memory {fork : Fork}
    -- The fork is Shapella or later, so `PUSH0` is an opcode.
    (hfork : .shapella ≤ fork)
    -- The message of the frame.
    (message : Message fork)
    -- Its code is `PUSH0 PUSH3 2941312 MSTORE STOP`.
    (hcode : message.code = { data := #[0x5f, 0x62, 0x2c, 0xe1, 0x80, 0x52, 0x00] })
    -- It has at least `2^24` gas.
    (hgas : TX_MAX_GAS_LIMIT ≤ message.gas)
    -- The state, the substate, the step bound and the runner of child frames.
    (state : State.TransactionState) (substate : Substate) (bound : Nat)
    (runChild : MessageRunner fork Nat bound)
    -- The gas that the frame starts with is within the step bound.
    (within : GasMeter.gasHeld
      (startFrame message state substate (GasMeter.start message.gas message.reservoir)).gas ≤
        bound) :
    -- The frame stops without error, with 2,941,344 bytes of memory.
    ∃ after, runFrame (step fork) (step_decreases fork) bound runChild
        (startFrame message state substate (GasMeter.start message.gas message.reservoir))
        within = .ok after ∧
      after.running = false ∧ after.error = none ∧ after.memory.size = 2941344 := by
  -- The memory costs 16,777,186 gas, and the opcodes 8, within `2^24`.
  refine runFrame_mstore_stop (word := 2941312) (price := 16777186) hfork message
    hcode rfl rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.le_trans (by decide) hgas) state substate bound runChild within

/-- A frame with `2^24 - 21000` gas can reach 2,939,488 bytes of memory.

Its code is `PUSH0 PUSH3 2939456 MSTORE STOP`.

It runs with the meter of the forks before Glamsterdam. -/
theorem runFrame_reaches_txMax_sub_TX_BASE_memory {fork : Fork}
    -- The fork is Shapella or later, so `PUSH0` is an opcode.
    (hfork : .shapella ≤ fork)
    -- The message of the frame.
    (message : Message fork)
    -- Its code is `PUSH0 PUSH3 2939456 MSTORE STOP`.
    (hcode : message.code = { data := #[0x5f, 0x62, 0x2c, 0xda, 0x40, 0x52, 0x00] })
    -- It has at least `2^24 - 21000` gas.
    (hgas : TX_MAX_GAS_LIMIT - TX_BASE ≤ message.gas)
    -- The state, the substate, the step bound and the runner of child frames.
    (state : State.TransactionState) (substate : Substate) (bound : Nat)
    (runChild : MessageRunner fork Nat bound)
    -- The gas that the frame starts with is within the step bound.
    (within : GasMeter.gasHeld
      (startFrame message state substate (GasMeter.start message.gas message.reservoir)).gas ≤
        bound) :
    -- The frame stops without error, with 2,939,488 bytes of memory.
    ∃ after, runFrame (step fork) (step_decreases fork) bound runChild
        (startFrame message state substate (GasMeter.start message.gas message.reservoir))
        within = .ok after ∧
      after.running = false ∧ after.error = none ∧ after.memory.size = 2939488 := by
  -- The memory costs 16,756,193 gas, and the opcodes 8, within `2^24 - 21000`.
  refine runFrame_mstore_stop (word := 2939456) (price := 16756193) hfork message
    hcode rfl rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.le_trans (by decide) hgas) state substate bound runChild within

/-! ## The bound of a valid transaction -/

/-- From Fusaka, a frame of a valid transaction steps with at most the memory bound of its fork.

The bound is 2,939,488 bytes before Glamsterdam and 2,940,256 bytes from Glamsterdam.

The message gets at most `2^24` gas less the base cost, 21000 or 12000. -/
theorem processTransactionWith_inv_of_valid_memory {fork : Fork}
    -- The fork is Fusaka or later.
    (hfork : .fusaka ≤ fork)
    -- An invariant of the state that the run records.
    (inv : σ → Prop)
    -- The change that each event of the run makes to that state.
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    -- A step keeps `inv` from a frame at depth at most 501 with memory within the fork bound.
    (keeps : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (evm : Evm fork Meter)
      result s, evm.message.depth ≤ 501 →
      evm.memory.size ≤ (if fork < .glamsterdam then 2939488 else 2940256) →
      -- There, a charge of gas and memory for a range past that, not empty, runs out of gas.
      (∀ cost ranges r, r ∈ ranges → r.2 ≠ 0 →
        (if fork < .glamsterdam then 2939488 else 2940256) < r.1.toNat + r.2.toNat →
        chargeGasAndMemory evm cost ranges = .error .outOfGas) →
      inv s → inv (f (.step evm result) s))
    -- The end of each child frame keeps `inv`.
    (ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
      inv (f (.ended child) s))
    -- The inputs of the run of the transaction, with no rule lifted.
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address)
    -- The change that the refund of the authorizations makes to the recorded state.
    (authorize : Nat → σ → σ)
    -- That change keeps `inv` at any refund.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- The transaction passes validation with its intrinsic gas.
    (valid : validateTransaction fork included.sender tx = .ok included.intrinsicGas)
    -- The invariant holds at the state `s` where the run starts.
    {s : σ} (start : inv s)
    -- The output of the run and the recorded state at its end.
    {r : TransactionOutput × σ}
    -- The run that records each event and each refund succeeds from `s` with `r`.
    (run : processTransactionWith (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles {}
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The invariant holds at the end.
    inv r.2 := by
  -- One byte past the fork bound costs more than `2^24` less the base cost.
  have more : TX_MAX_GAS_LIMIT - (if fork < .glamsterdam then TX_BASE else TX_BASE_COST) <
      memoryGasCost ((if fork < .glamsterdam then 2939488 else 2940256) + 1) := by
    split <;> decide +kernel
  refine processTransactionWith_inv_of_gasAtDepth (Nat.le_trans (by decide) hfork) inv f
    (fun evm result s held above => keeps evm result s ?_ ?_ ?_) ends env block included tx
    precompiles {} authorize authorizes (allocateGas_execution_le_of_valid hfork valid) start run
  · -- A frame below depth 501 has a level above it that held less than 100.
    refine Nat.le_of_not_lt fun deep => ?_
    rcases above with h | h
    · omega
    · have := gasAtDepth_anti TX_MAX_GAS_LIMIT (show 501 ≤ evm.message.depth - 1 by omega)
      have := gasAtDepth_mono (Nat.sub_le TX_MAX_GAS_LIMIT
        (if fork < .glamsterdam then TX_BASE else TX_BASE_COST)) (evm.message.depth - 1)
      have := gasAtDepth_txMax_lt
      omega
  · -- The price of the memory of the frame is at most its potential, which is within the budget.
    exact size_le_of_memoryGasCost_le_of_lt more (Nat.le_trans (memoryGasCost_le_framePotential evm)
      (Nat.le_trans held (gasAtDepth_anti _ (Nat.zero_le _))))
  · -- A range past the bound costs more than the frame holds with the price of its memory.
    intro cost ranges range hr hne past
    exact chargeGasAndMemory_eq_error hr hne (Nat.lt_of_lt_of_le
      (Nat.lt_of_le_of_lt (Nat.le_trans held (gasAtDepth_anti _ (Nat.zero_le _))) more)
      (memoryGasCost_mono past))

end EthLib.Execution.Transactions
