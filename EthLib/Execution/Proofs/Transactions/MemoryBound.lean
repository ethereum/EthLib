module

public import EthLib.Execution.Proofs.Evm.Gas.MemoryBound
public import EthLib.Execution.Proofs.Transactions.Depth
public import EthLib.Execution.Proofs.Transactions.Validity
import EthLib.Execution.Proofs.Transactions.Settlement
import EthLib.Execution.Proofs.Evm.Logic.Steps
import EthLib.Execution.Proofs.Evm.Logic.Region
import EthLib.Execution.Proofs.Evm.Logic.Reach

/-!
# Proofs: from Fusaka, a frame of a transaction steps with at most 2,941,344 bytes of memory

The rules are the cap of `2^24` gas of [EIP-7825][eip7825] and the price `C_mem` of memory.

That price is in Appendix H.1 of the [Yellow Paper][yp].

Derived here: before each step, a frame has at most 2,941,344 bytes of memory.

A charge of gas and memory for a range past that, not empty, then runs out of gas.

[eip7825]: https://eips.ethereum.org/EIPS/eip-7825#specification
[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState)
open EthLib.Execution.Evm.GasCosts (TX_MAX_GAS_LIMIT)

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

/-- The run of `PUSH0`, `PUSH3`, `MSTORE`, `STOP` from the facts of its code. -/
private theorem reach_mstore_stop {fork : Fork}
    -- The fork is Shapella or later, so `PUSH0` is available.
    (hf : .shapella ≤ fork)
    -- The code, offset word, expansion price, target memory size, and starting gas.
    {code : ByteArray} {word : U256} {price size gas : Nat}
    -- The execution message.
    (message : Message fork)
    -- The code is seven bytes long.
    (hs : code.size = 7)
    -- Byte 0 is `PUSH0`.
    (h0 : code[0] = 0x5f)
    -- Byte 1 is `PUSH3`.
    (h1 : code[1] = 0x62)
    -- Byte 5 is `MSTORE`.
    (h5 : code[5] = 0x52)
    -- Byte 6 is `STOP`.
    (h6 : code[6] = 0x00)
    -- The 3-byte immediate decodes to `word`.
    (hw : Evm.pushData code 1 3 = word)
    -- Extending empty memory to cover `[word, word + 32)` costs `price`.
    (hc : (extendMemory (ByteArray.empty).size [(word, 32)]).cost = price)
    -- Rounding `word + 32` up to a 32-byte word gives `size`.
    (hz : ceil32 (word.toNat + 32) = size)
    -- The written range fits inside `size`.
    (hle : word.toNat + 32 ≤ size)
    -- The starting gas covers the memory expansion and the eight gas of the four opcodes.
    (hg : price + 8 ≤ gas)
    -- The starting transaction state and substate.
    (state : State.TransactionState) (substate : Substate) :
    -- The frame halts without error and ends with `size` bytes of memory.
    Evm.Logic.Hoare fork (Evm.Logic.At code message 0 [] .empty gas state substate .empty)
      fun evm => evm.running = false ∧ evm.error = none ∧ evm.memory.size = size := by
  refine Evm.Logic.Triple.seq (Evm.Logic.push0 hf (by omega) h0 (by omega) (by decide)) ?_
  refine Evm.Logic.Triple.seq (Evm.Logic.push (n := 3) (word := word) (by decide) (by omega) h1
    (by rfl) hw (by omega) (by decide)) ?_
  refine Evm.Logic.Triple.seq (Evm.Logic.mstore (by show 5 < _; omega) h5 (by rw [hc]; omega)) ?_
  refine Evm.Logic.At.rule (byte := 0x00) (op := .stop) (run := stopStep) (by show 6 < _; omega) h6
    (Evm.Logic.ofByte_of_decode (op := .stop) rfl (Fork.frontier_le _)) rfl (fun _ => rfl) ?_
  rintro evm ⟨-, -, -, -, -, hm, -, -, herr, -, -, -, -⟩
  refine ⟨_, stopStep_eq evm, rfl, herr, ?_⟩
  show evm.memory.size = _
  have e : (memoryExtend .empty (extendMemory (ByteArray.empty).size
      [(word, 32)]).expandBy).size = size := by
    rw [Evm.Logic.size_memoryExtend_extendMemory rfl (by decide)]
    show max 0 (ceil32 (word.toNat + 32)) = size
    omega
  have v : (wordBytes 0).size = 32 := by decide +kernel
  rw [hm, size_memoryWrite (by rw [e, v]; exact hle), e]

/-- A fresh frame starts at program counter 0 with empty stack, memory, and return data. -/
private theorem startFrame_at {fork : Fork} (message : Message fork)
    (state : State.TransactionState) (substate : Substate) (gas : Nat) :
    Evm.Logic.At message.code message 0 [] .empty gas state substate .empty
      (startFrame message state substate gas) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A gas budget pays for at most `bound` bytes when one more byte costs more. -/
private theorem memorySize_le_of_gas_lt {size gas bound : Nat}
    -- One byte past `bound` exceeds the gas budget.
    (more : gas < memoryGasCost (bound + 1))
    -- The memory size fits inside the gas budget.
    (h : memoryGasCost size ≤ gas) :
    -- The memory size is at most `bound`.
    size ≤ bound := by
  refine Nat.le_of_not_lt fun above => ?_
  have := memoryGasCost_mono (show bound + 1 ≤ size from above)
  omega

/-- The execution gas of a valid transaction leaves out at least the fork base intrinsic cost. -/
private theorem executionGas_le_of_valid {fork : Fork}
    -- The fork is Fusaka or later.
    (hfork : .fusaka ≤ fork)
    -- The sender, transaction, and validated intrinsic gas.
    {sender : Address} {tx : Transaction} {intrinsic : Nat}
    -- Validation succeeds with `intrinsic`.
    (valid : validateTransaction fork sender tx = .ok intrinsic) :
    -- Execution gas is at most `2^24` minus the fork base intrinsic cost.
    (allocateGas fork tx intrinsic).execution ≤
      TX_MAX_GAS_LIMIT - (if fork < .glamsterdam then 21000 else 12000) := by
  obtain ⟨heq, -, -, -, cap, -⟩ := validateTransaction_eq_ok_iff.mp valid
  by_cases hlt : fork < .glamsterdam
  · have floor : 21000 ≤ intrinsic := heq ▸ TX_BASE_le_intrinsicGas hlt sender tx
    simp only [hlt, ↓reduceIte]
    rw [allocateGas_of_lt hlt]
    exact Nat.le_trans (Nat.sub_le_sub_right (cap hfork hlt) _) (Nat.sub_le_sub_left floor _)
  · have floor : 12000 ≤ intrinsic := heq ▸ TX_BASE_COST_le_intrinsicGas fork sender tx
    simp only [hlt, ↓reduceIte]
    exact Nat.le_trans (allocateGas_execution_le (Nat.le_of_not_lt hlt) tx intrinsic)
      (Nat.sub_le_sub_left floor _)

/-- The 2,941,344-byte frame bound and both valid-transaction bounds are tight.

A 7-byte `PUSH0 PUSH3 MSTORE STOP` frame starting with `2^24` gas ends with 2,941,344 bytes.

With `2^24 - 12000` or `2^24 - 21000` gas, the same pattern reaches 2,940,256 or 2,939,488 bytes. -/
theorem runFrame_reaches_memoryBound
    -- The witness code, starting gas budget, and target memory size.
    {code : ByteArray} {gas size : Nat}
    -- The triple is one of the three exact tightness witnesses.
    (mem : (code, gas, size) ∈
      [((⟨#[0x5f, 0x62, 0x2c, 0xe1, 0x80, 0x52, 0x00]⟩ : ByteArray),
          TX_MAX_GAS_LIMIT, 2941344),
        (⟨#[0x5f, 0x62, 0x2c, 0xdd, 0x40, 0x52, 0x00]⟩,
          TX_MAX_GAS_LIMIT - 12000, 2940256),
        (⟨#[0x5f, 0x62, 0x2c, 0xda, 0x40, 0x52, 0x00]⟩,
          TX_MAX_GAS_LIMIT - 21000, 2939488)])
    -- The fork is Shapella or later.
    {fork : Fork} (hf : .shapella ≤ fork)
    -- The message executes the witness code.
    (message : Message fork) (hcode : message.code = code)
    -- The starting state, substate, and step bound.
    (state : State.TransactionState) (substate : Substate) (bound : Nat)
    -- The child frame runner.
    (runChild : MessageRunner fork Nat bound)
    -- The starting gas fits within the step bound.
    (within : GasMeter.gasHeld (startFrame message state substate gas).gas ≤ bound) :
    -- Running the frame succeeds, halts cleanly, and ends with `size` bytes of memory.
    ∃ after, runFrame (step fork) (step_decreases fork) bound runChild
        (startFrame message state substate gas) within = .ok after ∧
      after.running = false ∧ after.error = none ∧ after.memory.size = size := by
  have key : Evm.Logic.Hoare fork (Evm.Logic.At code message 0 [] .empty gas state substate .empty)
      fun evm => evm.running = false ∧ evm.error = none ∧ evm.memory.size = size := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact reach_mstore_stop (word := 2941312) (price := 16777186) hf message rfl rfl rfl rfl rfl
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) state substate
    · exact reach_mstore_stop (word := 2940224) (price := 16764878) hf message rfl rfl rfl rfl rfl
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) state substate
    · exact reach_mstore_stop (word := 2939456) (price := 16756193) hf message rfl rfl rfl rfl rfl
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) state substate
  subst hcode
  obtain ⟨after, reaches, stopped, rest⟩ := key _ (startFrame_at message state substate gas)
  exact ⟨after, Evm.Logic.runFrame_of_reaches reaches stopped within, stopped, rest⟩

/-- From Fusaka, a valid transaction steps within the fork-tight memory bound.

Before Glamsterdam, each frame has at most 2,939,488 bytes; from Glamsterdam, at most 2,940,256. -/
theorem processTransactionWith_inv_of_valid_memory {fork : Fork}
    -- The fork is Fusaka or later.
    (hfork : .fusaka ≤ fork)
    -- The invariant on the state recorded across the run.
    (inv : σ → Prop)
    -- The change that each event makes to the recorded state.
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    -- A step keeps `inv` from a frame within the sharpened fork memory bound.
    (keeps : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (evm : Evm fork Meter)
      result s, evm.memory.size ≤ (if fork < .glamsterdam then 2939488 else 2940256) →
      inv s → inv (f (.step evm result) s))
    -- The end of each child frame keeps `inv`.
    (ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
      inv (f (.ended child) s))
    -- The inputs of the run of the transaction.
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address)
    -- The change that the refund of the authorizations makes to the recorded state.
    (authorize : Nat → σ → σ)
    -- That change keeps `inv` at any refund.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- The transaction passes validation with `included.intrinsicGas`.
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
  refine processTransactionWith_inv_of_gasAtDepth (Nat.le_trans (by decide) hfork) inv f
    (fun evm result s held _ => keeps evm result s ?_) ends env block included tx
    precompiles {} authorize authorizes (executionGas_le_of_valid hfork valid) start run
  have paid := Nat.le_trans (memoryGasCost_le_framePotential evm)
    (Nat.le_trans held (gasAtDepth_anti _ (Nat.zero_le _)))
  change memoryGasCost evm.memory.size ≤ _ at paid
  by_cases hlt : fork < .glamsterdam
  · simp only [hlt, ↓reduceIte] at paid ⊢
    exact memorySize_le_of_gas_lt (by decide +kernel) paid
  · simp only [hlt, ↓reduceIte] at paid ⊢
    exact memorySize_le_of_gas_lt (by decide +kernel) paid

end EthLib.Execution.Transactions
