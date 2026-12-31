module

public import EthLib.Execution.Proofs.Blocks.SystemCall.PqRegistrations
public import EthLib.Execution.Proofs.Evm.Logic.Known

/-!
# Proofs: the EIP-8483 verifier response

The [validator][v] and [builder][b] contracts test the status, length and returned word.

[v]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#add-pq-registration-request
[b]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#builder-pq-registration-request-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.PqRegistrations

open EthLib.Base (U256 Address)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.PqRegistrationPredeploys (VALIDATOR_CODE BUILDER_CODE)
open EthLib.Execution.Blocks.SystemContract

variable {message : Message .hegota} {state : TransactionState} {substate : Substate}
  {gas : Nat}

variable {child : Evm .hegota Nat} {mem : ByteArray} {Q : Evm .hegota Nat → Prop}

/-- A successful static call that returned exactly the 32-byte word one, under any gas meter. -/
def Accepted {Meter : Type} (child : Evm .hegota Meter) : Prop :=
  child.error = none ∧ child.output.size = 32 ∧ child.output = wordBytes 1

/-- The output area after STATICCALL copies at most one word. -/
def replyMemory (mem output : ByteArray) : ByteArray :=
  memoryWrite mem 0 (output.extract 0 (min 32 output.size))

/-- The call fits its output area in the memory already grown for its input. -/
theorem size_replyMemory (hmem : mem.size = 2624) (output : ByteArray) :
    (replyMemory mem output).size = 2624 := by
  unfold replyMemory
  rw [size_memoryWrite (by simp only [ByteArray.size_extract]; omega), hmem]

/-- The word that JUMPI tests after the verifier call. -/
def failureWord (child : Evm .hegota Nat) (memory : ByteArray) : U256 :=
  -- MLOAD must read 1.
  bitwiseOr (bitwiseXor 1 (loadWord (memoryReadBytes memory 0 32) 0 32))
    -- RETURNDATASIZE must read 32.
    (bitwiseOr (bitwiseXor 32 (BitVec.ofNat 256 child.output.size))
      -- STATICCALL must have pushed 1.
      (isZero (if child.error.isNone then 1 else 0)))

/-- The jump falls through exactly on success with the single word one. -/
theorem failureWord_eq_zero_iff (hmem : mem.size = 2624) (hsize : child.output.size < 2 ^ 256) :
    failureWord child (replyMemory mem child.output) = 0#256 ↔ Accepted child := by
  have len : (32 : U256) = BitVec.ofNat 256 child.output.size ↔ child.output.size = 32 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsize]
    exact eq_comm
  have flag : isZero (if child.error.isNone then 1 else 0) = 0#256 ↔ child.error = none := by
    cases child.error <;> simp [isZero]
  unfold failureWord bitwiseOr bitwiseXor
  rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff,
    BitVec.xor_eq_zero_iff, len, flag]
  by_cases h : child.output.size = 32
  · -- Only this length lets us replace the entire output word by the return data.
    have read : memoryReadBytes (replyMemory mem child.output) 0 32 = child.output := by
      unfold replyMemory
      have he : child.output.extract 0 (min 32 child.output.size) = child.output := by
        rw [Nat.min_eq_right (Nat.le_of_eq h), ByteArray.extract_zero_size]
      rw [he, ← h]
      exact memoryReadBytes_memoryWrite (by omega)
    rw [read]
    have word : (1 : U256) = loadWord child.output 0 32 ↔ child.output = wordBytes 1 := by
      constructor
      · intro hw
        rw [← memoryReadBytes_of_size h, ← wordBytes_loadWord (Nat.le_of_eq h.symm), ← hw]
      · intro hw
        rw [hw, loadWord_wordBytes]
    rw [word]
    simp only [Accepted, h, true_and, and_comm]
  · simp [h, Accepted]

/-- The empty revert leaves the caller's logs and the state at the test in place. -/
def Rejected (state : TransactionState) (substate : Substate) (evm : Evm .hegota Nat) : Prop :=
  evm.error = some .revert ∧ evm.output = .empty ∧ evm.state = state ∧
    evm.substate.logs = substate.logs

local macro "validator_step" : tactic =>
  `(tactic| evm_stepG [validatorCode_eq_ofNat, validatorCodeNumber_eq])

local macro "builder_step" : tactic =>
  `(tactic| evm_stepG [builderCode_eq_ofNat, builderCodeNumber_eq])

local macro "validator_code" : tactic =>
  `(tactic| evm_code [validatorCode_eq_ofNat, validatorCodeNumber_eq])

local macro "builder_code" : tactic =>
  `(tactic| evm_code [builderCode_eq_ofNat, builderCodeNumber_eq])

/-- The response check either reaches the queue writes or stops with an empty revert. -/
private def Tested (code : ByteArray) (pc : Nat) (message : Message .hegota)
    (mem : ByteArray) (gas : Nat) (state : TransactionState) (substate : Substate)
    (child evm : Evm .hegota Nat) : Prop :=
  (Accepted child ∧ ∃ g, gas ≤ g + 100 ∧
    At code message pc [] (replyMemory mem child.output) g state substate child.output evm) ∨
  (¬ Accepted child ∧ evm.running = false ∧ Rejected state substate evm ∧ evm.gas + 46 = gas)

/-- Only the accepting branch needs further steps, under either relation on steps. -/
private theorem after_test {code : ByteArray} {pc : Nat}
    {S : Evm .hegota Nat → Evm .hegota Nat → Prop}
    -- A passing response continues with the writes.
    (yes : Accepted child → ∀ g, gas ≤ g + 100 →
      Triple S (At code message pc [] (replyMemory mem child.output) g state substate child.output)
        fun evm => evm.running = false ∧ Q evm)
    -- A failed response has already reverted.
    (no : ¬ Accepted child → ∀ evm, Rejected state substate evm →
      evm.gas + 46 = gas → Q evm) :
    -- In both cases the run stops and meets `Q`.
    Triple S (Tested code pc message mem gas state substate child)
      fun evm => evm.running = false ∧ Q evm := by
  rintro evm (⟨ok, g, hg, atWrite⟩ | ⟨bad, stop, reject, cost⟩)
  · exact yes ok g hg evm atWrite
  · exact ⟨evm, .refl _, stop, no bad evm reject cost⟩

/-- From the return of STATICCALL, the validator checks reach the writes or revert. -/
private theorem validator_test
    -- Memory grew for the 2596-byte input.
    (hmem : mem.size = 2624)
    -- The return length fits RETURNDATASIZE.
    (hsize : child.output.size < 2 ^ 256)
    -- The caller can pay for the checks and a revert.
    (hgas : 100 ≤ gas) :
    -- From the return of STATICCALL, the checks reach the writes or revert.
    HoareG .hegota (At VALIDATOR_CODE message 263 [if child.error.isNone then 1 else 0]
      (replyMemory mem child.output) gas state substate child.output)
      (Tested VALIDATOR_CODE 279 message mem gas state substate child) := by
  have hfork : EthLib.Base.Fork.shapella ≤ .hegota := by decide
  validator_step
  refine Triple.seq (returndatasizeG (by decide) (by validator_code) (by validator_code)
    (by omega) (by evm_room)) ?_
  validator_step
  validator_step
  validator_step
  validator_step
  have he : extendMemory (replyMemory mem child.output).size [(0, 32)] =
      { cost := 0, expandBy := 0 } := by
    rw [size_replyMemory hmem]
    decide
  refine Triple.seq (mloadG (by validator_code) (by validator_code) (by rw [he]; dsimp; omega)) ?_
  rw [he]
  dsimp only
  rw [memoryExtend_zero]
  validator_step
  validator_step
  validator_step
  validator_step
  by_cases h : Accepted child
  · have hz := (failureWord_eq_zero_iff hmem hsize).mpr h
    refine Triple.seq (jumpi_of_eq_zeroG (by validator_code) (by validator_code)
      (by omega) hz) ?_
    exact Triple.of_imp fun _ atWrite => .inl ⟨h, _, by omega, atWrite⟩
  · have hn := mt (failureWord_eq_zero_iff hmem hsize).mp h
    refine Triple.seq (jumpi_takenG (by validator_code) (by validator_code) (by omega) hn
      (by evm_dest [validatorCode_eq_ofNat, validatorCodeNumber_eq])) ?_
    evm_tidy
    validator_step
    validator_step
    validator_step
    refine Triple.consequence (revertG (by decide) (by validator_code) (by validator_code)
      (by rw [extendMemory_of_length_eq_zero]; exact Nat.zero_le _)) (fun _ p => p) ?_
    rintro evm ⟨stop, -, herr, hout, hg, hst, hss⟩
    -- The checks, taken jump and empty revert together spend 46 gas.
    refine .inr ⟨h, stop, ⟨herr, hout, hst, by rw [hss]⟩, ?_⟩
    rw [extendMemory_of_length_eq_zero] at hg
    dsimp only at hg
    omega

/-- With gas-monotone continuations, the validator response check meets the postcondition. -/
theorem validator_responseG
    -- Memory grew for the 2596-byte input.
    (hmem : mem.size = 2624)
    -- The return length fits RETURNDATASIZE.
    (hsize : child.output.size < 2 ^ 256)
    -- The caller can pay for the checks and a revert.
    (hgas : 100 ≤ gas)
    -- On acceptance, continue with the registration.
    (yes : Accepted child → ∀ g, gas ≤ g + 100 →
      SpecG .hegota (At VALIDATOR_CODE message 279 [] (replyMemory mem child.output) g
        state substate child.output) Q)
    -- On rejection, stop with an empty revert.
    (no : ¬ Accepted child → ∀ evm, Rejected state substate evm →
      evm.gas + 46 = gas → Q evm) :
    -- The run from the instruction after STATICCALL satisfies the postcondition.
    SpecG .hegota (At VALIDATOR_CODE message 263 [if child.error.isNone then 1 else 0]
      (replyMemory mem child.output) gas state substate child.output) Q :=
  Triple.seq (validator_test hmem hsize hgas) (after_test yes no)

/-- Only a successful proof reaches the validator queue writes. -/
theorem validator_response
    -- Memory grew for the 2596-byte input.
    (hmem : mem.size = 2624)
    -- The return length fits RETURNDATASIZE.
    (hsize : child.output.size < 2 ^ 256)
    -- The caller can pay for the checks and a revert.
    (hgas : 100 ≤ gas)
    -- On acceptance, continue with the registration.
    (yes : Accepted child → ∀ g, gas ≤ g + 100 →
      Spec .hegota (At VALIDATOR_CODE message 279 [] (replyMemory mem child.output) g
        state substate child.output) Q)
    -- On rejection, stop with an empty revert.
    (no : ¬ Accepted child → ∀ evm, Rejected state substate evm →
      evm.gas + 46 = gas → Q evm) :
    -- The run from the instruction after STATICCALL satisfies the postcondition.
    Spec .hegota (At VALIDATOR_CODE message 263 [if child.error.isNone then 1 else 0]
      (replyMemory mem child.output) gas state substate child.output) Q :=
  Triple.seq (validator_test hmem hsize hgas).toHoare (after_test yes no)

/-- From the return of STATICCALL, the builder checks reach the writes or revert. -/
private theorem builder_test
    -- Memory grew for the 2596-byte input.
    (hmem : mem.size = 2624)
    -- The return length fits RETURNDATASIZE.
    (hsize : child.output.size < 2 ^ 256)
    -- The caller can pay for the checks and a revert.
    (hgas : 100 ≤ gas) :
    -- From the return of STATICCALL, the checks reach the writes or revert.
    HoareG .hegota (At BUILDER_CODE message 247 [if child.error.isNone then 1 else 0]
      (replyMemory mem child.output) gas state substate child.output)
      (Tested BUILDER_CODE 263 message mem gas state substate child) := by
  have hfork : EthLib.Base.Fork.shapella ≤ .hegota := by decide
  builder_step
  refine Triple.seq (returndatasizeG (by decide) (by builder_code) (by builder_code)
    (by omega) (by evm_room)) ?_
  builder_step
  builder_step
  builder_step
  builder_step
  have he : extendMemory (replyMemory mem child.output).size [(0, 32)] =
      { cost := 0, expandBy := 0 } := by
    rw [size_replyMemory hmem]
    decide
  refine Triple.seq (mloadG (by builder_code) (by builder_code) (by rw [he]; dsimp; omega)) ?_
  rw [he]
  dsimp only
  rw [memoryExtend_zero]
  builder_step
  builder_step
  builder_step
  builder_step
  by_cases h : Accepted child
  · have hz := (failureWord_eq_zero_iff hmem hsize).mpr h
    refine Triple.seq (jumpi_of_eq_zeroG (by builder_code) (by builder_code)
      (by omega) hz) ?_
    exact Triple.of_imp fun _ atWrite => .inl ⟨h, _, by omega, atWrite⟩
  · have hn := mt (failureWord_eq_zero_iff hmem hsize).mp h
    refine Triple.seq (jumpi_takenG (by builder_code) (by builder_code) (by omega) hn
      (by evm_dest [builderCode_eq_ofNat, builderCodeNumber_eq])) ?_
    evm_tidy
    builder_step
    builder_step
    builder_step
    refine Triple.consequence (revertG (by decide) (by builder_code) (by builder_code)
      (by rw [extendMemory_of_length_eq_zero]; exact Nat.zero_le _)) (fun _ p => p) ?_
    rintro evm ⟨stop, -, herr, hout, hg, hst, hss⟩
    -- The checks, taken jump and empty revert together spend 46 gas.
    refine .inr ⟨h, stop, ⟨herr, hout, hst, by rw [hss]⟩, ?_⟩
    rw [extendMemory_of_length_eq_zero] at hg
    dsimp only at hg
    omega

/-- With gas-monotone continuations, the builder response check meets the postcondition. -/
theorem builder_responseG
    -- Memory grew for the 2596-byte input.
    (hmem : mem.size = 2624)
    -- The return length fits RETURNDATASIZE.
    (hsize : child.output.size < 2 ^ 256)
    -- The caller can pay for the checks and a revert.
    (hgas : 100 ≤ gas)
    -- On acceptance, continue with the registration.
    (yes : Accepted child → ∀ g, gas ≤ g + 100 →
      SpecG .hegota (At BUILDER_CODE message 263 [] (replyMemory mem child.output) g
        state substate child.output) Q)
    -- On rejection, stop with an empty revert.
    (no : ¬ Accepted child → ∀ evm, Rejected state substate evm →
      evm.gas + 46 = gas → Q evm) :
    -- The run from the instruction after STATICCALL satisfies the postcondition.
    SpecG .hegota (At BUILDER_CODE message 247 [if child.error.isNone then 1 else 0]
      (replyMemory mem child.output) gas state substate child.output) Q :=
  Triple.seq (builder_test hmem hsize hgas) (after_test yes no)

/-- Only a successful proof reaches the builder queue writes. -/
theorem builder_response
    -- Memory grew for the 2596-byte input.
    (hmem : mem.size = 2624)
    -- The return length fits RETURNDATASIZE.
    (hsize : child.output.size < 2 ^ 256)
    -- The caller can pay for the checks and a revert.
    (hgas : 100 ≤ gas)
    -- On acceptance, continue with the registration.
    (yes : Accepted child → ∀ g, gas ≤ g + 100 →
      Spec .hegota (At BUILDER_CODE message 263 [] (replyMemory mem child.output) g
        state substate child.output) Q)
    -- On rejection, stop with an empty revert.
    (no : ¬ Accepted child → ∀ evm, Rejected state substate evm →
      evm.gas + 46 = gas → Q evm) :
    -- The run from the instruction after STATICCALL satisfies the postcondition.
    Spec .hegota (At BUILDER_CODE message 247 [if child.error.isNone then 1 else 0]
      (replyMemory mem child.output) gas state substate child.output) Q :=
  Triple.seq (builder_test hmem hsize hgas).toHoare (after_test yes no)

end EthLib.Execution.Blocks.PqRegistrations
