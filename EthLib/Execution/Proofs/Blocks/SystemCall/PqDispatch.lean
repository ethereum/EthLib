module

public import EthLib.Execution.Proofs.Blocks.SystemCall.PqResponse

/-!
# Proofs: entry to the EIP-8483 registration paths

The [validator][v] and [builder][b] contracts check the [fee][fee] before adding a request.

[fee]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#shared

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

local macro "validator_step" : tactic =>
  `(tactic| evm_step [validatorCode_eq_ofNat, validatorCodeNumber_eq])

local macro "builder_step" : tactic =>
  `(tactic| evm_step [builderCode_eq_ofNat, builderCodeNumber_eq])

local macro "validator_code" : tactic =>
  `(tactic| evm_code [validatorCode_eq_ofNat, validatorCodeNumber_eq])

local macro "builder_code" : tactic =>
  `(tactic| evm_code [builderCode_eq_ofNat, builderCodeNumber_eq])

/-- The state after the registration contract reads the inhibitor. -/
def checkedState (message : Message .hegota) (state : TransactionState) : TransactionState :=
  state.recordStorageRead message.currentTarget (U256.toBeBytes 0)

/-- The first instruction that prepares a proof, after dispatch and the entry checks. -/
def Dispatched (code : ByteArray) (message : Message .hegota) (pc gas : Nat)
    (state : TransactionState) (substate : Substate) (evm : Evm .hegota Nat) : Prop :=
  ∃ g ss, At code message pc [] .empty g (checkedState message state) ss .empty evm ∧
    gas ≤ g + 3000 ∧ g ≤ gas ∧ ss.logs = substate.logs

/-- Every user path checks the caller and inhibitor, then pushes the fixed fee. -/
private theorem validator_entry
    -- The caller takes the user path.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The frame may read the caller and the queue.
    (hpure : message.txEnv.pure = false)
    -- Slot zero holds no inhibitor.
    (hopen : storageOf state message.currentTarget 0 = 0)
    -- The budget covers a cold load and dispatch.
    (hgas : 3000 ≤ gas) :
    -- The fixed fee is on the stack at CALLDATASIZE.
    Hoare .hegota (At VALIDATOR_CODE message 0 [] .empty gas state substate .empty)
      fun evm => ∃ g ss,
        -- The entry spends at most 2500 gas, a cold load included, and leaves the logs alone.
        (gas ≤ g + 2500 ∧ g ≤ gas) ∧ ss.logs = substate.logs ∧
        -- Only the inhibitor has been read.
        At VALIDATOR_CODE message 75 [500000000000000#256] .empty g
          (checkedState message state) ss .empty evm := by
  have hfork : EthLib.Base.Fork.shapella ≤ .hegota := by decide
  validator_step
  validator_step
  validator_step
  rw [equal_SYSTEM_ADDRESS_of_ne hcaller]
  validator_step
  validator_step
  validator_step
  have hprice := sloadPrice_le (AccessKind.of (U256.toBeBytes 0)
    (substate.accessedStorageKeys.getD message.currentTarget ∅))
  refine Triple.seq (sload (by decide) (by validator_code) (by validator_code) rfl
    (Nat.le_trans hprice (by omega)) hpure) ?_
  unfold storageOf at hopen
  rw [hopen]
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  refine Triple.of_imp fun _ h => ⟨_, _, ⟨?_, ?_⟩, ?_, h⟩
  · omega
  · omega
  · rfl

/-- The validator contract reaches ISZERO with the first word of PQ data. -/
private theorem validator_prefix
    -- The caller takes the user path.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The frame may read the caller and the queue.
    (hpure : message.txEnv.pure = false)
    -- Slot zero holds no inhibitor.
    (hopen : storageOf state message.currentTarget 0 = 0)
    -- The value covers the fixed fee of 0.0005 ETH.
    (hfee : 500000000000000 ≤ message.value.toNat)
    -- The size selects registration.
    (hsize : message.calldata.size = 2394)
    -- Dispatch has at least 3000 gas.
    (hgas : 3000 ≤ gas) :
    -- From entry, the contract checks the caller, inhibitor, input length and fee.
    Hoare .hegota (At VALIDATOR_CODE message 0 [] .empty gas state substate .empty)
      fun evm => ∃ g ss,
        -- Dispatch spends at most 2900 gas and leaves the logs alone.
        (gas ≤ g + 2900 ∧ g ≤ gas) ∧ ss.logs = substate.logs ∧
        -- The loaded word is the consolidation marker test's only operand.
        At VALIDATOR_CODE message 117 [loadWord message.calldata 48 32] .empty g
          (checkedState message state) ss .empty evm := by
  have hfork : EthLib.Base.Fork.shapella ≤ .hegota := by decide
  refine Triple.seq (validator_entry hcaller hpure hopen hgas)
    (Triple.of_gas_logs fun g ss hg hl => ?_)
  validator_step
  rw [hsize]
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  validator_step
  rw [show lessThan message.value 500000000000000#256 = 0 from
    ite_eq_right (Nat.not_lt.mpr hfee)]
  validator_step
  validator_step
  -- CALLDATALOAD at byte 48 reads the first 32 bytes of the XMSS key.
  validator_step
  validator_step
  refine Triple.of_imp fun _ h => ⟨_, _, ⟨?_, ?_⟩, ?_, h⟩
  · omega
  · omega
  · exact hl

/-- Both validator paths test the same 32 bytes, starting at offset 48. -/
theorem word_zero_iff_prefix_zero_of_le {input : ByteArray} (h : 80 ≤ input.size) :
    loadWord input 48 32 = 0 ↔ input.extract 48 80 = wordBytes 0 := by
  have he : wordBytes (loadWord input 48 32) = input.extract 48 80 := by
    rw [wordBytes_loadWord_eq_bufferBytes, ← memoryReadBytes_eq_bufferBytes (by omega)]
    rfl
  rw [← he]
  refine ⟨fun hz => congrArg wordBytes hz, fun hz => ?_⟩
  simpa only [loadWord_wordBytes] using congrArg (fun bytes => loadWord bytes 0 32) hz

/-- On a full validator input the zero test reads exactly bytes 48 through 79. -/
theorem word_zero_iff_prefix_zero {input : ByteArray} (h : input.size = 2394) :
    loadWord input 48 32 = 0 ↔ input.extract 48 80 = wordBytes 0 :=
  word_zero_iff_prefix_zero_of_le (by omega)

/-- A validator registration reaches the proof check with the stack and memory empty. -/
theorem validator_dispatch
    -- The caller takes the user path.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The frame may read the caller and the queue.
    (hpure : message.txEnv.pure = false)
    -- Slot zero holds no inhibitor.
    (hopen : storageOf state message.currentTarget 0 = 0)
    -- The value covers the fixed fee of 0.0005 ETH.
    (hfee : 500000000000000 ≤ message.value.toNat)
    -- The size selects registration.
    (hsize : message.calldata.size = 2394)
    -- The first word of the PQ data differs from the consolidation marker.
    (hprefix : loadWord message.calldata 48 32 ≠ 0)
    -- Dispatch has at least 3000 gas.
    (hgas : 3000 ≤ gas) :
    -- From entry, the code reaches the PUSH32 of the domain.
    Hoare .hegota (At VALIDATOR_CODE message 0 [] .empty gas state substate .empty)
      (Dispatched VALIDATOR_CODE message 122 gas state substate) := by
  have hfork : EthLib.Base.Fork.shapella ≤ .hegota := by decide
  refine Triple.seq (validator_prefix hcaller hpure hopen hfee hsize hgas)
    (Triple.of_gas_logs fun g ss hg hl => ?_)
  validator_step
  rw [show isZero (loadWord message.calldata 48 32) = 0 from ite_eq_right hprefix]
  validator_step
  validator_step
  exact Triple.of_imp fun _ h => ⟨_, _, h, by omega, by omega, hl⟩

/-- The common failure block at byte 566 returns an empty revert. -/
private theorem validator_revert (hgas : 5 ≤ gas) :
    Spec .hegota (At VALIDATOR_CODE message 566 [] .empty gas state substate .empty)
      (Rejected state substate) := by
  have hfork : EthLib.Base.Fork.shapella ≤ .hegota := by decide
  iterate 3 validator_step
  refine Spec.consequence (revert (by decide) (by validator_code) (by validator_code)
    (by rw [extendMemory_of_length_eq_zero]; exact Nat.zero_le _)) (fun _ p => p) ?_
  rintro evm ⟨-, herr, hout, -, hst, hss⟩
  exact ⟨herr, hout, hst, by rw [hss]⟩

/-- A full validator registration with the consolidation marker reverts before verification. -/
theorem validator_zero_prefix
    -- The caller takes the user path.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The frame may read the caller and the queue.
    (hpure : message.txEnv.pure = false)
    -- Slot zero holds no inhibitor.
    (hopen : storageOf state message.currentTarget 0 = 0)
    -- The value covers the fixed fee of 0.0005 ETH.
    (hfee : 500000000000000 ≤ message.value.toNat)
    -- The size selects registration.
    (hsize : message.calldata.size = 2394)
    -- The first word of the PQ data equals the consolidation marker.
    (hprefix : loadWord message.calldata 48 32 = 0)
    -- Dispatch has at least 3000 gas.
    (hgas : 3000 ≤ gas) :
    -- The call reverts with no log and only the inhibitor read.
    Spec .hegota (At VALIDATOR_CODE message 0 [] .empty gas state substate .empty)
      (Rejected (checkedState message state) substate) := by
  have hfork : EthLib.Base.Fork.shapella ≤ .hegota := by decide
  refine Spec.seq (validator_prefix hcaller hpure hopen hfee hsize hgas)
    (Triple.of_gas_logs fun g ss hg hl => ?_)
  rw [hprefix]
  -- ISZERO selects the common revert block at byte 566.
  iterate 3 validator_step
  refine Spec.consequence (validator_revert (by omega)) (fun _ p => p) ?_
  rintro evm ⟨herr, hout, hst, logs⟩
  exact ⟨herr, hout, hst, logs.trans hl⟩

/-- A 128-byte validator request either reverts or reaches the enqueue block with threshold zero. -/
theorem validator_consolidation_dispatch {Q : Evm .hegota Nat → Prop}
    -- An ordinary caller can read the queue.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS) (hpure : message.txEnv.pure = false)
    -- Slot zero holds no inhibitor.
    (hopen : storageOf state message.currentTarget 0 = 0)
    -- The size selects consolidation.
    (hsize : message.calldata.size = 128)
    -- Dispatch and either revert fit in this budget.
    (hgas : 3000 ≤ gas)
    -- A paid request with a zero marker skips the verifier.
    (yes : 500000000000000 ≤ message.value.toNat →
      message.calldata.extract 48 80 = wordBytes 0 →
      ∀ g ss, gas ≤ g + 3000 → ss.logs = substate.logs →
      Spec .hegota (At VALIDATOR_CODE message 307 [0] .empty g
        (checkedState message state) ss .empty) Q)
    -- Either failed check gives an empty revert.
    (no : message.value.toNat < 500000000000000 ∨
      message.calldata.extract 48 80 ≠ wordBytes 0 →
      ∀ evm, Rejected (checkedState message state) substate evm → Q evm) :
    -- From byte zero the frame stops in one of the two outcomes.
    Spec .hegota (At VALIDATOR_CODE message 0 [] .empty gas state substate .empty) Q := by
  have hfork : EthLib.Base.Fork.shapella ≤ .hegota := by decide
  refine Spec.seq (validator_entry hcaller hpure hopen hgas)
    (Triple.of_gas_logs fun g ss hg hl => ?_)
  -- The first size check falls through, the second jumps to byte 292.
  validator_step
  rw [hsize]
  iterate 5 validator_step
  rw [hsize]
  iterate 7 validator_step
  by_cases fee : message.value.toNat < 500000000000000
  · rw [show lessThan message.value 500000000000000#256 = 1 from ite_eq_left fee]
    iterate 2 validator_step
    refine Spec.consequence (validator_revert (by omega)) (fun _ p => p) ?_
    rintro evm ⟨err, out, st, logs⟩
    exact no (.inl fee) evm ⟨err, out, st, logs.trans hl⟩
  rw [show lessThan message.value 500000000000000#256 = 0 from ite_eq_right fee]
  -- CALLDATALOAD reads exactly bytes 48 through 79.
  iterate 5 validator_step
  have marker := word_zero_iff_prefix_zero_of_le (input := message.calldata) (by omega)
  by_cases zero : loadWord message.calldata 48 32 = 0
  · rw [zero]
    -- PUSH0 supplies the threshold that a full registration reads from offset 128.
    iterate 2 validator_step
    exact yes (Nat.le_of_not_lt fee) (marker.mp zero) _ _ (by omega) hl
  · refine Triple.seq (jumpi_taken (by validator_code) (by validator_code) (by omega) zero
      (by evm_dest [validatorCode_eq_ofNat, validatorCodeNumber_eq])) ?_
    evm_tidy
    refine Spec.consequence (validator_revert (by omega)) (fun _ p => p) ?_
    rintro evm ⟨err, out, st, logs⟩
    exact no (.inr (mt marker.mpr zero)) evm ⟨err, out, st, logs.trans hl⟩

/-- A builder registration reaches the proof check with the stack and memory empty. -/
theorem builder_dispatch
    -- The caller takes the user path.
    (hcaller : message.caller ≠ SYSTEM_ADDRESS)
    -- The frame may read the caller and the queue.
    (hpure : message.txEnv.pure = false)
    -- Slot zero holds no inhibitor.
    (hopen : storageOf state message.currentTarget 0 = 0)
    -- The value covers the fixed fee of 0.0005 ETH.
    (hfee : 500000000000000 ≤ message.value.toNat)
    -- The size selects registration.
    (hsize : message.calldata.size = 2352)
    -- Dispatch has at least 3000 gas.
    (hgas : 3000 ≤ gas) :
    -- From entry, the code reaches the PUSH32 of the domain.
    Hoare .hegota (At BUILDER_CODE message 0 [] .empty gas state substate .empty)
      (Dispatched BUILDER_CODE message 106 gas state substate) := by
  have hfork : EthLib.Base.Fork.shapella ≤ .hegota := by decide
  builder_step
  builder_step
  builder_step
  rw [equal_SYSTEM_ADDRESS_of_ne hcaller]
  builder_step
  builder_step
  builder_step
  have hprice := sloadPrice_le (AccessKind.of (U256.toBeBytes 0)
    (substate.accessedStorageKeys.getD message.currentTarget ∅))
  refine Triple.seq (sload (by decide) (by builder_code) (by builder_code) rfl
    (Nat.le_trans hprice (by omega)) hpure) ?_
  unfold storageOf at hopen
  rw [hopen]
  builder_step
  builder_step
  builder_step
  builder_step
  -- CALLDATASIZE selects the registration branch before the fee query.
  builder_step
  builder_step
  rw [hsize]
  builder_step
  builder_step
  builder_step
  builder_step
  builder_step
  builder_step
  builder_step
  rw [show lessThan message.value 500000000000000#256 = 0 from
    ite_eq_right (Nat.not_lt.mpr hfee)]
  builder_step
  builder_step
  exact Triple.of_imp fun _ h => ⟨_, _, h, by omega, by omega, rfl⟩

end EthLib.Execution.Blocks.PqRegistrations
