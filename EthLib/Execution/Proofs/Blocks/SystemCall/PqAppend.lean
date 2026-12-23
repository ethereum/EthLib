module

public import EthLib.Execution.Proofs.Blocks.SystemCall.PqRecords

/-!
# Proofs: appending a PQ registration after the verifier check

The EIP-8483 [validator][v] and [builder][b] contracts log the record without the signature.

[v]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#add-pq-registration-request
[b]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#builder-pq-registration-request-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.PqRegistrations

open EthLib.Base (Fork U256 byteAtOrZero_extract)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.PqRegistrationPredeploys (VALIDATOR_CODE BUILDER_CODE)
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.RequestQueue
open EthLib.Execution.Blocks.RequestQueue.AddPathCode (pushData_one)

/-- Both add paths end with the same 23 bytes except for two lengths. -/
private structure LogCode (code : ByteArray) (pc n : Nat) : Prop where
  fit : pc + 23 ≤ code.size
  bytes : ∀ i (h : pc + i < code.size), i < 23 → i ≠ 7 → i ≠ 13 →
    code[pc + i] = NatCode.natByte ADD_LOG_NUMBER 23 i
  -- CALLDATACOPY copies only the prefix before the signature.
  copy : pushData code (pc + 6) 1 = BitVec.ofNat 256 n
  -- LOG0 includes the caller too.
  size : pushData code (pc + 12) 1 = BitVec.ofNat 256 (20 + n)

/-- The validator log block copies the first 130 bytes. -/
private theorem validator_log : LogCode VALIDATOR_CODE 355 130 := by
  rw [validatorCode_eq_ofNat]
  exact {
    fit := by simp [NatCode.size_ofNat]
    bytes := fun i h hi h1 h2 =>
      getElem_of_holdsExcept (skip := [7, 13]) (by decide +kernel) h hi (by simp; omega)
    copy := by evm_code [validatorCodeNumber_eq]
    size := by evm_code [validatorCodeNumber_eq] }

/-- The builder log block copies the first 88 bytes. -/
private theorem builder_log : LogCode BUILDER_CODE 305 88 := by
  rw [builderCode_eq_ofNat]
  exact {
    fit := by simp [NatCode.size_ofNat]
    bytes := fun i h hi h1 h2 =>
      getElem_of_holdsExcept (skip := [7, 13]) (by decide +kernel) h hi (by simp; omega)
    copy := by evm_code [builderCodeNumber_eq]
    size := by evm_code [builderCodeNumber_eq] }

/-- The two writes replace the start of the verifier buffer with the record. -/
private theorem log_prefix {c : U256} {data memory : ByteArray} {n : Nat}
    -- The copy ends within the call data.
    (hn : 0 < n) (hsize : n ≤ data.size)
    -- The memory already covers the caller word and the whole record.
    (hw : 32 ≤ memory.size) (he : 20 + n ≤ memory.size) :
    -- LOG0 reads the caller and the exact prefix of the call data.
    memoryReadBytes (memoryWrite (memoryWrite memory 0 (wordBytes (bitwiseShl 96#256 c))) 20
      ⟨(bufferRead data 0 n).toArray⟩) 0 (20 + n) =
        (wordBytes c).extract 12 32 ++ data.extract 0 n := by
  rw [← memoryReadBytes_eq_bufferRead _ (by omega),
    show memoryReadBytes data 0 n = data.extract 0 n by simp [memoryReadBytes, Nat.ne_of_gt hn]]
  have h := holds_memoryWrite (memory := memory) (start := 0)
    (value := wordBytes (bitwiseShl 96#256 c)) (by rw [size_wordBytes]; omega)
  have hs : (memoryWrite memory 0 (wordBytes (bitwiseShl 96#256 c))).size = memory.size :=
    size_memoryWrite (by rw [size_wordBytes]; omega)
  -- The shift puts the caller in the first 20 bytes.
  have ha : Holds (memoryWrite memory 0 (wordBytes (bitwiseShl 96#256 c))) 0
      ((wordBytes c).extract 12 32) := by
    refine Holds.of_byteAtOrZero (by simp [hs, size_wordBytes]; omega) fun i hi => ?_
    simp only [ByteArray.size_extract, size_wordBytes] at hi
    rw [h.byteAtOrZero_eq (by rw [size_wordBytes]; omega),
      byteAtOrZero_wordBytes_shl c (by omega), byteAtOrZero_extract, size_wordBytes,
      ite_eq_left (by omega)]
  -- The copy keeps the caller and overwrites the remaining 12 bytes of that word.
  have hs' : (data.extract 0 n).size = n := by simp [Nat.min_eq_left hsize]
  have hf : 20 + (data.extract 0 n).size ≤
      (memoryWrite memory 0 (wordBytes (bitwiseShl 96#256 c))).size := by rw [hs, hs']; omega
  have hr := (ha.memoryWrite_of_disjoint hf (by simp [size_wordBytes])).append
    (by simpa [size_wordBytes] using holds_memoryWrite hf)
  have hh := hr.2
  rw [ByteArray.size_append, hs', ByteArray.size_extract, size_wordBytes] at hh
  exact hh

variable {message : Message .hegota} {memory returnData : ByteArray} {gas : Nat}
  {S : TransactionState} {ss : Substate}

set_option hygiene false in
/-- Run one opcode from the log block. -/
local macro "log_step" : tactic => `(tactic| evm_step [hc.bytes, hl, pushData_one, ne_eq,
  Nat.reduceEqDiff, not_false_eq_true, ADD_LOG_NUMBER, Nat.add_assoc])

set_option hygiene false in
/-- Run the PUSH1 of the copy or log length. -/
local macro "size_step" : tactic => `(tactic| evm_step [hc.bytes, hl, hc.copy, hc.size, ne_eq,
  Nat.reduceEqDiff, not_false_eq_true, ADD_LOG_NUMBER, Nat.add_assoc])

set_option hygiene false in
/-- Read a byte from the log block. -/
local macro "log_code" : tactic => `(tactic| evm_code [hc.bytes, hl, ne_eq, Nat.reduceEqDiff,
  not_false_eq_true, ADD_LOG_NUMBER, Nat.add_assoc])

/-- Both contracts log the record without topics and advance the tail by one. -/
private theorem spec_log {code : ByteArray} {pc n : Nat} {tail : U256}
    -- The bytecode has the log block at this position.
    (hc : LogCode code pc n)
    -- The call permits writes and CALLER.
    (hstatic : message.isStatic = false) (hpure : message.txEnv.pure = false)
    -- The contract account exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The record has at most 130 bytes after the caller, all present in the call data.
    (hn : 0 < n) (hn' : n ≤ 130) (hsize : n ≤ message.calldata.size)
    -- The verifier input already grew memory past the log.
    (hmem : 150 ≤ memory.size)
    -- The budget includes the final store at Hegotá prices.
    (hgas : 130000 ≤ gas) :
    -- Only the tail remains on the stack.
    Spec .hegota (At code message pc [tail] memory gas S ss returnData) fun evm =>
      -- The frame stops with no output.
      evm.error = none ∧ evm.output = .empty ∧
      -- The only write in this block is the increment of slot 3.
      WritesStorage message.currentTarget
        (setSlot (storageOf S message.currentTarget) 3 (tail + 1)) S evm.state ∧
      -- The log includes the caller and omits the signature.
      evm.substate.logs = ss.logs.push {
        address := message.currentTarget, topics := [],
        data := requestLog message.caller (message.calldata.extract 0 n) } := by
  have hfork : Fork.shapella ≤ .hegota := by decide
  have hl : ∀ i, i < 23 → pc + i < code.size := fun i _ => by have := hc.fit; omega
  rw [← Nat.add_zero pc]
  iterate 4 log_step
  have hex : extendMemory memory.size [(0, 32)] = ⟨0, 0⟩ :=
    extendMemory_of_le (by simp; omega)
  refine Triple.seq (mstore (by log_code) (by log_code) (by simp only [hex]; omega)) ?_
  rw [hex]
  dsimp only
  rw [memoryExtend_zero, show BitVec.toNat (0 : U256) = 0 from rfl]
  simp only [At.pc_add_add, Nat.reduceAdd]
  size_step
  log_step
  log_step
  have hlen : (BitVec.ofNat 256 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlog : (BitVec.ofNat 256 (20 + n)).toNat = 20 + n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hs : (memoryWrite memory 0
      (wordBytes (bitwiseShl 96#256 message.caller.toU256))).size = memory.size :=
    size_memoryWrite (by rw [size_wordBytes]; omega)
  have hex' : extendMemory memory.size [(20#256, BitVec.ofNat 256 n)] = ⟨0, 0⟩ :=
    extendMemory_of_le (by rw [hlen]; simp; omega)
  have hwc : wordCount n ≤ 5 := wordCount_le (by omega)
  refine Triple.seq (calldatacopy (by log_code) (by log_code)
    (by simp only [hs, hex', hlen]; omega)) ?_
  rw [hs, hex', hlen]
  dsimp only
  rw [memoryExtend_zero, show BitVec.toNat (0 : U256) = 0 from rfl,
    show (20#256 : U256).toNat = 20 from rfl]
  simp only [At.pc_add_add, Nat.reduceAdd]
  size_step
  log_step
  have hread := log_prefix (c := message.caller.toU256) hn hsize
    (by omega : 32 ≤ memory.size) (by omega)
  generalize hm : memoryWrite (memoryWrite memory 0
    (wordBytes (bitwiseShl 96#256 message.caller.toU256))) 20
    ⟨(bufferRead message.calldata 0 n).toArray⟩ = M at hread ⊢
  have hM : M.size = memory.size := by
    rw [← hm, size_memoryWrite (by rw [size_bufferRead, hs]; omega), hs]
  have hex'' : extendMemory M.size [(0, BitVec.ofNat 256 (20 + n))] = ⟨0, 0⟩ :=
    extendMemory_of_le (by rw [hlog]; simp; omega)
  refine Triple.seq (Logic.log (n := 0) (words := []) (rest := [tail]) rfl
    (by log_code) (by log_code) (by decide) hstatic (by
      simp only [hex'', logCost, GasCosts.OPCODE_LOG_BASE, GasCosts.OPCODE_LOG_DATA_PER_BYTE,
        GasCosts.OPCODE_LOG_TOPIC, hlog]
      omega)) ?_
  rw [hex'']
  dsimp only
  rw [memoryExtend_zero, hlog, show BitVec.toNat (0 : U256) = 0 from rfl, hread]
  simp only [logCost, GasCosts.OPCODE_LOG_BASE, GasCosts.OPCODE_LOG_DATA_PER_BYTE,
    GasCosts.OPCODE_LOG_TOPIC, Nat.add_zero, Fin.val_zero, Nat.mul_zero, At.pc_add_add,
    Nat.reduceAdd]
  iterate 3 log_step
  refine sstore_then (by decide) (by log_code) (by log_code) hstatic hacc
    (by rw [show storageGasScale .hegota = 5 by decide]; omega)
    fun S' hw _ g' ss' _ hl' => ?_
  refine Spec.consequence (stop (by log_code) (by log_code)) (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, -, hst, hss⟩
  rw [show add 1#256 tail = tail + 1 from BitVec.add_comm _ _] at hw
  exact ⟨by simpa using herr, hout, hst ▸ hw, hss ▸ hl'⟩

/-- Each ADD after the first write moves to the next slot. -/
private theorem increment (k : U256) : add 1#256 k = k + 1 :=
  BitVec.add_comm _ _

/-- Run one step in the builder contract. -/
local macro "builder_step" : tactic =>
  `(tactic| evm_step [builderCode_eq_ofNat, builderCodeNumber_eq])

/-- Read a byte in the builder contract. -/
local macro "builder_code" : tactic =>
  `(tactic| evm_code [builderCode_eq_ofNat, builderCodeNumber_eq])

/-- The builder code appends one request after the verifier test falls through. -/
theorem spec_append_builder
    -- The call is writable and can read the caller and storage.
    (hstatic : message.isStatic = false) (hpure : message.txEnv.pure = false)
    -- The contract account exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The input is a builder registration.
    (hsize : message.calldata.size = 2352)
    -- The memory covers the record.
    (hmem : 150 ≤ memory.size)
    -- This budget includes five stores at Hegotá prices.
    (hgas : 700000 ≤ gas) :
    -- The frame starts at the instruction after the rejecting branch.
    Spec .hegota (At BUILDER_CODE message 263 [] memory gas S ss returnData) fun evm =>
      -- The call stops with no error and returns no bytes.
      evm.error = none ∧ evm.output = .empty ∧
      -- The writes are the four record slots and the tail.
      WritesStorage message.currentTarget
        (builderAfterAdd message.caller message.calldata (storageOf S message.currentTarget))
        S evm.state ∧
      -- The anonymous log includes 88 bytes of call data after the address.
      evm.substate.logs = ss.logs.push {
        address := message.currentTarget, topics := [],
        data := requestLog message.caller (message.calldata.extract 0 88) } := by
  have hfork : Fork.shapella ≤ .hegota := by decide
  have hscale : storageGasScale .hegota = 5 := by decide
  -- Read the tail and store the caller at slot 4 + 4 * tail.
  builder_step
  refine sload_then (by decide) (by builder_code) (by builder_code) (by omega)
    hpure fun g0 ss0 hg0 hl0 => ?_
  iterate 7 builder_step
  refine sstore_then (by decide) (by builder_code) (by builder_code) hstatic hacc
    (by rw [hscale]; omega) fun S1 hw1 ha1 g1 ss1 hg1 hl1 => ?_
  rw [hscale] at hg1
  have hw1 := WritesStorage.trans (WritesStorage.recordStorageRead _ _ _ _) hw1
  -- Write two complete words, then the last 24 key bytes followed by eight zeros.
  iterate 5 builder_step
  refine sstore_then (by decide) (by builder_code) (by builder_code) hstatic ha1
    (by rw [hscale]; omega) fun S2 hw2 ha2 g2 ss2 hg2 hl2 => ?_
  rw [hscale] at hg2
  iterate 5 builder_step
  refine sstore_then (by decide) (by builder_code) (by builder_code) hstatic ha2
    (by rw [hscale]; omega) fun S3 hw3 ha3 g3 ss3 hg3 hl3 => ?_
  rw [hscale] at hg3
  iterate 9 builder_step
  refine sstore_then (by decide) (by builder_code) (by builder_code) hstatic ha3
    (by rw [hscale]; omega) fun S4 hw4 ha4 g4 ss4 hg4 hl4 => ?_
  rw [hscale] at hg4
  -- Log the record and advance the tail.
  refine Spec.consequence (spec_log builder_log hstatic hpure ha4 (by decide) (by decide)
    (by omega) hmem (by omega)) (fun _ h => h) ?_
  rintro evm ⟨herr, hout, hw, hlog⟩
  refine ⟨herr, hout, ?_, by rw [hlog, hl4, hl3, hl2, hl1, hl0]⟩
  rw [funext hw4.1, funext hw3.1, funext hw2.1, funext hw1.1] at hw
  simp only [storageOf_recordStorageRead, increment, BitVec.add_assoc, BitVec.reduceAdd] at hw
  exact hw1.trans (hw2.trans (hw3.trans (hw4.trans hw)))

/-- Run one step in the validator contract. -/
local macro "validator_step" : tactic =>
  `(tactic| evm_step [validatorCode_eq_ofNat, validatorCodeNumber_eq])

/-- Read a byte in the validator contract. -/
local macro "validator_code" : tactic =>
  `(tactic| evm_code [validatorCode_eq_ofNat, validatorCodeNumber_eq])

/-- The validator code appends one request after the verifier test falls through. -/
theorem spec_append_validator
    -- The call is writable and can read the caller and storage.
    (hstatic : message.isStatic = false) (hpure : message.txEnv.pure = false)
    -- The contract account exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The input is a validator registration.
    (hsize : message.calldata.size = 2394)
    -- The memory covers the record.
    (hmem : 150 ≤ memory.size)
    -- This budget includes six stores at Hegotá prices.
    (hgas : 700000 ≤ gas) :
    -- The frame starts at the instruction after the rejecting branch.
    Spec .hegota (At VALIDATOR_CODE message 279 [] memory gas S ss returnData) fun evm =>
      -- The call stops with no error and returns no bytes.
      evm.error = none ∧ evm.output = .empty ∧
      -- The writes are the five record slots and the tail.
      WritesStorage message.currentTarget
        (validatorAfterAdd message.caller message.calldata (storageOf S message.currentTarget))
        S evm.state ∧
      -- The anonymous log includes 130 bytes of call data after the address.
      evm.substate.logs = ss.logs.push {
        address := message.currentTarget, topics := [],
        data := requestLog message.caller (message.calldata.extract 0 130) } := by
  have hfork : Fork.shapella ≤ .hegota := by decide
  have hscale : storageGasScale .hegota = 5 := by decide
  -- Keep the two high bytes of the word at offset 128, then jump past the consolidation path.
  iterate 10 validator_step
  refine sload_then (by decide) (by validator_code) (by validator_code) (by omega)
    hpure fun g0 ss0 hg0 hl0 => ?_
  -- Pack the caller below the threshold at slot 4 + 5 * tail.
  iterate 9 validator_step
  refine sstore_then (by decide) (by validator_code) (by validator_code) hstatic hacc
    (by rw [hscale]; omega) fun S1 hw1 ha1 g1 ss1 hg1 hl1 => ?_
  rw [hscale] at hg1
  have hw1 := WritesStorage.trans (WritesStorage.recordStorageRead _ _ _ _) hw1
  -- Write the four words of the BLS key and PQ data.
  iterate 6 validator_step
  refine sstore_then (by decide) (by validator_code) (by validator_code) hstatic ha1
    (by rw [hscale]; omega) fun S2 hw2 ha2 g2 ss2 hg2 hl2 => ?_
  rw [hscale] at hg2
  iterate 5 validator_step
  refine sstore_then (by decide) (by validator_code) (by validator_code) hstatic ha2
    (by rw [hscale]; omega) fun S3 hw3 ha3 g3 ss3 hg3 hl3 => ?_
  rw [hscale] at hg3
  iterate 5 validator_step
  refine sstore_then (by decide) (by validator_code) (by validator_code) hstatic ha3
    (by rw [hscale]; omega) fun S4 hw4 ha4 g4 ss4 hg4 hl4 => ?_
  rw [hscale] at hg4
  iterate 5 validator_step
  refine sstore_then (by decide) (by validator_code) (by validator_code) hstatic ha4
    (by rw [hscale]; omega) fun S5 hw5 ha5 g5 ss5 hg5 hl5 => ?_
  rw [hscale] at hg5
  -- Log the record and advance the tail.
  refine Spec.consequence (spec_log validator_log hstatic hpure ha5 (by decide) (by decide)
    (by omega) hmem (by omega)) (fun _ h => h) ?_
  rintro evm ⟨herr, hout, hw, hlog⟩
  refine ⟨herr, hout, ?_, by rw [hlog, hl5, hl4, hl3, hl2, hl1, hl0]⟩
  rw [funext hw5.1, funext hw4.1, funext hw3.1, funext hw2.1, funext hw1.1] at hw
  simp only [storageOf_recordStorageRead, increment, BitVec.add_assoc, BitVec.reduceAdd] at hw
  exact hw1.trans (hw2.trans (hw3.trans (hw4.trans (hw5.trans hw))))

end EthLib.Execution.Blocks.PqRegistrations
