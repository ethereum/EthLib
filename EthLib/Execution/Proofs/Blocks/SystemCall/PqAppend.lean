module

public import EthLib.Execution.Proofs.Blocks.SystemCall.PqRecords

/-!
# Proofs: appending an EIP-8483 request

The EIP-8483 [validator][v] and [builder][b] contracts log the record without the signature.

A validator consolidation logs its 128 bytes and two zero threshold bytes.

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

/-- Growing memory for the copy preserves the caller written by MSTORE. -/
private theorem log_prefix {c : U256} {data memory : ByteArray} {n extra : Nat}
    -- The first expansion covers the caller word and the second covers the whole record.
    (hw : 32 ≤ memory.size) (he : 20 + n ≤ memory.size + extra) :
    -- LOG0 reads the caller and the copy, including zeros past the end of calldata.
    memoryReadBytes (memoryWrite
      (memoryExtend (memoryWrite memory 0 (wordBytes (bitwiseShl 96#256 c))) extra) 20
      ⟨(bufferRead data 0 n).toArray⟩) 0 (20 + n) =
        (wordBytes c).extract 12 32 ++ bufferBytes data 0 n := by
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
  rw [← bufferBytes_eq]
  have hf : 20 + (bufferBytes data 0 n).size ≤
      (memoryExtend (memoryWrite memory 0 (wordBytes (bitwiseShl 96#256 c))) extra).size := by
    rw [size_memoryExtend, hs, size_bufferBytes]
    exact he
  have hr := ((ha.memoryExtend extra).memoryWrite_of_disjoint hf (by simp [size_wordBytes])).append
    (by simpa [size_wordBytes] using holds_memoryWrite hf)
  have hh := hr.2
  rw [ByteArray.size_append, size_bufferBytes, ByteArray.size_extract, size_wordBytes] at hh
  exact hh

variable {message : Message .hegota} {memory returnData : ByteArray} {gas : Nat}
  {S : TransactionState} {ss : Substate}

set_option hygiene false in
/-- Run one opcode from the log block. -/
local macro "log_step" : tactic => `(tactic| evm_stepG [hc.bytes, hl, pushData_one, ne_eq,
  Nat.reduceEqDiff, not_false_eq_true, ADD_LOG_NUMBER, Nat.add_assoc])

set_option hygiene false in
/-- Run the PUSH1 of the copy or log length. -/
local macro "size_step" : tactic => `(tactic| evm_stepG [hc.bytes, hl, hc.copy, hc.size, ne_eq,
  Nat.reduceEqDiff, not_false_eq_true, ADD_LOG_NUMBER, Nat.add_assoc])

set_option hygiene false in
/-- Read a byte from the log block. -/
local macro "log_code" : tactic => `(tactic| evm_code [hc.bytes, hl, ne_eq, Nat.reduceEqDiff,
  not_false_eq_true, ADD_LOG_NUMBER, Nat.add_assoc])

/-- Only a consolidation needs new memory for the log, first one word and then four more. -/
private theorem log_growth {size n : Nat}
    -- The copy has at most 130 bytes.
    (hn : n ≤ 130)
    -- Memory already covers the log, or a consolidation starts with empty memory.
    (hmem : 150 ≤ size ∨ size = 0 ∧ n = 130) :
    -- MSTORE of the caller grows memory by `x` bytes for `a` gas.
    ∃ a b x y, extendMemory size [(0, 32)] = { cost := a, expandBy := x } ∧
      -- CALLDATACOPY then grows it by `y` bytes for `b` gas.
      extendMemory (size + x) [(20#256, BitVec.ofNat 256 n)] =
        { cost := b, expandBy := y } ∧
      -- The two expansions cover the caller word and the record.
      32 ≤ size + x ∧ 20 + n ≤ size + x + y ∧
      -- Both cost at most 15 gas.
      a + b ≤ 15 := by
  rcases hmem with h | ⟨rfl, rfl⟩
  · refine ⟨0, 0, 0, 0, extendMemory_of_le (by simp; omega), extendMemory_of_le ?_,
      by omega, by omega, by decide⟩
    simp only [BitVec.toNat_ofNat, show (20#256).toNat = 20 from rfl,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 256)]
    omega
  · exact ⟨3, 12, 32, 128, by decide, by decide, by decide, by decide, by decide⟩

/-- A registration supplies all its log bytes in calldata. -/
private theorem copy_prefix {input : ByteArray} {n : Nat} (hn : 0 < n) (h : n ≤ input.size) :
    bufferBytes input 0 n = input.extract 0 n := by
  rw [← memoryReadBytes_eq_bufferBytes (by omega)]
  simp [memoryReadBytes, Nat.ne_of_gt hn]

/-- The read of the tail costs at most 2,100 gas and preserves the logs. -/
private theorem read_tail {code : ByteArray} {pc : Nat} {key : U256} {rest : List U256}
    -- The instruction at this position is SLOAD.
    {Q : Evm .hegota Nat → Prop} (hlt : pc < code.size) (hbyte : code[pc] = 0x54)
    -- The frame can afford a cold read and may read storage.
    (hgas : 2100 ≤ gas) (hpure : message.txEnv.pure = false)
    -- The continuation uses the price bound and the unchanged logs.
    (next : ∀ g sub, gas ≤ g + 2100 → sub.logs = ss.logs →
      SpecG .hegota (At code message (pc + 1) (storageOf S message.currentTarget key :: rest)
        memory g (S.recordStorageRead message.currentTarget (U256.toBeBytes key)) sub returnData)
        Q) :
    -- Start at the read with the slot on top.
    SpecG .hegota (At code message pc (key :: rest) memory gas S ss returnData) Q := by
  refine Triple.seq (sloadG (by decide) hlt hbyte rfl (Nat.le_trans (sloadPrice_le _) hgas)
    hpure) ?_
  exact next _ _ (by split <;> omega) rfl

/-- After a store, continue with the new slot and the logs from before the store. -/
private theorem write_slot {code : ByteArray} {pc : Nat} {key new : U256} {rest : List U256}
    -- The instruction at this position is SSTORE.
    {Q : Evm .hegota Nat → Prop} (hlt : pc < code.size) (hbyte : code[pc] = 0x55)
    -- The call permits writes.
    (hstatic : message.isStatic = false)
    -- The account exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The counter covers even a fresh slot.
    (hgas : 25000 * storageGasScale .hegota ≤ gas)
    -- The continuation uses the new storage, price bound and unchanged logs.
    (next : ∀ S', WritesStorage message.currentTarget
        (setSlot (storageOf S message.currentTarget) key new) S S' →
      (S'.getAccountOptional message.currentTarget).isSome = true → ∀ g sub,
      gas ≤ g + 22100 * storageGasScale .hegota → sub.logs = ss.logs →
      SpecG .hegota (At code message (pc + 1) rest memory g S' sub returnData) Q) :
    -- Start at the write with the slot and its value on top.
    SpecG .hegota (At code message pc (key :: new :: rest) memory gas S ss returnData) Q := by
  obtain ⟨S', hw, -, -, h⟩ := sstore_writesG (rest := rest) (memory := memory)
    (substate := ss) (returnData := returnData) (by decide) hlt hbyte hstatic hacc hgas
  exact Triple.seq h (Triple.of_gas_logs fun g sub hg hl =>
    next S' hw (by rw [hw.2.2.1]; exact hacc) g sub hg hl)

/-- Both contracts log the record without topics and advance the tail by one. -/
private theorem spec_log {code payload : ByteArray} {pc n : Nat} {tail : U256}
    -- The bytecode has the log block at this position.
    (hc : LogCode code pc n)
    -- The call permits writes and CALLER.
    (hstatic : message.isStatic = false) (hpure : message.txEnv.pure = false)
    -- The contract account exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The copy reads the payload with zero padding.
    (hn : n ≤ 130) (hcopy : bufferBytes message.calldata 0 n = payload)
    -- The verifier input already covers the log, or a consolidation starts with empty memory.
    (hmem : 150 ≤ memory.size ∨ memory.size = 0 ∧ n = 130)
    -- The budget includes the final store at Hegotá prices.
    (hgas : 130000 ≤ gas) :
    -- Only the tail remains on the stack.
    SpecG .hegota (At code message pc [tail] memory gas S ss returnData) fun evm =>
      -- The frame stops with no output.
      evm.error = none ∧ evm.output = .empty ∧
      -- The only write in this block is the increment of slot 3.
      WritesStorage message.currentTarget
        (setSlot (storageOf S message.currentTarget) 3 (tail + 1)) S evm.state ∧
      -- The log includes the caller and omits the signature.
      evm.substate.logs = ss.logs.push {
        address := message.currentTarget, topics := [],
        data := requestLog message.caller payload } := by
  have hfork : Fork.shapella ≤ .hegota := by decide
  have hl : ∀ i, i < 23 → pc + i < code.size := fun i _ => by have := hc.fit; omega
  rw [← Nat.add_zero pc]
  iterate 4 log_step
  obtain ⟨a, b, x, y, hex, hex', hw, he, cost⟩ := log_growth hn hmem
  refine Triple.seq (mstoreG (by log_code) (by log_code) (by simp only [hex]; omega)) ?_
  rw [hex]
  dsimp only
  rw [show BitVec.toNat (0 : U256) = 0 from rfl]
  simp only [At.pc_add_add, Nat.reduceAdd]
  size_step
  log_step
  log_step
  have hlen : (BitVec.ofNat 256 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlog : (BitVec.ofNat 256 (20 + n)).toNat = 20 + n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hs : (memoryWrite (memoryExtend memory x) 0
      (wordBytes (bitwiseShl 96#256 message.caller.toU256))).size = memory.size + x := by
    rw [size_memoryWrite (by rw [size_wordBytes, size_memoryExtend]; omega), size_memoryExtend]
  have hwc : wordCount n ≤ 5 := wordCount_le (by omega)
  refine Triple.seq (copyWithG (base := 3) (by log_code) (by log_code)
    (ofByte_of_decode (op := .calldatacopy) rfl (by decide)) instruction_calldatacopy
    (fun _ => rfl) (fun _ _ hm => by rw [hm]) (by simp only [hs, hex', hlen]; omega)) ?_
  rw [hs, hex', hlen]
  dsimp only
  rw [show BitVec.toNat (0 : U256) = 0 from rfl,
    show (20#256 : U256).toNat = 20 from rfl]
  simp only [At.pc_add_add, Nat.reduceAdd]
  size_step
  log_step
  have hread := log_prefix (c := message.caller.toU256) (data := message.calldata)
    (memory := memoryExtend memory x) (n := n) (extra := y)
    (by rw [size_memoryExtend]; exact hw) (by rw [size_memoryExtend]; exact he)
  generalize hm : memoryWrite (memoryExtend (memoryWrite (memoryExtend memory x) 0
    (wordBytes (bitwiseShl 96#256 message.caller.toU256))) y) 20
    ⟨(bufferRead message.calldata 0 n).toArray⟩ = M at hread ⊢
  have hM : M.size = memory.size + x + y := by
    rw [← hm, size_memoryWrite (by rw [size_bufferRead, size_memoryExtend, hs]; omega),
      size_memoryExtend, hs]
  have hex'' : extendMemory M.size [(0, BitVec.ofNat 256 (20 + n))] = ⟨0, 0⟩ :=
    extendMemory_of_le (by rw [hlog]; simp; omega)
  refine Triple.seq (Logic.logG (n := 0) (words := []) (rest := [tail]) rfl
    (by log_code) (by log_code) (by decide) hstatic (by
      simp only [hex'', logCost, GasCosts.OPCODE_LOG_BASE, GasCosts.OPCODE_LOG_DATA_PER_BYTE,
        GasCosts.OPCODE_LOG_TOPIC, hlog]
      omega)) ?_
  rw [hex'']
  dsimp only
  rw [memoryExtend_zero, hlog, show BitVec.toNat (0 : U256) = 0 from rfl, hread, hcopy]
  simp only [logCost, GasCosts.OPCODE_LOG_BASE, GasCosts.OPCODE_LOG_DATA_PER_BYTE,
    GasCosts.OPCODE_LOG_TOPIC, Nat.add_zero, Fin.val_zero, Nat.mul_zero, At.pc_add_add,
    Nat.reduceAdd]
  iterate 3 log_step
  refine write_slot (by log_code) (by log_code) hstatic hacc
    (by rw [show storageGasScale .hegota = 5 by decide]; omega)
    fun S' hw _ g' ss' _ hl' => ?_
  refine SpecG.consequence (stopG (by log_code) (by log_code)) (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, -, hst, hss⟩
  rw [show add 1#256 tail = tail + 1 from BitVec.add_comm _ _] at hw
  exact ⟨by simpa using herr, hout, hst ▸ hw, hss ▸ hl'⟩

/-- Each ADD after the first write moves to the next slot. -/
private theorem increment (k : U256) : add 1#256 k = k + 1 :=
  BitVec.add_comm _ _

/-- Run one step in the builder contract. -/
local macro "builder_step" : tactic =>
  `(tactic| evm_stepG [builderCode_eq_ofNat, builderCodeNumber_eq])

/-- Read a byte in the builder contract. -/
local macro "builder_code" : tactic =>
  `(tactic| evm_code [builderCode_eq_ofNat, builderCodeNumber_eq])

/-- After acceptance, the builder appends one request in steps monotone in gas. -/
theorem spec_append_builderG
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
    SpecG .hegota (At BUILDER_CODE message 263 [] memory gas S ss returnData) fun evm =>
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
  refine read_tail (by builder_code) (by builder_code) (by omega)
    hpure fun g0 ss0 hg0 hl0 => ?_
  iterate 7 builder_step
  refine write_slot (by builder_code) (by builder_code) hstatic hacc
    (by rw [hscale]; omega) fun S1 hw1 ha1 g1 ss1 hg1 hl1 => ?_
  rw [hscale] at hg1
  have hw1 := WritesStorage.trans (WritesStorage.recordStorageRead _ _ _ _) hw1
  -- Write two complete words, then the last 24 key bytes followed by eight zeros.
  iterate 5 builder_step
  refine write_slot (by builder_code) (by builder_code) hstatic ha1
    (by rw [hscale]; omega) fun S2 hw2 ha2 g2 ss2 hg2 hl2 => ?_
  rw [hscale] at hg2
  iterate 5 builder_step
  refine write_slot (by builder_code) (by builder_code) hstatic ha2
    (by rw [hscale]; omega) fun S3 hw3 ha3 g3 ss3 hg3 hl3 => ?_
  rw [hscale] at hg3
  iterate 9 builder_step
  refine write_slot (by builder_code) (by builder_code) hstatic ha3
    (by rw [hscale]; omega) fun S4 hw4 ha4 g4 ss4 hg4 hl4 => ?_
  rw [hscale] at hg4
  -- Log the record and advance the tail.
  refine SpecG.consequence (spec_log builder_log hstatic hpure ha4 (by decide)
    (copy_prefix (by decide) (by omega)) (.inl hmem) (by omega)) (fun _ h => h) ?_
  rintro evm ⟨herr, hout, hw, hlog⟩
  refine ⟨herr, hout, ?_, by rw [hlog, hl4, hl3, hl2, hl1, hl0]⟩
  rw [funext hw4.1, funext hw3.1, funext hw2.1, funext hw1.1] at hw
  simp only [storageOf_recordStorageRead, increment, BitVec.add_assoc, BitVec.reduceAdd] at hw
  exact hw1.trans (hw2.trans (hw3.trans (hw4.trans hw)))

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
        data := requestLog message.caller (message.calldata.extract 0 88) } :=
  (spec_append_builderG hstatic hpure hacc hsize hmem hgas).toSpec

/-- Run one step in the validator contract. -/
local macro "validator_step" : tactic =>
  `(tactic| evm_stepG [validatorCode_eq_ofNat, validatorCodeNumber_eq])

/-- Read a byte in the validator contract. -/
local macro "validator_code" : tactic =>
  `(tactic| evm_code [validatorCode_eq_ofNat, validatorCodeNumber_eq])

/-- The shared validator enqueue block is monotone in gas. -/
private theorem spec_enqueue_validatorG {payload : ByteArray}
    -- The call is writable and can read the caller and storage.
    (hstatic : message.isStatic = false) (hpure : message.txEnv.pure = false)
    -- The contract account exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The 130-byte copy, zero-padded past the input, is the payload.
    (hcopy : bufferBytes message.calldata 0 130 = payload)
    -- Only the verifier path has already expanded memory.
    (hmem : 150 ≤ memory.size ∨ memory.size = 0)
    -- This budget includes six stores at Hegotá prices and the memory growth of a consolidation.
    (hgas : 699900 ≤ gas) :
    -- The two high bytes hold the threshold, zero for a consolidation.
    SpecG .hegota (At VALIDATOR_CODE message 307
      [bitwiseShl 240 (bitwiseShr 240 (loadWord message.calldata 128 32))]
      memory gas S ss returnData) fun evm =>
      -- The call stops with no error and returns no bytes.
      evm.error = none ∧ evm.output = .empty ∧
      -- The writes are the five record slots and the tail.
      WritesStorage message.currentTarget
        (validatorAfterAdd message.caller message.calldata (storageOf S message.currentTarget))
        S evm.state ∧
      -- The anonymous log includes 130 bytes after the address.
      evm.substate.logs = ss.logs.push {
        address := message.currentTarget, topics := [],
        data := requestLog message.caller payload } := by
  have hfork : Fork.shapella ≤ .hegota := by decide
  have hscale : storageGasScale .hegota = 5 := by decide
  iterate 2 validator_step
  refine read_tail (by validator_code) (by validator_code) (by omega)
    hpure fun g0 ss0 hg0 hl0 => ?_
  -- Pack the caller below the threshold at slot 4 + 5 * tail.
  iterate 9 validator_step
  refine write_slot (by validator_code) (by validator_code) hstatic hacc
    (by rw [hscale]; omega) fun S1 hw1 ha1 g1 ss1 hg1 hl1 => ?_
  rw [hscale] at hg1
  have hw1 := WritesStorage.trans (WritesStorage.recordStorageRead _ _ _ _) hw1
  -- Write the four words of the BLS key and PQ data.
  iterate 6 validator_step
  refine write_slot (by validator_code) (by validator_code) hstatic ha1
    (by rw [hscale]; omega) fun S2 hw2 ha2 g2 ss2 hg2 hl2 => ?_
  rw [hscale] at hg2
  iterate 5 validator_step
  refine write_slot (by validator_code) (by validator_code) hstatic ha2
    (by rw [hscale]; omega) fun S3 hw3 ha3 g3 ss3 hg3 hl3 => ?_
  rw [hscale] at hg3
  iterate 5 validator_step
  refine write_slot (by validator_code) (by validator_code) hstatic ha3
    (by rw [hscale]; omega) fun S4 hw4 ha4 g4 ss4 hg4 hl4 => ?_
  rw [hscale] at hg4
  iterate 5 validator_step
  refine write_slot (by validator_code) (by validator_code) hstatic ha4
    (by rw [hscale]; omega) fun S5 hw5 ha5 g5 ss5 hg5 hl5 => ?_
  rw [hscale] at hg5
  -- Log the record and advance the tail.
  refine SpecG.consequence (spec_log validator_log hstatic hpure ha5 (by decide) hcopy
    (hmem.imp_right fun h => ⟨h, rfl⟩) (by omega)) (fun _ h => h) ?_
  rintro evm ⟨herr, hout, hw, hlog⟩
  refine ⟨herr, hout, ?_, by rw [hlog, hl5, hl4, hl3, hl2, hl1, hl0]⟩
  rw [funext hw5.1, funext hw4.1, funext hw3.1, funext hw2.1, funext hw1.1] at hw
  simp only [storageOf_recordStorageRead, increment, BitVec.add_assoc, BitVec.reduceAdd] at hw
  exact hw1.trans (hw2.trans (hw3.trans (hw4.trans (hw5.trans hw))))

/-- Both validator paths enter the same enqueue block with the threshold on the stack. -/
theorem spec_enqueue_validator {payload : ByteArray}
    -- The call is writable and can read the caller and storage.
    (hstatic : message.isStatic = false) (hpure : message.txEnv.pure = false)
    -- The contract account exists.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- The 130-byte copy, zero-padded past the input, is the payload.
    (hcopy : bufferBytes message.calldata 0 130 = payload)
    -- Only the verifier path has already expanded memory.
    (hmem : 150 ≤ memory.size ∨ memory.size = 0)
    -- This budget includes six stores at Hegotá prices and the memory growth of a consolidation.
    (hgas : 699900 ≤ gas) :
    -- The two high bytes hold the threshold, zero for a consolidation.
    Spec .hegota (At VALIDATOR_CODE message 307
      [bitwiseShl 240 (bitwiseShr 240 (loadWord message.calldata 128 32))]
      memory gas S ss returnData) fun evm =>
      -- The call stops with no error and returns no bytes.
      evm.error = none ∧ evm.output = .empty ∧
      -- The writes are the five record slots and the tail.
      WritesStorage message.currentTarget
        (validatorAfterAdd message.caller message.calldata (storageOf S message.currentTarget))
        S evm.state ∧
      -- The anonymous log includes 130 bytes after the address.
      evm.substate.logs = ss.logs.push {
        address := message.currentTarget, topics := [],
        data := requestLog message.caller payload } :=
  (spec_enqueue_validatorG hstatic hpure hacc hcopy hmem hgas).toSpec

/-- After acceptance, the validator appends one request in steps monotone in gas. -/
theorem spec_append_validatorG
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
    SpecG .hegota (At VALIDATOR_CODE message 279 [] memory gas S ss returnData) fun evm =>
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
  -- Keep the two high bytes of the word at offset 128 and jump to the common enqueue block.
  iterate 8 validator_step
  exact spec_enqueue_validatorG hstatic hpure hacc (copy_prefix (by decide) (by omega))
    (.inl hmem) (by omega)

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
        data := requestLog message.caller (message.calldata.extract 0 130) } :=
  (spec_append_validatorG hstatic hpure hacc hsize hmem hgas).toSpec

end EthLib.Execution.Blocks.PqRegistrations
