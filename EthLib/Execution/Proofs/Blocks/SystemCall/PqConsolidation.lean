module

public import EthLib.Execution.Proofs.Blocks.SystemCall.PqMessage

/-!
# Proofs: validator consolidations in the Hegotá single-counter model

The [devnet-1 contract][code] takes the [128-byte path][add] without a verifier call.

A paid call with a zero marker appends and logs one record.

A short payment or a nonzero marker reverts.

[code]: https://github.com/ethereum/sys-asm/blob/38c6ece09e771256d8b7d6bef545c100f5d2a792/src/pq_validator_registrations/main.eas
[add]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#add-pq-registration-request
-/

@[expose] public section

namespace EthLib.Execution.Blocks.PqRegistrations

open EthLib.Base (U256)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.PqRegistrationPredeploys (VALIDATOR_CODE)
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.RequestQueue (requestLog)

/-- A direct call with a nonzero transfer, before the contract checks the fee and marker. -/
structure ConsolidationCall (m : Message .hegota) (s paid : TransactionState) : Prop where
  target : m.target = some validator.address
  current : m.currentTarget = validator.address
  address : m.codeAddress = some validator.address
  code : m.code = VALIDATOR_CODE
  installed : s.getCode (s.getAccount validator.address).codeHash = .ok VALIDATOR_CODE
  ordinary : m.caller ≠ SYSTEM_ADDRESS
  impure : m.txEnv.pure = false
  route : m.txEnv.precompiles = some
  transfer : m.shouldTransferValue = true ∧ m.value ≠ 0
  moved : s.moveEther .hegota m.caller m.currentTarget m.value = .ok paid
  -- Debiting the sender cannot delete its account and storage.
  live : (s.getAccount m.caller).nonce ≠ 0 ∨
    (s.getAccount m.caller).codeHash ≠ State.EMPTY_CODE_HASH
  length : m.calldata.size = VALIDATOR_PQ_CONSOLIDATION_REQUEST_SIZE
  openQueue : storageOf s m.currentTarget 0 = 0

variable {m : Message .hegota} {s paid : TransactionState} {ss : Substate}

/-- The transfer leaves the validator queue unchanged. -/
private theorem ConsolidationCall.storage (h : ConsolidationCall m s paid) :
    storageOf paid m.currentTarget = storageOf s m.currentTarget :=
  funext fun k => TransactionState.getStorage_moveEther_of_nonceOrCode h.moved h.transfer.2
    h.live _ (U256.toBeBytes k)

/-- A run without child messages gives the result of the call, including any rollback. -/
private theorem ConsolidationCall.finish {Q : Evm .hegota Nat → Prop}
    -- The call moves value to the installed validator contract.
    (h : ConsolidationCall m s paid)
    -- The frame runs from byte zero to a stop by ordinary steps.
    (spec : Spec .hegota (At VALIDATOR_CODE m 0 [] .empty m.gas paid (paidSubstate m ss) .empty)
      Q) :
    -- The same frame gives the message result.
    ∃ last, Reaches (Step .hegota) (entryFrame m paid ss) last ∧
      -- The trace runs through the final instruction.
      last.running = false ∧
      -- An error restores the state from before the transfer.
      registrationRun m s ss = .ok (rollbackOnError s last) ∧ Q last := by
  obtain ⟨last, reach, stop, post⟩ := spec _ (at_startFrame h.code paid (paidSubstate m ss))
  refine ⟨last, reach, stop, ?_, post⟩
  have plain : m.codeAddress.filter (isProtocolVerifier .hegota) = none := by
    rw [h.address]
    decide +kernel
  have pre : precompileAddress .hegota m = none := by
    rw [precompileAddress, h.address, h.route]
    decide +kernel
  exact processMessage_map_val_value h.transfer h.moved plain pre
    (runFrame_of_reaches (runChild := processRunner .hegota m.gas) reach stop (Nat.le_refl _))

/-- The copy reads two zeros past the target key, and the threshold word is entirely zero. -/
private theorem consolidation_padding {input : ByteArray} (h : input.size = 128) :
    bufferBytes input 0 130 = input ++ ByteArray.mk (Array.replicate 2 0) ∧
    loadWord input 128 32 = 0 := by
  constructor
  · rw [bufferBytes_eq, bufferRead_eq_append_zeros (by omega), h]
    apply ByteArray.ext
    simp
  · rw [loadWord, bufferRead_of_size_le _ (Nat.le_of_eq h)]
    rfl

/-- A paid consolidation appends and logs one record without sending any child message. -/
theorem consolidation_appends
    -- A direct call transfers value to the enabled validator contract.
    (h : ConsolidationCall m s paid)
    -- The frame may write storage and emit logs.
    (writable : m.isStatic = false)
    -- The fixed fee of EIP-8483, 0.0005 ETH in wei.
    (fee : 500000000000000 ≤ m.value.toNat)
    -- The marker between the two 48-byte keys is zero.
    (marker : m.calldata.extract 48 80 = wordBytes 0)
    -- The five slots of the new record fit without wraparound.
    (room : 4 + 5 * (storageOf s m.currentTarget 3).toNat + 4 < 2 ^ 256)
    -- Allow 3000 gas for dispatch and at least 699900 for the enqueue block.
    (gas : 703000 ≤ m.gas) :
    -- Read the queue before the transfer.
    let read := storageOf s m.currentTarget
    -- The caller precedes the input and two zero threshold bytes follow it.
    let bytes := requestLog m.caller (m.calldata ++ ByteArray.mk (Array.replicate 2 0))
    -- Ordinary steps reach the stopped frame without a verifier call.
    ∃ last, Reaches (Step .hegota) (entryFrame m paid ss) last ∧ last.running = false ∧
      -- The message returns that frame successfully with empty output.
      registrationRun m s ss = .ok last ∧ last.error = none ∧ last.output = .empty ∧
      -- Only the record and the tail change in the contract's storage.
      let post := storageOf last.state m.currentTarget
      post = validatorAfterAdd m.caller m.calldata read ∧
      -- The head stays in place.
      post 2 = read 2 ∧
      -- The tail advances once without wrapping.
      (post 3).toNat = (read 3).toNat + 1 ∧
      -- The dequeue reads all 150 bytes at the old tail.
      validatorRecord post (read 3) = bytes ∧
      bytes.size = VALIDATOR_PQ_REGISTRATION_RECORD_SIZE ∧
      -- One anonymous log with those bytes follows the transfer logs.
      last.substate.logs = (paidSubstate m ss).logs.push {
        address := m.currentTarget, topics := [], data := bytes } := by
  intro read bytes
  have account : (paid.getAccountOptional m.currentTarget).isSome = true := by
    apply isSome_of_getCode (code := VALIDATOR_CODE) (by simp [VALIDATOR_CODE])
    rw [TransactionState.getCode_moveEther h.moved,
      (TransactionState.moveEther_nonce_codeHash h.moved _).2, h.current, h.installed]
  obtain ⟨copy, zero⟩ := consolidation_padding h.length
  have spec := validator_consolidation_dispatch (substate := paidSubstate m ss) (gas := m.gas)
    (Q := fun last => last.error = none ∧ last.output = .empty ∧
      storageOf last.state m.currentTarget = validatorAfterAdd m.caller m.calldata read ∧
      last.substate.logs = (paidSubstate m ss).logs.push {
        address := m.currentTarget, topics := [], data := bytes })
    h.ordinary h.impure (by rw [h.storage, h.openQueue]) h.length (by omega)
    (fun _ _ g sub budget logs => by
      have enqueue := spec_enqueue_validator (gas := g) (memory := .empty) (ss := sub)
        (S := checkedState m paid) (returnData := .empty) writable h.impure account copy
        (.inr rfl) (by omega)
      -- PUSH0 and the zero-padded threshold word give the same stack.
      rw [zero, show bitwiseShl 240 (bitwiseShr 240 0) = 0 by decide] at enqueue
      refine Spec.consequence enqueue (fun _ p => p) ?_
      rintro last ⟨ok, out, writes, log⟩
      have slots := funext writes.1
      rw [checkedState, storageOf_recordStorageRead, h.storage] at slots
      exact ⟨ok, out, slots, by rw [log, logs]⟩)
    (fun bad => (bad.elim (Nat.not_lt.mpr fee) (fun nz => nz marker)).elim)
  obtain ⟨last, reach, stop, ran, ok, out, slots, log⟩ := h.finish spec
  rw [rollbackOnError_of_error_eq_none ok] at ran
  have record := validator_after_consolidation m.caller m.calldata read h.length room
  refine ⟨last, reach, stop, ran, ok, out, slots, ?_, ?_, ?_, ?_, log⟩
  · rw [slots, record.1]
  · rw [slots, record.2.1]
  · rw [slots, record.2.2]
  · dsimp only [bytes, requestLog]
    rw [← copy, ByteArray.size_append, ByteArray.size_extract, size_wordBytes, size_bufferBytes]
    rfl

/-- A short payment or a nonzero marker reverts before any append or registration log. -/
theorem consolidation_reverts
    -- The call transfers a nonzero amount to the enabled validator contract.
    (h : ConsolidationCall m s paid)
    -- The payment is below the fee, or the marker between the two keys is nonzero.
    (bad : m.value.toNat < 500000000000000 ∨ m.calldata.extract 48 80 ≠ wordBytes 0)
    -- Dispatch and the empty revert fit in 3000 gas.
    (gas : 3000 ≤ m.gas) :
    -- The state reads as before the transfer and the frame keeps only its entry logs.
    RolledBack m s ss := by
  have spec := validator_consolidation_dispatch (substate := paidSubstate m ss) (gas := m.gas)
    (Q := Rejected (checkedState m paid) (paidSubstate m ss))
    h.ordinary h.impure (by rw [h.storage, h.openQueue]) h.length gas
    (fun fee marker => (bad.elim (Nat.not_lt.mpr fee) (fun nz => nz marker)).elim)
    (fun _ _ p => p)
  obtain ⟨_, _, _, ran, err, out, _, logs⟩ := h.finish spec
  exact rolledBack_of_revert ran err out logs

end EthLib.Execution.Blocks.PqRegistrations
