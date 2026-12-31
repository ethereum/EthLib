module

public import EthLib.Execution.Proofs.Blocks.SystemCall.PqMessage

/-!
# Proofs: proof of possession for ordinary EIP-8483 registrations

The [validator][v] and [builder][b] contracts check the verifier response before appending.

The theorems use one gas counter and leave signature verification to the child message.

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

open EthLib.Execution.Blocks.RequestQueue (requestLog)

variable {r : Registration} {m msg : Message .hegota} {s paid : TransactionState} {ss : Substate}
  {caller child : Evm .hegota Nat} {verifier : ByteArray}

/-- The message succeeded and changed the queue tail. -/
def Committed (m : Message .hegota) (s : TransactionState) (ss : Substate) : Prop :=
  ∃ evm, registrationRun m s ss = .ok evm ∧ evm.error = none ∧
    storageOf evm.state m.currentTarget 3 ≠ storageOf s m.currentTarget 3

/-- The frame wrote exactly one record and logged its bytes without topics, under any meter. -/
def AppendedFrame {Meter : Type} (r : Registration) (m : Message .hegota) (s : TransactionState)
    (ss : Substate) (evm : Evm .hegota Meter) : Prop :=
  let read := storageOf s m.currentTarget
  let bytes := requestLog m.caller (m.calldata.extract 0 r.inputSize)
  -- STOP returns no bytes.
  evm.error = none ∧ evm.output = .empty ∧
    -- The storage update is relative to the queue before the transfer.
    let post := storageOf evm.state m.currentTarget
    post = r.write m.caller m.calldata read ∧
    -- The head stays and the old tail becomes the new record's index.
    post 2 = read 2 ∧
    (post 3).toNat = (read 3).toNat + 1 ∧
    -- Dequeue reads the exact bytes emitted by LOG0.
    r.record post (read 3) = bytes ∧ bytes.size = 20 + r.inputSize ∧
    evm.substate.logs = (paidSubstate m ss).logs.push {
      address := m.currentTarget, topics := [], data := bytes }

/-- A successful registration writes exactly one record and logs its bytes without topics. -/
def Appended (r : Registration) (m : Message .hegota) (s : TransactionState) (ss : Substate) :
    Prop :=
  ∃ evm, registrationRun m s ss = .ok evm ∧ AppendedFrame r m s ss evm

/-- The revert keeps the [recorded reads][reads] and charges for the response path.

[reads]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7928.md#edge-cases-normative
-/
def RevertEffects (m : Message .hegota) (s : TransactionState) (ss : Substate)
    (caller child : Evm .hegota Nat) : Prop :=
  ∀ evm, registrationRun m s ss = .ok evm →
    -- Restore the snapshot with the account and storage reads through the verifier call.
    evm.state = child.state.restoreTxState s ∧
    -- The checks, taken jump and revert use 46 gas after the child returns.
    evm.gas + 46 = caller.gas + child.gas

/-- The contract rejects a failed check and appends on a passing check with enough gas. -/
structure RegistrationResult (r : Registration) (m : Message .hegota) (s : TransactionState)
    (ss : Substate) (caller child : Evm .hegota Nat) : Prop where
  reject : ¬ Accepted child → RolledBack m s ss ∧ RevertEffects m s ss caller child
  -- Only the successful path needs a budget for the storage writes.
  accept : Accepted child → 700100 ≤ caller.gas + child.gas → Appended r m s ss

/-- An error-free registration requires the success flag, exactly 32 bytes and the word one. -/
theorem RegistrationResult.accepted_of_success {evm : Evm .hegota Nat}
    (h : RegistrationResult r m s ss caller child)
    (ran : registrationRun m s ss = .ok evm) (ok : evm.error = none) :
    child.error = none ∧ child.output.size = 32 ∧ child.output = wordBytes 1 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨other, ran', err, -⟩ := (h.reject bad).1
  rw [Except.ok.inj (ran.symm.trans ran'), err] at ok
  contradiction

/-- With room for the writes, the verifier check is also sufficient. -/
theorem RegistrationResult.committed_iff (h : RegistrationResult r m s ss caller child)
    (gas : 700100 ≤ caller.gas + child.gas) :
    Committed m s ss ↔ Accepted child := by
  refine ⟨fun ⟨_, ran, ok, _⟩ => h.accepted_of_success ran ok, fun ok => ?_⟩
  obtain ⟨evm, ran, clean, -, -, -, inc, -⟩ := h.accept ok gas
  refine ⟨evm, ran, clean, fun same => ?_⟩
  rw [same] at inc
  omega

/-- The bytecode sends the canonical call and checks every response that the interpreter gives. -/
def ChecksProof (r : Registration) (m : Message .hegota) (s paid : TransactionState)
    (ss : Substate) (verifier : ByteArray) : Prop :=
  ∃ caller msg, CallsVerifier r m paid ss verifier caller msg ∧
    -- The verifier can return or fail with arbitrary output.
    ∀ child, VerifierRun caller msg child →
      RegistrationResult r m s ss caller child

/-- A successful STATICCALL to an empty verifier reverts the registration. -/
private theorem ChecksProof.missing_code (h : ChecksProof r m s paid ss .empty)
    (route : m.txEnv.precompiles = some) : RolledBack m s ss := by
  obtain ⟨caller, msg, c, check⟩ := h
  have empty := c.call.installed
  have route' : msg.txEnv.precompiles = some := by rw [c.call.tx, route]
  have hp : precompileAddress .hegota msg = none := by
    rw [precompileAddress, c.call.address, route']
    decide +kernel
  have plain : msg.codeAddress.filter (isProtocolVerifier .hegota) = none := by
    rw [c.call.address]
    decide +kernel
  -- The empty frame stops at once with its success flag set and no output.
  obtain ⟨last, ran, -, -⟩ := runFrame_startFrame_empty (state := caller.state)
    (substate := caller.substate.child) (runChild := processRunner .hegota msg.gas)
    (within := Nat.le_refl _) empty
  have hr : VerifierRun caller msg (rollbackOnError caller.state last) :=
    processMessage_map_val (by simp [c.call.value]) plain hp ran
  obtain ⟨-, out⟩ := verifier_no_code hr c.call.address route' empty
  exact ((check _ hr).reject (fun ok => by
    have := ok.2.1
    rw [out] at this
    contradiction)).1

/-- The postcondition of the append instructions before the outer message finishes. -/
def Stored (r : Registration) (m : Message .hegota) (child : Evm .hegota Nat)
    (sub : Substate) (last : Evm .hegota Nat) : Prop :=
  last.error = none ∧ last.output = .empty ∧
    WritesStorage m.currentTarget
      (r.write m.caller m.calldata (storageOf child.state m.currentTarget))
      child.state last.state ∧
    last.substate.logs = sub.logs.push {
      address := m.currentTarget, topics := [],
      data := requestLog m.caller (m.calldata.extract 0 r.inputSize) }

/-- The append instructions after an unchanged queue give the exact record and log. -/
theorem appendedFrame_of_stored {child last : Evm .hegota Nat} {sub : Substate}
    -- The paid call goes to one of the two registration contracts.
    (kind : r = validator ∨ r = builder) (h : PaidCall r m s paid)
    -- The verifier kept the queue as it was before payment.
    (storage : storageOf child.state m.currentTarget = storageOf s m.currentTarget)
    -- No log followed the value transfer before the append.
    (logs : sub.logs = (paidSubstate m ss).logs)
    -- The append instructions wrote the record and its log.
    (stored : Stored r m child sub last) :
    -- The frame holds the record and the log that the dequeue reads.
    AppendedFrame r m s ss last := by
  obtain ⟨clean, out, writes, hl⟩ := stored
  have slots := funext writes.1
  rw [storage] at slots
  have record : let read := storageOf s m.currentTarget
      let post := r.write m.caller m.calldata read
      post 2 = read 2 ∧ (post 3).toNat = (read 3).toNat + 1 ∧
      r.record post (read 3) = requestLog m.caller (m.calldata.extract 0 r.inputSize) := by
    rcases kind with rfl | rfl
    · exact validator_after_add _ _ _ (by rw [h.length]; decide) h.fits
    · exact builder_after_add _ _ _ h.length h.fits
  dsimp only at record
  refine ⟨clean, out, slots, ?_, ?_, ?_, ?_, ?_⟩
  · rw [slots, record.1]
  · rw [slots, record.2.1]
  · rw [slots, record.2.2]
  · simp only [requestLog, ByteArray.size_append, ByteArray.size_extract, size_wordBytes,
      h.length]
    omega
  · rw [hl, logs]

/-- The two response branches give the two message outcomes. -/
private theorem result_of_response
    -- The paid message runs the bytecode of one of the two contracts.
    (kind : r = validator ∨ r = builder) (h : PaidCall r m s paid)
    -- The paid frame reached the verifier call and the child ran.
    (hc : CallsVerifier r m paid ss verifier caller msg) (hr : VerifierRun caller msg child)
    -- The verifier address holds the given code.
    (lookup : s.getCode (s.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok verifier)
    -- For each postcondition the bytecode branches on the three response checks.
    (response : ∀ Q : Evm .hegota Nat → Prop,
      let sub := (incorporateChild .hegota caller child).substate
      (Accepted child → ∀ g, caller.gas + child.gas ≤ g + 100 →
        Spec .hegota (At r.code m (r.callPc + 17) [] (replyMemory caller.memory child.output)
          g child.state sub child.output) Q) →
      (¬ Accepted child → ∀ last, Rejected child.state sub last →
        last.gas + 46 = caller.gas + child.gas → Q last) →
      Spec .hegota (resumed r m caller child) Q)
    -- The fall-through path appends one record.
    (write : ∀ g, (child.state.getAccountOptional m.currentTarget).isSome = true →
      150 ≤ (replyMemory caller.memory child.output).size → 700000 ≤ g →
      let sub := (incorporateChild .hegota caller child).substate
      Spec .hegota (At r.code m (r.callPc + 17) [] (replyMemory caller.memory child.output)
        g child.state sub child.output) (Stored r m child sub)) :
    -- Rejection rolls back and acceptance commits when the writes have enough gas.
    RegistrationResult r m s ss caller child := by
  obtain ⟨acc, storage, logs⟩ :=
    h.verifier_effects hc lookup (Registration.code_size_ne_zero kind) hr
  let sub := (incorporateChild .hegota caller child).substate
  constructor
  · intro bad
    obtain ⟨last, ran, ⟨err, out, st, hl⟩, cost⟩ := h.resume (h.plain kind) (h.pre kind) hc hr
      (response (fun last => Rejected child.state sub last ∧
        last.gas + 46 = caller.gas + child.gas)
        (fun ok => (bad ok).elim) (fun _ _ p gas => ⟨p, gas⟩))
    refine ⟨rolledBack_of_revert ran err out (hl.trans logs), ?_⟩
    intro evm he
    rw [Except.ok.inj (he.symm.trans ran)]
    simp only [rollbackOnError, err, Option.isSome_some, ↓reduceIte, st]
    exact ⟨trivial, cost⟩
  · intro ok gas
    have mem := size_replyMemory hc.call.size child.output
    obtain ⟨last, ran, stored⟩ := h.resume (h.plain kind) (h.pre kind) hc hr
      (response (Stored r m child sub) (fun _ g hg => write g acc (by omega) (by omega))
        (fun bad => (bad ok).elim))
    rw [rollbackOnError_of_error_eq_none stored.1] at ran
    exact ⟨last, ran, appendedFrame_of_stored kind h storage logs stored⟩

/-- A full validator registration with a consolidation marker reverts before the verifier. -/
theorem validator_reverts_of_zero_prefix (h : PaidCall validator m s paid)
    (zero : m.calldata.extract 48 80 = wordBytes 0) : RolledBack m s ss := by
  have dispatch := validator_zero_prefix (substate := paidSubstate m ss) (gas := m.gas)
    h.ordinary h.impure (by rw [h.storage h.nonzero, h.openQueue]) h.fee h.length
    ((word_zero_iff_prefix_zero (by rw [h.length]; decide)).mpr zero)
    (Nat.le_trans (by decide) h.gas)
  obtain ⟨last, ran, err, out, _, logs⟩ :=
    dispatch.runFrame (runChild := processRunner .hegota m.gas)
      (at_startFrame h.code paid (paidSubstate m ss)) (Nat.le_refl _)
  exact rolledBack_of_revert
    (h.result h.nonzero (h.plain (.inl rfl)) (h.pre (.inl rfl)) ran) err out logs

/-- The validator code checks the proof before appending the record. -/
theorem validator_checks_proof
    -- The caller pays for a 2394-byte registration to the installed contract.
    (h : PaidCall validator m s paid)
    -- The validator's first 32 bytes of PQ data are not the consolidation marker.
    (nonzero : m.calldata.extract 48 80 ≠ wordBytes 0)
    -- The verifier lookup can return any code, including empty code.
    (lookup : s.getCode (s.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok verifier)
    -- The address does not delegate to a different account.
    (direct : delegatedAddress .hegota verifier = none) :
    -- The actual call precedes the outcome for every verifier response.
    ChecksProof validator m s paid ss verifier := by
  have start := at_startFrame h.code paid (paidSubstate m ss)
  obtain ⟨entry, steps, g, sub, hat, cost, le, logs⟩ :=
    validator_dispatch h.ordinary h.impure (by rw [h.storage h.nonzero, h.openQueue]) h.fee h.length
      (mt (word_zero_iff_prefix_zero (by rw [h.length]; decide)).mp nonzero)
      (Nat.le_trans (by decide) h.gas) _ start
  obtain ⟨ready, prep, hr⟩ :=
    validator_input h.impure h.length (by have := h.gas; omega) entry hat
  -- The call step reads the code at the verifier address after the fee moved.
  obtain ⟨c, msg, running, sent, call⟩ := send_verifier
    (by evm_code [validatorCode_eq_ofNat])
    (by evm_code [validatorCode_eq_ofNat, validatorCodeNumber_eq])
    h.impure h.depth ((h.lookup _).trans lookup) direct h.gas h.gasFits cost le logs hr
  have hc : CallsVerifier validator m paid ss verifier c msg :=
    ⟨⟨ready, steps.trans prep, running, sent⟩,
      by rw [call.input]; exact size_verifierInput h.length, call⟩
  refine ⟨c, msg, hc, ?_⟩
  intro child run
  have size := verifier_output_size run call.address (by rw [call.tx, h.route])
  refine result_of_response (.inl rfl) h hc run lookup ?_ ?_
  · intro Q substate yes no
    exact validator_response (gas := c.gas + child.gas) call.size size
      (Nat.le_trans call.retained (Nat.le_add_right _ _)) yes no
  · intro g acc mem gas
    exact (spec_append_validator h.writable h.impure acc h.length mem gas).toSpec

/-- The builder code checks the proof before appending the record. -/
theorem builder_checks_proof
    -- The caller pays for a 2352-byte registration to the installed contract.
    (h : PaidCall builder m s paid)
    -- The verifier lookup can return any code, including empty code.
    (lookup : s.getCode (s.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok verifier)
    -- The address does not delegate to a different account.
    (direct : delegatedAddress .hegota verifier = none) :
    -- The actual call precedes the outcome for every verifier response.
    ChecksProof builder m s paid ss verifier := by
  have start := at_startFrame h.code paid (paidSubstate m ss)
  obtain ⟨entry, steps, g, sub, hat, cost, le, logs⟩ :=
    builder_dispatch h.ordinary h.impure (by rw [h.storage h.nonzero, h.openQueue]) h.fee h.length
      (Nat.le_trans (by decide) h.gas) _ start
  obtain ⟨ready, prep, hr⟩ :=
    builder_input h.impure h.length (by have := h.gas; omega) entry hat
  -- The call step reads the code at the verifier address after the fee moved.
  obtain ⟨c, msg, running, sent, call⟩ := send_verifier
    (by evm_code [builderCode_eq_ofNat]) (by evm_code [builderCode_eq_ofNat, builderCodeNumber_eq])
    h.impure h.depth ((h.lookup _).trans lookup) direct h.gas h.gasFits cost le logs hr
  have hc : CallsVerifier builder m paid ss verifier c msg :=
    ⟨⟨ready, steps.trans prep, running, sent⟩,
      by rw [call.input]; exact size_verifierInput h.length, call⟩
  refine ⟨c, msg, hc, ?_⟩
  intro child run
  have size := verifier_output_size run call.address (by rw [call.tx, h.route])
  refine result_of_response (.inr rfl) h hc run lookup ?_ ?_
  · intro Q substate yes no
    exact builder_response (gas := c.gas + child.gas) call.size size
      (Nat.le_trans call.retained (Nat.le_add_right _ _)) yes no
  · intro g acc mem gas
    exact (spec_append_builder h.writable h.impure acc h.length mem gas).toSpec

/-- If the paid message returns a frame under any meter, its first child returned one too. -/
theorem PaidCall.exists_verifier_run {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    -- The meter holds at most the gas of the message, under any lawful meter type.
    {meter : Meter} {held : GasMeter.gasHeld meter ≤ m.gas} {evm caller last : Evm .hegota Meter}
    {resume : Evm .hegota Meter → Except EvmError (Evm .hegota Meter)}
    -- The paid message runs the bytecode of one of the two contracts.
    (kind : r = validator ∨ r = builder) (h : PaidCall r m s paid)
    -- The paid frame reaches a step that sends a message to the verifier.
    (reach : Reaches (Step .hegota) (startFrame m paid (paidSubstate m ss) meter) evm)
    -- That frame is running and its next step sends the message.
    (running : evm.running = true) (sent : step .hegota evm = .ok (.child caller msg resume))
    -- The message calls the verifier address.
    (target : msg.target = some LEANXMSS_VERIFIER_ADDRESS)
    -- The interpreter returned the registration frame.
    (outerRun : (processMessage .hegota m s ss meter held).map Subtype.val = .ok last) :
    -- The child returned a frame to the registration code.
    ∃ child, VerifierRun caller msg child := by
  have within : GasMeter.gasHeld evm.gas ≤ m.gas :=
    Nat.le_trans (reach.gasHeld_le Step.gasHeld_le) held
  have lt : msg.gas < m.gas :=
    Nat.lt_of_lt_of_le (step_decreases .hegota running sent).1 within
  cases ran : processRunner .hegota (Meter := Meter) m.gas caller msg lt with
  | ok ended =>
    simp only [processRunner, target] at ran
    exact ⟨ended.val, EthLib.Base.map_ok_iff.mpr ⟨ended, ran, rfl⟩⟩
  | error e =>
    -- If the interpreter aborts, the parent cannot have returned a frame.
    have fail := (runFrame_eq_of_reaches (runChild := processRunner .hegota m.gas)
      Step.gasHeld_le Step.runFrame_eq reach held).trans
        (runFrame_of_runChild_eq_error running sent lt ran)
    rw [processMessage_map_val_value ⟨h.transfer, h.nonzero⟩ h.moved (h.plain kind) (h.pre kind)
      fail] at outerRun
    contradiction

/-- A successful registration requires a successful verifier call on the signed fields. -/
theorem verifier_of_success {evm : Evm .hegota Nat}
    -- Select the validator or builder bytecode.
    (kind : r = validator ∨ r = builder)
    -- The call pays the fixed fee and meets the queue and gas bounds.
    (h : PaidCall r m s paid)
    -- The verifier address holds the given code.
    (lookup : s.getCode (s.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok verifier)
    -- No delegation intervenes.
    (direct : delegatedAddress .hegota verifier = none)
    -- The paid message returned a frame without an error.
    (ran : registrationRun m s ss = .ok evm) (ok : evm.error = none) :
    -- A validator has a nonzero first word of PQ data.
    (r = validator → m.calldata.extract 48 80 ≠ wordBytes 0) ∧
    -- The interpreter ran the verifier on the canonical ABI call.
    ∃ caller msg child, CallsVerifier r m paid ss verifier caller msg ∧
      VerifierRun caller msg child ∧
      -- The call succeeded and returned exactly the word one.
      child.error = none ∧ child.output.size = 32 ∧ child.output = wordBytes 1 := by
  have nz : r = validator → m.calldata.extract 48 80 ≠ wordBytes 0 := by
    rintro rfl zero
    obtain ⟨_, ran', err, -⟩ := validator_reverts_of_zero_prefix (ss := ss) h zero
    rw [Except.ok.inj (ran.symm.trans ran'), err] at ok
    contradiction
  have check : ChecksProof r m s paid ss verifier := by
    rcases kind with rfl | rfl
    · exact validator_checks_proof h (nz rfl) lookup direct
    · exact builder_checks_proof h lookup direct
  obtain ⟨c, msg, sent, response⟩ := check
  obtain ⟨_, reach, running, step⟩ := sent.sent
  obtain ⟨child, run⟩ := h.exists_verifier_run kind reach running step sent.call.target ran
  exact ⟨nz, c, msg, child, sent, run,
    (response child run).accepted_of_success ran ok⟩

/-- Any trace up to the first child identifies the same verifier call. -/
theorem ChecksProof.result (h : ChecksProof r m s paid ss verifier)
    (sent : Sends (entryFrame m paid ss) caller msg) (run : VerifierRun caller msg child) :
    CallsVerifier r m paid ss verifier caller msg ∧ RegistrationResult r m s ss caller child := by
  obtain ⟨c, v, call, check⟩ := h
  obtain ⟨rfl, rfl⟩ := sent.unique call.sent
  exact ⟨call, check child run⟩

/-- An accepted proof and a budget for the verifier and the writes suffice for an append. -/
theorem ChecksProof.append_of_success {budget : Nat}
    -- The contract sends the proof and checks the response.
    (h : ChecksProof r m s paid ss verifier)
    -- Allow 10000 gas before the verifier runs and 700100 gas after it.
    (gas : 710100 + budget ≤ m.gas)
    -- The interpreter runs the first child message.
    (sent : Sends (entryFrame m paid ss) caller msg) (run : VerifierRun caller msg child)
    -- The verifier succeeds and returns the word one.
    (ok : child.error = none) (out : child.output = wordBytes 1)
    -- The verifier spends at most its budget.
    (cost : msg.gas ≤ child.gas + budget) :
    -- Exactly one record and one anonymous registration log result.
    Appended r m s ss := by
  obtain ⟨call, result⟩ := h.result sent run
  have paidGas := call.call.paid
  exact result.accept ⟨ok, by rw [out, size_wordBytes], out⟩ (by omega)

/-- A call failure, a wrong length or a non-one word reverts the message. -/
theorem RegistrationResult.rolledBack_of_failure
    (h : RegistrationResult r m s ss caller child)
    (bad : child.error ≠ none ∨ child.output.size ≠ 32 ∨ loadWord child.output 0 32 ≠ 1) :
    RolledBack m s ss ∧ RevertEffects m s ss caller child := by
  apply h.reject
  rintro ⟨ok, len, word⟩
  rcases bad with failed | size | wrong
  · exact failed ok
  · exact size len
  · exact wrong (by rw [word, loadWord_wordBytes])

/-- Without verifier code, every registration reverts, as EIP-8483 requires. -/
theorem rolledBack_of_empty_verifier
    -- Select the validator or builder bytecode.
    (kind : r = validator ∨ r = builder)
    -- The call pays the fixed fee and meets the queue and gas bounds.
    (h : PaidCall r m s paid)
    -- The verifier address holds no code.
    (lookup : s.getCode (s.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok .empty) :
    -- The registration reverts with no new record or registration log.
    RolledBack m s ss := by
  have direct : delegatedAddress .hegota ByteArray.empty = none := by decide +kernel
  rcases kind with rfl | rfl
  · by_cases zero : m.calldata.extract 48 80 = wordBytes 0
    · exact validator_reverts_of_zero_prefix h zero
    · exact (validator_checks_proof h zero lookup direct).missing_code h.route
  · exact (builder_checks_proof h lookup direct).missing_code h.route

end EthLib.Execution.Blocks.PqRegistrations
