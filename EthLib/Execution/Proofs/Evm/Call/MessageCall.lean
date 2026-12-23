module

public import EthLib.Base.Proofs.MapM
public import EthLib.Execution.Evm.Call.MessageCall
public import EthLib.Execution.Proofs.Evm.Interpreter
public import EthLib.Execution.Proofs.State.Tracker

/-!
# Proofs: `Evm.Call.MessageCall`

The theorems below state how a creation starts, and how a message and a creation end.

They cover the writes, the logs, the refunds, the touches, the gas and the errors.

The touches of a failed message stay undone, except at the precompile 0x03.

From Spurious Dragon to Paris, 0x03 stays touched when the message touched it.

0x03 also stays touched when the message called it and its account exists and is empty.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork Hash32 bind_eq_error)
open EthLib.Execution.State (MAX_NONCE TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

open GasCosts in
/-- The check of the code of the account that signed fails only when the state lacks that code. -/
theorem checkSignerCode_eq_error {signer : Address} {evm : Evm fork Meter} {e : EvmError}
    (h : checkSignerCode signer evm = .error e) : ∃ error,
      evm.state.getCode (evm.state.getAccount signer).codeHash = .error error ∧
        e = .state error := by
  unfold checkSignerCode at h
  dsimp only at h
  split at h
  · cases h
  · rename_i paid hpaid
    -- The access and the charge keep the state.
    have hstate : paid.state = evm.state := by
      unfold chargeGas at hpaid
      revert hpaid
      cases GasMeter.charge (accessAddress evm signer).2.gas
          (externalBaseCost fork (accessAddress evm signer).1) with
      | error _ => intro h; cases h
      | ok _ =>
        intro h
        cases h
        unfold accessAddress
        split <;> rfl
    have hcode : (recordAccountRead paid signer).state.getCode
        ((recordAccountRead paid signer).state.getAccount signer).codeHash =
        evm.state.getCode (evm.state.getAccount signer).codeHash := by
      rw [← hstate]
      rfl
    revert h
    unfold TransactionState.getAccountCode
    rw [hcode]
    cases evm.state.getCode (evm.state.getAccount signer).codeHash with
    | error se =>
      intro h
      cases h
      exact ⟨se, rfl, rfl⟩
    | ok code =>
      simp only [Except.mapError, bind, Except.bind]
      split
      · intro h; cases h
      · split <;> intro h <;> cases h

/-- A precompile fails only when the state lacks the code of an account. -/
theorem runPrecompile_eq_error_code {address : Nat} {evm : Evm fork Meter} {e : EvmError}
    (h : runPrecompile fork address evm = .error e) : ∃ signer error,
      evm.state.getCode (evm.state.getAccount signer).codeHash = .error error ∧
        e = .state error := by
  unfold runPrecompile at h
  split at h
  · cases h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · rename_i signer _
          simp only [Functor.map, Except.map] at h
          split at h
          · rename_i e' hk
            cases h
            obtain ⟨error, hse, rfl⟩ := checkSignerCode_eq_error hk
            exact ⟨signer, error, hse, rfl⟩
          · cases h
        · cases h
      · cases h

/-- A precompile fails only for a missing code. -/
theorem runPrecompile_eq_error_missingCode {address : Nat} {evm : Evm fork Meter} {e : EvmError}
    (h : runPrecompile fork address evm = .error e) :
    ∃ codeHash, e = .state (.missingCode codeHash) := by
  obtain ⟨_, _, hse, rfl⟩ := runPrecompile_eq_error_code h
  exact ⟨_, by rw [TransactionState.error_getCode hse]⟩

/-- A precompile fails only with an error that aborts the whole execution. -/
theorem runPrecompile_eq_error {address : Nat} {evm : Evm fork Meter} {e : EvmError}
    (h : runPrecompile fork address evm = .error e) : e.aborts = true := by
  unfold runPrecompile at h
  split at h
  · cases h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · simp only [Functor.map, Except.map] at h
          split at h
          · rename_i e' hk
            cases h
            obtain ⟨error, -, rfl⟩ := checkSignerCode_eq_error hk
            rfl
          · cases h
        · cases h
      · cases h

/-- A message with no observer unfolds to its run in the monad of errors. -/
theorem processMessage_unfold [LawfulGasMeter Meter] (fork : Fork) (message : Message fork)
    -- The state, the substate and the meter that the message starts from.
    (state : TransactionState) (substate : Substate) (meter : Meter)
    -- The meter holds at most the gas of the message.
    (held : GasMeter.gasHeld meter ≤ message.gas) :
    -- The run of the message equals the following program.
    processMessage fork message state substate meter held = (
      -- The final frame rolls back the state on failure, and holds at most the message gas.
      let rollback (ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }) :
          { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } :=
        ⟨rollbackOnError state ended.val,
          Nat.le_trans gasHeld_rollbackOnError_le ended.property⟩
      -- The run applies that rollback to the frame that the steps below return.
      Except.map rollback do
        -- Before Paris, the start state touches the target.
        let state := startState fork message state
        -- The message moves ether when it should and its value is not zero.
        let transfers := message.shouldTransferValue ∧ message.value ≠ 0
        -- The ether moves from the caller to the target, or the run fails with a state error.
        let state ←
          if transfers then
            (state.moveEther fork message.caller message.currentTarget message.value).mapError
              EvmError.state
          else pure state
        -- A message that moves ether may add a transfer log and a simulated transfer log.
        let substate :=
          if transfers then
            { substate with
              logs := pushTransferLog fork substate.logs message.caller message.currentTarget
                message.value
              simulatedLogs := pushSimulatedTransferLog fork substate.simulatedLogs
                message.caller message.currentTarget message.value message.isCallCode }
          else substate
        -- The frame starts from that state, that substate and the meter.
        let evm : Evm fork Meter := startFrame message state substate meter
        match message.codeAddress.filter (isProtocolVerifier fork) with
        -- The target is the precompile at `address`.
        | some address =>
          if message.disablePrecompiles then pure ⟨{ evm with running := false }, held⟩
          else
            pure ⟨exceptionalHalt evm (.protocolVerifierCall address), by
              simp only [exceptionalHalt, LawfulGasMeter.gasHeld_exhaust]
              exact Nat.zero_le _⟩
        -- With no precompile, the frame of the code runs.
        | none =>
        -- The message calls a precompile, or runs the frame of its code.
        match precompileAddress fork message with
        | some address =>
          -- With precompiles disabled, the frame stops at once.
          if message.disablePrecompiles then
            pure ⟨{ evm with running := false }, held⟩
          else
            -- Otherwise the precompile runs on the frame.
            match h : runPrecompile fork address evm with
            -- When the precompile runs, its frame `after` is returned.
            | .ok (some after) => pure ⟨after, Nat.le_trans (gasHeld_runPrecompile_le h) held⟩
            -- When no precompile runs, the frame stops at once.
            | .ok none => pure ⟨{ evm with running := false }, held⟩
            -- An error of the run aborts it, and a frame that ends is returned.
            | .error e => throw e
        | none =>
          match h : runFrame (step fork) (step_decreases fork) message.gas
              -- Each child runs from the state and the child substate of its caller.
              (fun caller child _ =>
                match child.target with
                -- A child with a target is a call.
                | some _ => processMessage fork child caller.state caller.substate.child
                -- A child with no target is a creation.
                | none => processCreateMessage fork child caller.state caller.substate.child)
              evm held with
          | .error e => throw e
          | .ok after => pure ⟨after, Nat.le_trans (gasHeld_runFrame_le h) held⟩) := by
  have key : ∀ (runChild : MessageRunner fork Meter message.gas) (evm : Evm fork Meter)
      (within : GasMeter.gasHeld evm.gas ≤ message.gas),
      runFrameWith (fun _ => pure ()) (step fork) (step_decreases fork) message.gas runChild
        evm within =
      match h : runFrame (step fork) (step_decreases fork) message.gas runChild evm within with
      | .error e => throw e
      | .ok after => pure ⟨after, Nat.le_trans (gasHeld_runFrame_le h) within⟩ := by
    intro runChild evm within
    symm
    split <;> rename_i hr <;> unfold runFrame at hr <;>
      cases hw : runFrameWith (fun _ => pure ()) (step fork) (step_decreases fork) message.gas
        runChild evm within <;>
      rw [hw] at hr <;>
      simp only [Functor.map, Except.map, pure, Except.pure, throw,
        throwThe, MonadExceptOf.throw, reduceCtorEq, Except.ok.injEq, Except.error.injEq] at hr ⊢
    · exact hr.symm
    · exact Subtype.ext hr.symm
  rw [processMessage, processMessageWith]
  show Except.map _ _ = Except.map _ _
  congr 1
  dsimp only
  cases Except.mapError EvmError.state (TransactionState.moveEther fork
      (startState fork message state) message.caller message.currentTarget message.value) <;>
    congr 1 <;> cases Option.filter (isProtocolVerifier fork) message.codeAddress <;>
    first | rfl | (cases precompileAddress fork message <;> first | rfl | exact key _ _ _)

/-- A creation with no observer unfolds to its run in the monad of errors. -/
theorem processCreateMessage_unfold [LawfulGasMeter Meter] (fork : Fork) (message : Message fork)
    -- The state, the substate and the meter that the creation starts from.
    (state : TransactionState) (substate : Substate) (meter : Meter)
    -- The meter holds at most the gas of the message.
    (held : GasMeter.gasHeld meter ≤ message.gas) :
    -- The run of the creation equals the following program.
    processCreateMessage fork message state substate meter held = (do
      -- It prepares the account at the target, or fails.
      let prepared ← prepareCreation fork state message.currentTarget
      -- It runs the message from the prepared state.
      let ⟨evm, used⟩ ← processMessage fork message prepared substate meter held
      -- It then deposits the code, with the state before the creation as the snapshot.
      match h : depositCode fork state evm with
      -- An error of the deposit aborts the run, and a frame that ends is returned.
      | .error e => throw e
      | .ok after => pure ⟨after, Nat.le_trans (gasHeld_depositCode_le h) used⟩) := by
  rw [processCreateMessage, processCreateMessageWith]
  cases prepareCreation fork state message.currentTarget <;> rfl

/-- The same writes as a snapshot, apart from the record of the created accounts. -/
structure SameWrites (tx snapshot : TransactionState) : Prop where
  accountWrites : tx.accountWrites = snapshot.accountWrites
  storageWrites : tx.storageWrites = snapshot.storageWrites
  codeWrites : tx.codeWrites = snapshot.codeWrites
  storageClears : tx.storageClears = snapshot.storageClears
  transientStorage : tx.transientStorage = snapshot.transientStorage
  /-- Both states hold the same vouches. -/
  vouchStorage : tx.vouchStorage = snapshot.vouchStorage

/-- A restored snapshot has the writes of the snapshot. -/
theorem sameWrites_restoreTxState (tx snapshot : TransactionState) :
    SameWrites (tx.restoreTxState snapshot) snapshot :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Same writes are reflexive. -/
theorem SameWrites.refl (tx : TransactionState) : SameWrites tx tx :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Same writes are symmetric. -/
theorem SameWrites.symm {a b : TransactionState} (h : SameWrites a b) : SameWrites b a :=
  ⟨h.accountWrites.symm, h.storageWrites.symm, h.codeWrites.symm, h.storageClears.symm,
    h.transientStorage.symm, h.vouchStorage.symm⟩

/-- Same writes are transitive. -/
theorem SameWrites.trans {a b c : TransactionState} (hab : SameWrites a b)
    (hbc : SameWrites b c) : SameWrites a c :=
  ⟨hab.accountWrites.trans hbc.accountWrites, hab.storageWrites.trans hbc.storageWrites,
    hab.codeWrites.trans hbc.codeWrites, hab.storageClears.trans hbc.storageClears,
    hab.transientStorage.trans hbc.transientStorage, hab.vouchStorage.trans hbc.vouchStorage⟩

/-- Recording an account read keeps the writes. -/
theorem SameWrites.recordAccountRead (tx : TransactionState) (address : Address) :
    SameWrites (tx.recordAccountRead address) tx :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Recording a storage read keeps the writes. -/
theorem SameWrites.recordStorageRead (tx : TransactionState) (address : Address) (key : Bytes32) :
    SameWrites (tx.recordStorageRead address key) tx :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Copying reads from another transaction keeps the writes. -/
theorem SameWrites.withReadsOf (tx other : TransactionState) :
    SameWrites (tx.withReadsOf other) tx :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Two states with the same writes and the same block state read the same optional accounts. -/
theorem SameWrites.getAccountOptional {tx snapshot : TransactionState}
    (h : SameWrites tx snapshot) (hp : tx.blockState = snapshot.blockState) (address : Address) :
    tx.getAccountOptional address = snapshot.getAccountOptional address := by
  simp only [TransactionState.getAccountOptional, h.accountWrites, hp]

/-- Two states with the same writes and the same block state read the same accounts. -/
theorem SameWrites.getAccount {tx snapshot : TransactionState}
    (h : SameWrites tx snapshot) (hp : tx.blockState = snapshot.blockState) (address : Address) :
    tx.getAccount address = snapshot.getAccount address := by
  simp only [TransactionState.getAccount, h.getAccountOptional hp address]

/-- Two states with the same writes and the same block state read the same code. -/
theorem SameWrites.getCode {tx snapshot : TransactionState}
    (h : SameWrites tx snapshot) (hp : tx.blockState = snapshot.blockState) (hash : Hash32) :
    tx.getCode hash = snapshot.getCode hash := by
  simp only [TransactionState.getCode, h.codeWrites, hp]

/-- Two states with the same writes and the same block state read the same storage. -/
theorem SameWrites.getStorage {tx snapshot : TransactionState}
    (h : SameWrites tx snapshot) (hp : tx.blockState = snapshot.blockState)
    (address : Address) (key : Bytes32) :
    tx.getStorage address key = snapshot.getStorage address key := by
  simp only [TransactionState.getStorage, h.storageWrites, h.storageClears, hp]

/-- The end of a message either rolls back a frame that failed, or keeps a frame with no error.

A rollback puts back the writes of the snapshot, and after a revert it rolls back the state gas. -/
theorem rollbackOnError_cases (snapshot : TransactionState) (evm : Evm fork Meter) :
    (evm.error.isSome = true ∧ rollbackOnError snapshot evm =
        { evm with
          state := evm.state.restoreTxState snapshot
          gas := if evm.error = some .revert then GasMeter.rollback evm.gas else evm.gas }) ∨
      (evm.error = none ∧ rollbackOnError snapshot evm = evm) := by
  unfold rollbackOnError
  split
  · exact .inl ⟨‹_›, rfl⟩
  · exact .inr ⟨Option.not_isSome_iff_eq_none.mp ‹_›, rfl⟩

/-- A message that fails leaves the writes of the transaction as they were before it.

The reads and the record of the created accounts may differ. -/
theorem processMessage_sameWrites_of_error [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {evm : Evm fork Meter}
    {used : GasMeter.gasHeld evm.gas ≤ message.gas}
    (h : processMessage fork message state substate meter held = .ok ⟨evm, used⟩)
    (failed : evm.error.isSome) : SameWrites evm.state state := by
  rw [processMessage_unfold] at h
  obtain ⟨ended, -, rolled⟩ := Base.map_ok_iff.mp h
  have hval := congrArg Subtype.val rolled
  simp only at hval
  subst hval
  rcases rollbackOnError_cases state ended.val with ⟨-, hr⟩ | ⟨hn, hr⟩ <;> rw [hr] at failed ⊢
  · exact sameWrites_restoreTxState _ _
  · simp [hn] at failed

/-- A message that fails ends with a state that rolls back to the state it started from.

It is a rollback, so it keeps the reads of the state that it rolls back. -/
theorem processMessage_state_of_error [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {evm : Evm fork Meter}
    {used : GasMeter.gasHeld evm.gas ≤ message.gas}
    (h : processMessage fork message state substate meter held = .ok ⟨evm, used⟩)
    (failed : evm.error.isSome) :
    ∃ ended : TransactionState, evm.state = ended.restoreTxState state := by
  rw [processMessage_unfold] at h
  obtain ⟨ended, -, rolled⟩ := Base.map_ok_iff.mp h
  have hval := congrArg Subtype.val rolled
  simp only at hval
  subst hval
  rcases rollbackOnError_cases state ended.val with ⟨-, hr⟩ | ⟨hn, hr⟩ <;> rw [hr] at failed ⊢
  · exact ⟨_, rfl⟩
  · simp [hn] at failed

/-- A message ends with at most the execution gas it was given. -/
theorem gasLeft_processMessage_le [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (_ : processMessage fork message state substate = .ok ended) :
    GasMeter.gasLeft ended.val.gas ≤ message.gas :=
  Nat.le_trans (LawfulGasMeter.gasLeft_le_gasHeld _) ended.property

/-- A creation ends with at most the execution gas it was given. -/
theorem gasLeft_processCreateMessage_le [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (_ : processCreateMessage fork message state substate = .ok ended) :
    GasMeter.gasLeft ended.val.gas ≤ message.gas :=
  Nat.le_trans (LawfulGasMeter.gasLeft_le_gasHeld _) ended.property

/-- From Glamsterdam, a message that reverts rolls its state gas back to the baseline.

The spill goes back to the execution gas, and the reservoir becomes the baseline. -/
theorem rollbackOnError_of_revert {snapshot : TransactionState} {evm : Evm fork StateGasMeter}
    (reverted : evm.error = some .revert) :
    (rollbackOnError snapshot evm).gas = evm.gas.restore := by
  simp [rollbackOnError, reverted, GasMeter.rollback]

/-- An exceptional halt keeps the meter it halted with: that meter has already rolled back. -/
theorem rollbackOnError_of_halt {snapshot : TransactionState} {evm : Evm fork Meter}
    {error : EvmError} (halted : evm.error = some error) (notRevert : error ≠ .revert) :
    (rollbackOnError snapshot evm).gas = evm.gas := by
  simp [rollbackOnError, halted, notRevert]

/-- A message that succeeds appends its logs and adds its refund. -/
theorem incorporateChild_of_success {caller child : Evm fork Meter} (ok : child.error = none) :
    (incorporateChild fork caller child).substate.logs =
        caller.substate.logs ++ child.substate.logs ∧
      (incorporateChild fork caller child).substate.refundCounter =
        caller.substate.refundCounter + child.substate.refundCounter := by
  simp [incorporateChild_eq, ok]

/-- A message that fails passes on no log, no refund, no account to delete and no access. -/
theorem incorporateChild_of_error {caller child : Evm fork Meter} (failed : child.error.isSome) :
    let after := incorporateChild fork caller child
    after.substate.logs = caller.substate.logs ∧
      after.substate.refundCounter = caller.substate.refundCounter ∧
      after.substate.accountsToDelete = caller.substate.accountsToDelete ∧
      after.substate.accessedAddresses = caller.substate.accessedAddresses ∧
      after.substate.accessedStorageKeys = caller.substate.accessedStorageKeys := by
  have : child.error.isNone = false := by cases h : child.error <;> simp_all
  simp [incorporateChild_eq, this]

omit [GasMeter Meter] in
/-- Outside Spurious Dragon to Paris, a failed message leaves the touched accounts alone. -/
theorem touchedOnError_of_outside {caller child : Evm fork Meter}
    (outside : fork < .spuriousDragon ∨ .paris ≤ fork) :
    touchedOnError fork caller child = caller.substate.touchedAccounts := by
  unfold touchedOnError
  split
  · rename_i h
    obtain ⟨h1, h2, -⟩ := h
    exfalso
    revert h1 h2 outside
    cases fork <;> decide
  · rfl

/-! ## The start of a message -/

/-- Before Paris, a message starts from the state with its target touched.

From Paris, it starts from the state it is sent from. -/
theorem startState_cases (message : Message fork) (state : TransactionState) :
    (fork < .paris ∧
        startState fork message state = state.touchAccount message.currentTarget) ∨
      (.paris ≤ fork ∧ startState fork message state = state) := by
  unfold startState
  split
  · exact .inl ⟨‹_›, rfl⟩
  · exact .inr ⟨Nat.le_of_not_lt ‹_›, rfl⟩

/-! ## The start of a creation -/

/-- A successful start of a creation wipes the storage of its address and records it as created.

From Spurious Dragon, it then raises the nonce of the address.

Before Spurious Dragon, it stops after the record. -/
theorem prepareCreation_eq_ok {state prepared : TransactionState} {address : Address}
    (h : prepareCreation fork state address = .ok prepared) :
    (.spuriousDragon ≤ fork ∧
        ((state.destroyStorage address).markAccountCreated address).incrementNonce fork address =
          .ok prepared) ∨
      (fork < .spuriousDragon ∧
        prepared = (state.destroyStorage address).markAccountCreated address) := by
  unfold prepareCreation at h
  split at h
  · exact .inl ⟨‹_›, Base.mapError_ok_iff.mp h⟩
  · cases h
    exact .inr ⟨Nat.gt_of_not_le ‹_›, rfl⟩

/-- From Spurious Dragon, the start of a creation raises the nonce of the wiped address. -/
theorem incrementNonce_eq_of_prepareCreation (hfork : .spuriousDragon ≤ fork)
    {state prepared : TransactionState} {address : Address}
    (h : prepareCreation fork state address = .ok prepared) :
    ((state.destroyStorage address).markAccountCreated address).incrementNonce fork address =
      .ok prepared := by
  rcases prepareCreation_eq_ok h with ⟨-, h⟩ | ⟨hlt, -⟩
  · exact h
  · exact absurd hfork (Nat.not_le_of_lt hlt)

/-- From Spurious Dragon, the start of a creation gives its address a nonce.

The address must not start with the greatest nonce, which the raise would wrap to 0. -/
theorem nonce_prepareCreation (hfork : .spuriousDragon ≤ fork) {target : Address}
    {state prepared : TransactionState}
    -- The nonce of the new address is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount target).nonce ≠ MAX_NONCE)
    (hp : prepareCreation fork state target = .ok prepared) :
    1 ≤ (prepared.getAccount target).nonce := by
  have hinc := incrementNonce_eq_of_prepareCreation hfork hp
  rw [(TransactionState.getAccount_incrementNonce hinc).1]
  exact UInt64.pos_iff_ne_zero.mpr (State.nonce_add_one_ne_zero guard)

/-- The start of a creation never fails: a raise of a nonce always succeeds. -/
theorem prepareCreation_ne_error {state : TransactionState} {address : Address}
    {e : EvmError} : prepareCreation fork state address ≠ .error e := by
  unfold prepareCreation
  dsimp only
  split
  · obtain ⟨_, h⟩ := TransactionState.incrementNonce_isOk fork
      ((state.destroyStorage address).markAccountCreated address) address
    rw [h]
    nofun
  · nofun

/-! ## The end of a creation -/

/-- A creation fails exactly when its message fails, from the prepared state, with that error.

The deposit of code never fails: a failed deposit still returns the frame.

The write of the code always succeeds. -/
theorem processCreateMessage_eq_error_iff [LawfulGasMeter Meter]
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {e : EvmError} :
    processCreateMessage fork message state substate meter held = .error e ↔
      ∃ prepared, prepareCreation fork state message.currentTarget = .ok prepared ∧
        processMessage fork message prepared substate meter held = .error e := by
  constructor
  · intro h
    rw [processCreateMessage_unfold] at h
    rcases bind_eq_error h with hp | ⟨prepared, hprep, h⟩
    · exact absurd hp prepareCreation_ne_error
    rcases bind_eq_error h with hm | ⟨⟨evm, used⟩, -, h⟩
    · exact ⟨prepared, hprep, hm⟩
    dsimp only at h
    split at h
    · rename_i hdep
      obtain ⟨_, hset⟩ := TransactionState.setCode_isOk fork evm.state evm.message.currentTarget
        evm.output
      simp only [depositCode, hset] at hdep
      repeat' split at hdep
      all_goals cases hdep
    · cases h
  · rintro ⟨prepared, hprep, hm⟩
    rw [processCreateMessage_unfold, hprep]
    simp only [bind, Except.bind, hm]

/-- A creation ends with a frame exactly when its message and the deposit of the code both end.

The message runs from the prepared state, and the deposit gives the frame of the creation. -/
theorem processCreateMessage_eq_ok_iff [LawfulGasMeter Meter]
    {message : Message fork} {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas}
    -- The frame at the end of the creation.
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }} :
    -- The creation ends with the frame `ended`.
    processCreateMessage fork message state substate meter held = .ok ended ↔
      ∃ prepared ran,
        -- The creation prepares the account at the target, which gives `prepared`.
        prepareCreation fork state message.currentTarget = .ok prepared ∧
        -- The message runs from `prepared` and ends with the frame `ran`.
        processMessage fork message prepared substate meter held = .ok ran ∧
        -- The deposit of the code of `ran`, with the state before the creation, gives `ended`.
        depositCode fork state ran.val = .ok ended.val := by
  constructor
  · intro h
    rw [processCreateMessage_unfold] at h
    obtain ⟨prepared, hprep, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨ran, hran, h⟩ := Base.bind_ok_iff.mp h
    refine ⟨prepared, ran, hprep, hran, ?_⟩
    obtain ⟨evm, used⟩ := ran
    dsimp only at h ⊢
    split at h
    · cases h
    · rename_i after hd
      rw [← Except.ok.inj h]
      exact hd
  · rintro ⟨prepared, ⟨evm, used⟩, hprep, hran, hdep⟩
    rw [processCreateMessage_unfold, hprep]
    simp only [bind, Except.bind, hran]
    dsimp only at hdep ⊢
    split
    · rename_i e hd
      rw [hd] at hdep
      cases hdep
    · rename_i after hd
      rw [hd] at hdep
      exact congrArg Except.ok (Subtype.ext (Except.ok.inj hdep))

/-! ## Errors that abort the run -/

/-- An error of the state aborts the run. -/
private theorem aborts_of_mapError_state {α : Type} {x : Except State.StateError α}
    {e : EvmError} (h : x.mapError EvmError.state = .error e) : e.aborts = true := by
  cases x <;> simp [Except.mapError] at h
  subst h
  rfl

/-- A message and a creation fail only with an error that aborts the run.

It is the induction on the gas of the message, as the messages of its code have less gas. -/
theorem aborts_of_process_eq_error [LawfulGasMeter Meter] (n : Nat) :
    ∀ message : Message fork, message.gas = n →
      (∀ state substate (meter : Meter) held e,
        processMessage fork message state substate meter held = .error e → e.aborts = true) ∧
      ∀ state substate (meter : Meter) held e,
        processCreateMessage fork message state substate meter held = .error e →
          e.aborts = true := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro message hn
    -- The messages of its code have less gas, so they fail only with an error that aborts.
    have runner : ∀ (caller : Evm fork Meter) (child : Message fork)
        (lt : child.gas < message.gas) e, (match child.target with
          | some _ => processMessage (Meter := Meter) fork child caller.state caller.substate.child
          | none => processCreateMessage (Meter := Meter) fork child caller.state
            caller.substate.child) = .error e → e.aborts = true := by
      intro caller child lt e h
      split at h
      · exact (ih child.gas (hn ▸ lt) child rfl).1 _ _ _ _ _ h
      · exact (ih child.gas (hn ▸ lt) child rfl).2 _ _ _ _ _ h
    have call : ∀ state substate (meter : Meter) held e,
        processMessage fork message state substate meter held = .error e → e.aborts = true := by
      intro state substate meter held e h
      rw [processMessage_unfold] at h
      simp only [Except.map] at h
      split at h
      · rename_i hdo
        cases h
        split at hdo
        all_goals
          rcases bind_eq_error hdo with hm | ⟨state1, -, hdo⟩
          · first
              | exact aborts_of_mapError_state hm
              | cases hm
          · repeat' split at hdo
            all_goals first
              | (cases hdo; done)
              | (rename_i hrun; cases hdo; exact runPrecompile_eq_error hrun)
              | (rename_i hrun; cases hdo; exact aborts_of_runFrame_eq_error runner hrun)
      · cases h
    refine ⟨call, fun state substate meter held e h => ?_⟩
    rw [processCreateMessage_unfold] at h
    rcases bind_eq_error h with hp | ⟨prepared, -, h⟩
    · exact absurd hp prepareCreation_ne_error
    · rcases bind_eq_error h with hm | ⟨⟨evm, used⟩, -, h⟩
      · exact call _ _ _ _ _ hm
      · split at h
        split at h
        · rename_i hdep
          cases h
          unfold depositCode at hdep
          dsimp only at hdep
          split at hdep
          · cases hdep
          split at hdep
          · cases hdep
          repeat' split at hdep
          all_goals first
            | (cases hdep; done)
            | (rcases bind_eq_error hdep with hm | ⟨_, -, hdep⟩
               · exact aborts_of_mapError_state hm
               · cases hdep)
        · cases h

/-! ## The deposit of code -/

omit [GasMeter Meter] in
/-- An indicator pending for the account of a creation is from Hegotá, and recorded for it. -/
theorem pendingIndicator_eq_some {evm : Evm fork Meter} {codeHash : Hash32}
    (h : pendingIndicator fork evm = some codeHash) :
    .hegota ≤ fork ∧ evm.state.pendingCode[evm.message.currentTarget]? = some codeHash := by
  unfold pendingIndicator at h
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

/-- A deposit of an indicator fails for returned data or for lack of gas, or deploys it.

A failure puts back the snapshot, leaves no gas and no output, and records its error.

A deposit needs empty output, pays for 23 bytes, and points the account to the stored indicator.

The indicator is then no longer pending. -/
theorem depositIndicator_eq (snapshot : TransactionState) (evm : Evm fork Meter)
    (codeHash : Hash32) :
    -- A failure, for returned data or, with no data, for lack of gas.
    (∃ e, (evm.output.isEmpty = false ∧ e = .selfDelegateWithOutput ∨
        evm.output.isEmpty = true ∧ chargeCodeDeposit fork evm.gas DELEGATION_SIZE = .error e) ∧
      depositIndicator fork snapshot evm codeHash = { evm with
        state := evm.state.restoreTxState snapshot, gas := GasMeter.exhaust evm.gas,
        output := .empty, error := some e }) ∨
    -- A deposit, after the charge for 23 bytes.
    (evm.output.isEmpty = true ∧ ∃ gas,
      chargeCodeDeposit fork evm.gas DELEGATION_SIZE = .ok gas ∧
      depositIndicator fork snapshot evm codeHash = { evm with gas, state :=
        ((evm.state.adoptCode evm.message.currentTarget codeHash).clearPendingCode
          evm.message.currentTarget) }) := by
  unfold depositIndicator
  dsimp only
  by_cases hout : evm.output.isEmpty = true
  · simp only [hout, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i e he
      exact .inl ⟨e, .inr ⟨trivial, he⟩, rfl⟩
    · rename_i gas hc
      exact .inr ⟨trivial, gas, hc, rfl⟩
  · simp only [hout, Bool.not_false, ↓reduceIte]
    exact .inl ⟨_, .inl ⟨trivial, rfl⟩, rfl⟩

/-- A deposit of an indicator keeps the substate and the memory of the init code.

Its state is the snapshot restored, or points the account to the indicator, no longer pending. -/
theorem depositIndicator_cases (snapshot : TransactionState) (evm : Evm fork Meter)
    (codeHash : Hash32) :
    -- The substate is kept.
    (depositIndicator fork snapshot evm codeHash).substate = evm.substate ∧
      -- The memory is kept.
      (depositIndicator fork snapshot evm codeHash).memory = evm.memory ∧
      -- The state is the snapshot restored after a failure.
      ((depositIndicator fork snapshot evm codeHash).state = evm.state.restoreTxState snapshot ∨
        -- Or the account takes the indicator, which is no longer pending.
        (depositIndicator fork snapshot evm codeHash).state =
          (evm.state.adoptCode evm.message.currentTarget codeHash).clearPendingCode
            evm.message.currentTarget) := by
  rcases depositIndicator_eq snapshot evm codeHash with ⟨_, -, h⟩ | ⟨-, _, -, h⟩ <;> rw [h]
  · exact ⟨rfl, rfl, .inl rfl⟩
  · exact ⟨rfl, rfl, .inr rfl⟩

/-- A successful deposit of code keeps the substate and the memory of the frame of the init code.

Its state is the snapshot restored, the state of that frame, or that state with the code set.

The code is the output of the frame.

From Hegotá, the account may instead point to an indicator pending for it, no longer pending. -/
theorem depositCode_cases {snapshot : TransactionState} {evm after : Evm fork Meter}
    -- The deposit succeeded.
    (h : depositCode fork snapshot evm = .ok after) :
    -- The substate and the memory are kept.
    after.substate = evm.substate ∧ after.memory = evm.memory ∧
      -- The state is the snapshot restored, or the state of the init code.
      (after.state = evm.state.restoreTxState snapshot ∨ after.state = evm.state ∨
        -- Or the output is written as code.
        evm.state.setCode fork evm.message.currentTarget evm.output = .ok after.state ∨
        -- Or the account takes the pending indicator, which is then cleared.
        ∃ codeHash, pendingIndicator fork evm = some codeHash ∧
          after.state = (evm.state.adoptCode evm.message.currentTarget codeHash).clearPendingCode
            evm.message.currentTarget) := by
  unfold depositCode at h
  dsimp only at h
  split at h
  · cases h
    exact ⟨rfl, rfl, .inl rfl⟩
  split at h
  · rename_i codeHash hp
    cases h
    obtain ⟨hs, hm, hc⟩ := depositIndicator_cases snapshot evm codeHash
    refine ⟨hs, hm, ?_⟩
    rcases hc with hc | hc
    · exact .inl hc
    · exact .inr (.inr (.inr ⟨codeHash, hp, hc⟩))
  split at h
  · cases h
    exact ⟨rfl, rfl, .inl rfl⟩
  split at h
  · cases h
    exact ⟨rfl, rfl, .inl rfl⟩
  split at h
  · cases h
    split
    · exact ⟨rfl, rfl, .inl rfl⟩
    · exact ⟨rfl, rfl, .inr (.inl rfl)⟩
  split at h
  · cases h
    exact ⟨rfl, rfl, .inl rfl⟩
  obtain ⟨st, hst, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact ⟨rfl, rfl, .inr (.inr (.inl (Base.mapError_ok_iff.mp hst)))⟩

/-- A deposit of code that ends with an error puts back the snapshot.

The only deposits that write code end with no error. -/
theorem depositCode_state_of_error {snapshot : TransactionState} {evm after : Evm fork Meter}
    (h : depositCode fork snapshot evm = .ok after) (failed : after.error.isSome) :
    after.state = evm.state.restoreTxState snapshot := by
  unfold depositCode at h
  dsimp only at h
  split at h
  · cases h
    rfl
  rename_i ok
  split at h
  · -- A failed deposit of an indicator rolls back, and a successful one has no error.
    cases h
    rcases depositIndicator_eq snapshot evm _ with ⟨_, -, he⟩ | ⟨-, _, -, he⟩
    · rw [he]
    · rw [he] at failed
      exact absurd failed ok
  split at h
  · cases h
    rfl
  split at h
  · cases h
    rfl
  split at h
  · cases h
    split
    · rfl
    · rename_i early
      simp only [early, ↓reduceIte] at failed
      exact absurd failed ok
  split at h
  · cases h
    rfl
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact absurd failed ok

/-- A creation that fails leaves the writes of the transaction as they were before it.

The reads and the record of the created accounts may differ. -/
theorem processCreateMessage_sameWrites_of_error [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processCreateMessage fork message state substate meter held = .ok ended)
    (failed : ended.val.error.isSome) : SameWrites ended.val.state state := by
  obtain ⟨_, _, -, -, deposit⟩ := processCreateMessage_eq_ok_iff.mp h
  rw [depositCode_state_of_error deposit failed]
  exact sameWrites_restoreTxState _ _

/-- A deposit of code puts back the state with an error, or keeps the substate with no error.

In the second case it keeps the state, stores the code, or adopts a pending indicator. -/
theorem depositCode_cases_error {snapshot : TransactionState} {evm after : Evm fork Meter}
    (h : depositCode fork snapshot evm = .ok after) :
    (after.state = evm.state.restoreTxState snapshot ∧ after.error ≠ none) ∨
      (evm.error = none ∧ after.error = none ∧ after.substate = evm.substate ∧
        (after.state = evm.state ∨
          evm.state.setCode fork evm.message.currentTarget evm.output = .ok after.state ∨
          ∃ codeHash, pendingIndicator fork evm = some codeHash ∧ after.state =
            (evm.state.adoptCode evm.message.currentTarget codeHash).clearPendingCode
              evm.message.currentTarget)) := by
  unfold depositCode at h
  dsimp only at h
  split at h
  · rename_i hs
    cases h
    exact .inl ⟨rfl, Option.isSome_iff_ne_none.mp hs⟩
  rename_i hok
  have hnone : evm.error = none := by simpa using hok
  split at h
  · rename_i codeHash hpend
    -- A deposit of an indicator fails, or points the account to it.
    cases h
    rcases depositIndicator_eq _ evm _ with ⟨_, -, he⟩ | ⟨-, _, -, he⟩
    · rw [he]
      exact .inl ⟨rfl, by simp⟩
    · rw [he]
      exact .inr ⟨hnone, hnone, rfl, .inr (.inr ⟨_, hpend, rfl⟩)⟩
  split at h
  · cases h
    exact .inl ⟨rfl, by simp⟩
  split at h
  · cases h
    exact .inl ⟨rfl, by simp⟩
  split at h
  · cases h
    split
    · exact .inl ⟨rfl, by simp⟩
    · exact .inr ⟨hnone, hnone, rfl, .inl rfl⟩
  split at h
  · cases h
    exact .inl ⟨rfl, by simp⟩
  obtain ⟨st, hst, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact .inr ⟨hnone, hnone, rfl, .inr (.inl (Base.mapError_ok_iff.mp hst))⟩

/-- A failed init code ends its creation with one rollback, to the state before the creation. -/
theorem depositCode_rollbackOnError
    -- The state from before the creation, and any state that the init code rolls back to.
    (state prepared : TransactionState)
    -- The frame that ends the init code.
    (evm : Evm fork Meter)
    -- The init code failed.
    (failed : evm.error.isSome) :
    -- The deposit succeeds and keeps the frame of the init code, apart from its state and meter.
    depositCode fork state (rollbackOnError prepared evm) =
      .ok { evm with
        -- Its state is the state from before the creation, with the records that a rollback keeps.
        state := evm.state.restoreTxState state
        -- A revert rolls back its meter, and an exceptional halt keeps it.
        gas := if evm.error = some .revert then GasMeter.rollback evm.gas else evm.gas } := by
  simp [rollbackOnError, depositCode, failed, State.TransactionState.restoreTxState_restoreTxState]

/-- A code address that the transaction maps to a precompile of the fork names that precompile. -/
theorem precompileAddress_of_precompiles {message : Message fork} {code precompile : Address}
    (hcode : message.codeAddress = some code)
    (hmap : message.txEnv.precompiles code = some precompile)
    (hpre : Precompiles.isPrecompile fork precompile.toU256.toNat = true) :
    precompileAddress fork message = some precompile.toU256.toNat := by
  simp only [precompileAddress, hcode, Option.bind_some, hmap, hpre, ↓reduceIte]

/-- A message to a precompile with precompiles off ends with no error, no output and its meter. -/
theorem processMessage_of_disablePrecompiles [LawfulGasMeter Meter] {message : Message fork}
    -- The state, the substate and the meter that the message starts from.
    {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ message.gas}
    -- The frame at the end of the message, and the address of a precompile.
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }} {address : Nat}
    -- The message calls the precompile at `address`.
    (hpre : precompileAddress fork message = some address)
    -- The message has precompiles off.
    (hoff : message.disablePrecompiles = true)
    -- The message runs and ends with the frame `ended`.
    (h : processMessage fork message state substate meter held = .ok ended) :
    ended.val.error = none ∧ ended.val.output = .empty ∧ ended.val.gas = meter := by
  rw [processMessage_unfold] at h
  unfold startState at h
  obtain ⟨ended0, hdo, rfl⟩ := Base.map_ok_iff.mp h
  split at hdo <;> (dsimp only at hdo; split at hdo)
  all_goals
    obtain ⟨state1, -, hdo⟩ := Base.bind_ok_iff.mp hdo
    -- A message to a protocol verifier with precompiles off also stops at once.
    split at hdo
    · cases hdo
      simp [rollbackOnError, startFrame]
    · simp only [hpre] at hdo
      cases hdo
      simp [rollbackOnError, startFrame]

/-- A message to a protocol verifier with precompiles off ends with no error, no output, its gas. -/
theorem processMessage_of_verifierDelegate [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }} {address : Address}
    (hcode : message.codeAddress = some address) (hv : isProtocolVerifier fork address = true)
    (hoff : message.disablePrecompiles = true)
    (h : processMessage fork message state substate meter held = .ok ended) :
    ended.val.error = none ∧ ended.val.output = .empty ∧ ended.val.gas = meter := by
  rw [processMessage_unfold] at h
  unfold startState at h
  obtain ⟨ended0, hdo, rfl⟩ := Base.map_ok_iff.mp h
  split at hdo <;> (dsimp only at hdo; split at hdo)
  all_goals
    obtain ⟨state1, -, hdo⟩ := Base.bind_ok_iff.mp hdo
    simp only [hcode, Option.filter, hv, ite_true] at hdo
    cases hdo
    simp [rollbackOnError, startFrame]

end EthLib.Execution.Evm
