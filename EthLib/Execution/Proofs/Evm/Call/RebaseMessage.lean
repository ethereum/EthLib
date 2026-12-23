module

public import EthLib.Execution.Proofs.Evm.Call.RebaseRun
public import EthLib.Execution.Proofs.Evm.Call.MessageCall

/-!
# Proofs: a message on a rebased meter

A message from the meter of a first frame ends as the rebased end of the fresh message.

That holds when the code of the message runs alike from both start frames.

Source: [EIP-8037][eip8037], its reservoir model and its accounting for halts and reverts.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (ExceptRel Fork)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} (first : StateGasMeter) (gas : Nat)

/-- The frame `after` of the run from `first` ends as the rebased end of the frame `fresh`.

It has stopped, and it is `fresh` rebased up to its meter.

Its meter settles by the error of `fresh` to the rebased end meter of `fresh`. -/
def EndsRebased (fresh after : Evm fork StateGasMeter) : Prop :=
  -- The frame has stopped.
  after.running = false ∧
    -- It is the rebased fresh frame, with its own meter.
    after = { fresh.rebaseTop first gas with gas := after.gas } ∧
    -- Its meter settles to the rebased end meter of the fresh frame.
    after.gas.settle fresh.error = first.rebaseEnd fresh.error fresh.gas

/-- A frame with another meter settles to that frame with the settled meter of the first. -/
theorem Evm.settleFailure_with_gas (e : Evm fork StateGasMeter) (meter : StateGasMeter) :
    { e.settleFailure with gas := meter } = { e with gas := meter } := by
  unfold Evm.settleFailure
  split <;> rfl

/-- A frame that stopped ends as the rebased end of `fresh` when it settles as its rebase. -/
theorem endsRebased_of_settleFailure {fresh after : Evm fork StateGasMeter}
    (stopped : fresh.running = false)
    (h : after.settleFailure = (fresh.rebaseTop first gas).settleFailure) :
    EndsRebased first gas fresh after := by
  have hrun : after.running = false := by
    simpa [stopped] using congrArg Evm.running h
  have herr : after.error = fresh.error := by
    simpa using congrArg Evm.error h
  refine ⟨hrun, ?_, ?_⟩
  · have := congrArg (fun e => { e with gas := after.gas }) h
    simpa only [Evm.settleFailure_with_gas] using this
  · have := congrArg Evm.gas h
    unfold Evm.settleFailure at this
    simpa [hrun, stopped, herr, StateGasMeter.rebaseEnd] using this

/-- A frame that ends as the rebased end of `fresh`, with a settled meter, is that end. -/
theorem EndsRebased.eq {fresh after : Evm fork StateGasMeter}
    (h : EndsRebased first gas fresh after)
    (settled : after.gas.settle after.error = after.gas) :
    after = { fresh.rebaseTop first gas with gas := first.rebaseEnd fresh.error fresh.gas } := by
  obtain ⟨-, hframe, hgas⟩ := h
  have herr : after.error = fresh.error := by
    rw [hframe]; rfl
  rw [← hgas, ← herr, settled]
  exact hframe

/-- An exceptional halt ends as the rebased end of the halt, for any other error than a revert. -/
theorem endsRebased_exceptionalHalt (e : Evm fork StateGasMeter) {err : EvmError}
    (h : err ≠ .revert) :
    EndsRebased first gas (exceptionalHalt e err) (exceptionalHalt (e.rebaseTop first gas) err) :=
  endsRebased_of_settleFailure first gas rfl (by
    rw [Evm.settleFailure_exceptionalHalt, exceptionalHalt_rebaseTop first gas e h])

/-- The rollback of a failed message keeps the match with the rebased end. -/
theorem EndsRebased.rollbackOnError {fresh after : Evm fork StateGasMeter}
    (h : EndsRebased first gas fresh after) (snapshot : TransactionState) :
    EndsRebased first gas (rollbackOnError snapshot fresh) (rollbackOnError snapshot after) := by
  obtain ⟨hrun, hframe, hgas⟩ := h
  obtain ⟨pc, stack, memory, code, flags, meter, running, message, output, returnData, state,
    substate, error⟩ := after
  simp only [Evm.rebaseTop, Evm.mk.injEq] at hframe
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hframe
  simp only at hrun hgas
  unfold Evm.rollbackOnError
  split
  · refine ⟨hrun, rfl, ?_⟩
    simp only [StateGasMeter.rebaseEnd] at hgas ⊢
    split
    · rename_i hrev
      rw [hrev] at hgas ⊢
      simp only [StateGasMeter.settle, reduceCtorEq, ↓reduceIte] at hgas ⊢
      show meter.restore.restore = (first.rebase fresh.gas.restore).restore
      rw [StateGasMeter.restore_rebase_restore, ← hgas]
      rfl
    · exact hgas
  · exact ⟨hrun, rfl, hgas⟩

/-- A frame that stopped with no error ends as the rebased end of itself, once rebased. -/
theorem endsRebased_rebaseTop {fresh : Evm fork StateGasMeter} (stopped : fresh.running = false)
    (succeeded : fresh.error = none) :
    EndsRebased first gas fresh (fresh.rebaseTop first gas) :=
  ⟨by simpa using stopped, rfl, by simp [succeeded]⟩

/-- A frame that keeps its meter and its error, and changes its state, keeps the match. -/
theorem EndsRebased.with_state {fresh after : Evm fork StateGasMeter}
    (h : EndsRebased first gas fresh after) (state : TransactionState) :
    EndsRebased first gas { fresh with state } { after with state } := by
  obtain ⟨hrun, hframe, hgas⟩ := h
  refine ⟨hrun, ?_, hgas⟩
  rw [hframe]
  rfl

/-! ## The start of the message -/

/-- The start frame of the fresh message, rebased on `first`, is the start frame from `first`. -/
theorem startFrame_rebaseTop (message : Message fork) (entry : TransactionState)
    (entrySubstate : Substate) :
    (startFrame { message with gas := first.gasLeft } entry entrySubstate
        (StateGasMeter.start first.gasLeft first.reservoir)).rebaseTop first message.gas =
      startFrame message entry entrySubstate first := by
  simp only [startFrame, Evm.rebaseTop, StateGasMeter.rebase_start]

/-- The check of the code of the signer of ECRECOVER agrees on the rebased frame.

The frame must have stopped with no error, as a paid precompile has. -/
theorem checkSignerCode_rebased (signer : Base.Address) (e : Evm fork StateGasMeter)
    -- The frame has stopped.
    (stopped : e.running = false)
    -- The frame has no error.
    (succeeded : e.error = none) :
    -- Both checks fail alike.
    (∃ err, checkSignerCode signer e = .error err ∧
        checkSignerCode signer (e.rebaseTop first gas) = .error err) ∨
      -- Or the check from `first` ends as the rebased end of the other.
      ∃ y z, checkSignerCode signer e = .ok y ∧
        checkSignerCode signer (e.rebaseTop first gas) = .ok z ∧ EndsRebased first gas y z := by
  unfold checkSignerCode
  dsimp only
  rw [accessAddress_rebaseTop, chargeGas_rebaseTop]
  cases hc : chargeGas (accessAddress e signer).2 (externalBaseCost fork (accessAddress e signer).1)
    with
  | error err =>
    have oog := chargeGas_eq_error hc
    subst oog
    exact .inr ⟨_, _, rfl, rfl, endsRebased_exceptionalHalt first gas e (by decide)⟩
  | ok paid =>
    -- The charge and the access keep the frame stopped with no error.
    have hpaid : paid.running = false ∧ paid.error = none := by
      unfold chargeGas at hc
      cases hg : GasMeter.charge (accessAddress e signer).2.gas
          (externalBaseCost fork (accessAddress e signer).1) with
      | error _ =>
        rw [hg] at hc
        cases hc
      | ok _ =>
        rw [hg] at hc
        cases hc
        unfold accessAddress
        split <;> exact ⟨stopped, succeeded⟩
    simp only [Functor.map, Except.map, recordAccountRead_rebaseTop, Evm.state_rebaseTop,
      Evm.message_rebaseTop]
    cases ((recordAccountRead paid signer).state.getAccountCode signer).mapError EvmError.state
      with
    | error err => exact .inl ⟨err, rfl, rfl⟩
    | ok code =>
      refine .inr ?_
      simp only [bind, Except.bind, pure, Except.pure]
      split
      · exact ⟨_, _, rfl, rfl, endsRebased_rebaseTop first gas hpaid.1 hpaid.2⟩
      split
      · exact ⟨_, _, rfl, rfl, endsRebased_rebaseTop first gas hpaid.1 hpaid.2⟩
      · exact ⟨_, _, rfl, rfl,
          endsRebased_rebaseTop first gas (fresh := { recordAccountRead paid signer with
            output := .empty }) hpaid.1 hpaid.2⟩

/-- A precompile on the rebased frame ends as the rebased end of the precompile on the frame.

The frame must have no error, as a start frame has none. -/
theorem runPrecompile_rebased (address : Nat) (e : Evm fork StateGasMeter)
    -- The frame has no error.
    (succeeded : e.error = none) :
    -- No precompile runs on either frame.
    (runPrecompile fork address e = .ok none ∧
        runPrecompile fork address (e.rebaseTop first gas) = .ok none) ∨
      -- Or both fail alike, in the check of the signer of ECRECOVER from Hegotá.
      (∃ err, runPrecompile fork address e = .error err ∧
        runPrecompile fork address (e.rebaseTop first gas) = .error err) ∨
      -- Or it runs on both, and the frame from `first` ends as the rebased end of the other.
      ∃ y z, runPrecompile fork address e = .ok (some y) ∧
        runPrecompile fork address (e.rebaseTop first gas) = .ok (some z) ∧
        EndsRebased first gas y z := by
  unfold runPrecompile
  simp only [Evm.message_rebaseTop, Evm.gas_rebaseTop, gasLeft_rebase]
  rcases Precompiles.run fork address e.message.calldata (GasMeter.gasLeft e.gas) with
    _ | _ | output
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inr ⟨_, _, rfl, rfl, endsRebased_exceptionalHalt first gas e (by simp)⟩)
  · have hc : GasMeter.charge (first.rebase e.gas)
        ((Precompiles.price fork address e.message.calldata).getD 0) =
        first.rebase <$> GasMeter.charge e.gas
          ((Precompiles.price fork address e.message.calldata).getD 0) :=
      StateGasMeter.charge_rebase first _ _
    simp only [hc]
    rcases hcharge : GasMeter.charge e.gas
        ((Precompiles.price fork address e.message.calldata).getD 0) with err | meter
    · have hout := (StateGasMeter.charge_eq_error_iff.mp hcharge).2
      subst hout
      exact .inr (.inr ⟨_, _, rfl, rfl, endsRebased_exceptionalHalt first gas e (by simp)⟩)
    · let paid : Evm fork StateGasMeter := { e with gas := meter, output, running := false }
      have done : ∃ y z, Except.ok (some paid) = (.ok (some y) : Except EvmError _) ∧
          Except.ok (some (paid.rebaseTop first gas)) = (.ok (some z) : Except EvmError _) ∧
          EndsRebased first gas y z :=
        ⟨paid, paid.rebaseTop first gas, rfl, rfl, endsRebased_rebaseTop first gas rfl succeeded⟩
      dsimp only [Functor.map, Except.map]
      split
      · split
        · rename_i signer _
          rcases checkSignerCode_rebased first gas signer paid rfl succeeded with
            ⟨err, hy, hz⟩ | ⟨y, z, hy, hz, hends⟩
          · refine .inr (.inl ⟨err, ?_, ?_⟩)
            · show some <$> checkSignerCode signer paid = _
              rw [hy]
              rfl
            · show some <$> checkSignerCode signer (paid.rebaseTop first gas) = _
              rw [hz]
              rfl
          · refine .inr (.inr ⟨y, z, ?_, ?_, hends⟩)
            · show some <$> checkSignerCode signer paid = _
              rw [hy]
              rfl
            · show some <$> checkSignerCode signer (paid.rebaseTop first gas) = _
              rw [hz]
              rfl
        · exact .inr (.inr done)
      · exact .inr (.inr done)

/-! ## The deposit of code -/

/-- The charge of a deposit of code commutes with the rebase of the meter. -/
theorem chargeCodeDeposit_rebase (meter : StateGasMeter) (size : Nat) :
    chargeCodeDeposit fork (first.rebase meter) size =
      first.rebase <$> chargeCodeDeposit fork meter size := by
  have hc : ∀ amount, GasMeter.charge (first.rebase meter) amount =
      first.rebase <$> GasMeter.charge meter amount :=
    fun _ => StateGasMeter.charge_rebase first _ _
  unfold chargeCodeDeposit
  split
  · rw [hc]
    cases GasMeter.charge meter _ with
    | error e => rfl
    | ok charged => exact StateGasMeter.chargeState_rebase first charged _
  · exact hc _

/-- The charge of a deposit of code fails only by running out of gas. -/
theorem eq_outOfGas_of_chargeCodeDeposit {meter : StateGasMeter} {size : Nat} {e : EvmError}
    (h : chargeCodeDeposit fork meter size = .error e) : e = .outOfGas := by
  unfold chargeCodeDeposit at h
  split at h
  · cases hc : GasMeter.charge meter (GasCosts.OPCODE_KECCAK256_PER_WORD * wordCount size) with
    | error e' =>
      rw [hc] at h
      cases h
      exact (StateGasMeter.charge_eq_error_iff.mp hc).2
    | ok charged =>
      rw [hc] at h
      exact (StateGasMeter.chargeState_eq_error_iff.mp h).2
  · exact (StateGasMeter.charge_eq_error_iff.mp h).2

/-- A failed deposit keeps the match with the rebased end, for any other error than a revert. -/
theorem endsRebased_failedDeposit {fresh : Evm fork StateGasMeter}
    -- The fresh frame has stopped.
    (stopped : fresh.running = false)
    -- Take the state and the output of the failed deposit.
    (state : TransactionState) (output : ByteArray)
    -- The error is not a revert.
    {error : EvmError} (notRevert : error ≠ .revert) :
    -- The fresh frame with the error ends as the rebased frame with the error.
    EndsRebased first gas
      { fresh with state, gas := GasMeter.exhaust fresh.gas, output, error := some error }
      { fresh.rebaseTop first gas with
        state, gas := GasMeter.exhaust (fresh.rebaseTop first gas).gas, output,
        error := some error } := by
  refine ⟨stopped, rfl, ?_⟩
  show (first.rebase fresh.gas).halt.settle (some error) =
    first.rebaseEnd (some error) fresh.gas.halt
  rw [StateGasMeter.settle_halt, StateGasMeter.rebaseEnd_of_ne first notRevert,
    StateGasMeter.halt_rebase_halt]

/-- The pending indicator of a frame stays on the rebased frame. -/
theorem pendingIndicator_rebaseTop (e : Evm fork StateGasMeter) :
    pendingIndicator fork (e.rebaseTop first gas) = pendingIndicator fork e := rfl

/-- The deposit of a pending indicator keeps the match with the rebased end. -/
theorem endsRebased_depositIndicator {fresh : Evm fork StateGasMeter}
    -- The fresh frame has stopped with no error.
    (stopped : fresh.running = false) (succeeded : fresh.error = none)
    -- Take the state before the creation and the pending code hash.
    (snapshot : TransactionState) (codeHash : Base.Hash32) :
    -- The deposit on the fresh frame ends as the deposit on the rebased frame.
    EndsRebased first gas (depositIndicator fork snapshot fresh codeHash)
      (depositIndicator fork snapshot (fresh.rebaseTop first gas) codeHash) := by
  unfold depositIndicator
  simp only [Evm.output_rebaseTop, Evm.gas_rebaseTop, Evm.state_rebaseTop,
    Evm.message_rebaseTop, chargeCodeDeposit_rebase]
  split
  · exact endsRebased_failedDeposit first gas stopped _ _ (by decide)
  cases hc : chargeCodeDeposit fork fresh.gas DELEGATION_SIZE with
  | error e =>
    have he := eq_outOfGas_of_chargeCodeDeposit hc
    subst he
    exact endsRebased_failedDeposit first gas stopped _ _ (by decide)
  | ok charged =>
    simp only [Functor.map, Except.map]
    -- The indicator is adopted alike on both frames.
    let target := fresh.message.currentTarget
    let state := (fresh.state.adoptCode target codeHash).clearPendingCode target
    exact endsRebased_rebaseTop first gas (fresh := { fresh with gas := charged, state })
      stopped succeeded

/-- The deposit of code keeps the match with the rebased end. -/
theorem EndsRebased.depositCode {fresh after : Evm fork StateGasMeter}
    (h : EndsRebased first gas fresh after) (snapshot : TransactionState) :
    ExceptRel (EndsRebased first gas) (depositCode fork snapshot fresh)
      (depositCode fork snapshot after) := by
  have herr : after.error = fresh.error := by
    rw [h.2.1]
    rfl
  have hstate : after.state = fresh.state := by
    rw [h.2.1]
    rfl
  unfold Evm.depositCode
  by_cases failed : fresh.error.isSome
  · have failed' : after.error.isSome := by
      rw [herr]
      exact failed
    simp only [failed, failed', ↓reduceIte, ExceptRel.ok_ok, hstate]
    exact h.with_state first gas _
  · have succeeded : fresh.error = none := by simpa using failed
    -- With no error, the frame from `first` is the rebased frame.
    have hafter : after = fresh.rebaseTop first gas := by
      obtain ⟨-, hframe, hgas⟩ := h
      rw [succeeded, StateGasMeter.settle_none, StateGasMeter.rebaseEnd_none] at hgas
      rw [hframe, hgas]
      rfl
    have stopped : fresh.running = false := by
      simpa [hafter] using h.1
    subst hafter
    simp only [failed, Evm.error_rebaseTop, Evm.output_rebaseTop, Evm.gas_rebaseTop,
      Evm.state_rebaseTop, Evm.message_rebaseTop, Bool.false_eq_true, ↓reduceIte,
      chargeCodeDeposit_rebase, pendingIndicator_rebaseTop]
    -- From Hegotá, a pending indicator is deposited in place of the output.
    split
    · exact endsRebased_depositIndicator first gas stopped succeeded _ _
    split
    · exact endsRebased_failedDeposit first gas stopped _ _ (by decide)
    split
    · exact endsRebased_failedDeposit first gas stopped _ _ (by decide)
    cases hc : chargeCodeDeposit fork fresh.gas fresh.output.size with
    | error e =>
      have he := eq_outOfGas_of_chargeCodeDeposit hc
      subst he
      simp only [Functor.map, Except.map]
      split
      · exact endsRebased_failedDeposit first gas stopped _ _ (by decide)
      · exact ⟨stopped, rfl, by simp [succeeded]⟩
    | ok charged =>
      simp only [Functor.map, Except.map]
      split
      · exact endsRebased_failedDeposit first gas stopped _ _ (by decide)
      · cases (fresh.state.setCode fork fresh.message.currentTarget fresh.output).mapError
            EvmError.state with
        | error e => rfl
        | ok state =>
          exact endsRebased_rebaseTop first gas (fresh := { fresh with gas := charged, state })
            stopped succeeded

/-! ## The message -/

/-- The fresh meter with the gas left and the reservoir of a meter holds at most that gas left. -/
theorem StateGasMeter.gasHeld_start_gasLeft (meter : StateGasMeter) :
    GasMeter.gasHeld (StateGasMeter.start meter.gasLeft meter.reservoir) ≤ meter.gasLeft :=
  Nat.le_of_eq (Nat.add_zero _)

/-- A call from `first` ends as the rebased end of the call from a fresh meter.

The fresh meter has the gas left and the reservoir of `first`, and the fresh message that gas.

The run of the code of the call must end alike from both start frames. -/
theorem processMessage_endsRebased {message : Message fork} {state : TransactionState}
    {substate : Substate}
    -- The meter `first` holds at most the gas of the message.
    (held : GasMeter.gasHeld first ≤ message.gas)
    -- From each state that the call enters, with no precompile, the code runs alike.
    (frames : ∀ entry entrySubstate, Entered fork message state substate entry entrySubstate →
      precompileAddress fork message = none → ∀ withinFresh withinRebased,
      ExceptRel (SettlesRebased first message.gas)
        (runFrame (step fork) (step_decreases fork) first.gasLeft
          (processRunner fork first.gasLeft)
          (startFrame { message with gas := first.gasLeft } entry entrySubstate
            (StateGasMeter.start first.gasLeft first.reservoir)) withinFresh)
        (runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
          (startFrame message entry entrySubstate first) withinRebased)) :
    -- The call from `first` ends as the rebased end of the fresh call, or both fail alike.
    ExceptRel (fun fresh after => EndsRebased first message.gas fresh.val after.val)
      (processMessage fork { message with gas := first.gasLeft } state substate
        (StateGasMeter.start first.gasLeft first.reservoir)
        (StateGasMeter.gasHeld_start_gasLeft first))
      (processMessage fork message state substate first held) := by
  rw [processMessage_unfold, processMessage_unfold]
  refine ExceptRel.map (r := fun fresh after => EndsRebased first message.gas fresh.val after.val)
    ?_ fun h => h.rollbackOnError first message.gas state
  have hpre : precompileAddress fork { message with gas := first.gasLeft } =
      precompileAddress fork message := rfl
  dsimp only at hpre ⊢
  rw [hpre]
  -- The substate that the frame starts with.
  generalize hsub : (if message.shouldTransferValue = true ∧ message.value ≠ 0 then
      ({ substate with
        logs := pushTransferLog fork substate.logs message.caller message.currentTarget
          message.value
        simulatedLogs := pushSimulatedTransferLog fork substate.simulatedLogs message.caller
          message.currentTarget message.value message.isCallCode } : Substate)
    else substate) = entrySubstate
  -- The message enters a state, after the move of its value when it moves one.
  split <;> refine ExceptRel.bind_same fun entry hentry => ?_ <;> rename_i transfers
  all_goals
    have hentered : Entered fork message state substate entry entrySubstate := by
      first
      | exact .inr ⟨transfers, Base.mapError_ok_iff.mp hentry,
          by rw [← hsub, ite_eq_left transfers]⟩
      | exact .inl ⟨transfers, (Except.ok.inj hentry).symm,
          by rw [← hsub, ite_eq_right transfers]⟩
    clear hentry hsub
  all_goals
    -- The start frame from `first` is the rebased fresh start frame.
    have hstart := (startFrame_rebaseTop first message entry entrySubstate).symm
    -- From Glamsterdam, a call to a protocol verifier stops or halts alike on both frames.
    rcases message.codeAddress.filter (isProtocolVerifier fork) with _ | verifier
    rotate_left
    · dsimp only
      split
      · refine ExceptRel.ok_ok.mpr ?_
        dsimp only
        rw [hstart]
        exact endsRebased_rebaseTop first message.gas
          (fresh := { startFrame { message with gas := first.gasLeft } entry entrySubstate
            (StateGasMeter.start first.gasLeft first.reservoir) with running := false }) rfl rfl
      · refine ExceptRel.ok_ok.mpr ?_
        dsimp only
        rw [hstart]
        exact endsRebased_exceptionalHalt first message.gas _ nofun
    dsimp only
    cases hp : precompileAddress fork message with
    | none =>
      dsimp only
      have hrel :=
        frames entry entrySubstate hentered hp (StateGasMeter.gasHeld_start_gasLeft first) held
      split <;> split <;> rename_i y hfresh z hrebased
      · have h : ExceptRel (ε := EvmError) (SettlesRebased (fork := fork) first message.gas)
            (.error y) (.error z) := by
          rw [← hfresh, ← hrebased]
          exact hrel
        exact h
      · have h : ExceptRel (ε := EvmError) (SettlesRebased (fork := fork) first message.gas)
            (.error y) (.ok z) := by
          rw [← hfresh, ← hrebased]
          exact hrel
        exact absurd h id
      · have h : ExceptRel (ε := EvmError) (SettlesRebased (fork := fork) first message.gas)
            (.ok y) (.error z) := by
          rw [← hfresh, ← hrebased]
          exact hrel
        exact absurd h id
      · have h : ExceptRel (ε := EvmError) (SettlesRebased (fork := fork) first message.gas)
            (.ok y) (.ok z) := by
          rw [← hfresh, ← hrebased]
          exact hrel
        exact endsRebased_of_settleFailure first message.gas (running_runFrame hfresh) h
    | some address =>
      dsimp only
      split
      · refine ExceptRel.ok_ok.mpr ?_
        dsimp only
        rw [hstart]
        exact endsRebased_rebaseTop first message.gas rfl rfl
      · rcases runPrecompile_rebased first message.gas address
          (startFrame { message with gas := first.gasLeft } entry entrySubstate
            (StateGasMeter.start first.gasLeft first.reservoir)) rfl with
          ⟨hfresh, hrebased⟩ | ⟨err, hfresh, hrebased⟩ | ⟨y, z, hfresh, hrebased, hends⟩ <;>
        rw [← hstart] at hrebased <;>
        split <;> rename_i h <;> rw [hfresh] at h <;> cases h <;>
        split <;> rename_i h' <;> rw [hrebased] at h' <;> cases h'
        · -- No precompile runs, and both frames stop at once.
          refine ExceptRel.ok_ok.mpr ?_
          dsimp only
          rw [hstart]
          exact endsRebased_rebaseTop first message.gas
            (fresh := { startFrame { message with gas := first.gasLeft } entry entrySubstate
              (StateGasMeter.start first.gasLeft first.reservoir) with running := false }) rfl rfl
        · -- Both checks of the signer fail with the same error.
          rfl
        · -- The precompile runs on both frames.
          exact hends

/-- A creation from `first` ends as the rebased end of the creation from a fresh meter.

The fresh meter has the gas left and the reservoir of `first`, and the fresh message that gas.

The run of the init code must end alike from both start frames. -/
theorem processCreateMessage_endsRebased {message : Message fork} {state : TransactionState}
    {substate : Substate}
    -- The meter `first` holds at most the gas of the message.
    (held : GasMeter.gasHeld first ≤ message.gas)
    -- From each prepared state and each state that the creation enters, the init code runs alike.
    (frames : ∀ prepared, prepareCreation fork state message.currentTarget = .ok prepared →
      ∀ entry entrySubstate, Entered fork message prepared substate entry entrySubstate →
      precompileAddress fork message = none → ∀ withinFresh withinRebased,
      ExceptRel (SettlesRebased first message.gas)
        (runFrame (step fork) (step_decreases fork) first.gasLeft
          (processRunner fork first.gasLeft)
          (startFrame { message with gas := first.gasLeft } entry entrySubstate
            (StateGasMeter.start first.gasLeft first.reservoir)) withinFresh)
        (runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
          (startFrame message entry entrySubstate first) withinRebased)) :
    -- The creation from `first` ends as the rebased end of the fresh one, or both fail alike.
    ExceptRel (fun fresh after => EndsRebased first message.gas fresh.val after.val)
      (processCreateMessage fork { message with gas := first.gasLeft } state substate
        (StateGasMeter.start first.gasLeft first.reservoir)
        (StateGasMeter.gasHeld_start_gasLeft first))
      (processCreateMessage fork message state substate first held) := by
  rw [processCreateMessage_unfold, processCreateMessage_unfold]
  refine ExceptRel.bind_same fun prepared hprepared => ?_
  refine ExceptRel.bind
    (processMessage_endsRebased first held (frames prepared hprepared))
    fun {y z} hends _ _ => ?_
  revert hends
  obtain ⟨y, -⟩ := y
  obtain ⟨z, -⟩ := z
  intro hends
  have hdeposit := EndsRebased.depositCode first message.gas hends state
  dsimp only
  split <;> split <;> rename_i a hfresh b hrebased <;> rw [hfresh, hrebased] at hdeposit
  · exact hdeposit
  · exact absurd hdeposit id
  · exact absurd hdeposit id
  · exact hdeposit

/-! ## The end of the message -/

/-- The meter that ends a call is settled by the error that ends it. -/
theorem settle_processMessage {message : Message fork} {state : TransactionState}
    {substate : Substate} {meter : StateGasMeter} {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended} (h : processMessage fork message state substate meter held = .ok ended) :
    ended.val.gas.settle ended.val.error = ended.val.gas := by
  rcases herr : ended.val.error with _ | error
  · rfl
  · by_cases reverted : error = .revert
    · subst reverted
      obtain ⟨before, hgas⟩ := gas_processMessage_of_revert h herr
      rw [hgas]
      exact StateGasMeter.restore_restore before
    · obtain ⟨before, hgas⟩ := gas_processMessage_of_halt h herr reverted
      rw [hgas]
      exact StateGasMeter.settle_halt _ before

/-- The meter that ends a creation is settled by the error that ends it. -/
theorem settle_processCreateMessage {message : Message fork} {state : TransactionState}
    {substate : Substate} {meter : StateGasMeter} {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended} (h : processCreateMessage fork message state substate meter held = .ok ended) :
    ended.val.gas.settle ended.val.error = ended.val.gas := by
  rcases herr : ended.val.error with _ | error
  · rfl
  · by_cases reverted : error = .revert
    · subst reverted
      obtain ⟨before, hgas⟩ := gas_processCreateMessage_of_revert h herr
      rw [hgas]
      exact StateGasMeter.restore_restore before
    · obtain ⟨before, hgas⟩ := gas_processCreateMessage_of_halt h herr reverted
      rw [hgas]
      exact StateGasMeter.settle_halt _ before

/-- A run from `first` that ends as the rebased end of a fresh run is the mapped fresh run.

The run from `first` must end with a settled meter. -/
theorem map_eq_of_endsRebased {bound bound' : Nat}
    -- Take the fresh run and the run from `first`.
    {fresh : Except EvmError { evm : Evm fork StateGasMeter // GasMeter.gasHeld evm.gas ≤ bound }}
    {after : Except EvmError { evm : Evm fork StateGasMeter // GasMeter.gasHeld evm.gas ≤ bound' }}
    -- The two runs fail alike, or the run from `first` ends as the rebased end of the other.
    (h : ExceptRel (fun fresh after => EndsRebased first gas fresh.val after.val) fresh after)
    -- The run from `first` ends with a settled meter.
    (settled : ∀ ended, after = .ok ended → ended.val.gas.settle ended.val.error = ended.val.gas) :
    -- The run from `first` is the fresh run, with each end rebased.
    Subtype.val <$> after =
      (fun ended => { ended.rebaseTop first gas with
        gas := first.rebaseEnd ended.error ended.gas }) <$> Subtype.val <$> fresh := by
  cases fresh with
  | error e =>
    cases after with
    | error e' =>
      cases h
      rfl
    | ok _ => exact absurd h id
  | ok y =>
    cases after with
    | error _ => exact absurd h id
    | ok z => exact congrArg Except.ok (EndsRebased.eq first gas h (settled z rfl))

end EthLib.Execution.Evm
