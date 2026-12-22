module

public import EthLib.Execution.Proofs.Evm.Call.RebaseCalls
public import EthLib.Execution.Proofs.Evm.Interpreter

/-!
# Proofs: the run of a frame on a rebased frame

The run of the rebased frame follows the run of the fresh frame, step by step.

Each frame that runs is the rebased fresh frame, and the messages run alike from both callers.

That needs each frame of the fresh run to take back no spill of the first meter.

The run then ends in the rebased end of the fresh run, up to the meter of a failure.

Source: [EIP-8037][eip8037], its reservoir model and its accounting for halts and reverts.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (ExceptRel Fork)

variable {fork : Fork} (first : StateGasMeter) (gas : Nat)

/-- The frame `after` agrees with the rebase of `fresh`, up to the meter of a failure. -/
abbrev SettlesRebased (fresh after : Evm fork StateGasMeter) : Prop :=
  after.settleFailure = (fresh.rebaseTop first gas).settleFailure

/-- The run of the rebased frame ends in the rebased end of the run of the fresh frame.

The two ends agree up to the meter of a failure. -/
theorem runFrame_rebased
    -- The bounds on the gas of the fresh run and of the rebased run.
    {boundFresh boundRebased : Nat}
    -- The runners of messages of the fresh run and of the rebased run.
    {runFresh : MessageRunner fork StateGasMeter boundFresh}
    {runRebased : MessageRunner fork StateGasMeter boundRebased}
    -- The rebased runner runs a message from the rebased caller as the fresh one from the caller.
    (sameRuns : ∀ caller message ltFresh ltRebased,
      runRebased (caller.rebaseTop first gas) message ltRebased = runFresh caller message ltFresh)
    -- An invariant `Inv` of the frames of the fresh run, and a fact `C` of its messages.
    {Inv : Evm fork StateGasMeter → Prop}
    {C : Evm fork StateGasMeter → Message fork → Evm fork StateGasMeter → Prop}
    -- Each step from a running frame with the invariant gives frames with the invariant.
    (keeps : ∀ {evm result}, Inv evm → evm.running = true → step fork evm = .ok result →
      StepResult.Keeps (fun _ after => Inv after) C evm result)
    -- From a caller with the invariant, each message ends in a frame that `C` relates.
    (runs : ∀ caller message lt ended, Inv caller → runFresh caller message lt = .ok ended →
      C caller message ended.val)
    -- In a running frame with code and the invariant, the fresh spill covers the refill of SSTORE.
    (covered : ∀ evm, Inv evm → evm.running = true → evm.code.size ≠ 0 → RefillCovered first evm)
    -- A frame with the invariant takes back no spill of the first meter, unless it failed.
    (noSpillBack : ∀ evm, Inv evm →
      first.spill = 0 ∨ evm.gas.reservoir = 0 ∨ (evm.running = false ∧ evm.error ≠ none))
    -- The fresh frame, which has the invariant.
    (e : Evm fork StateGasMeter) (start : Inv e)
    -- Each frame holds at most the gas bound of its run.
    (withinFresh : GasMeter.gasHeld e.gas ≤ boundFresh)
    -- The rebased frame holds at most its bound too.
    (withinRebased : GasMeter.gasHeld (e.rebaseTop first gas).gas ≤ boundRebased) :
    -- The two runs fail alike, or end in frames that agree up to the meter of a failure.
    ExceptRel (SettlesRebased first gas)
      (runFrame (step fork) (step_decreases fork) boundFresh runFresh e withinFresh)
      (runFrame (step fork) (step_decreases fork) boundRebased runRebased (e.rebaseTop first gas)
        withinRebased) := by
  induction hm : measure e using Nat.strongRecOn generalizing e with
  | _ k ih =>
  subst hm
  -- A frame with the invariant that the step relates to a frame goes on as the rebased runs.
  have goOn : ∀ {y z : Evm fork StateGasMeter}, Inv y → RebasedFrame first gas y z →
      measure y < measure e → ∀ withinY withinZ,
        ExceptRel (SettlesRebased first gas)
          (runFrame (step fork) (step_decreases fork) boundFresh runFresh y withinY)
          (runFrame (step fork) (step_decreases fork) boundRebased runRebased z withinZ) := by
    intro y z hy h lower withinY withinZ
    have hz := h (noSpillBack _ hy)
    by_cases yruns : y.running = true
    · obtain rfl := Evm.eq_of_settleFailure_eq (e' := y.rebaseTop first gas) yruns hz
      exact ih _ lower y hy _ _ rfl
    · have ystops : y.running = false := by simpa using yruns
      have zstops : z.running = false := by
        simpa [ystops] using congrArg Evm.running hz
      rw [runFrame_of_running_eq_false ystops, runFrame_of_running_eq_false zstops]
      exact hz
  by_cases running : e.running = true
  · have running' : (e.rebaseTop first gas).running = true := running
    have hstep := step_rebased first gas e (covered e start running)
    cases hs : step fork e with
    | error err =>
      rw [hs] at hstep
      cases hs' : step fork (e.rebaseTop first gas) with
      | ok => rw [hs'] at hstep; exact absurd hstep id
      | error err' =>
        rw [hs'] at hstep
        cases (hstep : err = err')
        by_cases aborts : err.aborts = true
        · rw [runFrame_of_step_eq_abort running hs aborts,
            runFrame_of_step_eq_abort running' hs' aborts]
          rfl
        · have halts : err.aborts = false := by simpa using aborts
          rw [runFrame_of_step_eq_error running hs halts,
            runFrame_of_step_eq_error running' hs' halts]
          simp only [ExceptRel.ok_ok, SettlesRebased, Evm.settleFailure_exceptionalHalt]
          exact exceptionalHalt_rebaseTop first gas e (NoRevert.ne hs (noRevert_step e))
    | ok result =>
      rw [hs] at hstep
      cases hs' : step fork (e.rebaseTop first gas) with
      | error => rw [hs'] at hstep; exact absurd hstep id
      | ok result' =>
        rw [hs'] at hstep
        have hk := keeps start running hs
        have dec := step_decreases fork running hs
        cases result with
        | next y =>
          cases result' with
          | child => exact absurd hstep id
          | next z =>
            rw [runFrame_of_step_eq_next running hs, runFrame_of_step_eq_next running' hs']
            exact goOn hk hstep dec _ _
        | child caller message resume =>
          cases result' with
          | next => exact absurd hstep id
          | child caller' message' resume' =>
            obtain ⟨rfl, hmessage, hresumes⟩ := hstep
            subst message'
            have ltFresh : message.gas < boundFresh := Nat.lt_of_lt_of_le dec.1 withinFresh
            have ltRebased : message.gas < boundRebased :=
              Nat.lt_of_lt_of_le (step_decreases fork running' hs').1 withinRebased
            have same := sameRuns caller message ltFresh ltRebased
            cases hc : runFresh caller message ltFresh with
            | error err =>
              rw [runFrame_of_runChild_eq_error running hs ltFresh hc,
                runFrame_of_runChild_eq_error running' hs' ltRebased (same.trans hc)]
              rfl
            | ok child =>
              have hc' := same.trans hc
              obtain ⟨noRevert, hrel⟩ := hresumes child.1
              have hC := runs caller message ltFresh child hk.1 hc
              cases hr : resume child.1 with
              | error err =>
                rw [hr] at hrel noRevert
                cases hr' : resume' child.1 with
                | ok => rw [hr'] at hrel; exact absurd hrel id
                | error err' =>
                  rw [hr'] at hrel
                  cases (hrel : err = err')
                  by_cases aborts : err.aborts = true
                  · rw [runFrame_of_step_eq_child_abort running hs ltFresh hc hr aborts,
                      runFrame_of_step_eq_child_abort running' hs' ltRebased hc' hr' aborts]
                    rfl
                  · have halts : err.aborts = false := by simpa using aborts
                    rw [runFrame_of_step_eq_child_error running hs ltFresh hc hr halts,
                      runFrame_of_step_eq_child_error running' hs' ltRebased hc' hr' halts]
                    simp only [ExceptRel.ok_ok, SettlesRebased, Evm.settleFailure_exceptionalHalt]
                    exact exceptionalHalt_rebaseTop first gas e (NoRevert.ne rfl noRevert)
              | ok y =>
                rw [hr] at hrel
                cases hr' : resume' child.1 with
                | error => rw [hr'] at hrel; exact absurd hrel id
                | ok z =>
                  rw [hr'] at hrel
                  rw [runFrame_of_step_eq_child running hs ltFresh hc hr,
                    runFrame_of_step_eq_child running' hs' ltRebased hc' hr']
                  exact goOn (hk.2 child.1 y hr hC) hrel (dec.2 child.1 y child.2 hr) _ _
  · have stopped : e.running = false := by simpa using running
    have stopped' : (e.rebaseTop first gas).running = false := stopped
    rw [runFrame_of_running_eq_false stopped, runFrame_of_running_eq_false stopped']
    rfl

end EthLib.Execution.Evm
