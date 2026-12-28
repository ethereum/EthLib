-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Execution.Proofs.Evm.Call.VouchStep

/-!
# Vouches at a recovery call or at the end of a message

[Failed messages][vouch] discard their writes only on return.

[vouch]: https://github.com/ethereum/EIPs/blob/70b153fe0fa9a472de8debaaa8e1b0cf83fc1c12/EIPS/eip-8565.md#vouch-storage
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork)
open State State.TransactionState

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The surviving writes, newest first, of an execution prefix.

With no selected call the run finishes, otherwise it stops at the selected ECRECOVER.

The final frame is the result of that run or of the selected precompile. -/
inductive VouchTrace : BurnStart fork Meter → Option (Evm fork Meter) →
    Evm fork Meter → List VouchWrite → Prop where
  | stopped {f : Evm fork Meter} (stop : f.running = false) : VouchTrace (.frame f) none f []
  | halt {f : Evm fork Meter} {e} (running : f.running = true)
      (failed : step fork f = .error e) (localError : e.aborts = false) :
      VouchTrace (.frame f) none (exceptionalHalt f e) []
  | next {f g : Evm fork Meter} {atCall result ws} (running : f.running = true)
      (ran : step fork f = .ok (.next g)) (tail : VouchTrace (.frame g) atCall result ws) :
      VouchTrace (.frame f) atCall result (ws ++ stepVouches f)
  -- A completed child contributes its surviving writes before the caller resumes.
  | resume {f caller child g : Evm fork Meter} {msg cont mid atCall result ws}
      (running : f.running = true) (sent : step fork f = .ok (.child caller msg cont))
      (ran : VouchTrace (BurnStart.child caller msg) none child mid)
      (back : cont child = .ok g) (tail : VouchTrace (.frame g) atCall result ws) :
      VouchTrace (.frame f) atCall result (ws ++ mid)
  | failedResume {f caller child : Evm fork Meter} {msg cont log e}
      (running : f.running = true) (sent : step fork f = .ok (.child caller msg cont))
      (ran : RunBurns fork Meter (BurnStart.child caller msg) child log)
      (failed : cont child = .error e) (localError : e.aborts = false) :
      VouchTrace (.frame f) none (exceptionalHalt f e) []
  -- When recovery is inside the child, the return and its rollback are still in the future.
  | descend {f caller : Evm fork Meter} {msg cont atCall result ws}
      (running : f.running = true) (sent : step fork f = .ok (.child caller msg cont))
      (ran : VouchTrace (BurnStart.child caller msg) (some atCall) result ws) :
      VouchTrace (.frame f) (some atCall) result ws
  | code {f : Evm fork Meter} {atCall result ws}
      (plain : precompileAddress fork f.message = none)
      (ordinary : f.message.codeAddress.filter (isProtocolVerifier fork) = none)
      (ran : VouchTrace (.frame f) atCall result ws) :
      VouchTrace (.body f) atCall result ws
  -- A completed precompile or protocol verifier executed no bytecode.
  | builtin {f result : Evm fork Meter} {log}
      (selected : precompileAddress fork f.message ≠ none ∨
        f.message.codeAddress.filter (isProtocolVerifier fork) ≠ none)
      (ran : RunBurns fork Meter (.body f) result log) :
      VouchTrace (.body f) none result []
  | recovery {f result : Evm fork Meter}
      (selected : precompileAddress fork f.message = some 1)
      (ordinary : f.message.codeAddress.filter (isProtocolVerifier fork) = none)
      (enabled : f.message.disablePrecompiles = false)
      (ran : runPrecompile fork 1 f = .ok (some result)) :
      VouchTrace (.body f) (some f) result []
  | call {msg state sub meter entry sub' result ws}
      (entered : Entered fork msg state sub entry sub')
      (ran : VouchTrace (.body (startFrame msg entry sub' meter)) none result ws) :
      VouchTrace (.call msg state sub meter) none (rollbackOnError state result)
        (if result.error.isSome then [] else ws)
  | inCall {msg state sub meter entry sub' atCall result ws}
      (entered : Entered fork msg state sub entry sub')
      (ran : VouchTrace (.body (startFrame msg entry sub' meter)) (some atCall) result ws) :
      VouchTrace (.call msg state sub meter) (some atCall) result ws
  -- The deposit can still fail after init code succeeded.
  | create {msg : Message fork} {state sub meter prepared init result ws}
      (prep : prepareCreation fork state msg.currentTarget = .ok prepared)
      (ran : VouchTrace (.call msg prepared sub meter) none init ws)
      (deposit : depositCode fork state init = .ok result) :
      VouchTrace (.create msg state sub meter) none result
        (if result.error.isSome then [] else ws)
  | inCreate {msg : Message fork} {state sub meter prepared atCall result ws}
      (prep : prepareCreation fork state msg.currentTarget = .ok prepared)
      (ran : VouchTrace (.call msg prepared sub meter) (some atCall) result ws) :
      VouchTrace (.create msg state sub meter) (some atCall) result ws

variable {start : BurnStart fork Meter} {result atCall : Evm fork Meter} {ws : List VouchWrite}

/-- Every completed interpreter run with a burn certificate has a vouch trace. -/
theorem RunBurns.vouchTrace {log} (run : RunBurns fork Meter start result log) :
    ∃ writes, VouchTrace start none result writes := by
  induction run with
  | stopped _ h => exact ⟨_, .stopped h⟩
  | halt r h e => exact ⟨_, .halt r h e⟩
  | next r h _ ih =>
    obtain ⟨_, t⟩ := ih
    exact ⟨_, .next r h t⟩
  | child r h _ back _ left right =>
    obtain ⟨_, t⟩ := left
    obtain ⟨_, u⟩ := right
    exact ⟨_, .resume r h t back u⟩
  | failedResume r h child back e _ => exact ⟨_, .failedResume r h child back e⟩
  | bodyFrame sel plain _ ih =>
    obtain ⟨_, t⟩ := ih
    exact ⟨_, .code sel plain t⟩
  | skipPrecompile f a sel plain skip =>
    exact ⟨_, .builtin (.inl (by simp [sel])) (.skipPrecompile f a sel plain skip)⟩
  | verifierSkip f sel skip =>
    exact ⟨_, .builtin (.inr (by simp [sel])) (.verifierSkip f sel skip)⟩
  | verifierHalt f sel on =>
    exact ⟨_, .builtin (.inr (by simp [sel])) (.verifierHalt f sel on)⟩
  | precompile sel plain on h =>
    exact ⟨_, .builtin (.inl (by simp [sel])) (.precompile sel plain on h)⟩
  | call entered _ _ ih =>
    obtain ⟨_, t⟩ := ih
    exact ⟨_, .call entered t⟩
  | createKeep prep _ deposit _ ih | createRollback prep _ deposit _ _ ih =>
    obtain ⟨_, t⟩ := ih
    exact ⟨_, .create prep t deposit⟩

/-- The selected call actually ran the recovery precompile. -/
theorem VouchTrace.runPrecompile (trace : VouchTrace start (some atCall) result ws) :
    Evm.runPrecompile fork 1 atCall = .ok (some result) := by
  generalize eq : some atCall = stop at trace
  induction trace <;> try cases eq
  case recovery => assumption
  all_goals (apply_assumption; rfl)

private theorem getVouchStorage_deposit {state : TransactionState} {init : Evm fork Meter}
    (deposit : depositCode fork state init = .ok result) (a : Address) (k : Bytes32) :
    result.state.getVouchStorage a k =
      if result.error.isSome then state.getVouchStorage a k
      else init.state.getVouchStorage a k := by
  rcases depositCode_cases_error deposit with ⟨rolled, error⟩ | ⟨-, ok, -, kept⟩
  · rw [ite_eq_left (Option.isSome_iff_ne_none.mpr error), rolled]
    rfl
  · simp only [ok, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rcases kept with h | h | ⟨hash, -, h⟩
    · rw [h]
    · simp only [getVouchStorage, vouchStorage_setCode h]
    · rw [h]
      rcases adoptCode_cases init.state init.message.currentTarget hash with
        he | ⟨_, -, -, he⟩ <;> rw [he] <;> rfl

/-- At the selected call or on return, each slot holds its latest surviving write. -/
theorem VouchTrace.getVouchStorage {stop : Option (Evm fork Meter)}
    (trace : VouchTrace start stop result ws) (a : Address) (k : Bytes32) :
    (stop.getD result).state.getVouchStorage a k =
      latestVouch a k (start.state.getVouchStorage a k) ws := by
  induction trace with
  | stopped | recovery => rfl
  | halt | failedResume => exact keeps_halt _ _
  | next _ step _ ih =>
    rw [latestVouch_append]
    exact ih.trans (by rw [BurnStart.state, getVouchStorage_step_next step a k]; rfl)
  | resume _ sent _ back _ left right =>
    -- Resuming takes the state returned by the child, including any rollback.
    rw [latestVouch_append]
    rw [BurnStart.state_child] at left
    simp only [Option.getD_none] at left
    simp only [BurnStart.state, (sameContext_of_step_eq_child sent back).state,
      state_incorporateChild, left] at right
    simpa only [BurnStart.state, TransactionState.getVouchStorage, vouchStorage_step_child sent]
      using right
  | descend _ sent _ ih =>
    rw [BurnStart.state_child] at ih
    simpa only [BurnStart.state, TransactionState.getVouchStorage, vouchStorage_step_child sent]
      using ih
  | code _ _ _ ih => exact ih
  | builtin selected ran =>
    cases ran with
    | bodyFrame hp hv => exact False.elim (selected.elim (· hp) (· hv))
    | skipPrecompile | verifierSkip => rfl
    | verifierHalt => exact keeps_halt _ _
    | precompile _ _ _ h =>
      rw [Option.getD_none, (staticStep_runPrecompile h).tracker.rest]
      rfl
  | call entered _ ih =>
    simp only [Option.getD_none, BurnStart.state, rollbackOnError]
    split
    · rfl
    · exact ih.trans (by rw [BurnStart.state, startFrame, getVouchStorage_entered entered])
  | inCall entered _ ih =>
    exact ih.trans (by rw [BurnStart.state, startFrame, getVouchStorage_entered entered]; rfl)
  | create prep _ deposit ih =>
    rw [Option.getD_none, getVouchStorage_deposit deposit]
    split
    · rfl
    · simpa only [Option.getD_none, BurnStart.state, TransactionState.getVouchStorage,
        vouchStorage_prepareCreation prep] using ih
  | inCreate prep _ ih =>
    simpa only [BurnStart.state, TransactionState.getVouchStorage,
      vouchStorage_prepareCreation prep] using ih
where
  keeps_halt (f : Evm fork Meter) (e : EvmError) :
      (exceptionalHalt f e).state.getVouchStorage a k = f.state.getVouchStorage a k := by
    rw [(staticStep_exceptionalHalt f e).tracker.rest]
    rfl

end EthLib.Execution.Evm
