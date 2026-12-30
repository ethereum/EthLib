module

public import EthLib.Execution.Proofs.Evm.Logic.MeterSimulation
public import EthLib.Execution.Proofs.Evm.Call.Instructions
public import EthLib.Execution.Proofs.Evm.Logic.Message
import EthLib.Execution.Proofs.Evm.Call.Charges
import EthLib.Execution.Proofs.Evm.Call.Halts
import EthLib.Execution.Proofs.Evm.Call.StateGasRestore
import EthLib.Execution.Proofs.Evm.Call.StaticStep

/-!
# Proofs: the step of a call under the state gas meter

A call under the state gas meter of EIP-8037 passes on at least its gas under one counter.

Its caller keeps execution gas that covers the counter, and the two callers resume alike.

After GAS, the call under the state gas meter asks for more gas, by exactly its excess.

A CALL with value to an absent account pays the new account before the cap, reservoir first.

If a low balance or the depth limit then skips the child, the caller gets that charge back.

Sources: the cap of [EIP-150][eip150] and the reservoir of [EIP-8037][eip8037].

[eip150]: https://eips.ethereum.org/EIPS/eip-150#specification
[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256 toAddressMasked)
open EthLib.Execution.State (TransactionState)
open GasCosts

variable {fork : Fork}

/-! ## The relation of the results -/

/-- A result of a step under one counter relates to the run of that step under the state gas meter.

The step starts from `start`, and its next opcode is at `next`. -/
def ResultLifts (start : Evm fork Nat) (next : Nat) :
    StepResult fork Nat → Except EvmError (StepResult fork StateGasMeter) → Prop
  -- A frame keeps the fields of `start`.
  --
  -- When its error is none or a revert, the other run gives a frame that follows it.
  | .next after, high => MeterFields start after next ∧
      (Carried after.error → ∃ b, high = .ok (.next b) ∧ FollowsMeter after b)
  -- A message: the other run sends the message with at least its gas, and a reservoir.
  --
  -- Its caller follows the caller under one counter.
  | .child caller message resume, high => ∃ caller' message' resume',
      high = .ok (.child caller' message' resume') ∧ FollowsMeter caller caller' ∧
      MessageCovers message message' ∧
      -- Two frames that end the messages resume alike, when they follow each other.
      --
      -- Their messages may differ, but not in their current target.
      --
      -- A lift of whole runs gets this only for children that end with no error or a revert.
      --
      -- The child under the state gas meter can hold more gas, so it may succeed alone.
      ∀ child child', FollowsMeter child { child' with message := child.message } →
        child'.message.currentTarget = child.message.currentTarget →
        Lifts start next (resume child) (resume' child')

/-- Each result of a step under one counter has a related run under the state gas meter.

The step under one counter never fails with the error of a revert. -/
def StepLifts (start : Evm fork Nat) (next : Nat) (low : Except EvmError (StepResult fork Nat))
    (high : Except EvmError (StepResult fork StateGasMeter)) : Prop :=
  (∀ result, low = .ok result → ResultLifts start next result high) ∧ low ≠ .error .revert

/-! ## The gas of a call -/

/-- With more gas left, a call that the frame can pay passes on and keeps at least as much gas. -/
theorem messageCallGas_mono {value : U256} {asked asked' low high memoryCost extraGas : Nat}
    -- With more gas left, the call may ask for more gas, as `asked'`.
    (asks : asked ≤ asked')
    -- The gas left `high` is at least `low` plus the extra gas that the call asks for.
    (gap : low + (asked' - asked) ≤ high)
    -- With `low` left, the frame pays the call of `asked` with `value` and memory for `memoryCost`.
    (paid : (messageCallGas fork value asked low memoryCost extraGas).cost + memoryCost ≤ low) :
    -- With `high` left, the frame pays the call of `asked'` and the growth of memory.
    (messageCallGas fork value asked' high memoryCost extraGas).cost + memoryCost ≤ high ∧
      -- It keeps at least as much gas after it pays.
      low - ((messageCallGas fork value asked low memoryCost extraGas).cost + memoryCost) ≤
        high - ((messageCallGas fork value asked' high memoryCost extraGas).cost + memoryCost) ∧
      -- It passes on at least as much gas to the callee.
      (messageCallGas fork value asked low memoryCost extraGas).subCall ≤
        (messageCallGas fork value asked' high memoryCost extraGas).subCall := by
  simp only [messageCallGas, messageCallGasUsing, maxMessageCallGas] at paid ⊢
  by_cases tw : fork ≥ .tangerineWhistle <;>
    simp only [tw, true_and, false_and, ↓reduceIte] at paid ⊢
  · by_cases fits : extraGas + memoryCost ≤ low
    · simp only [fits, show extraGas + memoryCost ≤ high by omega, ↓reduceIte,
        Nat.min_def] at paid ⊢
      -- The cap of all but one 64th grows by at most the growth of the gas left.
      split <;> split <;> omega
    · simp only [fits, ↓reduceIte] at paid
      omega
  · omega

/-- A call pays the gas it passes on and its extra price, less the stipend it gives. -/
private theorem messageCallGas_parts (value : U256) (gas gasLeft memoryCost extraGas : Nat) :
    (messageCallGas fork value gas gasLeft memoryCost extraGas).cost +
        (if value = 0 then 0 else CALL_STIPEND) =
      (messageCallGas fork value gas gasLeft memoryCost extraGas).subCall + extraGas := by
  simp only [messageCallGas, messageCallGasUsing]
  omega

/-! ## Runs of the parts of a step -/

/-- A failure of the step under one counter, other than a revert, lifts. -/
theorem StepLifts.error {start : Evm fork Nat} {next : Nat} {e : EvmError}
    {high : Except EvmError (StepResult fork StateGasMeter)}
    (other : e ≠ .revert := by intro h; cases h) : StepLifts start next (.error e) high :=
  ⟨fun _ h => (nomatch h), fun h => other (Except.error.inj h)⟩

/-- A run with related first results, then rests of the step that lift. -/
theorem Sim.bindStepLifts {α β : Type} {R : α → β → Prop} {start : Evm fork Nat} {next : Nat}
    {low : Except EvmError α} {high : Except EvmError β}
    {f : α → Except EvmError (StepResult fork Nat)}
    {g : β → Except EvmError (StepResult fork StateGasMeter)}
    (h : Sim R low high) (rest : ∀ a b, R a b → StepLifts start next (f a) (g b)) :
    StepLifts start next (low >>= f) (high >>= g) := by
  refine ⟨fun c hc => ?_, fun hc => ?_⟩
  · obtain ⟨a, ha, hf⟩ := EthLib.Base.bind_ok_iff.mp hc
    obtain ⟨b, hb, hab⟩ := h.1 a ha
    have := (rest a b hab).1 c hf
    rw [hb]
    exact this
  · cases ha : low with
    | error e =>
      rw [ha] at hc h
      change Except.error e = _ at hc
      exact h.2 (by rw [Except.error.inj hc])
    | ok a =>
      rw [ha] at hc
      obtain ⟨b, -, hab⟩ := h.1 a ha
      exact (rest a b hab).2 hc

/-- A run of a frame that lifts gives a step that lifts. -/
theorem Lifts.next {start : Evm fork Nat} {next : Nat} {low : Except EvmError (Evm fork Nat)}
    {high : Except EvmError (Evm fork StateGasMeter)} (h : Lifts start next low high) :
    StepLifts start next (StepResult.next <$> low) (StepResult.next <$> high) := by
  refine ⟨fun r hr => ?_, fun hr => ?_⟩
  · cases hl : low with
    | error e => rw [hl] at hr; cases hr
    | ok a =>
      rw [hl] at hr
      cases hr
      refine ⟨(h.1 a hl).1, fun carried => ?_⟩
      obtain ⟨b, hb, follows⟩ := (h.1 a hl).2 carried
      exact ⟨b, by rw [hb]; rfl, follows⟩
  · cases hl : low with
    | error e => rw [hl] at hr; exact h.2 (by rw [hl]; cases hr; rfl)
    | ok a => rw [hl] at hr; cases hr

/-- Steps that lift, whose carried frames keep the execution gas and the reservoir. -/
private def StepKept (start : Evm fork Nat) (meter : StateGasMeter) (next : Nat)
    (low : Except EvmError (StepResult fork Nat))
    (high : Except EvmError (StepResult fork StateGasMeter)) : Prop :=
  StepLifts start next low high ∧ ∀ after b, low = .ok (.next after) → high = .ok (.next b) →
    Carried after.error → Keeps start meter after b

/-- A failure of the step under one counter, other than a revert, lifts and keeps the gas. -/
private theorem StepKept.error {start : Evm fork Nat} {meter : StateGasMeter} {next : Nat}
    {e : EvmError} {high : Except EvmError (StepResult fork StateGasMeter)}
    (other : e ≠ .revert := by intro h; cases h) : StepKept start meter next (.error e) high :=
  ⟨StepLifts.error other, fun _ _ h => (nomatch h)⟩

/-- A run with related first results, then rests of the step that lift and keep the gas. -/
private theorem Sim.bindStepKept {α β : Type} {R : α → β → Prop} {start : Evm fork Nat}
    {meter : StateGasMeter} {next : Nat} {low : Except EvmError α} {high : Except EvmError β}
    {f : α → Except EvmError (StepResult fork Nat)}
    {g : β → Except EvmError (StepResult fork StateGasMeter)}
    (h : Sim R low high) (rest : ∀ a b, R a b → StepKept start meter next (f a) (g b)) :
    StepKept start meter next (low >>= f) (high >>= g) := by
  refine ⟨h.bindStepLifts fun a b r => (rest a b r).1, fun after d ok highOk carried => ?_⟩
  obtain ⟨a, ha, hf⟩ := EthLib.Base.bind_ok_iff.mp ok
  obtain ⟨b, hb, hg⟩ := EthLib.Base.bind_ok_iff.mp highOk
  obtain ⟨b', hb', r⟩ := h.1 a ha
  rw [hb, Except.ok.injEq] at hb'
  subst hb'
  exact (rest a b r).2 after d hf hg carried

/-- Runs of a frame whose successes land give steps that lift and keep the gas. -/
private theorem Sim.stepKept {start : Evm fork Nat} {meter : StateGasMeter} {next : Nat}
    {low : Except EvmError (Evm fork Nat)} {high : Except EvmError (Evm fork StateGasMeter)}
    (h : Sim (Lands start meter next) low high) :
    StepKept start meter next (StepResult.next <$> low) (StepResult.next <$> high) := by
  refine ⟨h.lifts.next, fun after b ok highOk _ => ?_⟩
  obtain ⟨a, ha, ra⟩ := EthLib.Base.map_ok_iff.mp ok
  obtain ⟨c, hc, rc⟩ := EthLib.Base.map_ok_iff.mp highOk
  injection ra with ra
  injection rc with rc
  subst ra rc
  obtain ⟨c', hc', -, keeps, -⟩ := h.1 _ ha
  rw [hc, Except.ok.injEq] at hc'
  exact hc' ▸ keeps

namespace Tracks

variable {start low : Evm fork Nat} {meter : StateGasMeter} {high : Evm fork StateGasMeter}

/-- The rest of a step that keeps its reads lifts when the rest lifts. -/
theorem keepReadsStep {next : Nat} (t : Tracks start meter low high)
    {rest : Except EvmError (StepResult fork Nat)}
    {highRest : Except EvmError (StepResult fork StateGasMeter)}
    (h : StepLifts start next rest highRest) :
    StepLifts start next (Evm.keepReads low .next rest) (Evm.keepReads high .next highRest) := by
  obtain ⟨_, -, hc, hf, -, -⟩ := t
  refine ⟨fun after ok => ?_, fun hk => ?_⟩
  · cases hr : rest with
    | error e =>
      simp only [Evm.keepReads, hr] at ok
      split at ok
      · cases ok
      · cases ok
        refine ⟨⟨hc, hf, fun h => by simp [exceptionalHalt] at h,
          fun h => by simp [exceptionalHalt] at h, fun h => by simp [exceptionalHalt] at h⟩,
          fun carried => ?_⟩
        -- The rest fails with no revert, so the halt carries no error.
        rcases carried with hv | hv <;> simp only [exceptionalHalt, reduceCtorEq,
          Option.some.injEq] at hv
        subst hv
        exact (h.2 hr).elim
    | ok a =>
      simp only [Evm.keepReads, hr, Except.ok.injEq] at ok
      subst ok
      have := h.1 a hr
      cases a with
      | next after =>
        refine ⟨this.1, fun carried => ?_⟩
        obtain ⟨b, hb, follows⟩ := this.2 carried
        exact ⟨b, by simp only [Evm.keepReads, hb], follows⟩
      | child caller message resume =>
        obtain ⟨c', m', r', hb, rest'⟩ := this
        exact ⟨c', m', r', by simp only [Evm.keepReads, hb], rest'⟩
  · cases hr : rest with
    | error e =>
      simp only [Evm.keepReads, hr] at hk
      split at hk
      · cases hk
        exact h.2 hr
      · cases hk
    | ok a => simp [Evm.keepReads, hr] at hk

/-- The rest of a step that keeps its reads lifts and keeps the gas when the rest does. -/
private theorem keepReadsStepKept {next : Nat} (t : Tracks start meter low high)
    {rest : Except EvmError (StepResult fork Nat)}
    {highRest : Except EvmError (StepResult fork StateGasMeter)}
    (h : StepKept start meter next rest highRest) :
    StepKept start meter next (Evm.keepReads low .next rest)
      (Evm.keepReads high .next highRest) := by
  refine ⟨t.keepReadsStep h.1, fun after b ok highOk carried => ?_⟩
  cases hr : rest with
  | error e =>
    simp only [Evm.keepReads, hr] at ok
    split at ok
    · cases ok
    · cases ok
      -- The rest fails with no revert, so the halt carries no error.
      rcases carried with hv | hv <;> simp only [exceptionalHalt, reduceCtorEq,
        Option.some.injEq] at hv
      subst hv
      exact (h.1.2 hr).elim
  | ok a =>
    simp only [Evm.keepReads, hr, Except.ok.injEq] at ok
    subst ok
    obtain ⟨b', hb', -⟩ := (h.1.1 _ hr).2 carried
    simp only [Evm.keepReads, hb', Except.ok.injEq, StepResult.next.injEq] at highOk
    exact h.2 after b hr (highOk ▸ hb') carried

/-- The pops of the operands of a call take the same operands, and keep the relation. -/
theorem popCallOperands (t : Tracks start meter low high) (kind : CallKind) :
    Sim (fun p q => p.1 = q.1 ∧ Tracks start meter p.2 q.2) (Evm.popCallOperands kind low)
      (Evm.popCallOperands kind high) := by
  unfold Evm.popCallOperands
  refine t.popWord.bind ?_
  rintro ⟨g, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine t.popWord.bind ?_
  rintro ⟨a, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine (show Sim (fun p q => p.1 = q.1 ∧ Tracks start meter p.2 q.2) (popCallValue kind _)
      (popCallValue kind _) by
    unfold popCallValue
    split
    · exact t.popWord
    · exact Sim.ok ⟨rfl, t⟩).bind ?_
  rintro ⟨v, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine t.popWord.bind ?_
  rintro ⟨i, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine t.popWord.bind ?_
  rintro ⟨isz, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine t.popWord.bind ?_
  rintro ⟨o, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  refine t.popWord.bind ?_
  rintro ⟨osz, _⟩ ⟨_, _⟩ ⟨rfl, t⟩
  exact Sim.pure ⟨rfl, t⟩

/-- An access to an address gives the same flag, and keeps the relation. -/
theorem accessAddress (t : Tracks start meter low high) (address : Base.Address) :
    (Evm.accessAddress high address).1 = (Evm.accessAddress low address).1 ∧
      Tracks start meter (Evm.accessAddress low address).2
        (Evm.accessAddress high address).2 := by
  obtain ⟨⟨m, below, rfl⟩, keeps, hc, hf, hp, he⟩ := t
  unfold Evm.accessAddress
  split
  · exact ⟨rfl, ⟨m, below, rfl⟩, keeps, hc, hf, hp, he⟩
  · exact ⟨rfl, ⟨m, below, rfl⟩, keeps, hc, hf, hp, he⟩

/-- A record of a read keeps the relation. -/
theorem recordAccountRead (t : Tracks start meter low high) (address : Base.Address) :
    Tracks start meter (Evm.recordAccountRead low address)
      (Evm.recordAccountRead high address) := by
  obtain ⟨⟨m, below, rfl⟩, keeps, hc, hf, hp, he⟩ := t
  exact ⟨⟨m, below, rfl⟩, keeps, hc, hf, hp, he⟩

/-- A read of the code of an account gives the same code. -/
theorem getAccountCode (t : Tracks start meter low high) (address : Base.Address) :
    Sim (· = ·) ((low.state.getAccountCode address).mapError EvmError.state)
      ((high.state.getAccountCode address).mapError EvmError.state) := by
  obtain ⟨⟨m, below, rfl⟩, -⟩ := t
  exact Sim.ofState

/-- The access to a delegate gives the same code, and keeps the relation. -/
theorem accessDelegation (t : Tracks start meter low high) (address : Base.Address)
    (known : Nat) :
    Sim (fun p q => p.1 = q.1 ∧ Tracks start meter p.2 q.2)
      (Evm.accessDelegation low address known) (Evm.accessDelegation high address known) := by
  unfold Evm.accessDelegation
  refine (t.getAccountCode address).bind ?_
  rintro code _ rfl
  obtain ⟨⟨m, below, rfl⟩, keeps, hc, hf, hp, he⟩ := t
  dsimp only
  rw [show (withStateGas low m).message = low.message from rfl]
  split
  · rename_i delegate _
    have t' := (Tracks.accessAddress ⟨⟨m, below, rfl⟩, keeps, hc, hf, hp, he⟩ delegate)
    obtain ⟨access, t'⟩ := t'
    rw [access]
    refine (t'.checkGas _).bind fun _ _ _ => ?_
    refine ((t'.recordAccountRead delegate).getAccountCode delegate).bind ?_
    rintro code' _ rfl
    exact Sim.pure ⟨rfl, t'.recordAccountRead delegate⟩
  · exact Sim.pure ⟨rfl, ⟨m, below, rfl⟩, keeps, hc, hf, hp, he⟩

/-- A charge of execution gas keeps the relation, and an excess of execution gas over the counter.
-/
theorem chargeGas_ahead {excess : Nat} (t : Tracks start meter low high)
    (ahead : low.gas + excess ≤ high.gas.gasLeft) (amount : Nat) :
    Sim (fun l h => Tracks start meter l h ∧ l.gas + excess ≤ h.gas.gasLeft)
      (Evm.chargeGas low amount) (Evm.chargeGas high amount) := by
  refine ((t.chargeGas amount).and (fun _ ok => chargeGas_eq_ok_iff.mp ok)
    (fun _ ok => chargeGas_eq_ok_iff_charge.mp ok)).mono ?_
  rintro _ _ ⟨t, ⟨paid, rfl⟩, gas, charged, rfl⟩
  refine ⟨t, ?_⟩
  change StateGasMeter.charge high.gas amount = .ok gas at charged
  unfold StateGasMeter.charge at charged
  split at charged
  · cases charged
  · cases charged
    simp only
    omega

/-- A charge of state gas keeps the relation, and an excess of execution gas over the counter.

The state gas meter pays at most the same amount from its execution gas. -/
theorem chargeStateGas_ahead {excess : Nat} (t : Tracks start meter low high)
    (ahead : low.gas + excess ≤ high.gas.gasLeft) (amount : Nat) :
    Sim (fun l h => Tracks start meter l h ∧ l.gas + excess ≤ h.gas.gasLeft)
      (Evm.chargeStateGas low amount) (Evm.chargeStateGas high amount) := by
  refine ((t.chargeStateGas amount).and (fun _ ok => EthLib.Base.bind_ok_iff.mp ok)
    (fun _ ok => EthLib.Base.bind_ok_iff.mp ok)).mono ?_
  rintro _ _ ⟨t, ⟨gas, paid, hl⟩, ⟨m, charged, hh⟩⟩
  simp only [pure, Except.pure, Except.ok.injEq] at hl hh
  subst hl hh
  refine ⟨t, ?_⟩
  change (if low.gas < amount then Except.error EvmError.outOfGas
    else Except.ok (low.gas - amount)) = Except.ok gas
    at paid
  change StateGasMeter.chargeState high.gas amount = .ok m at charged
  unfold StateGasMeter.chargeState at charged
  split at paid
  · cases paid
  · cases paid
    split at charged
    · cases charged
      simp only
      omega
    · split at charged
      · cases charged
        simp only
        omega
      · cases charged

/-- The charge of a call, priced from the gas left of each frame, keeps the relation of the frames.
-/
theorem chargeCall
    -- The high frame tracks the low frame from `start`, with the meter `meter` of `start`.
    (t : Tracks start meter low high)
    -- The value of the call, and the gas that each frame asks for.
    (value : U256) {asked asked' : Nat}
    -- Take the price of the growth of memory, and the extra price of the call.
    (memoryCost extraGas : Nat)
    -- The call under the state gas meter may ask for more gas.
    (asks : asked ≤ asked')
    -- It asks for more by at most its excess of execution gas over the counter.
    (ahead : low.gas + (asked' - asked) ≤ high.gas.gasLeft) :
    -- The low charge never reverts, and each of its successes has a related success of the other.
    Sim (fun l h =>
        -- The high frame tracks the low frame, by a bound that starts from no meter.
        Tracks start (StateGasMeter.start 0 0) l h ∧
        -- The high call passes on at least as much gas.
        (messageCallGas fork value asked low.gas memoryCost extraGas).subCall ≤
          (messageCallGas fork value asked' high.gas.gasLeft memoryCost extraGas).subCall ∧
        -- With the gas passed on, execution gas and reservoir drop at most as the counter drops.
        l.gas + (messageCallGas fork value asked low.gas memoryCost extraGas).subCall +
            meter.gasLeft + meter.reservoir ≤
          start.gas + h.gas.gasLeft +
            (messageCallGas fork value asked' high.gas.gasLeft memoryCost extraGas).subCall +
            h.gas.reservoir)
      -- The low frame pays the call of `asked`, priced from its gas left, and the growth of memory.
      (Evm.chargeGas low ((messageCallGas fork value asked low.gas memoryCost extraGas).cost +
        memoryCost))
      -- The high frame pays the call of `asked'`, priced from its execution gas, and the growth.
      (Evm.chargeGas high
        ((messageCallGas fork value asked' high.gas.gasLeft memoryCost extraGas).cost +
          memoryCost)) := by
  obtain ⟨⟨m, below, rfl⟩, keeps, hc, hf, hp, he⟩ := t
  have ahead : low.gas + (asked' - asked) ≤ m.gasLeft := ahead
  refine ⟨fun after ok => ?_, ?_⟩
  · obtain ⟨paid, rfl⟩ := chargeGas_eq_ok_iff.mp ok
    obtain ⟨fits, kept, more⟩ := messageCallGas_mono (fork := fork) (value := value)
      (memoryCost := memoryCost) (extraGas := extraGas) asks ahead paid
    have lowParts := messageCallGas_parts (fork := fork) value asked low.gas memoryCost extraGas
    have highParts :=
      messageCallGas_parts (fork := fork) value asked' m.gasLeft memoryCost extraGas
    refine ⟨withStateGas { low with gas := low.gas - _ }
      { m with gasLeft := m.gasLeft - _ }, ?_, ⟨⟨_, kept, rfl⟩, ?_, hc, hf, hp, he⟩, more, ?_⟩
    · simp only [Evm.chargeGas, gas_withStateGas, GasMeter.charge, StateGasMeter.charge,
        Nat.not_lt.mpr fits, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      rfl
    · simp only [Keeps, gas_withStateGas, StateGasMeter.start]
      omega
    · simp only [Keeps, gas_withStateGas] at keeps ⊢
      omega
  · unfold Evm.chargeGas
    simp only [GasMeter.charge]
    split <;> simp [bind, Except.bind, pure, Except.pure]

/-- The payment of a call keeps the relation of the frames. -/
theorem payCall
    -- The high frame tracks the low frame from `start`, with the meter `meter` of `start`.
    (t : Tracks start meter low high)
    -- Take the kind and the operands of the call.
    (kind : CallKind) (call : CallOperands)
    -- The call under the state gas meter asks for at least the gas of the operands, as `asked`.
    {asked : U256} (asks : call.gas.toNat ≤ asked.toNat)
    -- It asks for more by at most its excess of execution gas over the counter.
    (ahead : low.gas + (asked.toNat - call.gas.toNat) ≤ high.gas.gasLeft)
    -- Take the price of the growth of memory, the extra price, and the state gas of a new account.
    (memoryCost extraGas newAccount : Nat) :
    -- The low payment never reverts, and each of its successes has a related success of the other.
    Sim (fun p q =>
        -- The high call passes on at least as much gas.
        p.1 ≤ q.1 ∧
        -- The high frame tracks the low frame, by a bound that starts from no meter.
        Tracks start (StateGasMeter.start 0 0) p.2 q.2 ∧
        -- With the gas passed on, execution gas and reservoir drop at most as the counter drops.
        p.2.gas + p.1 + meter.gasLeft + meter.reservoir ≤
          start.gas + q.2.gas.gasLeft + q.1 + q.2.gas.reservoir)
      -- The low frame pays the call with the gas of the operands.
      (Evm.payCall kind call memoryCost extraGas newAccount low)
      -- The high frame pays the call with the gas `asked`.
      (Evm.payCall kind { call with gas := asked } memoryCost extraGas newAccount high) := by
  simp only [Evm.payCall_eq]
  split
  · refine (t.chargeGas_ahead ahead _).bind fun _ _ ⟨t, ahead⟩ => ?_
    refine (t.chargeStateGas_ahead ahead _).bind fun _ _ ⟨t, ahead⟩ => ?_
    have h := t.chargeCall call.value 0 0 asks ahead
    simp only [Nat.add_zero] at h
    exact h.bind fun _ _ ⟨t, more, kept⟩ => Sim.pure ⟨more, t, kept⟩
  · exact (t.chargeCall call.value memoryCost extraGas asks ahead).bind
      fun _ _ ⟨t, more, kept⟩ => Sim.pure ⟨more, t, kept⟩

end Tracks

/-- The execution gas of a caller and of its child adds up, at least, when the caller absorbs it. -/
theorem gasLeft_absorb (caller child : StateGasMeter) (succeeded : Bool) :
    caller.gasLeft + child.gasLeft ≤ (StateGasMeter.absorb caller child succeeded).gasLeft := by
  unfold StateGasMeter.absorb
  split
  · simp only [StateGasMeter.repay]
    omega
  · exact Nat.le_refl _

/-- A caller resumes alike from a frame with another message that has the same current target. -/
theorem resumeCall_message {Meter : Type} [GasMeter Meter] {caller child : Evm fork Meter}
    {newAccount : Nat} {outputStart outputSize : U256} {message : Message fork}
    (target : child.message.currentTarget = message.currentTarget) :
    resumeCall fork caller newAccount outputStart outputSize { child with message } =
      resumeCall fork caller newAccount outputStart outputSize child := by
  simp only [resumeCall, incorporateChild, touchedOnSuccess, touchedOnError, target]

/-- A caller that follows resumes alike from two frames that follow each other.

The two frames have the same current target. -/
theorem resumeCall_lifts {start caller : Evm fork Nat} {meter : StateGasMeter}
    {caller' : Evm fork StateGasMeter} (t : Tracks start meter caller caller') (newAccount : Nat)
    (outputStart outputSize : U256) {child : Evm fork Nat} {child' : Evm fork StateGasMeter}
    (ended : FollowsMeter child { child' with message := child.message })
    (target : child'.message.currentTarget = child.message.currentTarget) :
    Lifts start (start.pc + 1) (resumeCall fork caller newAccount outputStart outputSize child)
      (resumeCall fork caller' newAccount outputStart outputSize child') := by
  rw [← resumeCall_message target]
  obtain ⟨⟨meter, below, rfl⟩, -, hc, hf, hp, he⟩ := t
  obtain ⟨m, hm, ended⟩ := ended
  rw [ended]
  -- The caller takes the gas of the child, so it keeps the bound of the zero meter only.
  have covers : (incorporateChild fork caller child).gas ≤
      (StateGasMeter.absorb meter m child.error.isNone).gasLeft := by
    have := gasLeft_absorb meter m child.error.isNone
    rw [incorporateChild_eq]
    simp only [GasMeter.absorb] at *
    omega
  have merged : Tracks start (StateGasMeter.start 0 0) (incorporateChild fork caller child)
      (withStateGas (incorporateChild fork caller child)
        (StateGasMeter.absorb meter m child.error.isNone)) := by
    refine ⟨⟨_, covers, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Keeps, gas_withStateGas, StateGasMeter.start]
      omega
    all_goals simp only [incorporateChild_eq, hc, hf, hp, he]
  have same : incorporateChild fork (withStateGas caller meter) (withStateGas child m) =
      withStateGas (incorporateChild fork caller child)
        (StateGasMeter.absorb meter m child.error.isNone) := by
    rw [incorporateChild_eq, incorporateChild_eq]
    rfl
  unfold resumeCall
  simp only [same, error_withStateGas, output_withStateGas]
  have refilled : Tracks start (StateGasMeter.start 0 0)
      (if child.error.isNone = true then incorporateChild fork caller child
        else refillStateGas (incorporateChild fork caller child) newAccount)
      (if child.error.isNone = true then
        withStateGas (incorporateChild fork caller child)
          (StateGasMeter.absorb meter m child.error.isNone)
        else refillStateGas (withStateGas (incorporateChild fork caller child)
          (StateGasMeter.absorb meter m child.error.isNone)) newAccount) := by
    split
    · exact merged
    · exact merged.refillStateGas newAccount
  generalize (if child.error.isNone = true then incorporateChild fork caller child
    else refillStateGas (incorporateChild fork caller child) newAccount) = l at refilled
  generalize (if child.error.isNone = true then _ else _) = h at refilled
  obtain ⟨⟨meter', below', rfl⟩, keeps', hc', hf', hp', he'⟩ := refilled
  refine Sim.lifts (meter := StateGasMeter.start 0 0)
    (Sim.bind (Tracks.pushWord (low := { l with returnData := child.output })
      ⟨⟨meter', below', rfl⟩, keeps', hc', hf', hp', he'⟩ _) fun a b t => ?_)
  obtain ⟨⟨meter'', below'', rfl⟩, keeps'', hc'', hf'', hp'', he''⟩ := t
  exact Sim.pure (Tracks.advance (low := { a with
      memory := memoryWrite a.memory outputStart.toNat
        (child.output.extract 0 (min outputSize.toNat child.output.size)) })
    ⟨⟨meter'', below'', rfl⟩, keeps'', hc'', hf'', hp'', he''⟩ 1)

/-- A frame that follows keeps the bound on the gas of the zero meter. -/
private theorem Tracks.toZero {start low : Evm fork Nat} {meter : StateGasMeter}
    {high : Evm fork StateGasMeter} (t : Tracks start meter low high) :
    Tracks start (StateGasMeter.start 0 0) low high := by
  obtain ⟨⟨m, below, rfl⟩, -, hc, hf, hp, he⟩ := t
  refine ⟨⟨m, below, rfl⟩, ?_, hc, hf, hp, he⟩
  simp only [Keeps, gas_withStateGas, StateGasMeter.start]
  omega

/-- A call that runs no message gives back what each frame passes on, and lands.

The gas given back keeps the bound on the execution gas and the reservoir. -/
private theorem skipCall_sim {start low : Evm fork Nat} {meter meter' : StateGasMeter}
    {high : Evm fork StateGasMeter} (t : Tracks start meter' low high)
    {gas gas' reservoir reservoir' : Nat} (more : gas ≤ gas')
    (kept : low.gas + gas + meter.gasLeft + meter.reservoir ≤
      start.gas + high.gas.gasLeft + gas' + high.gas.reservoir + reservoir') :
    Sim (Lands start meter (start.pc + 1)) (skipCall low gas reservoir)
      (skipCall high gas' reservoir') := by
  obtain ⟨⟨m, below, rfl⟩, -, hc, hf, hp, he⟩ := t
  unfold skipCall
  have credited : Tracks start meter
      { low with
        gas := GasMeter.credit low.gas gas reservoir
        returnData := .empty }
      (withStateGas
        { low with
          gas := GasMeter.credit low.gas gas reservoir
          returnData := .empty }
        (GasMeter.credit m gas' reservoir')) := by
    refine ⟨⟨_, ?_, rfl⟩, ?_, hc, hf, hp, he⟩
    · simp only [GasMeter.credit, StateGasMeter.cancel, StateGasMeter.start]
      omega
    · simp only [Keeps, gas_withStateGas, GasMeter.credit, StateGasMeter.cancel,
        StateGasMeter.start] at kept ⊢
      omega
  exact Sim.bind (credited.pushWord 0) fun a b t => Sim.pure (t.advance 1)

/-- A call that runs no message gives back what each frame passes on, and keeps the relation. -/
theorem skipCall_lifts {start low : Evm fork Nat} {meter : StateGasMeter}
    {high : Evm fork StateGasMeter} (t : Tracks start meter low high)
    {gas gas' reservoir reservoir' : Nat} (more : gas ≤ gas') :
    Lifts start (start.pc + 1) (skipCall low gas reservoir) (skipCall high gas' reservoir') := by
  obtain ⟨⟨m, below, rfl⟩, keeps, hc, hf, hp, he⟩ := t
  refine (skipCall_sim (meter := StateGasMeter.start 0 0)
    ⟨⟨m, below, rfl⟩, keeps, hc, hf, hp, he⟩ more ?_).lifts
  simp only [gas_withStateGas, StateGasMeter.start]
  omega

/-- The end of a call once it has paid lifts, when it passes on more gas. -/
private theorem finishCall_kept
    -- Take the first frame `start`, the low frame, the meter of `start` and the high frame.
    {start low : Evm fork Nat} {meter : StateGasMeter} {high : Evm fork StateGasMeter}
    -- The high frame tracks the low frame from `start`, by a bound that starts from no meter.
    (t : Tracks start (StateGasMeter.start 0 0) low high)
    -- Take the kind, the operands and the callee of the call.
    {kind : CallKind} {call : CallOperands} {callee : Callee}
    -- The gas that each frame passes on, the state gas of a new account and the growth of memory.
    {subCall subCall' newAccount expandBy : Nat}
    -- The high frame passes on at least as much gas.
    (more : subCall ≤ subCall')
    -- With the gas passed on, execution gas and reservoir drop at most as the counter drops.
    (kept : low.gas + subCall + meter.gasLeft + meter.reservoir ≤
      start.gas + high.gas.gasLeft + subCall' + high.gas.reservoir) :
    -- The ends lift to the next instruction, and a carried frame keeps the bound on the gas.
    StepKept start meter (start.pc + 1)
      -- The low frame ends the call, and passes on `subCall`.
      (finishCall kind call callee subCall newAccount expandBy low)
      -- The high frame ends the call, and passes on `subCall'`.
      (finishCall kind call callee subCall' newAccount expandBy high) := by
  obtain ⟨⟨m, below, rfl⟩, -, hc, hf, hp, he⟩ := t
  simp only [gas_withStateGas] at kept
  unfold finishCall finishCallUsing
  simp only [message_withStateGas]
  by_cases static : kind = .call ∧ low.message.isStatic = true ∧ call.value ≠ 0
  · simp only [static, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    exact StepKept.error
  simp only [static, ↓reduceIte]
  have caller : Tracks start (StateGasMeter.start 0 0) (callerFrame low expandBy)
      (callerFrame (withStateGas low m) expandBy) :=
    ⟨⟨StateGasMeter.drain m, below, rfl⟩, show low.gas + 0 + 0 ≤ start.gas + m.gasLeft + 0 by omega,
      hc, hf, hp, he⟩
  have same : callerFrame (withStateGas low m) expandBy =
      withStateGas (callerFrame low expandBy) (StateGasMeter.drain m) := rfl
  rw [same] at caller ⊢
  simp only [state_withStateGas, message_withStateGas]
  -- The refill and the reservoir given back keep the bound.
  have back : (callerFrame low expandBy).gas + subCall + meter.gasLeft + meter.reservoir ≤
      start.gas + (m.drain.refill newAccount).gasLeft + subCall' +
        (m.drain.refill newAccount).reservoir + m.reservoir := by
    simp only [StateGasMeter.refill, StateGasMeter.drain]
    exact Nat.le_trans kept (by omega)
  by_cases poor : ((callerFrame low expandBy).state.getAccount
      (callerFrame low expandBy).message.currentTarget).balance < call.value
  · simp only [poor, ↓reduceIte]
    exact (skipCall_sim (caller.refillStateGas newAccount) more back).stepKept
  · simp only [poor, ↓reduceIte]
    unfold genericCall
    by_cases deep : (callerFrame low expandBy).message.depth + 1 > STACK_DEPTH_LIMIT
    · simp only [message_withStateGas, deep, ↓reduceIte]
      exact (skipCall_sim (caller.refillStateGas newAccount) (by exact more) back).stepKept
    · simp only [message_withStateGas, deep, ↓reduceIte]
      refine ⟨⟨fun r hr => ?_, nofun⟩, fun _ _ h => (nomatch h)⟩
      cases hr
      refine ⟨_, _, _, rfl, ⟨m.drain, below, rfl⟩, ⟨by exact more, rfl⟩,
        fun child child' ended target => ?_⟩
      exact resumeCall_lifts caller newAccount call.outputStart call.outputSize ended target

/-- The end of a call once it has paid keeps the relation, when it passes on more gas. -/
theorem finishCall_lifts {start low : Evm fork Nat} {meter : StateGasMeter}
    {high : Evm fork StateGasMeter} (t : Tracks start meter low high) {kind : CallKind}
    {call : CallOperands} {callee : Callee} {subCall subCall' newAccount expandBy : Nat}
    (more : subCall ≤ subCall') :
    StepLifts start (start.pc + 1) (finishCall kind call callee subCall newAccount expandBy low)
      (finishCall kind call callee subCall' newAccount expandBy high) := by
  refine (finishCall_kept (meter := StateGasMeter.start 0 0) t.toZero more ?_).1
  obtain ⟨⟨m, below, rfl⟩, -⟩ := t
  simp only [gas_withStateGas, StateGasMeter.start]
  omega

/-! ## The gas that a call asks for -/

/-- The frame under the state gas meter follows the frame under one counter, but for its top word.

That word is the gas that a call asks for.

Under the state gas meter, it may ask for more, by at most its excess of execution gas.

When the stack under one counter is empty, the other stack is free. -/
def AsksMore (low : Evm fork Nat) (high : Evm fork StateGasMeter) : Prop :=
  ∃ meter, { high with stack := low.stack } = withStateGas low meter ∧ low.gas ≤ meter.gasLeft ∧
    ∀ asked rest, low.stack.val = asked :: rest → ∃ asked', high.stack.val = asked' :: rest ∧
      asked.toNat ≤ asked'.toNat ∧ low.gas + (asked'.toNat - asked.toNat) ≤ meter.gasLeft

/-- A frame that follows asks for the same gas. -/
theorem FollowsMeter.asksMore {low : Evm fork Nat} {high : Evm fork StateGasMeter}
    (h : FollowsMeter low high) : AsksMore low high := by
  obtain ⟨meter, below, rfl⟩ := h
  exact ⟨meter, rfl, below, fun asked _ hs => ⟨asked, hs, Nat.le_refl _, by omega⟩⟩

/-- The pops of a call from a frame whose top word differs: only the gas asked differs. -/
theorem popCallOperands_top {Meter : Type} [GasMeter Meter] {kind : CallKind}
    {evm : Evm fork Meter} {stack : Stack} {asked asked' : U256} {rest : List U256}
    (hs : stack.val = asked :: rest) (hs' : evm.stack.val = asked' :: rest) :
    Evm.popCallOperands kind evm =
      (fun p => ({ p.1 with gas := asked' }, p.2)) <$>
        Evm.popCallOperands kind { evm with stack } := by
  rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output, returnData,
    state, substate, error⟩
  rcases stack with ⟨l', hl'⟩
  simp only at hs hs'
  subst hs hs'
  rcases rest with _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, l⟩⟩⟩⟩⟩⟩ <;>
    cases kind <;>
    simp [Evm.popCallOperands, popCallValue, CallKind.sendsValue, Evm.popWord, Stack.pop, bind,
      Except.bind, pure, Except.pure, Functor.map, Except.map]

/-- The pops of a call keep the relation, and the gas asked differs by at most the excess. -/
theorem AsksMore.popCallOperands {low : Evm fork Nat} {high : Evm fork StateGasMeter}
    (h : AsksMore low high) (kind : CallKind) :
    Sim (fun p q => ∃ asked, q.1 = { p.1 with gas := asked } ∧ p.1.gas.toNat ≤ asked.toNat ∧
        Tracks low high.gas p.2 q.2 ∧ p.2.gas + (asked.toNat - p.1.gas.toNat) ≤ q.2.gas.gasLeft)
      (Evm.popCallOperands kind low) (Evm.popCallOperands kind high) := by
  obtain ⟨meter, same, below, asks⟩ := h
  have gas : high.gas = meter := congrArg Evm.gas same
  subst gas
  cases hs : low.stack.val with
  | nil =>
    have failed : Evm.popCallOperands kind low = .error .stackUnderflow :=
      popCallOperands_eq_error_iff.mpr ⟨by rw [hs]; split <;> decide, rfl⟩
    rw [failed]
    exact Sim.error
  | cons asked rest =>
    obtain ⟨asked', hs', more, ahead⟩ := asks asked rest hs
    -- The pops from the frame under the state gas meter are the pops of the same stack.
    rw [popCallOperands_top hs hs', same]
    have sim := (Tracks.init (start := low) below).popCallOperands kind
    -- The pops under one counter take `asked` first, from the same stack.
    have first : Evm.popCallOperands kind low =
        (fun p => ({ p.1 with gas := asked }, p.2)) <$>
          Evm.popCallOperands kind { low with stack := low.stack } :=
      popCallOperands_top hs hs
    refine ⟨fun p hp => ?_, sim.2⟩
    obtain ⟨q, hq, sameCall, t⟩ := sim.1 p hp
    have gasAsked : p.1.gas = asked := by
      rw [first] at hp
      obtain ⟨r, -, rfl⟩ := EthLib.Base.map_ok_iff.mp hp
      rfl
    refine ⟨({ p.1 with gas := asked' }, q.2), by rw [hq, sameCall]; rfl, asked', rfl, ?_, t, ?_⟩
    · rw [gasAsked]
      exact more
    · rw [gasAsked, congrArg Evm.gas (popCallOperands_eq_ok hp),
        congrArg Evm.gas (popCallOperands_eq_ok hq)]
      exact ahead

/-! ## The step of a call -/

/-- The step of a call under one counter lifts to a frame that asks for more gas, within its excess.

A carried frame keeps the bound on the execution gas and the reservoir. -/
private theorem callStep_kept (kind : CallKind) {low : Evm fork Nat}
    {high : Evm fork StateGasMeter} (h : AsksMore low high) :
    StepKept low high.gas (low.pc + 1) (callStep kind low) (callStep kind high) := by
  simp only [callStep_eq]
  refine (h.popCallOperands kind).bindStepKept ?_
  rintro ⟨call, l⟩ ⟨_, h⟩ ⟨asked, rfl, asks, t, ahead⟩
  obtain ⟨⟨meter, below, rfl⟩, keeps, hc, hf, hp, he⟩ := t
  dsimp only
  simp only [message_withStateGas, memory_withStateGas]
  by_cases static : fork ≥ .glamsterdam ∧ kind = .call ∧ l.message.isStatic = true ∧
      call.value ≠ 0
  · simp only [static, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    exact StepKept.error
  simp only [static, ↓reduceIte]
  have t : Tracks low high.gas l (withStateGas l meter) :=
    ⟨⟨meter, below, rfl⟩, keeps, hc, hf, hp, he⟩
  obtain ⟨access, ta⟩ := t.accessAddress call.address
  rw [access]
  refine (ta.checkGas _).bindStepKept fun _ _ _ => ?_
  refine (ta.recordAccountRead call.address).keepReadsStepKept ?_
  refine (((ta.recordAccountRead call.address).accessDelegation call.address _).and
    (fun _ ok => gas_accessDelegation ok) (fun _ ok => gas_accessDelegation ok)).bindStepKept ?_
  rintro ⟨callee, l2⟩ ⟨_, h2⟩ ⟨⟨rfl, t2⟩, gasLow, gasHigh⟩
  refine t2.keepReadsStepKept ?_
  obtain ⟨⟨meter2, below2, rfl⟩, keeps2, hc2, hf2, hp2, he2⟩ := t2
  have t2 : Tracks low high.gas l2 (withStateGas l2 meter2) :=
    ⟨⟨meter2, below2, rfl⟩, keeps2, hc2, hf2, hp2, he2⟩
  -- The pops and the accesses keep the gas of each frame, so the excess stays.
  have ahead2 : l2.gas + (asked.toNat - call.gas.toNat) ≤ meter2.gasLeft := by
    have lowKept : l2.gas = l.gas := gasLow.trans (accessAddress_of_stack l l.stack _).2
    have highKept : meter2 = meter :=
      gasHigh.trans (accessAddress_of_stack (withStateGas l meter) l.stack _).2
    rw [lowKept, highKept]
    exact ahead
  simp only [state_withStateGas]
  refine (t2.payCall kind call asks ahead2 _ _ _).bindStepKept ?_
  rintro ⟨sub, l3⟩ ⟨sub', h3⟩ ⟨more, t3, kept⟩
  exact finishCall_kept t3 more kept

/-- The step of a call under one counter lifts to a frame that asks for more gas, within its excess.

It holds for every kind of call, at every fork. -/
theorem callStep_asks (kind : CallKind) {low : Evm fork Nat} {high : Evm fork StateGasMeter}
    (h : AsksMore low high) :
    StepLifts low (low.pc + 1) (callStep kind low) (callStep kind high) :=
  (callStep_kept kind h).1

/-- In a call that sends no message, the execution gas and reservoir drop as the counter drops.

The call runs from a frame that asks for more gas, within its excess. -/
theorem callStep_keeps (kind : CallKind) {low after : Evm fork Nat}
    {high b : Evm fork StateGasMeter} (h : AsksMore low high)
    (ok : callStep kind low = .ok (.next after)) (highOk : callStep kind high = .ok (.next b))
    (carried : Carried after.error) : Keeps low high.gas after b :=
  (callStep_kept kind h).2 after b ok highOk carried

/-- The step of a call under one counter lifts to a state gas meter that covers the counter.

It holds for every kind of call, at every fork, whatever gas the call asks for. -/
theorem callStep_bridge (kind : CallKind) {evm : Evm fork Nat} {meter : StateGasMeter}
    (below : evm.gas ≤ meter.gasLeft) :
    StepLifts evm (evm.pc + 1) (callStep kind evm) (callStep kind (withStateGas evm meter)) :=
  callStep_asks kind (FollowsMeter.asksMore ⟨meter, below, rfl⟩)

/-! ## GAS right before a call -/

/-- The frames right after GAS: each has pushed its execution gas left, which fits a word.

Otherwise the frame under the state gas meter follows the frame under one counter. -/
def GasPending (low : Evm fork Nat) (high : Evm fork StateGasMeter) : Prop :=
  ∃ meter rest, { high with stack := low.stack } = withStateGas low meter ∧
    low.gas ≤ meter.gasLeft ∧ meter.gasLeft < 2 ^ 256 ∧
    low.stack.val = .ofNat 256 low.gas :: rest ∧ high.stack.val = .ofNat 256 meter.gasLeft :: rest

/-- After GAS, a call under the state gas meter asks for more gas, by exactly its excess. -/
theorem GasPending.asksMore {low : Evm fork Nat} {high : Evm fork StateGasMeter}
    (h : GasPending low high) : AsksMore low high := by
  obtain ⟨meter, rest, same, below, fits, hs, hs'⟩ := h
  refine ⟨meter, same, below, fun asked rest' hl => ?_⟩
  rw [hs] at hl
  obtain ⟨rfl, rfl⟩ := List.cons.inj hl
  refine ⟨_, hs', ?_, ?_⟩ <;>
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits,
      Nat.mod_eq_of_lt (show low.gas < 2 ^ 256 by omega)] <;> omega

/-- GAS has the same instruction under each meter. -/
theorem instruction_gas {Meter : Type} [GasMeter Meter] :
    instruction (Meter := Meter) fork .gas =
      some (readFrame OPCODE_GAS fun evm => .ofNat 256 (GasMeter.gasLeft evm.gas)) := by
  simp [instruction, stackOnlyStep, controlFlowStep, HOrElse.hOrElse, OrElse.orElse,
    Option.orElse]

/-- GAS under one counter never fails with a revert, and a success moves on by one. -/
theorem gasStep {run : Evm fork Nat → Except EvmError (Evm fork Nat)}
    -- The instruction of GAS under one counter is `run`.
    (dispatch : instruction fork .gas = some run)
    -- Take a frame `low` under one counter.
    (low : Evm fork Nat) :
    -- GAS on `low` does not fail with a revert.
    run low ≠ .error .revert ∧
      -- Each success `after` of GAS on `low` has the facts below.
      ∀ after, run low = .ok after →
        -- It keeps the code and jump destinations of `low`, and the error of `low` while it runs.
        MeterFields low after (low.pc + 1) ∧
        -- It moves on to the next instruction.
        after.pc = low.pc + 1 ∧
        -- It keeps the running flag of `low`.
        after.running = low.running ∧
        -- Take a state gas meter whose execution gas covers the counter and fits a word.
        ∀ meter : StateGasMeter, low.gas ≤ meter.gasLeft → meter.gasLeft < 2 ^ 256 → ∃ high,
          -- GAS on `low` under that meter succeeds with a frame `high`.
          (readFrame OPCODE_GAS fun evm => .ofNat 256 (GasMeter.gasLeft evm.gas))
            (withStateGas low meter) = .ok high ∧
          -- Each of `after` and `high` pushed its gas left, and `high` otherwise matches `after`.
          GasPending after high := by
  rw [instruction_gas] at dispatch
  cases dispatch
  refine ⟨fun failed => ?_, fun after ok => ?_⟩
  · by_cases enough : low.gas < OPCODE_GAS <;>
      by_cases full : low.stack.val.length = STACK_LIMIT <;>
      simp [readFrame, Evm.chargeGas, GasMeter.charge, Evm.pushWord, Stack.push, enough, full,
        bind, Except.bind, pure, Except.pure] at failed
  unfold readFrame at ok
  obtain ⟨_, paid, ok⟩ := EthLib.Base.bind_ok_iff.mp ok
  obtain ⟨enough, rfl⟩ := chargeGas_eq_ok_iff.mp paid
  obtain ⟨_, pushed, ok⟩ := EthLib.Base.bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  obtain ⟨stack, hpush, hx⟩ := EthLib.Base.bind_ok_iff.mp pushed
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  unfold Stack.push at hpush
  split at hpush
  · cases hpush
  rename_i notFull
  cases hpush
  refine ⟨⟨rfl, rfl, fun _ => .inl rfl, id, fun _ => rfl⟩, rfl, rfl, fun meter below fits => ?_⟩
  simp only [readFrame, Evm.chargeGas, gas_withStateGas, GasMeter.charge, StateGasMeter.charge,
    show ¬meter.gasLeft < OPCODE_GAS by omega, ↓reduceIte, bind, Except.bind, Evm.pushWord,
    Stack.push, stack_withStateGas, notFull, ↓reduceDIte, pure, Except.pure, Except.ok.injEq,
    exists_eq_left']
  exact ⟨{ meter with gasLeft := meter.gasLeft - OPCODE_GAS }, low.stack.val, rfl,
    by simp only [advance]; omega, by simp only; omega, rfl, rfl⟩

/-- A frame that asks for more gas is the frame under one counter, with its own meter and stack. -/
theorem AsksMore.eq {low : Evm fork Nat} {high : Evm fork StateGasMeter} (h : AsksMore low high) :
    ∃ meter, high = { withStateGas low meter with stack := high.stack } := by
  obtain ⟨meter, same, -⟩ := h
  exact ⟨meter, by rw [← same]⟩

/-! ## CALL with value to an absent account

[EIP-8038][price] prices the value at an account write plus the stipend.

To a dead account under [EIP-161][dead], the value also costs state gas.

[EIP-7928][read] requires the first gas check before the target read.

[EIP-8037][new] charges the account before the cap of CALL in the [Yellow Paper][yp], Appendix H.2.

A [halt][halt] restores the child's reservoir before the caller refills that charge.

If a low balance or the depth limit stops the call before the child, [EIP-8037][new] refills it.

[price]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8038.md#callcallcode
[dead]: https://eips.ethereum.org/EIPS/eip-161#specification
[read]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#gas-validation-before-state-access
[new]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-new-accounts
[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[halt]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-halts-and-reverts
-/

/-- An exceptional halt returns the child's initial reservoir and none of its execution gas. -/
private theorem resumeCall_of_halt
    -- The waiting caller, the message, the charge for a new account and the output range.
    {caller : Evm fork StateGasMeter} {msg : Message fork} {n : Nat} {o osz : U256}
    -- The stack after the pops has room for the failure flag.
    (room : caller.stack.val.length < STACK_LIMIT)
    -- The final frame holds at most the gas of the message.
    {child : { c : Evm fork StateGasMeter // GasMeter.gasHeld c.gas ≤ msg.gas }}
    -- The child runs from the calling frame with the gas and reservoir of the message.
    (ran : processMessage fork msg caller.state caller.substate.child = .ok child)
    -- The child halts with an error other than REVERT.
    {e : EvmError} (halt : child.val.error = some e) (exceptional : e ≠ .revert) :
    -- The caller resumes.
    ∃ after, resumeCall fork caller n o osz child.val = .ok after ∧
      -- The call pushes the failure flag.
      after.stack.val = 0 :: caller.stack.val ∧
      -- The caller recovers the reservoir before the refill of the new account charge.
      after.gas = { caller.gas with
        reservoir := caller.gas.reservoir + msg.reservoir }.refill n := by
  -- A halt exhausts the execution gas and restores the reservoir to the entry baseline.
  obtain ⟨before, exhausted⟩ := gas_processMessage_of_halt ran halt exceptional
  have zero : child.val.gas.gasLeft = 0 := by rw [exhausted]; rfl
  have ⟨spill, reservoir⟩ := StateGasMeter.processMessage_of_error ran (by simp [halt])
  change child.val.gas.reservoir = msg.reservoir at reservoir
  -- The only step that could fail on resumption is the push of 0.
  have space := Nat.ne_of_lt room
  have failed : child.val.error.isSome := by simp [halt]
  obtain ⟨after, resumed⟩ : ∃ after, resumeCall fork caller n o osz child.val = .ok after := by
    simp [resumeCall, incorporateChild_eq, halt, refillStateGas, pushWord, Stack.push, space,
      bind, Except.bind, pure, Except.pure]
  obtain ⟨stack, flag, rfl⟩ := resumeCall_of_error failed resumed
  refine ⟨_, resumed, flag, ?_⟩
  simp only [advance, GasMeter.refill, GasMeter.absorb,
    StateGasMeter.absorb, zero, spill, reservoir, Nat.add_zero, Bool.false_eq_true, ite_false]

/-- The call pays before either the balance or the depth can stop it. -/
private theorem callStepWithCharges_value_of_absent
    -- From Glamsterdam, CALL charges state gas before it caps the grant.
    (hf : .glamsterdam ≤ fork)
    -- The frame, the operands and the rest of the stack.
    {evm : Evm fork StateGasMeter} {g a v i isz o osz : U256} {rest : List U256}
    -- CALL takes the gas, address, value and both memory ranges from the stack.
    (hst : evm.stack.val = g :: a :: v :: i :: isz :: o :: osz :: rest)
    -- The transfer is nonzero.
    (hv : v ≠ 0)
    -- The frame may write.
    (writable : evm.message.isStatic = false)
    -- The recipient has no account, even if the address runs a precompile.
    (absent : evm.state.getAccountOptional (toAddressMasked a) = none) :
    -- Seven pops leave room for the result.
    ∃ stack : Stack, stack.val = rest ∧ stack.val.length < STACK_LIMIT ∧
      -- Access, the value transfer and both memory ranges cost execution gas.
      let to := toAddressMasked a
      let access := AccessKind.of to evm.substate.accessedAddresses
      let growth := extendMemory evm.memory.size [(i, isz), (o, osz)]
      let price := callBaseCost fork access + (ACCOUNT_WRITE + CALL_STIPEND) + growth.cost
      -- A shortage here fails before the account read.
      if evm.gas.gasLeft < price then callStepWithCharges .call evm = .error .outOfGas
      else
        -- A failed state charge halts the frame but keeps the read and the warm address.
        let read := { evm with
          stack, state := evm.state.recordAccountRead to
          substate := { evm.substate with
            accessedAddresses := evm.substate.accessedAddresses.insert to } }
        let left := evm.gas.gasLeft - price
        if evm.gas.reservoir + left < NEW_ACCOUNT_STATE_GAS then
          callStepWithCharges .call evm = .ok (.next (exceptionalHalt read .outOfGas), none)
        else
          -- Only the charge beyond the reservoir reduces the gas subject to the cap.
          let spill := NEW_ACCOUNT_STATE_GAS - evm.gas.reservoir
          let grant := min g.toNat (maxMessageCallGas (left - spill))
          let reservoir := evm.gas.reservoir - NEW_ACCOUNT_STATE_GAS
          -- The balance and depth checks see the frame after all three payments.
          let paid := { read with gas := { evm.gas with
            gasLeft := left - spill - grant, spill := evm.gas.spill + spill, reservoir } }
          -- A successful finish determines both the step and its charge record.
          ∀ result, finishCall .call
            { gas := g, address := to, value := v, inputStart := i, inputSize := isz,
              outputStart := o, outputSize := osz }
            { codeAddress := to, code := .empty, delegated := false, accessCost := 0 }
            (grant + CALL_STIPEND) NEW_ACCOUNT_STATE_GAS growth.expandBy paid = .ok result →
          -- Only a skip returns the unused reservoir immediately.
          callStepWithCharges .call evm = .ok (result, some {
            targetAccess := { kind := access, cost := callBaseCost fork access }
            delegateAccess := none, valueCost := ACCOUNT_WRITE + CALL_STIPEND
            newAccountExecutionGas := 0, newAccountStateGas := NEW_ACCOUNT_STATE_GAS
            requestedGas := g.toNat, grantedGas := grant, stipend := CALL_STIPEND
            returnedReservoir := match result with
              | .next _ => some reservoir
              | .child .. => none }) := by
  -- Seven pops leave a stack with room for the result.
  obtain ⟨stack, tail, pop⟩ : ∃ stack : Stack, stack.val = rest ∧
      popCallOperands .call evm =
        .ok (⟨g, toAddressMasked a, v, i, isz, o, osz⟩, { evm with stack }) := by
    rcases evm with ⟨_, ⟨l, hl⟩, _⟩
    simp only at hst
    subst hst
    exact ⟨_, rfl, rfl⟩
  have room : stack.val.length < STACK_LIMIT := by
    have bound := evm.stack.property
    rw [hst] at bound
    rw [tail]
    simp only [List.length_cons] at bound
    omega
  refine ⟨stack, tail, room, ?_⟩
  generalize run : callStepWithCharges .call evm = result
  have berlin : Fork.berlin ≤ fork := Nat.le_trans (by decide) hf
  have cap : Fork.tangerineWhistle ≤ fork := Nat.le_trans (by decide) hf
  -- The first check prices the access, the transfer and the expansion before any read.
  simp only [callStepWithCharges, callStepUsing, pop, bind, Except.bind, writable,
    Bool.false_eq_true, false_and, and_false, ite_false, accessAddress, ge_iff_le, berlin,
    ite_true, checkGas, GasMeter.gasLeft, hf, true_and, callValueCost, hv] at run
  dsimp only
  split
  · rename_i short
    simp only [short, ite_true] at run
    subst result
    rfl
  rename_i enough
  -- An absent account is dead and has empty code, so no delegate adds an access.
  have dead : evm.state.isAccountAlive (toAddressMasked a) = false := by
    simp only [TransactionState.isAccountAlive, absent]
  have code : evm.state.getAccountCode (toAddressMasked a) = .ok .empty := by
    simp [TransactionState.getAccountCode, TransactionState.getAccount, absent,
      State.EMPTY_ACCOUNT, TransactionState.getCode]
  have direct : delegateOf evm.message.txEnv (toAddressMasked a) .empty = none := by
    simp only [delegateOf, delegatedAddress_empty, ite_self]
  have readCode : (evm.state.recordAccountRead (toAddressMasked a)).getAccountCode
      (toAddressMasked a) = .ok .empty := code
  simp only [enough, ite_false, pure, Except.pure, recordAccountRead, bindDelegation,
    readCode, Except.mapError, bind, Except.bind, direct, payCallUsing, ge_iff_le, hf,
    ne_eq, true_and, ite_true, callExtraGas, callNewAccountExecutionGas, callNewAccountCost,
    Nat.add_zero, callValueCost, hv, callNewAccountStateGas,
    TransactionState.isAccountAlive_recordAccountRead,
    dead, Bool.false_eq_true, not_false_eq_true, chargeGas, GasMeter.charge, StateGasMeter.charge,
    chargeStateGas, GasMeter.chargeState] at run
  -- Only the execution price has been deducted when the state charge falls due.
  let price := callBaseCost fork (AccessKind.of (toAddressMasked a)
    evm.substate.accessedAddresses) + (ACCOUNT_WRITE + CALL_STIPEND) +
    (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost
  let left := evm.gas.gasLeft - price
  let m := { evm.gas with gasLeft := left }
  -- A shortage in the two pools together halts the frame with its target read.
  split
  · rename_i short
    have out : m.chargeState NEW_ACCOUNT_STATE_GAS = .error .outOfGas :=
      StateGasMeter.chargeState_eq_error_iff.mpr ⟨short, rfl⟩
    rw [out] at run
    subst result
    rfl
  rename_i covered
  have paid := StateGasMeter.chargeState_eq_ok_of_le (meter := m) (Nat.le_of_not_lt covered)
  rw [paid] at run
  -- The cap after the spill keeps the grant within the remaining execution gas.
  let spill := NEW_ACCOUNT_STATE_GAS - evm.gas.reservoir
  let grant := min g.toNat (maxMessageCallGas (left - spill))
  have fits : grant ≤ left - spill :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)
  have limit : ¬m.gasLeft - (NEW_ACCOUNT_STATE_GAS - m.reservoir) <
      min g.toNat (maxMessageCallGas (m.gasLeft - (NEW_ACCOUNT_STATE_GAS - m.reservoir))) :=
    Nat.not_lt.mpr fits
  -- Recording the reservoir leaves the outcome of the paid call unchanged.
  intro step finished
  simp only [messageCallGasUsing, GasMeter.gasLeft, ge_iff_le, cap, true_and, Nat.add_zero,
    Nat.zero_le, ite_true, Nat.sub_zero, hv, ite_false, limit] at run
  subst result
  simp only [finishCall, finishCallUsing, writable, Bool.false_eq_true, false_and, and_false,
    ite_false] at finished ⊢
  split at finished
  · rename_i low
    rw [ite_eq_left low, finished]
    cases step <;> rfl
  · rename_i funded
    rw [ite_eq_right funded, finished]
    cases step <;> rfl

/-- A funded CALL with value to an absent account either runs out of gas or enters the child. -/
theorem callStep_value_of_absent
    -- From Glamsterdam, CALL charges state gas before it caps the grant.
    (hf : .glamsterdam ≤ fork)
    -- The frame, the operands and the rest of the stack.
    {evm : Evm fork StateGasMeter} {g a v i isz o osz : U256} {rest : List U256}
    -- CALL takes the gas, address, value and both memory ranges from the stack.
    (hst : evm.stack.val = g :: a :: v :: i :: isz :: o :: osz :: rest)
    -- The transfer is nonzero.
    (hv : v ≠ 0)
    -- The frame may write.
    (writable : evm.message.isStatic = false)
    -- The recipient has no account, even if the address runs a precompile.
    (absent : evm.state.getAccountOptional (toAddressMasked a) = none)
    -- The caller has enough balance for the transfer.
    (funded : v ≤ (evm.state.getAccount evm.message.currentTarget).balance)
    -- The depth limit allows one more frame.
    (depth : evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT) :
    -- The pops leave the rest of the stack.
    ∃ stack : Stack, stack.val = rest ∧
      -- Access, the value transfer and both memory ranges cost execution gas.
      let to := toAddressMasked a
      let access := AccessKind.of to evm.substate.accessedAddresses
      let growth := extendMemory evm.memory.size [(i, isz), (o, osz)]
      let price := callBaseCost fork access + (ACCOUNT_WRITE + CALL_STIPEND) + growth.cost
      -- A shortage here fails before the account read.
      if evm.gas.gasLeft < price then callStep .call evm = .error .outOfGas
      else
        -- A failed state charge halts the frame but keeps the read and the warm address.
        let read := { evm with
          stack, state := evm.state.recordAccountRead to
          substate := { evm.substate with
            accessedAddresses := evm.substate.accessedAddresses.insert to } }
        let left := evm.gas.gasLeft - price
        if evm.gas.reservoir + left < NEW_ACCOUNT_STATE_GAS then
          callStep .call evm = .ok (.next (exceptionalHalt read .outOfGas))
        else
          -- Only the charge beyond the reservoir reduces the gas subject to the cap.
          let spill := NEW_ACCOUNT_STATE_GAS - evm.gas.reservoir
          let grant := min g.toNat (maxMessageCallGas (left - spill))
          let reservoir := evm.gas.reservoir - NEW_ACCOUNT_STATE_GAS
          -- The caller pays the grant, grows memory and drains the remaining reservoir.
          let caller := callerFrame { read with gas := { evm.gas with
            gasLeft := left - spill - grant, spill := evm.gas.spill + spill, reservoir } }
            growth.expandBy
          -- The message gets the grant, the stipend and the whole remaining reservoir.
          let msg := callMessage .call
            { gas := g, address := to, value := v, inputStart := i, inputSize := isz,
              outputStart := o, outputSize := osz }
            { codeAddress := to, code := .empty, delegated := false, accessCost := 0 }
            (grant + CALL_STIPEND) reservoir caller
          let resume := resumeCall fork caller NEW_ACCOUNT_STATE_GAS o osz
          -- The plain step sends that message.
          callStep .call evm = .ok (.child caller msg resume) ∧
          -- The charge record separates the grant from the stipend.
          callStepWithCharges .call evm = .ok (.child caller msg resume, some {
            targetAccess := { kind := access, cost := callBaseCost fork access }
            delegateAccess := none, valueCost := ACCOUNT_WRITE + CALL_STIPEND
            newAccountExecutionGas := 0, newAccountStateGas := NEW_ACCOUNT_STATE_GAS
            requestedGas := g.toNat, grantedGas := grant, stipend := CALL_STIPEND
            returnedReservoir := none }) ∧
          -- With no spill or no reservoir, the caller of a halted child loses only execution gas.
          (evm.gas.Repaid → ∀ child e,
            processMessage fork msg caller.state caller.substate.child = .ok child →
            child.val.error = some e → e ≠ .revert →
            -- The caller pushes 0 and loses only the execution price and the grant.
            ∃ after, resume child.val = .ok after ∧ after.stack.val = 0 :: rest ∧
              after.gas = { evm.gas with gasLeft := left - grant }) := by
  obtain ⟨stack, tail, room, run⟩ :=
    callStepWithCharges_value_of_absent hf hst hv writable absent
  refine ⟨stack, tail, ?_⟩
  -- Read the plain result by erasing the charge record of the same step.
  rw [← callStepWithCharges_fst]
  dsimp only at run ⊢
  split at run
  · rename_i short
    rw [ite_eq_left short, run]
    rfl
  rename_i enough
  rw [ite_eq_right enough]
  split at run
  · rename_i short
    rw [ite_eq_left short, run]
    rfl
  rename_i covered
  rw [ite_eq_right covered]
  -- The balance and depth checks now allow the message to run.
  have balance : ¬(evm.state.getAccount evm.message.currentTarget).balance < v := by
    simpa [BitVec.lt_def, BitVec.le_def] using funded
  simp only [finishCall, finishCallUsing, writable, Bool.false_eq_true, false_and,
    and_false, ite_false, callerFrame, recordAccountRead,
    TransactionState.getAccount_recordAccountRead, balance, genericCall, gt_iff_lt,
    Nat.not_lt.mpr depth] at run
  specialize run _ rfl
  rw [run]
  refine ⟨rfl, rfl, ?_⟩
  -- Resume from the exceptional halt of this very message.
  intro repaid child e ran halt exceptional
  obtain ⟨after, resumed, flag, gas⟩ := resumeCall_of_halt
    (n := NEW_ACCOUNT_STATE_GAS) (o := o) (osz := osz) (caller := _) room ran halt exceptional
  refine ⟨after, resumed, flag.trans (by rw [← tail]; rfl), ?_⟩
  -- Move the grant before the charge so the refill cancels that charge directly.
  let price := callBaseCost fork (AccessKind.of (toAddressMasked a)
    evm.substate.accessedAddresses) + (ACCOUNT_WRITE + CALL_STIPEND) +
    (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost
  let left := evm.gas.gasLeft - price
  let spill := NEW_ACCOUNT_STATE_GAS - evm.gas.reservoir
  let grant := min g.toNat (maxMessageCallGas (left - spill))
  have fits : grant ≤ left - spill :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)
  have still : NEW_ACCOUNT_STATE_GAS ≤ evm.gas.reservoir + (left - grant) := by
    change ¬evm.gas.reservoir + left < NEW_ACCOUNT_STATE_GAS at covered
    unfold spill at fits
    omega
  have restore := StateGasMeter.refill_chargeState
    (meter := { evm.gas with gasLeft := left - grant }) repaid
    (StateGasMeter.chargeState_eq_ok_of_le still)
  rw [gas]
  simp only [callerFrame, recordAccountRead, GasMeter.drain, StateGasMeter.drain,
    callMessage, Nat.zero_add]
  rw [Nat.sub_right_comm left spill grant]
  exact restore

/-- A skipped call returns its grant and stipend and repays the spill before the reservoir. -/
private theorem cancel_value_call (meter : StateGasMeter) (left amount grant : Nat)
    -- Both pools together cover the account charge.
    (covered : amount ≤ meter.reservoir + left)
    -- The grant fits after the spill.
    (fits : grant ≤ left - (amount - meter.reservoir)) :
    -- The paid meter has already withheld the grant.
    let spill := amount - meter.reservoir
    let paid := { meter with
      gasLeft := left - spill - grant
      reservoir := meter.reservoir - amount, spill := meter.spill + spill }
    -- The refill can also retire earlier spill from the reservoir's share.
    let back := min meter.spill (min meter.reservoir amount)
    (paid.drain.refill amount).cancel (StateGasMeter.start (grant + CALL_STIPEND) paid.reservoir) =
      { meter with
        gasLeft := left + CALL_STIPEND + back
        reservoir := meter.reservoir - back, spill := meter.spill - back } := by
  simp only [StateGasMeter.cancel, StateGasMeter.start, StateGasMeter.refill, StateGasMeter.drain,
    StateGasMeter.mk.injEq, true_and, and_true]
  omega

/-- A CALL that a low balance or the depth limit stops pays for the account, then gets it back. -/
theorem callStep_value_skip_of_absent
    -- From Glamsterdam, CALL charges state gas before it caps the grant.
    (hf : .glamsterdam ≤ fork)
    -- The frame, the operands and the rest of the stack.
    {evm : Evm fork StateGasMeter} {g a v i isz o osz : U256} {rest : List U256}
    -- CALL takes the gas, address, value and both memory ranges from the stack.
    (hst : evm.stack.val = g :: a :: v :: i :: isz :: o :: osz :: rest)
    -- The transfer is nonzero.
    (hv : v ≠ 0)
    -- The frame may write.
    (writable : evm.message.isStatic = false)
    -- The recipient has no account, even if the address runs a precompile.
    (absent : evm.state.getAccountOptional (toAddressMasked a) = none)
    -- The balance is too low or one more frame would pass the depth limit.
    (skip : (evm.state.getAccount evm.message.currentTarget).balance < v ∨
      STACK_DEPTH_LIMIT < evm.message.depth + 1) :
    -- The pops leave the rest of the stack.
    ∃ stack : Stack, stack.val = rest ∧
      -- Access, the value transfer and both memory ranges cost execution gas.
      let to := toAddressMasked a
      let access := AccessKind.of to evm.substate.accessedAddresses
      let growth := extendMemory evm.memory.size [(i, isz), (o, osz)]
      let price := callBaseCost fork access + (ACCOUNT_WRITE + CALL_STIPEND) + growth.cost
      -- A shortage here fails before the account read.
      if evm.gas.gasLeft < price then
        callStep .call evm = .error .outOfGas ∧
        -- The step with charges fails at the same check.
        callStepWithCharges .call evm = .error .outOfGas
      else
        -- A failed state charge halts the frame but keeps the read and the warm address.
        let read := { evm with
          stack, state := evm.state.recordAccountRead to
          substate := { evm.substate with
            accessedAddresses := evm.substate.accessedAddresses.insert to } }
        let left := evm.gas.gasLeft - price
        if evm.gas.reservoir + left < NEW_ACCOUNT_STATE_GAS then
          callStep .call evm = .ok (.next (exceptionalHalt read .outOfGas)) ∧
          -- The halt gives no charge record.
          callStepWithCharges .call evm = .ok (.next (exceptionalHalt read .outOfGas), none)
        else
          -- Only the charge beyond the reservoir reduces the gas subject to the cap.
          let spill := NEW_ACCOUNT_STATE_GAS - evm.gas.reservoir
          let grant := min g.toNat (maxMessageCallGas (left - spill))
          let reservoir := evm.gas.reservoir - NEW_ACCOUNT_STATE_GAS
          -- A refill pays back any earlier spill up to the part drawn from the reservoir.
          let back := min evm.gas.spill (min evm.gas.reservoir NEW_ACCOUNT_STATE_GAS)
          -- The call pushes 0 in place of its operands.
          ∃ pushed : Stack, pushed.val = 0 :: rest ∧
            -- The caller keeps both reads, grows memory, clears return data and advances.
            let after := advance { read with
              stack := pushed, returnData := .empty
              memory := memoryExtend evm.memory growth.expandBy
              state := read.state.recordAccountRead evm.message.currentTarget
              -- The grant returns in full along with the stipend and the refill.
              gas := { evm.gas with
                gasLeft := left + CALL_STIPEND + back
                reservoir := evm.gas.reservoir - back, spill := evm.gas.spill - back } }
            -- Both steps return the same frame without a child.
            callStep .call evm = .ok (.next after) ∧
            -- The charge records the reservoir left after payment, before the refill.
            callStepWithCharges .call evm = .ok (.next after, some {
              targetAccess := { kind := access, cost := callBaseCost fork access }
              delegateAccess := none, valueCost := ACCOUNT_WRITE + CALL_STIPEND
              newAccountExecutionGas := 0, newAccountStateGas := NEW_ACCOUNT_STATE_GAS
              requestedGas := g.toNat, grantedGas := grant, stipend := CALL_STIPEND
              returnedReservoir := some reservoir }) := by
  obtain ⟨stack, tail, room, run⟩ :=
    callStepWithCharges_value_of_absent hf hst hv writable absent
  refine ⟨stack, tail, ?_⟩
  -- Read the plain result by erasing the charge record of the same step.
  rw [← callStepWithCharges_fst]
  dsimp only at run ⊢
  split at run
  · rename_i short
    rw [ite_eq_left short, run]
    exact ⟨rfl, rfl⟩
  rename_i enough
  rw [ite_eq_right enough]
  split at run
  · rename_i short
    rw [ite_eq_left short, run]
    exact ⟨rfl, rfl⟩
  rename_i covered
  rw [ite_eq_right covered]
  -- The skip refunds the account charge, then returns the grant, stipend and reservoir.
  rw [finishCall_eq_skip (by simp [writable]) (by simpa using skip)] at run
  have pushed : stack.push 0 = .ok ⟨0 :: stack.val, room⟩ :=
    Stack.push_eq_ok_iff.mpr ⟨room, rfl⟩
  simp only [skipCall, refillStateGas, callerFrame, recordAccountRead, pushWord, pushed,
    pure, Except.pure, bind, Except.bind, Functor.map, Except.map] at run
  specialize run _ rfl
  -- The capped grant fits even when state gas has drawn on execution gas.
  have refund := cancel_value_call evm.gas _ _ _ (Nat.le_of_not_lt covered)
    (Nat.le_trans (Nat.min_le_right g.toNat (maxMessageCallGas _)) (Nat.sub_le _ _))
  simp only [GasMeter.credit, GasMeter.refill, GasMeter.drain, GasMeter.reservoir] at run
  dsimp only at refund
  rw [refund] at run
  rw [run]
  refine ⟨_, ?_, rfl, rfl⟩
  simp only [tail]

end EthLib.Execution.Evm.Logic
