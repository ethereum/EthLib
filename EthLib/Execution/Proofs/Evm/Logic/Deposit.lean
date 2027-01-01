module

public import EthLib.Execution.Proofs.Evm.Logic.Create
public import EthLib.Execution.Proofs.State.Tracker
public import EthLib.Execution.Proofs.Evm.Logic.Callee

/-!
# Proofs: the deposit of the code of a creation

When a creation deposits the output of its init code as code, and what it pays.

The rules from Glamsterdam hold for every gas meter, and the others for one counter of gas.

Sources: [EIP-170][eip170], [EIP-3541][eip3541], [EIP-7954][eip7954] and [EIP-8037][eip8037].

EIP-7954 and EIP-8037 are in Last Call.

[eip170]: https://eips.ethereum.org/EIPS/eip-170#specification
[eip3541]: https://eips.ethereum.org/EIPS/eip-3541#specification
[eip7954]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7954.md#specification
[eip8037]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8037.md#parameter-changes
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Address Fork U256)
open EthLib.Execution.State (TransactionState)
open GasCosts

variable {fork : Fork}

/-- From Berlin to before Glamsterdam, a frame with no error deposits its output as code. -/
theorem depositCode_of_ok
    -- The fork is Berlin or later, after the limit of EIP-170 on the size of code.
    (hfork : .berlin ≤ fork)
    -- The fork is before Glamsterdam, so the limit is 24576 bytes and the price 200 gas a byte.
    (hglam : fork < .glamsterdam)
    -- The state before the creation, and the frame that ends the init code.
    {snapshot : TransactionState} {evm : Evm fork Nat}
    -- The frame has no error.
    (herr : evm.error = none)
    -- From London, the output does not start with the byte `0xEF`, which fails by EIP-3541.
    (hprefix : .london ≤ fork → evm.output[0]? ≠ some 0xef)
    -- The output holds at most 24576 bytes, since a longer one fails by EIP-170.
    (hsize : evm.output.size ≤ 24576)
    -- The frame holds 200 gas for each byte of the output, the price from Frontier.
    (hgas : evm.output.size * CODE_DEPOSIT_PER_BYTE ≤ evm.gas) :
    -- Setting the output as the code of the current account gives a state `state'`.
    ∃ state', evm.state.setCode fork evm.message.currentTarget evm.output = .ok state' ∧
      -- The deposit pays that gas and takes that state.
      depositCode fork snapshot evm =
        .ok { evm with
          gas := evm.gas - evm.output.size * CODE_DEPOSIT_PER_BYTE, state := state' } := by
  have hng : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt hglam
  have hsd : Fork.spuriousDragon ≤ fork := Nat.le_trans (by decide) hfork
  obtain ⟨state', hset⟩ := State.TransactionState.setCode_isOk fork evm.state
    evm.message.currentTarget evm.output
  refine ⟨state', hset, ?_⟩
  have hp : ¬(fork ≥ .london ∧ evm.output[0]? = some 0xef) := fun ⟨h1, h2⟩ => hprefix h1 h2
  simp [depositCode, herr, hp, hng, chargeCodeDeposit, GasMeter.charge, Nat.not_lt.mpr hgas,
    maxCodeSize_eq, hsd, Nat.not_lt.mpr hsize, hset, Except.mapError, bind, Except.bind,
    pure, Except.pure]

/-- From London, an output that starts with `0xEF` fails to deposit.

The frame then has the state from before the creation, no gas, no output and that error. -/
theorem depositCode_of_prefix (hfork : .london ≤ fork) {snapshot : TransactionState}
    {evm : Evm fork Nat} (herr : evm.error = none)
    (hprefix : evm.output[0]? = some 0xef) :
    depositCode fork snapshot evm = .ok { evm with
      state := evm.state.restoreTxState snapshot, gas := 0, output := .empty,
      error := some .invalidContractPrefix } := by
  have hby : Fork.byzantium ≤ fork := Nat.le_trans (by decide) hfork
  simp [depositCode, herr, hprefix, hfork, hby, GasMeter.exhaust]

/-- From Berlin to before Glamsterdam, an output too long or too dear fails to deposit. -/
theorem depositCode_of_outOfGas
    -- The fork is Berlin or later, after the limit of EIP-170 on the size of code.
    (hfork : .berlin ≤ fork)
    -- The fork is before Glamsterdam, so the limit is 24576 bytes and the price 200 gas a byte.
    (hglam : fork < .glamsterdam)
    -- The state before the creation, and the frame that ends the init code.
    {snapshot : TransactionState} {evm : Evm fork Nat}
    -- The frame has no error.
    (herr : evm.error = none)
    -- From London, the output does not start with `0xEF`.
    (hprefix : .london ≤ fork → evm.output[0]? ≠ some 0xef)
    -- It holds more than 24576 bytes, or the frame holds less than 200 gas for each of them.
    (hbad : 24576 < evm.output.size ∨ evm.gas < evm.output.size * CODE_DEPOSIT_PER_BYTE) :
    -- The deposit gives the frame with the fields below.
    depositCode fork snapshot evm = .ok { evm with
      -- It has the state from before the creation, no gas and no output.
      state := evm.state.restoreTxState snapshot, gas := 0, output := .empty,
      -- Its error is out of gas.
      error := some .outOfGas } := by
  have hng : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt hglam
  have hsd : Fork.spuriousDragon ≤ fork := Nat.le_trans (by decide) hfork
  have hby : Fork.byzantium ≤ fork := Nat.le_trans (by decide) hfork
  have hho : Fork.homestead ≤ fork := Nat.le_trans (by decide) hfork
  have hp : ¬(fork ≥ .london ∧ evm.output[0]? = some 0xef) := fun ⟨h1, h2⟩ => hprefix h1 h2
  by_cases hg : evm.gas < evm.output.size * CODE_DEPOSIT_PER_BYTE
  · simp [depositCode, herr, hp, hng, chargeCodeDeposit, GasMeter.charge, hg, hby, hho,
      GasMeter.exhaust]
  · have hs : 24576 < evm.output.size := hbad.resolve_right hg
    simp [depositCode, herr, hp, hng, chargeCodeDeposit, GasMeter.charge, hg, maxCodeSize_eq,
      hsd, hs, hby, GasMeter.exhaust]

/-- From Glamsterdam, an output of more than 65536 bytes fails to deposit, before any charge. -/
theorem depositCode_of_maxCodeSize_lt {Meter : Type} [GasMeter Meter]
    -- The fork is Glamsterdam or later.
    (hglam : .glamsterdam ≤ fork)
    -- The state before the creation, and the frame that ends the init code.
    {snapshot : TransactionState} {evm : Evm fork Meter}
    -- The frame has no error.
    (herr : evm.error = none)
    -- The output does not start with `0xEF`.
    (hprefix : evm.output[0]? ≠ some 0xef)
    -- The output holds more than 65536 bytes, the limit of EIP-7954.
    (hsize : 65536 < evm.output.size) :
    -- The deposit fails before it charges for the code, and gives the frame with the fields below.
    depositCode fork snapshot evm = .ok { evm with
      -- It has the state from before the creation, and its meter is exhausted.
      state := evm.state.restoreTxState snapshot, gas := GasMeter.exhaust evm.gas,
      -- It has no output, and halts out of gas.
      output := .empty, error := some .outOfGas } := by
  have hby : Fork.byzantium ≤ fork := Nat.le_trans (by decide) hglam
  have hp : ¬(fork ≥ .london ∧ evm.output[0]? = some 0xef) := fun h => hprefix h.2
  have hoversize : (maxCodeSize fork).any (· < evm.output.size) = true := by
    rw [maxCodeSize_eq, ite_eq_left hglam, Option.any_some, decide_eq_true_eq]
    exact hsize
  simp only [depositCode, herr, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    ite_eq_right hp, ite_eq_left (And.intro hglam hoversize), ite_eq_left hby]

/-- From Glamsterdam, an output of at most 65536 bytes deposits once its charge succeeds.

The output does not start with `0xEF`.

The deposit takes the meter after the charge and sets the code of the current account. -/
theorem depositCode_of_chargeCodeDeposit_ok {Meter : Type} [GasMeter Meter]
    (hglam : .glamsterdam ≤ fork) {snapshot : TransactionState} {evm : Evm fork Meter}
    (herr : evm.error = none) (hprefix : evm.output[0]? ≠ some 0xef)
    (hfit : evm.output.size ≤ 65536) {gas' : Meter}
    (hcharge : chargeCodeDeposit fork evm.gas evm.output.size = .ok gas') :
    ∃ state', evm.state.setCode fork evm.message.currentTarget evm.output = .ok state' ∧
      depositCode fork snapshot evm = .ok { evm with gas := gas', state := state' } := by
  obtain ⟨state', hset⟩ := State.TransactionState.setCode_isOk fork evm.state
    evm.message.currentTarget evm.output
  refine ⟨state', hset, ?_⟩
  have hp : ¬(fork ≥ .london ∧ evm.output[0]? = some 0xef) := fun h => hprefix h.2
  have hfits : ¬((maxCodeSize fork).any (· < evm.output.size) = true) := by
    rw [maxCodeSize_eq, ite_eq_left hglam, Option.any_some, decide_eq_true_eq]
    exact Nat.not_lt.mpr hfit
  have hskip : ¬(fork ≥ .glamsterdam ∧ (maxCodeSize fork).any (· < evm.output.size)) :=
    fun h => hfits h.2
  simp only [depositCode, herr, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    ite_eq_right hp, ite_eq_right hskip, hcharge, ite_eq_right hfits, hset,
    Except.mapError, bind, Except.bind, pure, Except.pure]

/-- From Glamsterdam, an output of at most 65536 bytes fails to deposit once its charge fails.

The output does not start with `0xEF`.

The frame rolls back, its meter is exhausted, and it halts with the error of the charge. -/
theorem depositCode_of_chargeCodeDeposit_error {Meter : Type} [GasMeter Meter]
    -- The fork is Glamsterdam or later.
    (hglam : .glamsterdam ≤ fork)
    -- The state before the creation, and the frame that ends the init code.
    {snapshot : TransactionState} {evm : Evm fork Meter}
    -- The frame has no error, and its output does not start with `0xEF`.
    (herr : evm.error = none) (hprefix : evm.output[0]? ≠ some 0xef)
    -- The output holds at most 65536 bytes, the limit of EIP-7954.
    (hfit : evm.output.size ≤ 65536)
    -- The charge for the deposit fails, which from Homestead fails the creation (EIP-2, item 3).
    {e : EvmError} (hcharge : chargeCodeDeposit fork evm.gas evm.output.size = .error e) :
    -- The deposit gives the frame with the fields below.
    depositCode fork snapshot evm = .ok { evm with
      -- It has the state from before the creation, and its meter is exhausted.
      state := evm.state.restoreTxState snapshot, gas := GasMeter.exhaust evm.gas,
      -- It has no output, and halts with the error of the charge.
      output := .empty, error := some e } := by
  have hby : Fork.byzantium ≤ fork := Nat.le_trans (by decide) hglam
  have hho : Fork.homestead ≤ fork := Nat.le_trans (by decide) hglam
  have hp : ¬(fork ≥ .london ∧ evm.output[0]? = some 0xef) := fun h => hprefix h.2
  have hfits : ¬((maxCodeSize fork).any (· < evm.output.size) = true) := by
    rw [maxCodeSize_eq, ite_eq_left hglam, Option.any_some, decide_eq_true_eq]
    exact Nat.not_lt.mpr hfit
  have hskip : ¬(fork ≥ .glamsterdam ∧ (maxCodeSize fork).any (· < evm.output.size)) :=
    fun h => hfits h.2
  simp only [depositCode, herr, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    ite_eq_right hp, ite_eq_right hskip, hcharge, ite_eq_left hho, ite_eq_left hby]

/-- From Glamsterdam, the deposit charge succeeds exactly when the meter can pay both parts.

The gas left pays 6 gas a word to hash the code.

The reservoir, then the rest of the gas left, pays 1530 state gas a byte. -/
theorem chargeCodeDeposit_ok_iff (hglam : .glamsterdam ≤ fork) (meter : StateGasMeter)
    (size : Nat) :
    (∃ after, chargeCodeDeposit fork meter size = .ok after) ↔
      OPCODE_KECCAK256_PER_WORD * wordCount size ≤ meter.gasLeft ∧
        size * CPSB ≤
          meter.reservoir + (meter.gasLeft - OPCODE_KECCAK256_PER_WORD * wordCount size) := by
  simp only [chargeCodeDeposit, ite_eq_left hglam, GasMeter.charge, GasMeter.chargeState,
    StateGasMeter.charge, StateGasMeter.chargeState]
  by_cases h1 : meter.gasLeft < OPCODE_KECCAK256_PER_WORD * wordCount size
  · simp [h1, bind, Except.bind]
    omega
  · simp only [h1, ↓reduceIte, bind, Except.bind]
    by_cases h2 : size * CPSB ≤ meter.reservoir
    · simp [h2]
      omega
    · by_cases h3 : size * CPSB ≤
          meter.reservoir + (meter.gasLeft - OPCODE_KECCAK256_PER_WORD * wordCount size)
      · simp [h2, h3]
        omega
      · simp [h2, h3]

/-- From Glamsterdam, a creation whose init code ends with no error deposits its output.

It holds under any meter.

The frame that ends the creation has the meter after the charge of the deposit. -/
theorem processCreateMessage_of_chargeCodeDeposit_ok {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] (hglam : .glamsterdam ≤ fork) {message : Message fork}
    {state prepared : TransactionState} {substate : Substate}
    {ran : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }} {deposited : Meter}
    -- The creation prepares the state `prepared` of the new account.
    (hprep : prepareCreation fork state message.currentTarget = .ok prepared)
    -- The init code runs from that state, and ends with the frame `ran`.
    (hran : processMessage fork message prepared substate = .ok ran)
    -- The frame has no error, and its output does not start with `0xEF`.
    (herr : ran.val.error = none) (hprefix : ran.val.output[0]? ≠ some 0xef)
    -- The output holds at most 65536 bytes, the limit of EIP-7954.
    (hfit : ran.val.output.size ≤ 65536)
    -- The meter pays the deposit of the output, which leaves `deposited`.
    (hcharge : chargeCodeDeposit fork ran.val.gas ran.val.output.size = .ok deposited) :
    -- The creation ends with the frame `ran`, with the meter `deposited` and the code set.
    ∃ ended state', ran.val.state.setCode fork ran.val.message.currentTarget ran.val.output =
        .ok state' ∧
      processCreateMessage fork message state substate = .ok ended ∧
      ended.val = { ran.val with gas := deposited, state := state' } := by
  obtain ⟨state', hset, hdep⟩ := depositCode_of_chargeCodeDeposit_ok (snapshot := state) hglam herr
    hprefix hfit hcharge
  -- The deposit charge leaves no more gas than the frame held.
  have held : GasMeter.gasHeld deposited ≤ message.gas := by
    simp only [chargeCodeDeposit, ite_eq_left hglam] at hcharge
    obtain ⟨hashed, hhash, hstate⟩ := Base.bind_ok_iff.mp hcharge
    exact Nat.le_trans (LawfulGasMeter.gasHeld_chargeState hstate)
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (LawfulGasMeter.gasHeld_charge hhash))
        ran.property)
  exact ⟨⟨{ ran.val with gas := deposited, state := state' }, held⟩, state', hset,
    processCreateMessage_eq_ok_iff.mpr ⟨prepared, ran, hprep, hran, hdep⟩, rfl⟩

/-- From Glamsterdam, a creation fails when its init code succeeds but its deposit charge fails.

It holds under any lawful meter.

The frame that ends the creation is rolled back, with its meter exhausted and the charge's error. -/
theorem processCreateMessage_of_chargeCodeDeposit_error {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] (hglam : .glamsterdam ≤ fork) {message : Message fork}
    {state prepared : TransactionState} {substate : Substate}
    {ran : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- The creation prepares the state `prepared` of the new account.
    (hprep : prepareCreation fork state message.currentTarget = .ok prepared)
    -- The init code runs from that state, and ends with the frame `ran`.
    (hran : processMessage fork message prepared substate = .ok ran)
    -- The frame has no error, and its output does not start with `0xEF`.
    (herr : ran.val.error = none) (hprefix : ran.val.output[0]? ≠ some 0xef)
    -- The output holds at most 65536 bytes, the limit of EIP-7954.
    (hfit : ran.val.output.size ≤ 65536)
    -- The meter cannot pay the deposit of the output.
    {e : EvmError} (hcharge : chargeCodeDeposit fork ran.val.gas ran.val.output.size = .error e) :
    -- The creation ends with the frame `ran` rolled back to `state`.
    ∃ ended, processCreateMessage fork message state substate = .ok ended ∧
      ended.val = { ran.val with
        state := ran.val.state.restoreTxState state, gas := GasMeter.exhaust ran.val.gas,
        output := .empty, error := some e } := by
  have hdep := depositCode_of_chargeCodeDeposit_error (snapshot := state) hglam herr hprefix hfit
    hcharge
  exact ⟨⟨_, Nat.le_trans (gasHeld_depositCode_le hdep) ran.property⟩,
    processCreateMessage_eq_ok_iff.mpr ⟨prepared, ran, hprep, hran, hdep⟩, rfl⟩

/-- A creation with no value and no precompile ends as its init code ends, then deposits. -/
theorem processCreateMessage_eq_ok {message : Message fork} {state : TransactionState}
    -- The substate it starts from, and the frame that ends the creation.
    {substate : Substate} {ended : { evm : Evm fork Nat // GasMeter.gasHeld evm.gas ≤ message.gas }}
    -- The message moves no value.
    (noValue : ¬(message.shouldTransferValue = true ∧ message.value ≠ 0))
    -- The code address of the message is no precompile.
    (noPrecompile : precompileAddress fork message = none)
    -- The creation ends with the frame `ended`.
    (h : processCreateMessage fork message state substate = .ok ended) :
    -- First the creation prepares the state `prepared` of the new account.
    ∃ prepared stopped, prepareCreation fork state message.currentTarget = .ok prepared ∧
      -- The init code runs from that state, with a new meter, to a stopped frame `stopped`.
      runFrame (step fork) (step_decreases fork) message.gas (processRunner fork message.gas)
        (startFrame message (startState fork message prepared) substate
          (GasMeter.start message.gas message.reservoir)) (Nat.le_refl _) = .ok stopped ∧
      -- That frame, rolled back on a failure, deposits its output, which gives `ended`.
      depositCode fork state (rollbackOnError prepared stopped) = .ok ended.val := by
  obtain ⟨prepared, ran, hprep, hrun, hdep⟩ := processCreateMessage_eq_ok_iff.mp h
  have hmap := congrArg (Except.map Subtype.val) hrun
  cases hr : runFrame (step fork) (step_decreases fork) message.gas
      (processRunner fork (Meter := Nat) message.gas)
      (startFrame message (startState fork message prepared) substate
        (GasMeter.start message.gas message.reservoir)) (Nat.le_refl _) with
  | error e =>
    rw [processMessage_map_val noValue noPrecompile hr] at hmap
    cases hmap
  | ok stopped =>
    rw [processMessage_map_val noValue noPrecompile hr] at hmap
    have he : rollbackOnError prepared stopped = ran.val := Except.ok.inj hmap
    exact ⟨prepared, stopped, hprep, hr, by rw [he]; exact hdep⟩

/-- The assumption that a creation with code `code` runs as a specification of that code says. -/
def CreatesAs (code : ByteArray) (G : Message fork → TransactionState → Substate → Prop)
    (Q : Message fork → TransactionState → Substate → Evm fork Nat → Prop)
    (caller : Evm fork Nat) (message : Message fork) (child : Evm fork Nat) : Prop :=
  -- The message runs that code, has no target, sends no value, and runs no precompile.
  message.code = code → message.target = none →
    ¬(message.shouldTransferValue = true ∧ message.value ≠ 0) →
    precompileAddress fork message = none →
    -- `G` holds of the message, of the state that the creation prepares, and of the substate.
    ∀ prepared, prepareCreation fork caller.state message.currentTarget = .ok prepared →
      G message prepared caller.substate.child →
      -- Then the frame that ends the init code is a stopped frame of `Q`.
      ∃ stopped, Q message prepared caller.substate.child stopped ∧
        -- The frame that ends the creation is the deposit of that frame, rolled back on a failure.
        depositCode fork caller.state (rollbackOnError prepared stopped) = .ok child

/-- The runner of the interpreter meets the assumption of a specification of some init code. -/
theorem meets_of_spec_create {code : ByteArray}
    -- The condition on a message and its start, and the postcondition of its stopped frame.
    {G : Message fork → TransactionState → Substate → Prop}
    {Q : Message fork → TransactionState → Substate → Evm fork Nat → Prop}
    -- From the frame of each message with that code and `G`, a specification with no message holds.
    (hspec : ∀ message state substate, message.code = code → G message state substate →
      Spec fork
        (At code message 0 [] .empty message.gas (startState fork message state) substate .empty)
        (Q message state substate))
    -- The bound on the gas of messages.
    (bound : Nat) :
    -- The runner meets the assumption on creations with that init code.
    Meets (CreatesAs code G Q) (processRunner fork bound) := by
  refine ⟨fun caller message _ child ran hcode htarget noValue noPrecompile prepared hprep hg => ?_,
    (meets_process fork bound).aborts⟩
  simp only [processRunner, htarget] at ran
  obtain ⟨prepared', stopped, hprep', hrun, hdep⟩ :=
    processCreateMessage_eq_ok noValue noPrecompile ran
  rw [hprep] at hprep'
  cases hprep'
  rcases (SpecUnder.of_spec (callee := fun _ _ _ => True)
      (hspec message prepared caller.substate.child hcode hg)).runFrame
      ((meets_process fork) message.gas) (at_startFrame hcode _ _) (Nat.le_refl _) with
    ⟨stopped', hrun', hq⟩ | ⟨e, hrun', -⟩
  · cases hrun.symm.trans hrun'
    exact ⟨stopped, hq, hdep⟩
  · cases hrun.symm.trans hrun'

end EthLib.Execution.Evm.Logic
