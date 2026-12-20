module

public import EthLib.Execution.Proofs.Evm.Call.Funded
public import EthLib.Execution.Proofs.Evm.Call.Supply

/-!
# Proofs: no call or creation overflows a balance when the supply leaves room

A message credits a balance in two places: the move of its value, and SELFDESTRUCT.

From Cancun, SELFDESTRUCT moves the balance of its account like a value, by [EIP-6780][e6780].

[e6780]: https://eips.ethereum.org/EIPS/eip-6780#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- Whether a supply of `supply` wei leaves room for every credit of a message at `fork`.

Before Cancun, twice the supply must be below `2^256`, for a SELFDESTRUCT to its own account.

From Cancun, the supply itself must be below `2^256`. -/
def SupplyRoom (fork : Fork) (supply : Nat) : Prop :=
  -- A supply below `2^255` leaves room for that SELFDESTRUCT.
  --
  -- A supply below `2^256` leaves room for a move.
  (if fork < .dencun then 2 * supply else supply) < 2 ^ 256

/-- A smaller supply leaves room when a larger one does. -/
theorem SupplyRoom.mono {supply supply' : Nat} (h : supply' ≤ supply)
    (room : SupplyRoom fork supply) : SupplyRoom fork supply' := by
  unfold SupplyRoom at *
  by_cases hf : fork < .dencun <;> simp only [hf, ↓reduceIte] at room ⊢ <;> omega

/-- A supply that leaves room is below `2^256`. -/
theorem SupplyRoom.lt {supply : Nat} (room : SupplyRoom fork supply) : supply < 2 ^ 256 := by
  unfold SupplyRoom at room
  split at room <;> omega

/-- The transfer of the balance of SELFDESTRUCT never overflows when the supply leaves room.

Before Cancun, the beneficiary gains the balance of the account.

So it ends with at most twice the supply. -/
theorem selfdestructTransfer_ne_balanceOverflow {tx : TransactionState}
    (room : SupplyRoom fork tx.supply) (originator beneficiary address : Address) :
    selfdestructTransfer fork tx originator beneficiary ≠ .error (.balanceOverflow address) := by
  intro h
  unfold selfdestructTransfer at h
  split at h
  -- From Cancun, the balance moves like a value.
  · rcases Base.bind_eq_error h with h | ⟨a, -, h⟩
    · exact TransactionState.moveEther_ne_balanceOverflow room.lt _ _ _ address h
    · split at h
      · cases TransactionState.modifyState_eq_error.mp h
      · cases h
  -- Before Cancun, it first credits the beneficiary, then sets the balance of its account to 0.
  --
  -- So an account that is its own beneficiary first doubles its balance.
  · rename_i hdencun
    rcases Base.bind_eq_error h with h | ⟨a, -, h⟩
    -- A credit fails when the balance it raises would reach `2^256`.
    · refine TransactionState.createEther_ne_balanceOverflow ?_ address h
      have := TransactionState.balanceOf_le_supply tx originator
      unfold TransactionState.balanceOf at this
      unfold SupplyRoom at room
      simp only [show fork < .dencun from Nat.lt_of_not_ge hdencun, ↓reduceIte] at room
      omega
    · cases TransactionState.modifyState_eq_error.mp h

/-- No step overflows a balance when the supply of its frame leaves room. -/
theorem step_ne_balanceOverflow [LawfulGasMeter Meter] {evm : Evm fork Meter}
    (room : SupplyRoom fork evm.state.supply) (address : Address) :
    step fork evm ≠ .error (.state (.balanceOverflow address)) := by
  intro h
  obtain ⟨tx, beneficiary, same, h⟩ := step_eq_balanceOverflow h
  rw [← TransactionState.supply_eq_of_sameOutside same] at room
  exact selfdestructTransfer_ne_balanceOverflow room _ _ address h

/-- Each step, APPROVE included, raises no supply. -/
private theorem step_supply_le {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : step fork evm = .ok result) :
    result.Keeps (fun a b => b.state.supply ≤ a.state.supply)
      (fun caller _ child => child.state.supply ≤ caller.state.supply) evm :=
  (stepRules_supply_le (fork := fork) (Meter := Meter)).step_of_approve
    (fun _ => supply_approveStep_le) h

/-- The rules for no call or creation to overflow a balance when the supply leaves room.

The invariant of a frame is that the supply of its state leaves room.

No step raises the supply, and no message ends with more supply than its caller has. -/
private theorem overflowRules [LawfulGasMeter Meter] :
    MessageErrorRules fork Meter (fun e => ∀ address, e ≠ .state (.balanceOverflow address))
      (fun _ state => SupplyRoom fork state.supply) (fun _ state => SupplyRoom fork state.supply)
      (fun evm : Evm fork Meter => SupplyRoom fork evm.state.supply) where
  prepare hk hprep := by rwa [supply_prepareCreation hprep]
  -- The move takes the value from the caller first, so the target ends within the supply.
  transfer hroom _ _ hx _ he := by
    cases he
    exact TransactionState.moveEther_ne_balanceOverflow
      (by rw [supply_startState]; exact hroom.lt) _ _ _ _ hx
  enter _ hroom hentered := hroom.mono (Nat.le_of_eq (supply_entered hentered))
  stepAbort inv hs _ address he := by
    subst he
    exact step_ne_balanceOverflow inv address hs
  -- A precompile fails only for a missing code.
  precompile _ h _ he := by
    obtain ⟨_, rfl⟩ := runPrecompile_eq_error_missingCode h
    cases he
  next inv hs := inv.mono (step_supply_le hs)
  send inv hs := by split <;> exact inv.mono (step_supply_le hs).1
  resumeAbort _ hs hr _ address he := by
    subst he
    exact resume_ne_state hs _ hr
  resumeOk inv hs hc hr := by
    simp only [processRunner] at hc
    refine inv.mono ?_
    rw [(sameContext_of_step_eq_child hs hr).state, state_incorporateChild]
    refine Nat.le_trans ?_ (step_supply_le hs).1
    split at hc
    · exact supply_processMessage_le hc
    · exact supply_processCreateMessage_le hc

/-- No call overflows a balance when the supply it starts with leaves room. -/
theorem processMessage_ne_balanceOverflow [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} (room : SupplyRoom fork state.supply)
    (address : Address) :
    processMessage fork message state substate meter held ≠
      .error (.state (.balanceOverflow address)) :=
  fun h => (overflowRules.errorsMeet message state substate meter held).1 room _ h address rfl

/-- No creation overflows a balance when the supply it starts with leaves room. -/
theorem processCreateMessage_ne_balanceOverflow [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} (room : SupplyRoom fork state.supply)
    (address : Address) :
    processCreateMessage fork message state substate meter held ≠
      .error (.state (.balanceOverflow address)) :=
  fun h => (overflowRules.errorsMeet message state substate meter held).2 room _ h address rfl

end EthLib.Execution.Evm
