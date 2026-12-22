module

public import EthLib.Execution.Proofs.Evm.Instructions.AccountData
public import EthLib.Execution.Proofs.Evm.OpTables.FailsStack
public import EthLib.Execution.Proofs.Evm.OpTables.FailsMemory
import EthLib.Execution.Proofs.Evm.Gas.Prices
import EthLib.Execution.Proofs.Evm.Instructions.Errors

/-!
# Proofs: the errors of the instructions that read accounts, use storage or log follow the tables

Each one fails on a stack error only when the stack is too short or would grow too high.

A read of the state that aborts the run comes only once the instruction has taken its words.

Below its price, an instruction that reads an account does not abort the run.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address ErrorsMeet Fork U256)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

variable [LawfulGasMeter Meter]

/-! ## Other accounts -/

/-- BALANCE fails by its tables. -/
theorem balanceStep_fails {evm : Evm fork Meter} {e : EvmError} (h : balanceStep evm = .error e) :
    FailsByTables 1 1 evm e := by
  rcases Base.bind_eq_error h with h | ⟨⟨word, e1⟩, h1, h⟩
  · exact .pop (.refl _) h
  rcases Base.bind_eq_error h with h | ⟨_, h2, h⟩
  · rw [chargeGas_eq_error h]
    exact .outOfGas
  rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
  · exact .push ((((popWord_moves h1).trans (accessAddress_moves _ _)).trans
      (chargeGas_moves h2)).trans (recordAccountRead_moves _ _)) h
  · cases h

/-- EXTCODESIZE fails by its tables. -/
theorem extcodesizeStep_fails {evm : Evm fork Meter} {e : EvmError}
    (h : extcodesizeStep evm = .error e) : FailsByTables 1 1 evm e := by
  rcases Base.bind_eq_error h with h | ⟨⟨word, e1⟩, h1, h⟩
  · exact .pop (.refl _) h
  rcases Base.bind_eq_error h with h | ⟨_, h2, h⟩
  · rw [chargeGas_eq_error h]
    exact .outOfGas
  have m := (((popWord_moves h1).trans (accessAddress_moves _ _)).trans
    (chargeGas_moves h2)).trans (recordAccountRead_moves _ (Base.toAddressMasked word))
  dsimp only at h
  rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
  · exact .of_aborts m (by omega) (aborts_of_getAccountCode h)
  rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
  · exact .push m h
  · cases h

/-- EXTCODECOPY fails by its tables. -/
theorem extcodecopyStep_fails {evm : Evm fork Meter} {e : EvmError}
    (h : extcodecopyStep evm = .error e) : FailsByTables 4 0 evm e := by
  rcases Base.bind_eq_error h with h | ⟨⟨word, e1⟩, h1, h⟩
  · exact .pop (.refl _) h
  have m1 := popWord_moves h1
  rcases Base.bind_eq_error h with h | ⟨⟨_, e2⟩, h2, h⟩
  · exact .pop m1 h
  have m2 := m1.trans (popWord_moves h2)
  rcases Base.bind_eq_error h with h | ⟨⟨_, e3⟩, h3, h⟩
  · exact .pop m2 h
  have m3 := m2.trans (popWord_moves h3)
  rcases Base.bind_eq_error h with h | ⟨⟨_, e4⟩, h4, h⟩
  · exact .pop m3 h
  have m4 := m3.trans (popWord_moves h4)
  rcases Base.bind_eq_error h with h | ⟨_, h5, h⟩
  · rw [chargeGasAndMemory_error h]
    exact .outOfGas
  have m := ((m4.trans (accessAddress_moves _ _)).trans (chargeGasAndMemory_moves h5)).trans
    (recordAccountRead_moves _ (Base.toAddressMasked word))
  dsimp only at h
  rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
  · exact .of_aborts m (by omega) (aborts_of_getAccountCode h)
  · cases h

/-- EXTCODEHASH fails by its tables. -/
theorem extcodehashStep_fails {evm : Evm fork Meter} {e : EvmError}
    (h : extcodehashStep evm = .error e) : FailsByTables 1 1 evm e := by
  rcases Base.bind_eq_error h with h | ⟨⟨word, e1⟩, h1, h⟩
  · exact .pop (.refl _) h
  rcases Base.bind_eq_error h with h | ⟨_, h2, h⟩
  · rw [chargeGas_eq_error h]
    exact .outOfGas
  rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
  · exact .push ((((popWord_moves h1).trans (accessAddress_moves _ _)).trans
      (chargeGas_moves h2)).trans (recordAccountRead_moves _ _)) h
  · cases h

/-- Each instruction that reads another account fails by its tables. -/
theorem accountStep_fails {op : Op} {f : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {evm : Evm fork Meter} {takes leaves : Nat} {immediate : UInt8} {e : EvmError}
    (hf : accountStep fork op = some f) (hw : op.stackWords immediate = some (takes, leaves))
    (h : f evm = .error e) : FailsByTables takes leaves evm e := by
  cases op <;> simp only [accountStep, Option.some.injEq, reduceCtorEq] at hf <;>
    simp only [Op.stackWords, Option.some.injEq, Prod.mk.injEq] at hw <;> obtain ⟨rfl, rfl⟩ := hw
  all_goals (repeat' split at hf) <;> (try simp only [Option.some.injEq] at hf) <;> (try subst hf)
  case balance => exact balanceStep_fails h
  case extcodesize => exact extcodesizeStep_fails h
  case extcodecopy => exact extcodecopyStep_fails h
  case extcodehash.isTrue => exact extcodehashStep_fails h
  case selfbalance.isTrue =>
    dsimp only at h
    exact .of_stack (b := recordAccountRead evm evm.message.currentTarget) rfl (readFrame_fails h)
  all_goals cases hf

/-- After an access, a charge of at least the price fails when the frame held less than it. -/
private theorem chargeGas_access_ne_ok {evm before after : Evm fork Meter} {address : Address}
    {paid price amount : Nat}
    -- The steps from `before` to `evm`, such as pops, kept or lowered the gas held.
    (hheld : GasMeter.gasHeld evm.gas + paid ≤ GasMeter.gasHeld before.gas)
    (hgas : GasMeter.gasHeld before.gas < price) (hle : price ≤ amount) :
    chargeGas (accessAddress evm address).2 amount ≠ .ok after := by
  -- The access keeps the gas.
  have := (accessAddress_moves evm address).gas
  exact chargeGas_ne_ok_of_gasHeld_lt (by omega)

/-- With a lawful meter, an instruction that reads an account cannot abort below its price.

With gas for the price, EXTCODESIZE and EXTCODECOPY abort when the state lacks the code. -/
theorem errorsMeet_accountStep_of_gasHeld_lt {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm : Evm fork Meter}
    (hf : accountStep fork op = some f)
    (hgas : GasMeter.gasHeld evm.gas < op.constantGas fork) :
    ErrorsMeet (·.aborts = false) (f evm) := by
  cases op <;> simp only [accountStep, Option.some.injEq, reduceCtorEq] at hf
  all_goals (repeat' split at hf) <;> (try simp only [Option.some.injEq] at hf) <;> (try subst hf)
  all_goals try cases hf
  -- SELFBALANCE charges and pushes its word.
  case selfbalance.isTrue => exact errorsMeet_readFrame _ _ _
  all_goals
    intro e h
    simp only [Op.constantGas] at hgas
  -- The other four pop, access the account and charge before they read the state.
  case balance | extcodesize | extcodehash.isTrue =>
    rcases Base.bind_eq_error h with h | ⟨_, h1, h⟩
    · exact errorsMeet_popWord _ e h
    rcases Base.bind_eq_error h with h | ⟨_, h2, -⟩
    · exact errorsMeet_chargeGas _ _ e h
    -- The constant price assumes a warm account, and a cold one never costs less.
    exact (chargeGas_access_ne_ok (popWord_moves h1).gas hgas (by first
      | exact balanceCost_le fork _
      | exact externalBaseCost_le fork _
      | exact extcodehashCost_le fork _) h2).elim
  case extcodecopy =>
    rcases Base.bind_eq_error h with h | ⟨⟨_, e1⟩, h1, h⟩
    · exact errorsMeet_popWord _ e h
    rcases Base.bind_eq_error h with h | ⟨⟨_, e2⟩, h2, h⟩
    · exact errorsMeet_popWord _ e h
    rcases Base.bind_eq_error h with h | ⟨⟨_, e3⟩, h3, h⟩
    · exact errorsMeet_popWord _ e h
    rcases Base.bind_eq_error h with h | ⟨⟨_, e4⟩, h4, h⟩
    · exact errorsMeet_popWord _ e h
    rcases Base.bind_eq_error h with h | ⟨_, h5, -⟩
    · exact errorsMeet_chargeGasAndMemory _ _ _ e h
    -- The charge of gas and memory charges the price, the copy and the growth together.
    obtain ⟨_, hc, -⟩ := Base.bind_ok_iff.mp h5
    have m := ((((popWord_moves h1).trans (popWord_moves h2)).trans (popWord_moves h3)).trans
      (popWord_moves h4)).gas
    exact (chargeGas_access_ne_ok m hgas
      (Nat.le_trans (Nat.le_trans (externalBaseCost_le fork _) (Nat.le_add_right _ _))
        (Nat.le_add_right _ _)) hc).elim

/-! ## Storage -/

/-- SLOAD fails by its tables. -/
theorem sloadStep_fails {evm : Evm fork Meter} {e : EvmError} (h : sloadStep evm = .error e) :
    FailsByTables 1 1 evm e := by
  rcases Base.bind_eq_error h with h | ⟨⟨word, e1⟩, h1, h⟩
  · exact .pop (.refl _) h
  rcases Base.bind_eq_error h with h | ⟨_, h2, h⟩
  · rw [chargeGas_eq_error h]
    exact .outOfGas
  rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
  · exact .push ((((popWord_moves h1).trans (accessStorageKey_moves _ _ _)).trans
      (chargeGas_moves h2)).trans (recordStorageRead_moves _ _ _)) h
  · cases h

omit [LawfulGasMeter Meter] in
/-- SSTORE fails by its tables. -/
theorem sstoreStep_fails {evm : Evm fork Meter} {e : EvmError} (h : sstoreStep evm = .error e) :
    FailsByTables 2 0 evm e := by
  unfold sstoreStep at h
  split at h
  · cases h
    exact .writeInStaticContext
  rcases Base.bind_eq_error h with h | ⟨⟨word, e1⟩, h1, h⟩
  · exact .pop (.refl _) h
  have m1 := popWord_moves h1
  rcases Base.bind_eq_error h with h | ⟨⟨new, e2⟩, h2, h⟩
  · exact .pop m1 h
  have m2 := m1.trans (popWord_moves h2)
  dsimp only at h
  split at h
  · cases h
    exact .outOfGas
  have m := (m2.trans (accessStorageKey_moves e2 e2.message.currentTarget
    (U256.toBeBytes word))).trans
    (recordStorageRead_moves _ e2.message.currentTarget (U256.toBeBytes word))
  exact .of_aborts m (by omega) (keepReads_eq_error.mp h).2

/-! ## Transient storage -/

/-- TLOAD fails by its tables. -/
theorem tloadStep_fails {evm : Evm fork Meter} {e : EvmError} (h : tloadStep evm = .error e) :
    FailsByTables 1 1 evm e := by
  rcases Base.bind_eq_error h with h | ⟨⟨_, e1⟩, h1, h⟩
  · exact .pop (.refl _) h
  rcases Base.bind_eq_error h with h | ⟨_, h2, h⟩
  · rw [chargeGas_eq_error h]
    exact .outOfGas
  rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
  · exact .push ((popWord_moves h1).trans (chargeGas_moves h2)) h
  · cases h

/-- TSTORE fails by its tables. -/
theorem tstoreStep_fails {evm : Evm fork Meter} {e : EvmError} (h : tstoreStep evm = .error e) :
    FailsByTables 2 0 evm e := by
  rcases Base.bind_eq_error h with h | ⟨⟨_, e1⟩, h1, h⟩
  · exact .pop (.refl _) h
  rcases Base.bind_eq_error h with h | ⟨⟨_, e2⟩, -, h⟩
  · exact .pop (popWord_moves h1) h
  rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
  · rw [chargeGas_eq_error h]
    exact .outOfGas
  split at h
  · cases h
    exact .writeInStaticContext
  · cases h

/-- VOUCH fails by its tables. -/
theorem vouchStep_fails {evm : Evm fork Meter} {e : EvmError} (h : vouchStep evm = .error e) :
    FailsByTables 2 0 evm e := by
  rcases Base.bind_eq_error h with h | ⟨⟨_, e1⟩, h1, h⟩
  · exact .pop (.refl _) h
  rcases Base.bind_eq_error h with h | ⟨⟨_, e2⟩, -, h⟩
  · exact .pop (popWord_moves h1) h
  rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
  · rw [chargeGas_eq_error h]
    exact .outOfGas
  split at h
  · cases h
    exact .writeInStaticContext
  · cases h

/-! ## Logs -/

omit [LawfulGasMeter Meter] in
/-- The pops of the topics of a log fail by the tables of a step that takes them too. -/
theorem popTopics_fails {before evm : Evm fork Meter} {n t p l : Nat} {e : EvmError}
    (m : Moves t 0 p before evm) (h : popTopics evm n = .error e) :
    FailsByTables (t + n) l before e := by
  induction n generalizing evm t with
  | zero => cases h
  | succ k ih =>
    rcases Base.bind_eq_error h with h | ⟨⟨_, e1⟩, h1, h⟩
    · exact .pop m h
    rcases Base.bind_eq_error h with h | ⟨⟨_, e2⟩, -, h⟩
    · have := ih ((m.trans (popWord_moves h1)).weaken (t' := t + 1) (l' := 0) (p' := p)) h
      rwa [show t + 1 + k = t + (k + 1) by omega] at this
    · cases h

/-- LOGn fails by its tables. -/
theorem logStep_fails {n : Nat} {evm : Evm fork Meter} {e : EvmError}
    (h : logStep n evm = .error e) : FailsByTables (n + 2) 0 evm e := by
  rcases Base.bind_eq_error h with h | ⟨⟨_, e1⟩, h1, h⟩
  · exact .pop (.refl _) h
  have m1 := popWord_moves h1
  rcases Base.bind_eq_error h with h | ⟨⟨_, e2⟩, h2, h⟩
  · exact .pop m1 h
  have m2 := (m1.trans (popWord_moves h2)).weaken (t' := 2) (l' := 0) (p' := 0)
  rcases Base.bind_eq_error h with h | ⟨⟨_, e3⟩, -, h⟩
  · rw [Nat.add_comm n 2]
    exact popTopics_fails m2 h
  rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
  · rw [chargeGasAndMemory_error h]
    exact .outOfGas
  split at h
  · cases h
    exact .writeInStaticContext
  · cases h

/-! ## SELFDESTRUCT -/

omit [LawfulGasMeter Meter] in
/-- SELFDESTRUCT fails by its tables. -/
theorem selfdestructStep_fails {evm : Evm fork Meter} {e : EvmError}
    (h : selfdestructStep fork evm = .error e) : FailsByTables 1 0 evm e := by
  unfold selfdestructStep at h
  -- In a frame transaction, SELFDESTRUCT reverts and never fails.
  split at h
  · cases h
  split at h
  · cases h
    exact .writeInStaticContext
  rcases Base.bind_eq_error h with h | ⟨⟨word, e1⟩, h1, h⟩
  · exact .pop (.refl _) h
  dsimp only at h
  rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
  · rw [checkGas_error h]
    exact .outOfGas
  have m := ((popWord_moves h1).trans (accessAddress_moves e1 (Base.toAddressMasked word))).trans
    (recordAccountRead_moves _ (Base.toAddressMasked word))
  exact .of_aborts m (by omega) (keepReads_eq_error.mp h).2

/-- SETSELFDELEGATE fails by its tables. -/
theorem setselfdelegateStep_fails {evm : Evm fork Meter} {e : EvmError}
    (h : setselfdelegateStep fork evm = .error e) : FailsByTables 1 0 evm e := by
  unfold setselfdelegateStep at h
  -- A static frame halts before the pop.
  by_cases hs : evm.message.isStatic = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at h
    cases h
    exact .writeInStaticContext
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at h
  rcases Base.bind_eq_error h with h | ⟨⟨word, e1⟩, h1, h⟩
  · exact .pop (.refl _) h
  dsimp only at h
  rcases Base.bind_eq_error h with h | ⟨e2, h2, h⟩
  · rw [chargeGas_eq_error h]
    exact .outOfGas
  have m := (popWord_moves h1).trans (chargeGas_moves h2)
  rcases Base.bind_eq_error h with h | ⟨code, -, h⟩
  · exact .of_aborts m (by omega) (aborts_of_getAccountCode h)
  -- Code that is no indicator halts the frame, and so does the zero delegate.
  split at h
  · cases h
    exact .of_halts nofun nofun rfl
  split at h
  · cases h
    exact .of_halts nofun nofun rfl
  -- The write may run out of gas, and the end of the frame does not fail.
  rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
  · rw [chargeGas_eq_error h]
    exact .outOfGas
  · cases h

/-! ## Every instruction that gives the next frame -/

/-- Each instruction that gives the next frame fails by its tables. -/
theorem instruction_fails {op : Op} {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {evm : Evm fork Meter} {takes leaves : Nat} {e : EvmError}
    (hrun : instruction fork op = some run)
    (hw : op.stackWords (immediateByte evm.code evm.pc) = some (takes, leaves))
    (h : run evm = .error e) : FailsByTables takes leaves evm e := by
  apply instruction_cases hrun <;> intro hf
  · exact stackOnlyStep_fails hf hw h
  · exact controlFlowStep_fails hf hw h
  · exact memoryDataStep_fails hf hw h
  · exact returnOpStep_fails hf hw h
  · exact environmentStep_fails hf hw h
  · exact accountStep_fails hf hw h
  · cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hf <;> subst hf <;>
      simp only [Op.stackWords, Option.some.injEq, Prod.mk.injEq] at hw <;>
      obtain ⟨rfl, rfl⟩ := hw
    · exact sloadStep_fails h
    · exact sstoreStep_fails h
  · cases op <;> simp only [transientStorageStep, reduceCtorEq] at hf <;> split at hf <;>
      simp only [Option.some.injEq, reduceCtorEq] at hf <;> subst hf <;>
      simp only [Op.stackWords, Option.some.injEq, Prod.mk.injEq] at hw <;>
      obtain ⟨rfl, rfl⟩ := hw
    · exact tloadStep_fails h
    · exact tstoreStep_fails h
    · exact vouchStep_fails h
  · cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    simp only [Op.stackWords, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact logStep_fails h
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    simp only [Op.stackWords, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact selfdestructStep_fails h
  · exact frameStep_fails hf hw h
  · cases op <;> simp only [setselfdelegateOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    simp only [Op.stackWords, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact setselfdelegateStep_fails h

end EthLib.Execution.Evm
