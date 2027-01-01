module

public import EthLib.Execution.Proofs.Evm.Call.ChildGas
public import EthLib.Execution.Proofs.Evm.Call.StepRules
public import EthLib.Execution.Proofs.Rpc.Trace
import EthLib.Execution.Proofs.Evm.Call.ChargeSteps
import EthLib.Execution.Proofs.Evm.Call.Charges
import EthLib.Execution.Proofs.Evm.Call.Observe
import EthLib.Execution.Proofs.Evm.Gas.StateGas
import EthLib.Execution.Proofs.Evm.Instructions.SelfDestruct
import EthLib.Execution.Proofs.Evm.Instructions.Storage
import EthLib.Execution.Proofs.Evm.Machine.Frame
import EthLib.Execution.Proofs.Evm.OpTables.Covers
import EthLib.Execution.Proofs.Evm.Step
import EthLib.Execution.Proofs.Transactions.Observe
import EthLib.Execution.Proofs.Transactions.Process

/-!
# Proofs: the gas of the entries of the opcode trace

Take a completed step other than a call or creation and the next entry at the same depth.

The gas falls by its cost and, from Glamsterdam, by the change of the spill of state gas.

From a call to its child, the [logger][schema] counts the grant in the cost and the child's gas.

Only the child gets the stipend, `G_callstipend` of Yellow Paper Appendix G, on top of the grant.

From Glamsterdam, see the [reservoir model][reservoir] and [SSTORE][sstore] of EIP-8037.

A creation whose address collides fails as an init code that starts with an invalid opcode.

That is [EIP-684][eip684].

So its message, all but one 64th of the gas left after its price ([EIP-150][eip150]), burns.

[schema]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/opcode-tracer.yaml#L148-L172

[reservoir]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
[sstore]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-sstore-opcode-level
[eip684]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-684.md#specification
[eip150]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-150.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState)
open EthLib.Execution.Transactions

/-- The mnemonics of the steps that can start a message. -/
private abbrev messageOps : List String :=
  ["CALL", "CALLCODE", "DELEGATECALL", "STATICCALL", "CREATE", "CREATE2"]

section StateGas

variable {fork : Fork}

/-- A step that completes, and is no call or creation, costs the gas held that it takes.

The gas held counts the state gas paid from the gas left, so moves of state gas keep it. -/
theorem stepCost_next {Meter : Type} [GasMeter Meter] {evm after : Evm fork Meter} {op : Op}
    (hop : stepOp evm = some op)
    (plain : op ∉ [.call, .callcode, .delegatecall, .staticcall, .create, .create2])
    (ok : stepError (.ok (.next after) : Except EvmError (StepResult fork Meter)) = none) :
    stepCost evm (.ok (.next after)) = GasMeter.gasHeld evm.gas - GasMeter.gasHeld after.gas := by
  simp only [stepCost, ok, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hop]
  split <;> simp_all

/-- Two frames with the same substate find a slot equally cold. -/
private theorem accessStorageKey_fst_of_substate {Meter : Type} [GasMeter Meter]
    {a b : Evm fork Meter} (h : a.substate = b.substate) (address : Address) (key : Bytes32) :
    (accessStorageKey a address key).1 = (accessStorageKey b address key).1 := by
  unfold accessStorageKey
  split <;> simp [h]

/-- Two frames with the same substate find an address equally cold. -/
private theorem accessAddress_fst_of_substate {Meter : Type} [GasMeter Meter]
    {a b : Evm fork Meter} (h : a.substate = b.substate) (address : Address) :
    (accessAddress a address).1 = (accessAddress b address).1 := by
  unfold accessAddress
  split <;> simp [h]

/-- With the meter of Glamsterdam, an SSTORE that completes lowers the gas held by its price. -/
theorem gasHeld_sstoreStep
    -- Take the frames before and after, the key, the new value and the rest of the stack.
    {evm after : Evm fork StateGasMeter} {key new : U256} {rest : List U256}
    -- The stack starts with the key, then the new value.
    (stack : evm.stack.val = key :: new :: rest)
    -- The SSTORE completes with the frame `after`.
    (h : sstoreStep evm = .ok after)
    -- The frame `after` holds no error.
    (ok : after.error = none) :
    -- The gas held falls by the price for the slot, as the frame finds it, and the new value.
    GasMeter.gasHeld after.gas + sstoreCost fork
        (evm.state.getStorageOriginal evm.message.currentTarget (U256.toBeBytes key))
        (evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key)) new
        (accessStorageKey evm evm.message.currentTarget (U256.toBeBytes key)).1 =
      GasMeter.gasHeld evm.gas := by
  -- Charged or refilled, from the reservoir or spilled, a new slot's state gas keeps the gas held.
  obtain ⟨-, k, e1, n, e2, h1, h2, -, h⟩ := sstoreStep_eq_ok h
  obtain ⟨rfl, s1, -, -⟩ := popWord_of_stack stack h1
  obtain ⟨rfl, -, -, -⟩ := popWord_of_stack s1 h2
  have c2 := (popWord_sameContext h1).trans (popWord_sameContext h2)
  have g2 : e2.gas = evm.gas := (gas_popWord h2).trans (gas_popWord h1)
  -- A halt sets an error, so the write ran to its end.
  rcases h with ⟨e4, e5, st, h4, h5, -, -, rfl⟩ | ⟨e, -, rfl⟩
  rotate_left
  · simp [exceptionalHalt] at ok
  obtain ⟨m4, hm4, rfl⟩ := chargeGas_eq_ok_iff_charge.mp h4
  obtain ⟨m5, hm5, h5'⟩ := Base.bind_ok_iff.mp h5
  cases h5'
  have hc : (accessStorageKey e2 evm.message.currentTarget (U256.toBeBytes key)).1 =
      (accessStorageKey evm evm.message.currentTarget (U256.toBeBytes key)).1 :=
    accessStorageKey_fst_of_substate c2.substate _ _
  simp only [refillStateGas, recordStorageRead, gas_accessStorageKey, g2, c2.state, c2.message,
    hc] at hm4
  simp only at hm5
  simp only [advance]
  -- The refill, then the charge of the price, then the charge of state gas.
  change StateGasMeter.charge (StateGasMeter.refill evm.gas _) _ = .ok m4 at hm4
  change StateGasMeter.chargeState m4 _ = .ok m5 at hm5
  obtain ⟨_, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp hm4
  have b5 := StateGasMeter.budget_chargeState hm5
  have br := StateGasMeter.budget_refill evm.gas
    (sstoreStateRefill fork (evm.state.getStorageOriginal evm.message.currentTarget key.toBeBytes)
      (evm.state.getStorage evm.message.currentTarget key.toBeBytes) new)
  simp only [GasMeter.gasHeld, StateGasMeter.gasHeld] at b5 br ⊢
  omega

/-- With the meter of Glamsterdam, the cost of an SSTORE that completes is its price. -/
theorem stepCost_sstore
    -- Take the frames before and after, the key, the new value and the rest of the stack.
    {evm after : Evm fork StateGasMeter} {key new : U256} {rest : List U256}
    -- The stack starts with the key, then the new value.
    (stack : evm.stack.val = key :: new :: rest)
    -- The step of the frame `evm` runs SSTORE.
    (op : stepOp evm = some .sstore)
    -- The SSTORE completes with the frame `after`.
    (h : sstoreStep evm = .ok after)
    -- The frame `after` holds no error.
    (ok : after.error = none) :
    -- The cost is the price alone, without the state gas that the write charges or refills.
    stepCost evm (.ok (.next after)) = sstoreCost fork
      (evm.state.getStorageOriginal evm.message.currentTarget (U256.toBeBytes key))
      (evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key)) new
      (accessStorageKey evm evm.message.currentTarget (U256.toBeBytes key)).1 := by
  have held := gasHeld_sstoreStep stack h ok
  rw [stepCost_next op (by simp) (by simp [stepError, ok])]
  omega

/-- From Glamsterdam, the cost of an SSTORE that sets a new slot is the access and 10000. -/
theorem stepCost_sstore_fill
    -- The fork is Glamsterdam or later.
    (glamsterdam : fork ≥ .glamsterdam)
    -- Take the frames before and after, the key, the new value and the rest of the stack.
    {evm after : Evm fork StateGasMeter} {key new : U256} {rest : List U256}
    -- The stack starts with the key, then the new value.
    (stack : evm.stack.val = key :: new :: rest)
    -- The step of the frame `evm` runs SSTORE.
    (op : stepOp evm = some .sstore)
    -- The SSTORE completes with the frame `after`.
    (h : sstoreStep evm = .ok after)
    -- The frame `after` holds no error.
    (ok : after.error = none)
    -- The slot held 0 at the start of the transaction.
    (original : evm.state.getStorageOriginal evm.message.currentTarget (U256.toBeBytes key) = 0)
    -- The slot holds 0 now.
    (current : evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key) = 0)
    -- The new value is not 0.
    (set : new ≠ 0) :
    -- The cost is the access of EIP-8038, 2100 when cold and 100 when warm, plus the write, 10000.
    stepCost evm (.ok (.next after)) =
      (if (accessStorageKey evm evm.message.currentTarget (U256.toBeBytes key)).1 = .cold then
        GasCosts.COLD_STORAGE_ACCESS else GasCosts.WARM_ACCESS) + GasCosts.STORAGE_WRITE := by
  -- The state gas of the new slot does not count, even when it spills into the gas left.
  have writes : (0 : U256) = 0 ∧ (0 : U256) ≠ new := ⟨rfl, Ne.symm set⟩
  rw [stepCost_sstore stack op h ok, sstoreCost_eq, ite_eq_left glamsterdam, original, current,
    ite_eq_left writes]

/-- From Glamsterdam, the cost of a warm SSTORE that clears a slot new in the transaction is 100. -/
theorem stepCost_sstore_refill
    -- The fork is Glamsterdam or later.
    (glamsterdam : fork ≥ .glamsterdam)
    -- Take the frames before and after, the key, the new value and the rest of the stack.
    {evm after : Evm fork StateGasMeter} {key new : U256} {rest : List U256}
    -- The stack starts with the key, then the new value.
    (stack : evm.stack.val = key :: new :: rest)
    -- The step of the frame `evm` runs SSTORE.
    (op : stepOp evm = some .sstore)
    -- The SSTORE completes with the frame `after`.
    (h : sstoreStep evm = .ok after)
    -- The frame `after` holds no error.
    (ok : after.error = none)
    -- The slot held 0 at the start of the transaction.
    (original : evm.state.getStorageOriginal evm.message.currentTarget (U256.toBeBytes key) = 0)
    -- The slot does not hold 0 now.
    (current : evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key) ≠ 0)
    -- The new value is 0.
    (cleared : new = 0)
    -- The access to the slot is warm, as the earlier write that set it makes it in a run.
    (warm : (accessStorageKey evm evm.message.currentTarget (U256.toBeBytes key)).1 = .warm) :
    -- The cost is the warm access, 100, without the state gas that the write refills.
    stepCost evm (.ok (.next after)) = GasCosts.WARM_ACCESS := by
  have dirty :
      ¬((0 : U256) = evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key) ∧
        evm.state.getStorage evm.message.currentTarget (U256.toBeBytes key) ≠ 0) :=
    fun same => current same.1.symm
  rw [stepCost_sstore stack op h ok, sstoreCost_eq, ite_eq_left glamsterdam, original, cleared,
    warm, ite_eq_right dirty]
  rfl

/-- With the meter of Glamsterdam, a completed SELFDESTRUCT lowers the gas held by its price. -/
theorem gasHeld_selfdestructStep
    -- Take the frames before and after, the word of the beneficiary and the rest of the stack.
    {evm after : Evm fork StateGasMeter} {word : U256} {rest : List U256}
    -- The stack starts with the word of the beneficiary.
    (stack : evm.stack.val = word :: rest)
    -- The SELFDESTRUCT completes with the frame `after`.
    (h : selfdestructStep fork evm = .ok after)
    -- The frame `after` holds no error.
    (ok : after.error = none) :
    -- The gas held falls by the price for the beneficiary, as the frame finds it.
    GasMeter.gasHeld after.gas + selfdestructCost fork
        (accessAddress evm (toAddressMasked word)).1
        (selfdestructCreatesAccount fork evm.state evm.message.currentTarget
          (toAddressMasked word)) =
      GasMeter.gasHeld evm.gas := by
  -- The state gas of a new account for the beneficiary keeps the gas held, even when it spills.
  unfold selfdestructStep at h
  by_cases hs : fork ≥ .glamsterdam ∧ evm.message.isStatic = true
  · simp only [hs, and_self, ↓reduceIte] at h
    cases h
  simp only [hs, ↓reduceIte] at h
  obtain ⟨⟨w, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨rfl, -, -, -⟩ := popWord_of_stack stack h1
  have c1 := popWord_sameContext h1
  have g1 : e1.gas = evm.gas := gas_popWord h1
  dsimp only at h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  -- A halt sets an error, so the instruction ran to its end.
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  rotate_left
  · simp [exceptionalHalt] at ok
  obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
  obtain ⟨m2, hm2, rfl⟩ := chargeGas_eq_ok_iff_charge.mp h2
  obtain ⟨m3, hm3, h3'⟩ := Base.bind_ok_iff.mp h3
  cases h3'
  have hc : (accessAddress e1 (toAddressMasked word)).1 =
      (accessAddress evm (toAddressMasked word)).1 :=
    accessAddress_fst_of_substate c1.substate _
  -- The record of the read leaves the accounts that decide a new account as they were.
  have hca : selfdestructCreatesAccount fork
      (recordAccountRead (accessAddress e1 (toAddressMasked word)).2 (toAddressMasked word)).state
      (recordAccountRead (accessAddress e1 (toAddressMasked word)).2
        (toAddressMasked word)).message.currentTarget (toAddressMasked word) =
      selfdestructCreatesAccount fork evm.state evm.message.currentTarget
        (toAddressMasked word) := by
    obtain ⟨_, ha⟩ := accessAddress_snd e1 (toAddressMasked word)
    rw [ha, ← c1.state, ← c1.message]
    rfl
  have hg : (recordAccountRead (accessAddress e1 (toAddressMasked word)).2
      (toAddressMasked word)).gas = evm.gas := by
    simp only [recordAccountRead, gas_accessAddress, g1]
  rw [hca, hg, hc] at hm2
  simp only at hm3
  simp only
  -- The charge of the price, then the charge of state gas.
  change StateGasMeter.charge evm.gas _ = .ok m2 at hm2
  change StateGasMeter.chargeState m2 _ = .ok m3 at hm3
  obtain ⟨_, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp hm2
  have b3 := StateGasMeter.budget_chargeState hm3
  simp only [GasMeter.gasHeld, StateGasMeter.gasHeld] at b3 ⊢
  omega

/-- With the meter of Glamsterdam, the cost of a SELFDESTRUCT that completes is its price. -/
theorem stepCost_selfdestruct
    -- Take the frames before and after, the word of the beneficiary and the rest of the stack.
    {evm after : Evm fork StateGasMeter} {word : U256} {rest : List U256}
    -- The stack starts with the word of the beneficiary.
    (stack : evm.stack.val = word :: rest)
    -- The step of the frame `evm` runs SELFDESTRUCT.
    (op : stepOp evm = some .selfdestruct)
    -- The SELFDESTRUCT completes with the frame `after`.
    (h : selfdestructStep fork evm = .ok after)
    -- The frame `after` holds no error.
    (ok : after.error = none) :
    -- The cost is the price alone, without the state gas of a new account for the beneficiary.
    stepCost evm (.ok (.next after)) = selfdestructCost fork
      (accessAddress evm (toAddressMasked word)).1
      (selfdestructCreatesAccount fork evm.state evm.message.currentTarget
        (toAddressMasked word)) := by
  have held := gasHeld_selfdestructStep stack h ok
  rw [stepCost_next op (by simp) (by simp [stepError, ok])]
  omega


/-- With the meter of Glamsterdam, a launch that collides burns the gas of the message.

It keeps the rest of the meter, as the address is alive and takes no state gas. -/
private theorem launchCreateUsing_collision_gas {evm : Evm fork StateGasMeter} {value : U256}
    -- The init code, the scheme of the address, the result, the address and the burned gas.
    {initCode : ByteArray} {scheme : CreateScheme} {result : StepResult fork StateGasMeter}
    {address : Address} {burned : Nat}
    -- The launch succeeds and reports a collision at `address` that burns `burned` gas.
    (h : launchCreateUsing Prod.mk evm value initCode scheme =
      .ok (result, some (address, burned))) :
    -- The burned gas is the gas of the message, all but one 64th of the gas left (EIP-150).
    burned = createMessageGas fork evm.gas.gasLeft ∧
      -- The frame goes on with the rest of the gas left and the rest of its meter.
      ∃ after, result = .next after ∧
        after.gas = { evm.gas with gasLeft := evm.gas.gasLeft - burned } := by
  unfold launchCreateUsing at h
  dsimp only at h
  split at h
  · cases hs : skipCall (recordAccountRead { evm with returnData := .empty }
        evm.message.currentTarget) 0 0 <;> simp [hs, Functor.map, Except.map] at h
  obtain ⟨created, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, halted⟩
  · obtain ⟨charged, hcharged, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨paid, hpaid, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨state, -, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · simp at h
    rename_i collides
    obtain ⟨pushed, hpushed, h⟩ := Base.bind_ok_iff.mp h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    obtain ⟨paidGas, hpaidGas, rfl⟩ := chargeGas_eq_ok_iff_charge.mp hpaid
    -- The address of a collision is alive, so the charge of state gas is a charge of 0.
    have free (state : State.TransactionState) (dead : state.accountDeployable created = false) :
        createNewAccountStateGas fork state created = 0 :=
      createNewAccountStateGas_of_accountDeployable_eq_false dead
    unfold chargeStateGas at hcharged
    obtain ⟨chargedGas, hchargedGas, hcharged⟩ := Base.bind_ok_iff.mp hcharged
    cases hcharged
    rw [free _ (Bool.eq_false_iff.mpr collides)] at hchargedGas
    simp only [recordAccountRead, gas_accessAddress, StateGasMeter.chargeState_zero,
      Except.ok.injEq] at hchargedGas
    subst hchargedGas
    obtain ⟨-, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp hpaidGas
    obtain ⟨stack, -, hpushed⟩ := Base.bind_ok_iff.mp hpushed
    cases hpushed
    refine ⟨rfl, _, rfl, ?_⟩
    simp only [advance, refillStateGas, free _ (Bool.eq_false_iff.mpr collides),
      StateGasMeter.refill_zero]
  · cases halted

/-- A step of CREATE or CREATE2 that collides pays its price, then burns the gas of the message.

The meter of Glamsterdam keeps the rest of the gas left and the rest of its fields. -/
private theorem createStepWithCharges_collision_gas
    -- The kind of the step, the frame, the result, the address and the burned gas.
    {kind : CreateKind} {evm : Evm fork StateGasMeter} {result : StepResult fork StateGasMeter}
    {address : Address} {burned : Nat}
    -- The step succeeds and reports a collision at `address` that burns `burned` gas.
    (h : createStepWithCharges kind evm = .ok (result, some (address, burned))) :
    -- The stack words, the rest of the stack and the next frame.
    ∃ (value offset size : U256) (rest : List U256) (after : Evm fork StateGasMeter),
      -- The price of the step: base, hash, init code and growth of memory.
      let price := createBaseCost fork + kind.hashCost size.toNat +
        (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
        (extendMemory evm.memory.size [(offset, size)]).cost
      -- The stack holds the value, the offset and the size.
      evm.stack.val = value :: offset :: size :: rest ∧
      -- The step goes on with the frame `after`.
      result = .next after ∧
      -- The gas left pays the price.
      price ≤ evm.gas.gasLeft ∧
      -- The burned gas is the gas of the message, from the gas left after the price.
      burned = createMessageGas fork (evm.gas.gasLeft - price) ∧
      -- The frame `after` keeps the rest of the gas left and the rest of the meter.
      after.gas = { evm.gas with gasLeft := evm.gas.gasLeft - price - burned } := by
  unfold createStepWithCharges createStepUsing at h
  by_cases hs : fork ≥ .glamsterdam ∧ evm.message.isStatic = true
  · simp [hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at h
  -- The pops of the value, the offset, the size and the scheme, then the charge.
  obtain ⟨⟨value, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨offset, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨size, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨scheme, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨paid, h5, h⟩ := Base.bind_ok_iff.mp h
  -- The launch passed the static check and the limit of the init code.
  unfold genericCreateUsing at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨burn, after, rfl, gasAfter⟩ := launchCreateUsing_collision_gas h
  obtain ⟨s1, m1, -⟩ := popWord_eq_ok h1
  obtain ⟨s2, m2, -⟩ := popWord_eq_ok h2
  obtain ⟨s3, m3, -⟩ := popWord_eq_ok h3
  have m4 := (popScheme_eq_ok h4).2.2
  obtain ⟨charged, hcharged, h5⟩ := Base.bind_ok_iff.mp h5
  cases h5
  obtain ⟨chargedGas, hchargedGas, rfl⟩ := chargeGas_eq_ok_iff_charge.mp hcharged
  change StateGasMeter.charge _ _ = .ok chargedGas at hchargedGas
  rw [gas_popScheme h4, gas_popWord h3, gas_popWord h2, gas_popWord h1, m4, m3, m2, m1]
    at hchargedGas
  obtain ⟨pays, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp hchargedGas
  exact ⟨value, offset, size, e3.stack.val, after, by rw [s1, s2, s3], rfl, pays, burn, gasAfter⟩

/-- With the meter of Glamsterdam, a step of CREATE or CREATE2 that collides costs its price.

The gas of the message, all but one 64th of the gas left after the price, burns apart. -/
theorem stepCost_create_collision
    -- The fork is Glamsterdam or later.
    (glamsterdam : fork ≥ .glamsterdam)
    -- Take the frame, the address of the collision and the burned gas.
    {evm : Evm fork StateGasMeter} {address : Address} {burned : Nat}
    -- The step reports a collision at `address` that burns `burned` gas.
    (h : (stepWithCharges fork evm).2 = some (.collision address burned)) :
    -- The kind of the creation, the stack words, the rest of the stack and the next frame.
    ∃ (kind : CreateKind) (value offset size : U256) (rest : List U256)
        (after : Evm fork StateGasMeter),
      -- The price: base, hash of CREATE2, init code of EIP-3860 and growth of memory.
      let price := createBaseCost fork + kind.hashCost size.toNat + initCodeCost size.toNat +
        (extendMemory evm.memory.size [(offset, size)]).cost
      -- The opcode of the step is CREATE or CREATE2, of that kind.
      (kind = .create ∧ stepOp evm = some .create ∨ kind = .create2 ∧ stepOp evm = some .create2) ∧
      -- The stack holds the value, the offset and the size.
      evm.stack.val = value :: offset :: size :: rest ∧
      -- The step goes on with the frame `after`.
      (stepWithCharges fork evm).1 = .ok (.next after) ∧
      -- The gas left splits into the price, the burned gas and the gas left after the step.
      evm.gas.gasLeft = price + burned + after.gas.gasLeft ∧
      -- One 64th of the gas left after the price remains, with the rest of the meter (EIP-150).
      after.gas = { evm.gas with gasLeft := (evm.gas.gasLeft - price) / 64 } ∧
      -- If the frame `after` holds no error, the cost is the price, without the burned gas.
      (after.error = none → stepCost evm (.ok (.next after)) = price) := by
  obtain ⟨inCode, op, stepKind, result, decoded, instruction, stepCreated, stepped⟩ :=
    stepWithCharges_collision h
  have hop : stepOp evm = some op := by
    unfold stepOp
    rw [dite_eq_left inCode]
    exact decoded
  -- The opcode is CREATE or CREATE2, whose creation step gives the collision.
  obtain ⟨kind, kindOp, created⟩ : ∃ kind : CreateKind,
      (kind = .create ∧ stepOp evm = some .create ∨ kind = .create2 ∧ stepOp evm = some .create2) ∧
        createStepWithCharges kind evm = .ok (result, some (address, burned)) := by
    rw [hop]
    cases op <;> simp only [createInstructionWithCharges, reduceCtorEq, Option.some.injEq,
      Option.ite_none_right_eq_some] at instruction
    · exact ⟨.create, by simp, by rw [instruction]; exact stepCreated⟩
    · exact ⟨.create2, by simp, by rw [instruction.2]; exact stepCreated⟩
  have shapella : fork ≥ .shapella :=
    Nat.le_trans (by decide : Fork.shapella ≤ .glamsterdam) glamsterdam
  have tangerine : fork ≥ .tangerineWhistle :=
    Nat.le_trans (by decide : Fork.tangerineWhistle ≤ .glamsterdam) glamsterdam
  obtain ⟨value, offset, size, rest, after, stack, rfl, pays, burn, gasAfter⟩ :=
    createStepWithCharges_collision_gas created
  dsimp only at pays burn gasAfter
  rw [ite_eq_left shapella] at pays burn gasAfter
  simp only [createMessageGas, tangerine, ite_true, maxMessageCallGas] at burn
  have collision : collisionGas evm = burned := by
    unfold collisionGas
    rw [h]
  refine ⟨kind, value, offset, size, rest, after, kindOp, stack, stepped, ?_, ?_, ?_⟩
  · rw [gasAfter]
    dsimp only
    omega
  · rw [gasAfter]
    congr 1
    omega
  · intro ok
    have cost : stepCost evm (.ok (.next after)) =
        (evm.gas.gasLeft + evm.gas.spill) - (after.gas.gasLeft + after.gas.spill) - burned := by
      unfold stepCost
      have quiet : stepError (.ok (.next after) : Except EvmError _) = none := by
        simp [stepError, ok]
      rw [quiet]
      rcases kindOp with ⟨-, op⟩ | ⟨-, op⟩ <;>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, op, collision] <;> rfl
    rw [cost, gasAfter]
    dsimp only
    omega

end StateGas

section Logger

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- An opcode with a call or a creation has the mnemonic of a message. -/
private theorem message_name {op : Op} {f : Evm fork Meter → _}
    (h : messageInstruction fork op = some f) : opMnemonic fork op ∈ messageOps := by
  cases op <;> simp [messageInstruction, callInstruction, callInstructionFor,
    createInstruction, HOrElse.hOrElse, OrElse.orElse, Option.orElse, opMnemonic, messageOps] at h ⊢

/-- A step that succeeds runs a call or a creation, or an instruction that gives the next frame. -/
private theorem step_ok_cases {v : Evm fork Meter} {r : StepResult fork Meter}
    (hs : step fork v = .ok r) :
    (v.code.size ≠ 0 ∧ mnemonicOf fork (stepByte v) (stepOp v) ∈ messageOps) ∨
    ∃ op f w, stepOp v = some op ∧ instruction fork op = some f ∧
      f v = .ok w ∧ r = .next w := by
  unfold Evm.step Evm.stepWith at hs
  dsimp (config := { zeta := false }) only [id] at hs
  split at hs
  · rename_i hpc
    dsimp only at hs
    cases hop : Op.ofByte fork (v.code[v.pc]) <;> simp only [hop] at hs
    · cases hs
    rename_i op
    cases hf : instruction (Meter := Meter) fork op <;> simp only [hf] at hs
    · cases hm : messageInstruction (Meter := Meter) fork op <;> simp only [hm] at hs
      · cases hs
      exact .inl ⟨by omega, by simp [stepOp, hpc, hop, mnemonicOf, message_name hm]⟩
    · rename_i f
      obtain ⟨w, hr, h⟩ := Base.map_ok_iff.mp hs
      exact .inr ⟨op, f, w, by simp [stepOp, hpc, hop], hf, hr, h.symm⟩
  · rename_i hpc
    obtain ⟨w, hr, h⟩ := Base.map_ok_iff.mp hs
    exact .inr ⟨.stop, stopStep, w, by simp [stepOp, hpc], rfl, hr, h.symm⟩

/-- The entry `x` logs the step of the running frame `v` to its successor `w`. -/
private def LoggedStep (x : StructLog) (v w : Evm fork Meter) : Prop :=
  v.running = true ∧ step fork v = .ok (.next w) ∧
  x.gas = GasMeter.gasLeft v.gas ∧ x.gasCost = stepCost v (.ok (.next w)) ∧
  stepError (.ok (.next w) : Except EvmError (StepResult fork Meter)) = none ∧
  x.op = mnemonicOf fork (stepByte v) (stepOp v)

/-- A logged step that is no call or creation runs an instruction and costs the gas it takes. -/
private theorem LoggedStep.plain [LawfulGasMeter Meter] {x : StructLog} {v w : Evm fork Meter}
    (logged : LoggedStep x v w) (plain : x.op ∉ messageOps) :
    x.gasCost = GasMeter.gasHeld v.gas - GasMeter.gasHeld w.gas ∧
      GasMeter.gasHeld w.gas ≤ GasMeter.gasHeld v.gas ∧
      ∃ op f, stepOp v = some op ∧ instruction fork op = some f ∧ f v = .ok w := by
  obtain ⟨run, hs, -, cost, err, name⟩ := logged
  rw [name] at plain
  rcases step_ok_cases hs with ⟨-, bad⟩ | ⟨op, f, w', hop, hf, hr, he⟩
  · contradiction
  cases he
  have outside : op ∉ [.call, .callcode, .delegatecall, .staticcall, .create, .create2] := by
    rw [hop] at plain
    intro mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mnemonicOf, opMnemonic, messageOps] at plain
  exact ⟨cost.trans (stepCost_next hop outside err),
    gasHeld_le_of_measure_lt (step_decreases fork run hs), op, f, hop, hf, hr⟩

/-- The logger state paired with the list of every event of the run. -/
private abbrev PairState (fork : Fork) (Meter : Type) := Tracer × List (RunEvent fork Meter)

/-- Record an event in the logger and at the end of the list. -/
private def recordBoth (cfg : TraceConfig) (e : RunEvent fork Meter) (s : PairState fork Meter) :
    PairState fork Meter := (Tracer.observe cfg e s.1, s.2 ++ [e])

/-- The recorded steps of frames with code, which the logger turns into entries. -/
private def loggedSteps (s : PairState fork Meter) := s.2.filter (fun e => countSteps e 0 == 1)

/-- On return the last entry can still be the sending instruction if the child logged nothing. -/
private def Returned (depth : Nat) (x : StructLog) : Prop :=
  depth < x.depth ∨ (x.depth = depth ∧ x.op ∈ messageOps)

/-- The last entry records the step that sent this message and supplied its initial meter. -/
private def Sent (e : Option (RunEvent fork Meter)) (m : Message fork) (gas : Meter)
    (x : StructLog) : Prop :=
  x.depth = m.depth ∧ x.op ∈ messageOps ∧ gas = GasMeter.start m.gas m.reservoir ∧
  ∃ u caller resume, e = some (.step u (.ok (.child caller m resume))) ∧
    step fork u = .ok (.child caller m resume) ∧
    x.op = mnemonicOf fork (stepByte u) (stepOp u) ∧ x.gas = GasMeter.gasLeft u.gas ∧
    x.gasCost = stepCost u (.ok (.child caller m resume))

/-- A plain predecessor gives the current frame directly.

A predecessor one level up must have sent the message whose first step is about to run. -/
private def Pending (e : Option (RunEvent fork Meter)) (v : Evm fork Meter)
    (x : StructLog) : Prop :=
  Returned v.message.depth x ∧ (v.code.size ≠ 0 →
    (x.depth = v.message.depth + 1 → x.error = none → x.op ∉ messageOps →
      ∃ u, e = some (.step u (.ok (.next v))) ∧ LoggedStep x u v) ∧
    (x.depth = v.message.depth → Sent e v.message v.gas x ∧
      ∃ st sub, v = startFrame v.message st sub v.gas))

/-- The first step in a fresh frame follows the step that sent the message. -/
private theorem Sent.pending {e : Option (RunEvent fork Meter)} {m : Message fork}
    {gas : Meter} {x : StructLog} (sent : Sent e m gas x) (st sub) :
    Pending e (startFrame m st sub gas) x := by
  refine ⟨.inr ⟨sent.1, sent.2.1⟩, fun _ => ⟨?_, fun _ => ⟨sent, st, sub, rfl⟩⟩⟩
  intro bad
  exact absurd (sent.1.symm.trans bad) (Nat.ne_of_lt (Nat.lt_succ_self _))

/-- A resumed caller follows a deeper entry or its own sending instruction. -/
private theorem Returned.pending {e : Option (RunEvent fork Meter)} {v : Evm fork Meter}
    {x : StructLog} (past : Returned (v.message.depth + 1) x) : Pending e v x := by
  rcases past with lt | ⟨eq, op⟩
  · exact ⟨.inl (by omega), fun _ => ⟨fun bad => by omega, fun bad => by omega⟩⟩
  · exact ⟨.inl (by omega), fun _ => ⟨fun _ _ plain => absurd op plain, fun bad => by omega⟩⟩

/-- The second entry of each pair logs a step whose frame fits the preceding event. -/
private def Linked (logs : Array StructLog) (l : List (RunEvent fork Meter)) : Prop :=
  ∀ i x y, logs[i]? = some x → logs[i+1]? = some y → ∃ w z,
    l[i+1]? = some (.step w z) ∧ step fork w = z ∧ w.running = true ∧ w.code.size ≠ 0 ∧
    y.depth = w.message.depth + 1 ∧ y.gas = GasMeter.gasLeft w.gas ∧ Pending l[i]? w x

/-- More events after the logged ones keep the links. -/
private theorem Linked.append {logs : Array StructLog} {l : List (RunEvent fork Meter)}
    (h : Linked logs l) (tail : List (RunEvent fork Meter)) : Linked logs (l ++ tail) := by
  intro i x y hx hy
  obtain ⟨w, z, hw, rest⟩ := h i x y hx hy
  have lt := (List.getElem?_eq_some_iff.mp hw).choose
  refine ⟨w, z, (List.getElem?_append_left lt).trans hw, ?_⟩
  rwa [List.getElem?_append_left (by omega : i < l.length)]

/-- Two consecutive plain entries at one depth log consecutive steps of one frame. -/
private theorem Linked.plain {logs : Array StructLog} {l : List (RunEvent fork Meter)}
    -- Take two entries of the linked log.
    (h : Linked logs l) (i : Nat) (x y : StructLog)
    -- They are consecutive.
    (hx : logs[i]? = some x) (hy : logs[i+1]? = some y)
    -- The first step completed at the same depth and sent no message.
    (hd : x.depth = y.depth) (he : x.error = none) (hp : x.op ∉ messageOps) :
    -- The step of the first entry gives the frame of the second.
    ∃ v w z, l[i]? = some (.step v (.ok (.next w))) ∧ l[i+1]? = some (.step w z) ∧
      LoggedStep x v w ∧ w.running = true ∧ y.gas = GasMeter.gasLeft w.gas := by
  obtain ⟨w, z, hw, -, run, code, depth, gas, prev⟩ := h i x y hx hy
  obtain ⟨v, hv, logged⟩ := (prev.2 code).1 (hd.trans depth) he hp
  exact ⟨v, w, z, hv, hw, logged, run, gas⟩

/-- Until the log fills, its length counts the logged steps and its last entry satisfies `p`.

Once the log fills, only the pairs already in the log matter. -/
private def Ready (cfg : TraceConfig) (s : PairState fork Meter) (p : Nat → StructLog → Prop) :
    Prop :=
  Linked s.1.logs (loggedSteps s) ∧ ((cfg.limit ≠ 0 ∧ cfg.limit ≤ s.1.logs.size) ∨
    s.1.logs.size = (loggedSteps s).length ∧ ∀ i x, i + 1 = s.1.logs.size →
      s.1.logs[i]? = some x → p i x)

/-- A weaker condition on the last entry keeps the log ready. -/
private theorem Ready.weaken {cfg : TraceConfig} {s : PairState fork Meter}
    {p q : Nat → StructLog → Prop} (h : Ready cfg s p) (imp : ∀ i x, p i x → q i x) :
    Ready cfg s q :=
  ⟨h.1, h.2.imp id fun g => ⟨g.1, fun i x a b => imp i x (g.2 i x a b)⟩⟩

/-- A step of a frame with code, with room in the log, adds one entry with its fields. -/
private theorem record_fields (cfg : TraceConfig) (s : PairState fork Meter)
    (v : Evm fork Meter) (r : Except EvmError (StepResult fork Meter))
    (nonempty : v.code.size ≠ 0) (space : ¬(cfg.limit ≠ 0 ∧ cfg.limit ≤ s.1.logs.size)) :
    ∃ x, (recordBoth cfg (.step v r) s).1.logs = s.1.logs.push x ∧
      x.gas = GasMeter.gasLeft v.gas ∧ x.gasCost = stepCost v r ∧
      x.depth = v.message.depth + 1 ∧ x.error = stepError r ∧
      x.op = mnemonicOf fork (stepByte v) (stepOp v) := by
  simp only [recordBoth, Tracer.observe, Tracer.record, nonempty, false_or, space, ↓reduceIte]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Recording a step keeps the links, including the pair that ends in the new entry. -/
private theorem ready_record {cfg : TraceConfig} {s : PairState fork Meter} {v : Evm fork Meter}
    {r : Except EvmError (StepResult fork Meter)} {p : Nat → StructLog → Prop}
    -- The next step starts in a running frame that fits the last entry.
    (h : Ready cfg s (fun i => Pending (loggedSteps s)[i]? v)) (run : v.running = true)
    -- The interpreter gives the result that the logger records.
    (stepped : step fork v = r)
    -- Empty code gives no entry and cannot follow a logged step of this frame.
    (skip : v.code.size = 0 → ∀ i x, Returned v.message.depth x → p i x)
    -- A new last entry must satisfy the next condition on the log.
    (last : ∀ i x, x.gas = GasMeter.gasLeft v.gas → x.gasCost = stepCost v r →
      x.depth = v.message.depth + 1 → x.error = stepError r →
      x.op = mnemonicOf fork (stepByte v) (stepOp v) → v.code.size ≠ 0 →
      (loggedSteps (recordBoth cfg (.step v r) s))[i]? = some (.step v r) → p i x) :
    -- Every pair remains linked.
    Ready cfg (recordBoth cfg (.step v r) s) p := by
  by_cases empty : v.code.size = 0
  · have logs : (recordBoth cfg (.step v r) s).1.logs = s.1.logs := by
      simp [recordBoth, Tracer.observe, Tracer.record, empty]
    have same : loggedSteps (recordBoth cfg (.step v r) s) = loggedSteps s := by
      simp [recordBoth, loggedSteps, countSteps]; simpa using empty
    unfold Ready
    rw [logs, same]
    exact h.weaken fun i x a => skip empty i x a.1
  have next : loggedSteps (recordBoth cfg (.step v r) s) = loggedSteps s ++ [.step v r] := by
    simp [recordBoth, loggedSteps, countSteps]; simpa using empty
  by_cases full : cfg.limit ≠ 0 ∧ cfg.limit ≤ s.1.logs.size
  · have logs : (recordBoth cfg (.step v r) s).1.logs = s.1.logs := by
      simp [recordBoth, Tracer.observe, Tracer.record, full]
    unfold Ready
    rw [logs, next]
    exact ⟨h.1.append _, .inl full⟩
  obtain ⟨length, prev⟩ := h.2.resolve_left full
  obtain ⟨e, logs, gas, cost, depth, err, name⟩ := record_fields cfg s v r empty full
  have atEnd : (loggedSteps (recordBoth cfg (.step v r) s))[s.1.logs.size]? =
      some (.step v r) := by
    rw [next, length, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  unfold Ready
  rw [logs, next]
  refine ⟨?_, .inr ⟨by simp [length], ?_⟩⟩
  · intro i x y hx hy
    have lt := (Array.getElem?_eq_some_iff.mp hy).choose
    rw [Array.size_push] at lt
    rw [Array.getElem?_push, ite_eq_right (by omega)] at hx
    rw [Array.getElem?_push] at hy
    split at hy
    · rename_i eq
      cases hy
      rw [next] at atEnd
      refine ⟨v, r, eq.symm ▸ atEnd, stepped, run, empty, depth, gas, ?_⟩
      rw [List.getElem?_append_left (by omega : i < (loggedSteps s).length)]
      exact prev i x eq hx
    · exact h.1.append _ i x y hx hy
  · intro i x hi hx
    rw [Array.size_push, Nat.succ.injEq] at hi
    subst i
    rw [Array.getElem?_push, ite_eq_left rfl] at hx
    cases hx
    exact last _ _ gas cost depth err name empty atEnd

/-- A step to the next frame leaves the log ready for that frame. -/
private theorem ready_next {cfg : TraceConfig} {s : PairState fork Meter}
    {v w : Evm fork Meter}
    (h : Ready cfg s (fun i => Pending (loggedSteps s)[i]? v)) (run : v.running = true)
    (hs : step fork v = .ok (.next w)) :
    let t := recordBoth cfg (.step v (.ok (.next w))) s
    Ready cfg t (fun i => Pending (loggedSteps t)[i]? w) := by
  have keep := stepRules_messageCode.step hs
  apply ready_record h run hs
  · intro empty i x past
    exact ⟨by rw [keep.1]; exact past, fun code => False.elim (code (by rw [keep.2, empty]))⟩
  · intro i x gas cost depth err name _ event
    rw [← keep.1] at depth
    refine ⟨.inl (by omega), fun _ => ⟨?_, fun bad => by omega⟩⟩
    exact fun _ ok _ => ⟨v, event, run, hs, gas, cost, err.symm.trans ok, name⟩

/-- A step that sends a message leaves its event pending until the first step of the child. -/
private theorem ready_child {cfg : TraceConfig} {s : PairState fork Meter}
    {v caller : Evm fork Meter} {message resume}
    (h : Ready cfg s (fun i => Pending (loggedSteps s)[i]? v)) (run : v.running = true)
    (hs : step fork v = .ok (.child caller message resume)) :
    let t := recordBoth cfg (.step v (.ok (.child caller message resume))) s
    Ready cfg t (fun i => Sent (loggedSteps t)[i]? message
      (GasMeter.start message.gas message.reservoir)) := by
  rcases step_ok_cases hs with ⟨code, op⟩ | ⟨_, _, _, -, -, -, bad⟩
  · refine ready_record h run hs (fun empty => absurd empty code) ?_
    intro i x gas cost depth _ name _ event
    exact ⟨depth.trans (depth_of_step_eq_child hs).symm, name.symm ▸ op, rfl,
      v, caller, resume, event, hs, name, gas, cost⟩
  · cases bad

/-- The end of a message adds no entry and keeps the log ready. -/
private theorem ready_ended {cfg : TraceConfig} {s : PairState fork Meter}
    {p : Nat → StructLog → Prop} (h : Ready cfg s p) (child : Evm fork Meter) :
    Ready cfg (recordBoth cfg (.ended child) s) p := by
  simpa [Ready, recordBoth, Tracer.observe, loggedSteps, countSteps] using h

omit [GasMeter Meter] in
/-- A step result selects one of three branches: an error, the next frame, or a child. -/
private theorem frame_cases {α : Type} {x : Except EvmError (StepResult fork Meter)}
    -- Keep the step result as an argument of the branch selector.
    {pick : ∀ r : Except EvmError (StepResult fork Meter),
      (∀ e, r = .error e → α) → (∀ w, r = .ok (.next w) → α) →
      (∀ c m f, r = .ok (.child c m f) → α) → α}
    -- An error ends the frame and a direct step continues in its successor.
    {err : ∀ e, x = .error e → α} {next : ∀ w, x = .ok (.next w) → α}
    -- The third branch runs a child before it resumes the caller.
    {child : ∀ c m f, x = .ok (.child c m f) → α} {a : α}
    -- The interpreter returns the value of the selected branch.
    (h : pick x err next child = a)
    -- An error selects the first branch.
    (fail : ∀ e g u v, pick (.error e) g u v = g e rfl)
    -- A direct step selects the second branch.
    (direct : ∀ w g u v, pick (.ok (.next w)) g u v = u w rfl)
    -- A call or creation selects the third branch.
    (enter : ∀ c m f g u v, pick (.ok (.child c m f)) g u v = v c m f rfl) :
    -- Each branch identifies the event to record.
    (∃ e hs, err e hs = a) ∨ (∃ w hs, next w hs = a) ∨ (∃ c m f hs, child c m f hs = a) := by
  cases x with
  | error e => exact .inl ⟨e, rfl, (fail ..).symm.trans h⟩
  | ok r =>
    cases r with
    | next w => exact .inr (.inl ⟨w, rfl, (direct ..).symm.trans h⟩)
    | child c m f => exact .inr (.inr ⟨c, m, f, rfl, (enter ..).symm.trans h⟩)

variable [LawfulGasMeter Meter]

/-- A frame run preserves the links and bounds the depth of the last entry. -/
private theorem runFrameWith_ready (cfg : TraceConfig) {bound : Nat}
    {runChild : MessageRunnerIn (StateT (PairState fork Meter) (Except EvmError))
      fork Meter bound}
    -- A child that logs no step can leave the sending instruction last.
    (children : ∀ caller (message : Message fork) lt s r,
      Ready cfg s (fun i => Sent (loggedSteps s)[i]? message
        (GasMeter.start message.gas message.reservoir)) →
      runChild caller message lt s = .ok r → Ready cfg r.2 (fun _ => Returned message.depth))
    -- The frame holds at most the gas bound.
    (v : Evm fork Meter) (within : GasMeter.gasHeld v.gas ≤ bound)
    -- The log is ready for this step.
    {s : PairState fork Meter} (pre : Ready cfg s (fun i => Pending (loggedSteps s)[i]? v))
    {r : { w : Evm fork Meter // GasMeter.gasHeld w.gas ≤ bound } × PairState fork Meter}
    -- The observed frame returns a result and a final record.
    (run : runFrameWith (fun e => modify (recordBoth cfg e)) (step fork)
      (step_decreases fork) bound runChild v within s = .ok r) :
    -- If the frame logged nothing, the last entry can still be the step that sent its message.
    Ready cfg r.2 (fun _ => Returned v.message.depth) := by
  induction h : measure v using Nat.strongRecOn generalizing v s r with
  | _ n ih =>
  subst h
  generalize hm : runFrameWith (fun e => modify (recordBoth cfg e)) (step fork)
    (step_decreases fork) bound runChild v within = m at run
  rw [runFrameWith] at hm
  by_cases running : v.running
  · simp only [running, dite_true] at hm
    rcases frame_cases (x := step fork v) hm
        (by intros; rfl) (by intros; rfl) (by intros; rfl) with
      ⟨e, hs, rfl⟩ | ⟨w, hs, rfl⟩ | ⟨caller, message, resume, hs, rfl⟩
    · by_cases aborts : e.aborts <;>
        simp [aborts, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, modify,
          modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, throw, throwThe,
          MonadExceptOf.throw, StateT.lift] at run
      subst run
      refine ready_record pre running hs (fun _ _ _ past => past) ?_
      intro i x _ _ depth _ _ _ _
      exact .inl (by omega)
    · simp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure] at run
      have same : w.message = v.message := (stepRules_messageCode.step hs).1
      have post := ih _ (step_decreases fork running hs) w _
        (ready_next pre running hs) run rfl
      rwa [same] at post
    · simp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure] at run
      generalize Nat.lt_of_lt_of_le (step_decreases fork running hs).1 within = lt at run
      cases hr : runChild caller message lt
          (recordBoth cfg (.step v (.ok (.child caller message resume))) s)
      all_goals rw [hr] at run
      · cases run
      rename_i a
      obtain ⟨⟨child, used⟩, mid⟩ := a
      have back := children _ _ _ _ _ (ready_child pre running hs) hr
      rw [depth_of_step_eq_child hs] at back
      have done' := ready_ended back child
      dsimp only at run
      cases hres : resume child with
      | error e =>
        rw [runFrameWith_match_error hres] at run
        by_cases aborts : e.aborts <;>
          simp [aborts, pure, StateT.pure, throw, throwThe, MonadExceptOf.throw,
            StateT.lift, Except.pure, bind, Except.bind] at run
        subst run
        exact done'.weaken fun i x past => .inl (by rcases past with lt | ⟨eq, -⟩ <;> omega)
      | ok w =>
        rw [runFrameWith_match_ok hres] at run
        have same : w.message = v.message := by
          rcases stepRules_messageCode.toFrameStepRules.step (C := fun _ _ _ => True)
            (fun _ => ⟨message_incorporateChild _ _, code_incorporateChild _ _⟩) hs with
            ⟨_, _, hne, _⟩ | ⟨-, hkeep⟩
          · cases hne
          · exact (hkeep.2 _ _ hres trivial).1
        have post := ih _ ((step_decreases fork running hs).2 child _ used hres) w _
          (done'.weaken fun _ _ past => Returned.pending (by rw [same]; exact past))
          run rfl
        rwa [same] at post
  · simp only [running] at hm
    subst hm
    cases run
    exact pre.weaken fun _ _ hx => hx.1

/-- A message or creation preserves the links from its sending step through its return. -/
private theorem process_ready (cfg : TraceConfig) (n : Nat) :
    -- The message has the induction gas.
    ∀ m : Message fork, m.gas = n →
      -- Track the sending step through a message call.
      (∀ st sub (gas : Meter) held s r,
        Ready cfg s (fun i => Sent (loggedSteps s)[i]? m gas) →
        processMessageWith (M := StateT (PairState fork Meter) (Except EvmError)) fork
          (fun e => modify (recordBoth cfg e)) m st sub gas held s = .ok r →
        Ready cfg r.2 (fun _ => Returned m.depth)) ∧
      -- The same holds for creation, including code deposit.
      (∀ st sub (gas : Meter) held s r,
        Ready cfg s (fun i => Sent (loggedSteps s)[i]? m gas) →
        processCreateMessageWith (M := StateT (PairState fork Meter) (Except EvmError)) fork
          (fun e => modify (recordBoth cfg e)) m st sub gas held s = .ok r →
        Ready cfg r.2 (fun _ => Returned m.depth)) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro m size
  have call : ∀ st sub (gas : Meter) held s r,
      Ready cfg s (fun i => Sent (loggedSteps s)[i]? m gas) →
      processMessageWith (M := StateT (PairState fork Meter) (Except EvmError)) fork
        (fun e => modify (recordBoth cfg e)) m st sub gas held s = .ok r →
      Ready cfg r.2 (fun _ => Returned m.depth) := by
    intro st sub gas held s r fresh h
    have done' : Ready cfg s (fun _ => Returned m.depth) :=
      fresh.weaken fun _ _ a => .inr ⟨a.1, a.2.1⟩
    rw [processMessageWith] at h
    obtain ⟨r', run, hr⟩ := Base.stateT_map_eq_ok h
    rw [hr]
    dsimp only at run
    split at run
    case' isTrue => obtain ⟨_, -, run⟩ := liftExcept_bind_eq_ok run
    case' isFalse =>
      simp only [pure, bind, StateT.bind, StateT.pure, Except.bind, Except.pure] at run
    all_goals
      cases hp : precompileAddress fork m with
      | some a =>
        simp only [hp] at run
        split at run
        · cases run; exact done'
        · obtain rfl := processMessageWith_match_state (fun _ _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) run
          exact done'
      | none =>
        simp only [hp] at run
        refine runFrameWith_ready cfg (bound := m.gas) ?_ _ held
          (fresh.weaken fun _ _ a => a.pending _ _) run
        intro caller child lt t b start running
        have rec' := ih _ (size ▸ lt : child.gas < n) child rfl
        cases ht : child.target <;> simp only [ht] at running
        · exact rec'.2 _ _ _ _ _ _ start running
        · exact rec'.1 _ _ _ _ _ _ start running
  refine ⟨call, ?_⟩
  intro st sub gas held s r fresh h
  rw [processCreateMessageWith] at h
  obtain ⟨_, -, h⟩ := liftExcept_bind_eq_ok h
  obtain ⟨⟨⟨evm, used⟩, mid⟩, body, dep⟩ := Base.stateT_bind_eq_ok h
  dsimp only at dep
  cases hd : depositCode fork st evm with
  | error e => rw [processCreateMessageWith_match_error hd] at dep; cases dep
  | ok w =>
    rw [processCreateMessageWith_match_ok hd] at dep
    cases dep
    exact call _ _ _ _ _ (⟨evm, used⟩, mid) fresh body

/-- Record the refund of the authorizations in the logger only. -/
private def authorizeBoth (n : Nat) (s : PairState fork Meter) : PairState fork Meter :=
  (Tracer.authorize n s.1, s.2)

/-- The message of a transaction links the entries of a fresh log. -/
private theorem processMessageCallWith_linked {cfg : TraceConfig} {m : Message fork}
    {id st sub a paid} {r : CallOutput × PairState fork Meter}
    (run : processMessageCallWith (Meter := Meter)
      (M := StateT (PairState fork Meter) (Except EvmError)) (fun e => modify (recordBoth cfg e))
      id m st sub a paid (fun n => modify (authorizeBoth n)) ({}, []) = .ok r) :
    Linked r.2.1.logs (loggedSteps r.2) := by
  have fresh : Ready cfg (({}, []) : PairState fork Meter) (fun _ _ => False) :=
    ⟨by intro i x y h; simp at h, .inr ⟨rfl, by intro i x h; simp at h⟩⟩
  rw [processMessageCallWith] at run
  rcases hp : prepareFirstFrame (Meter := Meter) id m st sub a paid with ⟨e, read⟩ | first
  · rw [hp] at run
    by_cases aborts : e.aborts <;>
      simp [aborts, pure, StateT.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift,
        bind, Except.bind, Except.pure] at run
    subst run
    exact fresh.1
  · rw [hp] at run
    have both := process_ready (Meter := Meter) cfg first.message.gas first.message rfl
    have initial : Ready cfg (authorizeBoth first.refund (({}, []) : PairState fork Meter))
        (fun _ _ => False) := fresh
    obtain ⟨⟨_, s⟩, ha, run⟩ := Base.stateT_bind_eq_ok run
    cases ha
    cases ht : m.target <;> simp only [ht] at run
    all_goals
      obtain ⟨⟨⟨v, used⟩, mid⟩, h, rest⟩ := Base.stateT_bind_eq_ok run
      cases rest
      first
      | exact (both.1 _ _ _ _ _ _ (initial.weaken fun _ _ a => a.elim) h).1
      | exact (both.2 _ _ _ _ _ _ (initial.weaken fun _ _ a => a.elim) h).1

/-- The entries of a logged transaction log the steps of the same run, recorded in full. -/
private theorem runTransactionWith_linked (cfg : TraceConfig)
    -- Take the block, the transaction, the precompiles and the lifted rules.
    {env : BlockEnvironment fork} {block : BlockState} {included : Included} {tx : Transaction}
    {precompiles : Address → Option Address} {lifted : LiftedRules}
    -- Take the output of the run and the logger at its end.
    {output : TransactionOutput} {tracer : Tracer}
    -- The logged run of the transaction gives the output and the logger `tracer`.
    (h : (runTransactionWith Meter (M := StateT Tracer (Except EvmError))
      (fun e => modify (Tracer.observe cfg e)) env block included tx precompiles lifted
      (fun n => modify (Tracer.authorize n))).run {} = .ok (output, tracer)) :
    -- The run that records every event gives the same output.
    ∃ events : List (RunEvent fork Meter),
      (runTransactionWith Meter (M := StateT (List (RunEvent fork Meter)) (Except EvmError))
        (fun e => modify (fun es : List (RunEvent fork Meter) => es ++ [e])) env block included
        tx precompiles lifted).run [] = .ok (output, events) ∧
      -- Its steps of frames with code link the consecutive entries.
      Linked tracer.logs (events.filter (fun e => countSteps e 0 == 1)) := by
  -- The authorization refund belongs to the logger only.
  have first := runTransactionWith_map (Meter := Meter) Prod.fst (recordBoth cfg)
    (Tracer.observe cfg) (fun _ _ => rfl) authorizeBoth Tracer.authorize (fun _ _ => rfl)
    env block included tx precompiles lifted ({}, [])
  have second := runTransactionWith_map (Meter := Meter) Prod.snd (recordBoth cfg)
    (fun e es => es ++ [e]) (fun _ _ => rfl) authorizeBoth (fun _ es => es) (fun _ _ => rfl)
    env block included tx precompiles lifted ({}, [])
  obtain ⟨⟨_, _, events⟩, run, heq⟩ := Base.map_ok_iff.mp (first.trans h)
  cases heq
  refine ⟨events, ?_, ?_⟩
  · rw [run] at second
    exact second.symm
  · rw [runTransactionWith] at run
    obtain ⟨_, -, run⟩ := liftExcept_bind_eq_ok run
    obtain ⟨_, -, run⟩ := liftExcept_bind_eq_ok run
    obtain ⟨_, -, run⟩ := liftExcept_bind_eq_ok run
    obtain ⟨⟨_, mid⟩, body, run⟩ := Base.stateT_bind_eq_ok run
    have linked := processMessageCallWith_linked body
    obtain ⟨_, -, run⟩ := liftExcept_bind_eq_ok run
    obtain ⟨_, -, run⟩ := liftExcept_bind_eq_ok run
    cases run
    exact linked

end Logger

/-- Before Glamsterdam, between two entries at one depth, the gas falls by the cost of the first. -/
theorem traceRun_gas
    -- Take the fork and the configuration of the trace.
    {fork : Fork} (config : TraceConfig)
    -- The fork is before Glamsterdam.
    (early : fork < .glamsterdam)
    -- Take the block environment, the block state and the inclusion data.
    {env : BlockEnvironment fork} {block : BlockState} {included : Included}
    -- Take the transaction, the precompiles and the lifted rules.
    {tx : Transaction} {precompiles : Address → Option Address} {lifted : LiftedRules}
    -- Take the output of the run and the logger at its end.
    {output : TransactionOutput} {tracer : Tracer}
    -- The traced run of the transaction gives the output and the logger `tracer`.
    (h : traceRun config env block included tx precompiles lifted = .ok (output, tracer))
    -- Take the position of the first entry.
    (i : Nat)
    -- The entry after it exists.
    (hi : i + 1 < tracer.logs.size)
    -- The two entries have the same depth.
    (depth : tracer.logs[i].depth = tracer.logs[i + 1].depth)
    -- The first entry is no call and no creation, whose unused gas comes back to the frame.
    (plain : tracer.logs[i].op ∉
      ["CALL", "CALLCODE", "DELEGATECALL", "STATICCALL", "CREATE", "CREATE2"])
    -- The first entry holds no error, since a failed step ends its frame.
    (ok : tracer.logs[i].error = none) :
    -- The gas of the second entry plus the cost of the first is the gas of the first.
    tracer.logs[i + 1].gas + tracer.logs[i].gasCost = tracer.logs[i].gas := by
  unfold traceRun at h
  have pre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt early
  rw [processTransactionWith, withForkMeter, ite_eq_right pre] at h
  obtain ⟨_, -, linked⟩ := runTransactionWith_linked config h
  obtain ⟨v, w, -, -, -, logged, -, gas⟩ := linked.plain i _ _
    (Array.getElem?_eq_getElem (by omega)) (Array.getElem?_eq_getElem hi) depth ok plain
  obtain ⟨cost, le, -⟩ := logged.plain plain
  have left := logged.2.2.1
  simp only [GasMeter.gasLeft, GasMeter.gasHeld] at cost le left gas
  omega

section Spill

variable {fork : Fork}

/-- The only opcode named SSTORE is SSTORE. -/
private theorem op_eq_sstore {op : Op} (h : opMnemonic fork op = "SSTORE") : op = .sstore := by
  cases op <;> simp only [opMnemonic] at h <;> first
    | rfl
    | contradiction
    | split at h <;> contradiction
    | have bad := congrArg String.toList h
      simp only [String.toList_append] at bad
      have b := congrArg (List.take 2) bad
      exfalso
      first
      | exact (by decide : ['P', 'U'] ≠ ['S', 'S']) b
      | exact (by decide : ['D', 'U'] ≠ ['S', 'S']) b
      | exact (by decide : ['S', 'W'] ≠ ['S', 'S']) b
      | exact (by decide : ['L', 'O'] ≠ ['S', 'S']) b

/-- The charge rules that keep the state gas taken from the gas left. -/
private theorem spillKept_rules : ChargeRules
    (fun a b : Evm fork StateGasMeter => b.gas.spill = a.gas.spill) where
  trans h g := g.trans h
  static _ h _ _ := congrArg StateGasMeter.spill h
  charge h := by obtain ⟨-, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp h; rfl
  chargeMemory h := by
    obtain ⟨gas, hc, rfl⟩ := chargeGasAndMemory_eq_ok_iff.mp h
    obtain ⟨-, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp hc
    rfl
  tstore _ _ _ _ := rfl
  log _ _ := rfl

/-- An instruction other than SSTORE that leaves its frame running keeps the spill. -/
private theorem spill_of_ne_sstore {v w : Evm fork StateGasMeter} {op f}
    (hf : instruction fork op = some f) (h : f v = .ok w)
    (go : w.running = true) (notStore : op ≠ .sstore) : w.gas.spill = v.gas.spill := by
  have R := spillKept_rules (fork := fork)
  apply instruction_cases hf <;> intro g
  · exact R.stackOnlyStep_keeps g h
  · exact R.controlFlowStep_keeps g h
  · exact R.memoryDataStep_keeps g h
  · rcases R.returnOpStep_keeps g h with ok | ⟨_, ok, _, rfl⟩ <;> exact ok
  · exact R.environmentStep_keeps g h
  · exact R.accountStep_keeps g h
  · cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at g
    · subst f; exact R.sloadStep_keeps h
    · exact absurd rfl notStore
  · exact R.transientStorageStep_keeps g h
  · exact R.logOpStep_keeps g h
  · cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at g
    subst f
    have hstop : w.running = false := by
      rcases selfdestructStep_eq_ok h with ⟨_, _, _, -, -, -, -, ⟨_, hr⟩ | ⟨_, rfl⟩⟩
      · exact running_finishSelfdestruct hr
      · rfl
    rw [hstop] at go
    cases go

/-- A refill, a charge and a state charge move the spill by the state charge and the refill. -/
private theorem spill_refill_chargeState {a b : StateGasMeter} {fill back cost : Nat}
    -- A single write cannot both create and clear a slot.
    (exclusive : fill = 0 ∨ back = 0)
    -- The meter refills first, pays the execution cost and then pays for state.
    (h : StateGasMeter.chargeState
      { a.refill back with gasLeft := (a.refill back).gasLeft - cost } fill = .ok b) :
    (b.spill : Int) - a.spill = ((fill - a.reservoir : Nat) : Int) - min back a.spill := by
  unfold StateGasMeter.chargeState at h
  split at h
  · cases h; simp only [StateGasMeter.refill] at *; omega
  · split at h
    · cases h; simp only [StateGasMeter.refill] at *; omega
    · cases h

/-- The meter of SSTORE moves the spill by its state charge and its refill. -/
private theorem spill_sstore_meter {v w : Evm fork StateGasMeter}
    {o c n : U256} {cost : Nat} {paid : Evm fork StateGasMeter}
    -- The execution charge follows the refill.
    (hc : chargeGas (refillStateGas v (sstoreStateRefill fork o c n)) cost = .ok paid)
    -- The state charge succeeds.
    (hs : chargeStateGas paid (sstoreStateGas fork o c n) = .ok w) :
    -- The charge past the reservoir adds to the spill, and the refill repays it first.
    (w.gas.spill : Int) - v.gas.spill = ((sstoreStateGas fork o c n - v.gas.reservoir : Nat) :
      Int) - min (sstoreStateRefill fork o c n) v.gas.spill := by
  obtain ⟨gas, hg, rfl⟩ := chargeGas_eq_ok_iff_charge.mp hc
  obtain ⟨-, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp hg
  obtain ⟨meter, h, heq⟩ := Base.bind_ok_iff.mp hs
  cases heq
  refine spill_refill_chargeState (a := v.gas) (b := meter) (cost := cost) ?_ h
  rw [sstoreStateGas_eq, sstoreStateRefill_eq]; split <;> split <;> grind

/-- An SSTORE that completes moves the spill by its state charge and its refill. -/
private theorem spill_sstoreStep {v w : Evm fork StateGasMeter}
    -- The write leaves a running frame.
    (h : sstoreStep v = .ok w) (go : w.running = true) :
    -- The key and new value come from the stack before the write.
    ∃ k n rest, v.stack.val = k :: n :: rest ∧
      -- Read the original and current values before the step.
      let o := v.state.getStorageOriginal v.message.currentTarget (U256.toBeBytes k)
      let c := v.state.getStorage v.message.currentTarget (U256.toBeBytes k)
      -- The charge past the reservoir adds to the spill, and the refill repays it first.
      (w.gas.spill : Int) - v.gas.spill = ((sstoreStateGas fork o c n - v.gas.reservoir : Nat) :
        Int) - min (sstoreStateRefill fork o c n) v.gas.spill := by
  obtain ⟨-, k, e1, n, e2, h1, h2, -, h⟩ := sstoreStep_eq_ok h
  have c2 := (popWord_sameContext h1).trans (popWord_sameContext h2)
  have g2 := (gas_popWord h2).trans (gas_popWord h1)
  rcases h with ⟨e4, e5, st, h4, h5, -, -, rfl⟩ | ⟨e, -, rfl⟩
  · have eq := spill_sstore_meter h4 h5
    simp only [recordStorageRead, gas_accessStorageKey, g2, c2.state, c2.message] at eq
    exact ⟨k, n, _, by rw [(popWord_eq_ok h1).1, (popWord_eq_ok h2).1], eq⟩
  · cases go

/-- A logged step that is no call or creation moves the gas by its cost and the spill. -/
private theorem residual_eq_spill {v w : Evm fork StateGasMeter} {x y : StructLog}
    -- The first entry logs a step other than a call or creation.
    (logged : LoggedStep x v w) (plain : x.op ∉ messageOps)
    -- The second entry reports the gas of the running successor.
    (go : w.running = true) (gas : y.gas = w.gas.gasLeft) :
    -- The residual is the change of the spill.
    let d := (x.gas : Int) - y.gas - x.gasCost
    d = (w.gas.spill : Int) - v.gas.spill ∧
    -- Only a storage write can leave a residual.
    (x.op ≠ "SSTORE" → d = 0) ∧
    -- A write gives the residual of its state charge and its refill.
    (x.op = "SSTORE" → ∃ k n rest, v.stack.val = k :: n :: rest ∧
      let o := v.state.getStorageOriginal v.message.currentTarget (U256.toBeBytes k)
      let c := v.state.getStorage v.message.currentTarget (U256.toBeBytes k)
      d = ((sstoreStateGas fork o c n - v.gas.reservoir : Nat) : Int) -
        min (sstoreStateRefill fork o c n) v.gas.spill) := by
  obtain ⟨cost, le, op, f, hop, hf, hr⟩ := logged.plain plain
  have hx : x.gas = v.gas.gasLeft := logged.2.2.1
  have name := logged.2.2.2.2.2
  have hd : (x.gas : Int) - y.gas - x.gasCost = (w.gas.spill : Int) - v.gas.spill := by
    simp only [GasMeter.gasHeld, StateGasMeter.gasHeld] at cost le
    omega
  dsimp only
  rw [hd, name, hop, mnemonicOf]
  by_cases store : op = .sstore
  · subst op
    obtain rfl : f = sstoreStep := Option.some.inj hf.symm
    exact ⟨rfl, fun bad => absurd rfl bad, fun _ => spill_sstoreStep hr go⟩
  · rw [spill_of_ne_sstore hf hr go store, Int.sub_self]
    exact ⟨rfl, fun _ => rfl, fun eq => absurd (op_eq_sstore eq) store⟩

end Spill

/-- From Glamsterdam, between two entries at one depth, the gas also moves with the spill. -/
theorem traceRun_gas_spill
    -- Take the fork and the configuration of the trace.
    {fork : Fork} (config : TraceConfig)
    -- The fork is Glamsterdam or later.
    (late : fork ≥ .glamsterdam)
    -- Take the block environment, the block state and the inclusion data.
    {env : BlockEnvironment fork} {block : BlockState} {included : Included}
    -- Take the transaction, the precompiles and the lifted rules.
    {tx : Transaction} {precompiles : Address → Option Address} {lifted : LiftedRules}
    -- Take the output of the run and the logger at its end.
    {output : TransactionOutput} {tracer : Tracer}
    -- The traced run of the transaction gives the output and the logger `tracer`.
    (h : traceRun config env block included tx precompiles lifted = .ok (output, tracer)) :
    -- Record every event of the same run, including message ends, with no bound on the log.
    let Event := RunEvent fork StateGasMeter
    ∃ events : List Event,
      (runTransactionWith StateGasMeter (M := StateT (List Event) (Except EvmError))
        (fun e => modify (fun es : List Event => es ++ [e])) env block included tx precompiles
        lifted).run [] = .ok (output, events) ∧
      -- The logger skips frames with no code and the ends of messages.
      let steps := events.filter (fun e => countSteps e 0 == 1)
      -- Take two consecutive entries.
      ∀ (i : Nat) (x y : StructLog), tracer.logs[i]? = some x → tracer.logs[i + 1]? = some y →
        -- The two entries have the same depth.
        x.depth = y.depth →
        -- The first entry holds no error, as a failed step ends its frame.
        x.error = none →
        -- The first entry is no call and no creation, whose unused gas comes back to the frame.
        x.op ∉ ["CALL", "CALLCODE", "DELEGATECALL", "STATICCALL", "CREATE", "CREATE2"] →
        -- The steps at the two indices are the step of `v` to `w`, and a step of `w`.
        ∃ (v w : Evm fork StateGasMeter) (z : Except EvmError (StepResult fork StateGasMeter)),
          steps[i]? = some (.step v (.ok (.next w))) ∧ steps[i + 1]? = some (.step w z) ∧
          -- The frame `w` is the running successor of `v`.
          step fork v = .ok (.next w) ∧ w.running = true ∧
          -- The first entry names the opcode of `v` and logs the cost of its step.
          x.op = mnemonicOf fork (stepByte v) (stepOp v) ∧ x.gasCost = stepCost v (.ok (.next w)) ∧
          -- The entries log the execution gas left of the two frames.
          x.gas = v.gas.gasLeft ∧ y.gas = w.gas.gasLeft ∧
          -- The residual is the change of the state gas taken from the gas left.
          let d := (x.gas : Int) - y.gas - x.gasCost
          d = (w.gas.spill : Int) - v.gas.spill ∧
          -- Only a storage write can leave a residual.
          (x.op ≠ "SSTORE" → d = 0) ∧
          -- A write adds its state gas past the reservoir, minus the refill that repays the spill.
          (x.op = "SSTORE" → ∃ (k n : U256) (rest : List U256), v.stack.val = k :: n :: rest ∧
            let o := v.state.getStorageOriginal v.message.currentTarget (U256.toBeBytes k)
            let c := v.state.getStorage v.message.currentTarget (U256.toBeBytes k)
            d = ((sstoreStateGas fork o c n - v.gas.reservoir : Nat) : Int) -
              min (sstoreStateRefill fork o c n) v.gas.spill) := by
  unfold traceRun at h
  rw [processTransactionWith, withForkMeter, ite_eq_left late] at h
  obtain ⟨events, run, linked⟩ := runTransactionWith_linked config h
  refine ⟨events, run, fun i x y hx hy hd he hp => ?_⟩
  obtain ⟨v, w, z, hv, hw, logged, go, gas⟩ := linked.plain i x y hx hy hd he hp
  exact ⟨v, w, z, hv, hw, logged.2.1, go, logged.2.2.2.2.2, logged.2.2.2.1, logged.2.2.1, gas,
    residual_eq_spill logged hp go gas⟩

section Call

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- A call mnemonic on a step that sent a message identifies the call instruction it ran. -/
private theorem callInstruction_of_step_eq_child
    -- Take the frame, caller, message and continuation.
    {v caller : Evm fork Meter} {m resume}
    -- The step sends a message.
    (step : step fork v = .ok (.child caller m resume))
    -- The entry names a call.
    (name : mnemonicOf fork (stepByte v) (stepOp v) ∈
      ["CALL", "CALLCODE", "DELEGATECALL", "STATICCALL"]) :
    -- The decoded opcode selects the kind of call and that call gives the same result.
    ∃ op kind, stepOp v = some op ∧ callInstructionFor id fork op = some kind ∧
      callStep kind v = .ok (.child caller m resume) := by
  rcases step_eq_ok_iff.mp step with
    ⟨-, bad⟩ | ⟨pc, op, byte, ⟨_, _, -, -, bad⟩ | ⟨f, -, dispatch, run⟩⟩
  · cases bad
  · cases bad
  have decoded : stepOp v = some op := by simp [stepOp, pc, byte]
  rw [decoded, mnemonicOf] at name
  -- The creation branches have different names.
  simp only [messageInstruction, Option.orElse_eq_orElse, Option.orElse_eq_or,
    Option.or_eq_some_iff] at dispatch
  rcases dispatch with call | ⟨-, create⟩
  · refine ⟨op, ?_⟩
    cases op <;> simp only [callInstruction, callInstructionFor, reduceCtorEq] at call
    all_goals (try split at call) <;> cases call
    all_goals exact ⟨_, decoded, by simp [callInstructionFor, *], run⟩
  · cases op <;> simp only [createInstruction, reduceCtorEq] at create
    all_goals simp [opMnemonic] at name

/-- Both transaction meters charge execution gas exactly. -/
private structure CallMeter (fork : Fork) (Meter : Type) [GasMeter Meter] : Prop where
  start (gas reservoir : Nat) :
    GasMeter.gasLeft (GasMeter.start (Meter := Meter) gas reservoir) = gas
  execution {v w : Evm fork Meter} {n : Nat} : chargeGas v n = .ok w →
    GasMeter.gasHeld w.gas + n = GasMeter.gasHeld v.gas
  -- Only the meter from Glamsterdam can take a separate state charge in a call.
  state {v w : Evm fork Meter} {n : Nat} : fork ≥ .glamsterdam → chargeStateGas v n = .ok w →
    GasMeter.gasHeld w.gas = GasMeter.gasHeld v.gas

/-- Before Glamsterdam the plain meter takes no state charge. -/
private theorem early_callMeter (early : ¬fork ≥ .glamsterdam) : CallMeter fork Nat where
  start _ _ := rfl
  execution h := by
    obtain ⟨le, rfl⟩ := chargeGas_eq_ok_iff.mp h
    exact Nat.sub_add_cancel le
  state late := (early late).elim

/-- From Glamsterdam a state charge keeps the gas held by the meter. -/
private theorem late_callMeter : CallMeter fork StateGasMeter where
  start _ _ := rfl
  execution h := by
    obtain ⟨_, charge, rfl⟩ := chargeGas_eq_ok_iff_charge.mp h
    obtain ⟨le, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp charge
    simp only [GasMeter.gasHeld, StateGasMeter.gasHeld]
    omega
  state _ h := by
    obtain ⟨_, charge, charged⟩ := Base.bind_ok_iff.mp h
    cases charged
    exact StateGasMeter.budget_chargeState charge

/-- The execution gas paid for a call equals the extra price plus memory and the grant. -/
private theorem gasHeld_payCall
    -- Use the meter of this fork.
    (meter : CallMeter fork Meter)
    -- Take the call, memory cost, extra price, state charge and grant.
    {kind : CallKind} {call : CallOperands} {memory extra state grant : Nat}
    -- Take the frames before and after payment.
    {v w : Evm fork Meter}
    -- The payment passes the grant plus any stipend to the callee.
    (paid : payCall kind call memory extra state v =
      .ok (grant + (if call.value = 0 then 0 else GasCosts.CALL_STIPEND), w)) :
    -- The stipend adds no separate charge.
    GasMeter.gasHeld w.gas + (extra + memory + grant) = GasMeter.gasHeld v.gas := by
  rcases payCall_steps paid with ⟨⟨late, -⟩, _, _, first, second, third, gas⟩ | ⟨-, one, gas⟩
  · have price := meter.execution first
    have keep := meter.state late second
    have cap := meter.execution third
    rw [subCall_eq_cost_add_stipend] at gas
    omega
  · have price := meter.execution one
    simp only [messageCallGas, messageCallGasUsing] at price gas
    omega

/-- Recover the charges of the call that actually sent the message. -/
private theorem callStepWithCharges_of_callStep [LawfulGasMeter Meter]
    -- Take the meter of the fork and the frames on either side of the charge.
    (meter : CallMeter fork Meter) {v caller : Evm fork Meter} {kind m resume}
    -- The ordinary step sent this message.
    (step : callStep kind v = .ok (.child caller m resume)) :
    -- The charged step sends the same message, with the same caller and continuation.
    ∃ charge call popped,
      callStepWithCharges kind v = .ok (.child caller m resume, some charge) ∧
      -- Its operands determine the growth of memory.
      popCallOperands kind v = .ok (call, popped) ∧
      -- The stipend is 0 for a call with no value, and the call stipend otherwise.
      charge.stipend = (if call.value = 0 then 0 else GasCosts.CALL_STIPEND) ∧
      -- The message gets the grant plus the stipend.
      m.gas = charge.grantedGas + charge.stipend ∧
      -- The price includes the grant and all the execution charges.
      let growth := extendMemory popped.memory.size
        [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)]
      stepCost v (.ok (.child caller m resume)) =
        charge.targetAccess.cost + charge.delegateAccess.elim 0 (·.cost) +
          charge.newAccountExecutionGas + charge.valueCost + growth.cost + charge.grantedGas := by
  -- Dropping the record gives the ordinary call, so its result fixes the charged result.
  obtain ⟨⟨result, evidence⟩, charged, same⟩ :=
    Base.map_ok_iff.mp ((callStepWithCharges_fst kind v).trans step)
  change result = _ at same
  subst result
  cases evidence with
  | none =>
    obtain ⟨_, _, bad⟩ := callStepWithCharges_ok charged
    cases bad
  | some charge =>
    obtain ⟨call, popped, callee, accessed, paid, pop, delegation, target, delegate, value,
      account, -, stipend, -, -, payment, gas, -, -, sentFrom⟩ := callStepWithCharges_ok charged
    refine ⟨charge, call, popped, charged, pop, stipend, gas, ?_⟩
    -- Popping the operands and resolving the callee leave the meter unchanged.
    have sameGas : accessed.gas = v.gas := by
      rw [gas_accessDelegation delegation]
      simp only [recordAccountRead, gas_accessAddress]
      rw [popCallOperands_eq_ok pop]
    -- Draining the reservoir keeps the gas held, so its decrease is the execution price.
    rw [stipend] at payment
    have price := gasHeld_payCall meter payment
    rw [sameGas] at price
    have targeted : m.target.isNone = false := by
      cases h : m.target
      · exact absurd h (callStep_target_ne step)
      · rfl
    subst sentFrom
    simp only [stepCost, stepError, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      targeted, gas_callerFrame, LawfulGasMeter.gasHeld_drain, target, delegate, account, value]
    rw [← price, Nat.add_sub_cancel_left, callExtraGas, accessDelegation_accessCost delegation]
    split <;> rfl

/-- Prove a trace property with the exact charges and the linked events of the fork's meter. -/
private theorem traceRun_linked
    -- Take the trace inputs, output and logger.
    {config : TraceConfig} {env : BlockEnvironment fork} {block : BlockState}
    {included : Included} {tx : Transaction} {precompiles : Address → Option Address}
    {lifted : LiftedRules} {output : TransactionOutput} {tracer : Tracer}
    -- The transaction ran with the opcode logger.
    (h : traceRun config env block included tx precompiles lifted = .ok (output, tracer))
    -- The property can depend on the meter.
    {P : (M : Type) → [GasMeter M] → [LawfulGasMeter M] → Prop}
    -- It follows from the meter's charges and the record of this run.
    (prove : ∀ (M : Type) [GasMeter M] [LawfulGasMeter M], CallMeter fork M →
      ∀ events : List (RunEvent fork M),
      (runTransactionWith M (M := StateT (List (RunEvent fork M)) (Except EvmError))
        (fun e => modify (fun es => es ++ [e])) env block included tx precompiles lifted).run [] =
          .ok (output, events) →
      Linked tracer.logs (events.filter (fun e => countSteps e 0 == 1)) → P M) :
    -- It holds for the meter the transaction used.
    withForkMeter fork P := by
  rw [traceRun, processTransactionWith, withForkMeter] at h
  rw [withForkMeter]
  split
  · rename_i late
    rw [ite_eq_left late] at h
    obtain ⟨_, run, linked⟩ := runTransactionWith_linked config h
    exact prove _ late_callMeter _ run linked
  · rename_i early
    rw [ite_eq_right early] at h
    obtain ⟨_, run, linked⟩ := runTransactionWith_linked config h
    exact prove _ (early_callMeter early) _ run linked

/-- A call charges its grant and the first entry of its child shows the grant plus the stipend. -/
theorem traceRun_call_gas
    -- Take the trace configuration and the inputs of the transaction.
    (config : TraceConfig) {env : BlockEnvironment fork} {block : BlockState}
    {included : Included} {tx : Transaction} {precompiles : Address → Option Address}
    {lifted : LiftedRules}
    -- Take the output and the logger at the end of the trace.
    {output : TransactionOutput} {tracer : Tracer}
    -- The trace returns both.
    (h : traceRun config env block included tx precompiles lifted = .ok (output, tracer)) :
    -- Record every event of that transaction with the meter of the fork.
    withForkMeter fork fun M =>
      let Event := RunEvent fork M
      ∃ events : List Event,
        (runTransactionWith M (M := StateT (List Event) (Except EvmError))
          (fun e => modify (fun es : List Event => es ++ [e])) env block included tx precompiles
          lifted).run [] = .ok (output, events) ∧
        -- Only steps of frames with code count towards the log.
        let steps := events.filter (fun e => countSteps e 0 == 1)
        -- Both consecutive entries are in the log, even when the trace has a limit.
        ∀ (i : Nat) (x y : StructLog), tracer.logs[i]? = some x → tracer.logs[i + 1]? = some y →
          -- A call is followed by an entry one level deeper.
          x.op ∈ ["CALL", "CALLCODE", "DELEGATECALL", "STATICCALL"] → y.depth = x.depth + 1 →
          -- The step at the first index sends the message of the call.
          ∃ v caller m resume st sub z op kind charge call popped,
            steps[i]? = some (.step v (.ok (.child caller m resume))) ∧
            -- The next logged step starts that message, even if the step fails.
            let child := startFrame m st sub (GasMeter.start (Meter := M) m.gas m.reservoir)
            steps[i + 1]? = some (.step child z) ∧ step fork child = z ∧
            -- The opcode selects this kind of call at this fork.
            stepOp v = some op ∧ x.op = opMnemonic fork op ∧
            callInstructionFor id fork op = some kind ∧
            -- The ordinary and charged steps agree on the caller, message and continuation.
            step fork v = .ok (.child caller m resume) ∧
            callStepWithCharges kind v = .ok (.child caller m resume, some charge) ∧
            -- The parent entry shows the gas before the call.
            x.gas = GasMeter.gasLeft v.gas ∧
            -- The child starts with the grant plus any stipend.
            y.gas = m.gas ∧ m.gas = charge.grantedGas + charge.stipend ∧
            -- The operands give the growth of memory for input and output.
            popCallOperands kind v = .ok (call, popped) ∧
            -- The stipend is 0 for a call with no value, and the call stipend otherwise.
            charge.stipend = (if call.value = 0 then 0 else GasCosts.CALL_STIPEND) ∧
            let growth := extendMemory popped.memory.size
              [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)]
            -- The execution cost adds the grant once, with no separate stipend or state charge.
            x.gasCost = charge.targetAccess.cost + charge.delegateAccess.elim 0 (·.cost) +
              charge.newAccountExecutionGas + charge.valueCost + growth.cost +
              charge.grantedGas := by
  apply traceRun_linked h
  intro M inst lawful meter events run linked
  refine ⟨events, run, fun i x y hx hy name depth => ?_⟩
  obtain ⟨w, z, second, ran, -, code, level, gas, prev⟩ := linked i x y hx hy
  -- A rise in depth rules out a direct step and a return to the caller.
  obtain ⟨⟨-, -, start, v, caller, resume, first, step, opName, left, cost⟩, st, sub, frame⟩ :=
    (prev.2 code).2 (by omega)
  obtain ⟨op, kind, decoded, dispatch, callStep⟩ :=
    callInstruction_of_step_eq_child step (opName ▸ name)
  obtain ⟨charge, call, popped, charged, pop, stipend, grant, price⟩ :=
    callStepWithCharges_of_callStep meter callStep
  rw [decoded, mnemonicOf] at opName
  rw [start, meter.start] at gas
  rw [start] at frame
  rw [frame] at second ran
  exact ⟨v, caller, w.message, resume, st, sub, z, op, kind, charge, call, popped,
    first, second, ran, decoded, opName, dispatch, step, charged, left, gas, grant, pop,
    stipend, cost.trans price⟩

end Call

end EthLib.Execution.Rpc
