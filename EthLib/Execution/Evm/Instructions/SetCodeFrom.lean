module

public import EthLib.Execution.Evm.Instructions.AccountData
public import EthLib.Execution.Evm.Measure
public import EthLib.Execution.SystemContracts

/-!
# `Evm.Instructions.SetCodeFrom`

SETCODEFROM: give the current account the code hash of a source account, from Hegotá.

The frame goes on running the code it loaded, while later calls run the adopted code.

[EIP-8298][eip8298] adds the instruction, in the version that writes the code hash at once.

Its version [`06f4e92e`][eip8298-deferred] defers the write, and bogota-devnet-3 adopts it.

[eip8298]: https://github.com/ethereum/EIPs/blob/f4a9f9655ee88ed923ceac6cb6271820477e11c5/EIPS/eip-8298.md#setcodefrom
[eip8298-deferred]: https://github.com/ethereum/EIPs/blob/06f4e92ed06a8a123e39df4e437119583b621e86/EIPS/eip-8298.md
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256 toAddressMasked)
open EthLib.Execution.State (EMPTY_CODE_HASH)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- Whether an account is a valid source for SETCODEFROM, in the state of the frame.

It must exist, hold code, not start that code with `0xef`, and not be created in the transaction.

The check reads the code, so it fails when the state lacks it. -/
def validSource (evm : Evm fork Meter) (source : Address) : Except EvmError Bool := do
  match evm.state.getAccountOptional source with
  -- The source account must exist in the state.
  | none => return false
  | some account =>
    -- The code hash of the source must differ from the empty one.
    if account.codeHash = EMPTY_CODE_HASH then return false
    -- The code of the source, which a nonempty code hash names, must not start with `0xef`.
    let code ← (evm.state.getCode account.codeHash).mapError .state
    -- The source must not be created in the current transaction.
    return code[0]? ≠ some 0xef && source ∉ evm.state.createdAccounts

/-- SETCODEFROM: pop a source, then give the current account its code hash if it is valid.

It pushes 1 for a valid source and 0 for any other.

It fails in a static frame, and in the frame of a system contract, before the pop. -/
def setcodefromStep (fork : Fork) (evm : Evm fork Meter) : Except EvmError (Evm fork Meter) := do
  -- A static frame halts, before the pop.
  if evm.message.isStatic then throw .writeInStaticContext
  -- The frame of a system contract halts too, before the pop.
  if Blocks.isSystemContract fork evm.message.currentTarget then
    throw .codeChangeInSystemContract
  let (word, evm) ← popWord evm
  -- The source is the low 160 bits of the word.
  let source := toAddressMasked word
  -- `SETCODEFROM_SOURCE_GAS`: a cold or warm access to the source, then a warm access for its code.
  --
  -- The source joins the accessed addresses whether or not it is valid.
  let (cold, evm) := accessAddress evm source
  let evm ← chargeGas evm (externalBaseCost fork cold)
  -- The read of the source, which the block access list records once paid.
  let evm := recordAccountRead evm source
  keepReads evm id do
    if !(← validSource evm source) then
      -- An invalid source changes nothing, and pushes 0.
      let evm ← pushWord evm 0
      return advance evm
    -- `SETCODEFROM_CURRENT_ACCESS_GAS`: a warm access to the current account.
    let evm ← chargeGas evm WARM_ACCESS
    let current := evm.message.currentTarget
    let evm := recordAccountRead evm current
    let codeHash := (evm.state.getAccount source).codeHash
    -- `SETCODEFROM_WRITE_GAS`: the write of a code hash that changes, by EIP-8038.
    let evm ← if (evm.state.getAccount current).codeHash ≠ codeHash then do
        let evm ← chargeGas evm ACCOUNT_WRITE
        -- The code hash is written at once, and a revert undoes it.
        let state ← (evm.state.adoptCode fork current codeHash).mapError .state
        pure { evm with state }
      else pure evm
    let evm ← pushWord evm 1
    return advance evm

/-- The instruction of SETCODEFROM at fork `fork`, and none for any other opcode. -/
def setcodefromOpStep (fork : Fork) :
    Op → Option (Evm fork Meter → Except EvmError (Evm fork Meter))
  | .setcodefrom => some (setcodefromStep fork)
  | _ => none

/-- A successful SETCODEFROM pays at least 1 gas, or halts, so it lowers the measure. -/
theorem setcodefromOpStep_measure_lt [LawfulGasMeter Meter] {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hf : setcodefromOpStep fork op = some f) (h : f evm = .ok after)
    (running : evm.running = true) : measure after < measure evm := by
  cases op <;> simp only [setcodefromOpStep, Option.some.injEq, reduceCtorEq] at hf
  subst hf
  unfold setcodefromStep at h
  -- A static frame and the frame of a system contract halt.
  by_cases hs : evm.message.isStatic = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at h
    cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at h
  by_cases hc : Blocks.isSystemContract fork evm.message.currentTarget = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
  obtain ⟨⟨word, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
  -- The pop, the access and the charge for the source pay at least 1 gas.
  have paid : Pays 1 evm (recordAccountRead e2 (Base.toAddressMasked word)) :=
    ((((popWord_pays h1).trans (accessAddress_pays _ _)).trans (chargeGas_pays h2)).trans
      (recordAccountRead_pays _ _)).mono (m := 1)
      (by simp only [Nat.zero_add, Nat.add_zero]; exact one_le_externalBaseCost _ _)
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨valid, -, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact ((paid.trans (pushWord_pays h3)).congr rfl rfl).measure_lt running
    · obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
      have p4 := (paid.trans (chargeGas_pays h4)).trans
        (recordAccountRead_pays _ e4.message.currentTarget)
      split at h
      · -- The write of the code hash pays more and keeps the running flag.
        obtain ⟨e7, h7, h⟩ := Base.bind_ok_iff.mp h
        obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
        obtain ⟨e8, h8, h⟩ := Base.bind_ok_iff.mp h
        have g8 : e8.gas = e7.gas ∧ e8.running = e7.running := by
          cases h8
          exact ⟨rfl, rfl⟩
        obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
        cases h
        have p7 := ((p4.trans (chargeGas_pays h7)).congr g8.1 g8.2).trans (pushWord_pays h6)
        exact ((p7.mono (m := 1) (by omega)).congr rfl rfl).measure_lt running
      · obtain ⟨e8, h8, h⟩ := Base.bind_ok_iff.mp h
        cases h8
        obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
        cases h
        exact (((p4.trans (pushWord_pays h6)).mono (m := 1) (by omega)).congr rfl rfl).measure_lt
          running
  · simp only [id, measure_exceptionalHalt]
    simp [measure, running]

end EthLib.Execution.Evm
