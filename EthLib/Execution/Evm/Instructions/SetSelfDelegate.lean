module

public import EthLib.Execution.Evm.Delegation
public import EthLib.Execution.Evm.Instructions.AccountData
public import EthLib.Execution.Evm.Measure

/-!
# `Evm.Instructions.SetSelfDelegate`

SETSELFDELEGATE: delegate the current account and disable its ECDSA key, from Hegotá.

The account must already hold a delegation indicator, of EIP-7702 or of EIP-7851.

The new indicator is pending: the end of the top-level frame writes it.

Until then, every frame and every call sees the code that the account held before.

That is [EIP-7851][eip7851], with the byte and the fork of [hegota-devnet-0][devnet].

[eip7851]: https://github.com/ethereum/EIPs/blob/2531ce094ea203db1999382143aa12b081b524e1/EIPS/eip-7851.md#setselfdelegate
[devnet]: https://notes.ethereum.org/@ethpandaops/hegota-devnet-0
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256 toAddressMasked)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- SETSELFDELEGATE: pop a delegate, then record its indicator of EIP-7851 for the current account.

It pushes 0 for the zero address, with no change, and 1 once it records.

The recorded indicator replaces any earlier one, and a revert of the frame undoes it.

It halts before the pop in a static frame.

It halts after the charge when the raw code of the current account is no delegation indicator. -/
def setselfdelegateStep (fork : Fork) (evm : Evm fork Meter) :
    Except EvmError (Evm fork Meter) := do
  -- A static frame halts, before the pop.
  if evm.message.isStatic then throw .writeInStaticContext
  -- The delegate is the low 160 bits of the word.
  let (word, evm) ← popWord evm
  let delegate := toAddressMasked word
  -- `SETSELFDELEGATE_GAS`, for each attempt.
  let evm ← chargeGas evm OPCODE_SETSELFDELEGATE
  -- The authority is the current account, and its code is the raw code in the state.
  let authority := evm.message.currentTarget
  let code ← accountCode evm authority
  -- Code that is no delegation indicator halts: a contract, an empty account, a creation.
  if !isDelegation fork code then throw .selfDelegateWithoutDelegation
  -- Step 1: the zero address pushes 0 and changes nothing.
  else if delegate = NULL_ADDRESS then
    let evm ← pushWord evm 0
    return advance evm
  -- Step 2: `0xef0101 || delegate_address` becomes the pending indicator of the authority.
  --
  -- The state keeps its code at once, under its hash, for the write at the end of the frame.
  else
    let indicator := ecdsaDisabledIndicator delegate
    let state := (evm.state.storeCode indicator).setPendingCode authority
      (Cryptography.Hash.Keccak.keccak256 indicator)
    let evm ← pushWord { evm with state } 1
    return advance evm

/-- The instruction of SETSELFDELEGATE at fork `fork`, and none for any other opcode. -/
def setselfdelegateOpStep (fork : Fork) :
    Op → Option (Evm fork Meter → Except EvmError (Evm fork Meter))
  | .setselfdelegate => some (setselfdelegateStep fork)
  | _ => none

/-- A SETSELFDELEGATE that does not halt pays its 9500 gas, so it lowers the measure. -/
theorem setselfdelegateOpStep_measure_lt [LawfulGasMeter Meter] {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hf : setselfdelegateOpStep fork op = some f) (h : f evm = .ok after)
    (running : evm.running = true) : measure after < measure evm := by
  cases op <;> simp only [setselfdelegateOpStep, Option.some.injEq, reduceCtorEq] at hf
  subst hf
  unfold setselfdelegateStep at h
  -- A static frame halts.
  by_cases hs : evm.message.isStatic = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at h
    cases h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at h
  obtain ⟨⟨word, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
  -- The pop and the charge pay at least 1 gas.
  have paid : Pays 1 evm e2 :=
    ((popWord_pays h1).trans (chargeGas_pays h2)).mono (m := 1)
      (by simp only [OPCODE_SETSELFDELEGATE, Nat.zero_add]; omega)
  obtain ⟨code, -, h⟩ := Base.bind_ok_iff.mp h
  -- Code that is no indicator halts.
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact ((paid.trans (pushWord_pays h3)).congr rfl rfl).measure_lt running
  · obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact ((paid.trans ((Pays.of_eq (by rfl) (by rfl)).trans (pushWord_pays h3))).congr rfl
      rfl).measure_lt running

end EthLib.Execution.Evm
