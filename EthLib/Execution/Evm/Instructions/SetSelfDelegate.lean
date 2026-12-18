module

public import EthLib.Execution.Evm.Delegation
public import EthLib.Execution.Evm.Instructions.AccountData
public import EthLib.Execution.Evm.Measure

/-!
# `Evm.Instructions.SetSelfDelegate`

SETSELFDELEGATE: delegate the current account and disable its ECDSA key, from Hegotá.

The account must hold a delegation indicator, of EIP-7702 or EIP-7851, unless it is being created.

The new indicator is pending: the end of the top-level frame writes it, or the creation deposits it.

Until then, every frame and every call sees the code that an existing account held before.

The instruction ends its frame, as RETURN with no output does.

That is [EIP-7851][eip7851], with the fork of [hegota-devnet-0][devnet].

[eip7851]: https://github.com/ethereum/EIPs/blob/870c91f28b184b0d2202b796a16a3b32ec56d355/EIPS/eip-7851.md#setselfdelegate
[devnet]: https://notes.ethereum.org/@ethpandaops/hegota-devnet-0
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256 toAddressMasked)
open EthLib.Execution.State (TransactionState)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The state once SETSELFDELEGATE records `delegate` for `authority`.

The state keeps the indicator under its hash, and records that hash as pending. -/
def selfDelegateState (state : TransactionState) (authority delegate : Address) :
    TransactionState :=
  (state.storeCode (ecdsaDisabledIndicator delegate)).setPendingCode authority
    (Cryptography.Hash.Keccak.keccak256 (ecdsaDisabledIndicator delegate))

/-- Whether `indicator` differs from the pending indicator of `authority`, or from its code.

The code counts only when no indicator is pending.

The state keeps a pending indicator by its Keccak-256 hash, so that case compares hashes. -/
def selfDelegateChanges (state : TransactionState) (authority : Address)
    (code indicator : ByteArray) : Bool :=
  match state.pendingCode[authority]? with
  | some codeHash => codeHash != Cryptography.Hash.Keccak.keccak256 indicator
  | none => code != indicator

/-- The price of SETSELFDELEGATE beyond the access: the write, when the indicator changes. -/
def selfDelegateWriteGas (state : TransactionState) (authority : Address)
    (code indicator : ByteArray) : Nat :=
  if selfDelegateChanges state authority code indicator then SETSELFDELEGATE_WRITE_GAS else 0

/-- SETSELFDELEGATE: pop a delegate, record its indicator of EIP-7851, then end the frame.

The recorded indicator replaces any earlier one, and a revert of the frame undoes it.

It halts in a static frame and for the zero delegate.

It halts for an account with no indicator too, unless the account is being created. -/
def setselfdelegateStep (fork : Fork) (evm : Evm fork Meter) :
    Except EvmError (Evm fork Meter) := do
  -- A static frame halts, before the pop.
  if evm.message.isStatic then throw .writeInStaticContext
  -- The delegate is the low 160 bits of the word.
  let (word, evm) ← popWord evm
  let delegate := toAddressMasked word
  -- `SETSELFDELEGATE_ACCESS_GAS`, for each attempt.
  let evm ← chargeGas evm SETSELFDELEGATE_ACCESS_GAS
  -- The authority is the current account, and its code is the raw code in the state.
  let authority := evm.message.currentTarget
  let code ← (evm.state.getAccountCode authority).mapError .state
  -- Code that is no delegation indicator halts: a contract or an empty account.
  --
  -- An account that is being created has empty code, and does not halt.
  if !(evm.message.creating && code.isEmpty) && !isDelegation fork code then
    throw .selfDelegateWithoutDelegation
  -- The zero delegate halts.
  else if delegate = NULL_ADDRESS then throw .selfDelegateToZero
  else
    -- `SETSELFDELEGATE_WRITE_GAS` when the indicator differs from the pending one, or the code.
    --
    -- An account that is being created pays it with the deposit of its code instead.
    let indicator := ecdsaDisabledIndicator delegate
    let write := if evm.message.creating then 0 else
      selfDelegateWriteGas evm.state authority code indicator
    let evm ← chargeGas evm write
    -- `0xef0101 || delegate_address` becomes the pending indicator of the authority.
    --
    -- The state keeps its code at once, under its hash, for its write or its deposit.
    let state := selfDelegateState evm.state authority delegate
    -- The frame ends successfully with empty return data, as RETURN with a zero-length region.
    return { evm with state, output := .empty, running := false }

/-- The instruction of SETSELFDELEGATE at fork `fork`, and none for any other opcode. -/
def setselfdelegateOpStep (fork : Fork) :
    Op → Option (Evm fork Meter → Except EvmError (Evm fork Meter))
  | .setselfdelegate => some (setselfdelegateStep fork)
  | _ => none

/-- A SETSELFDELEGATE that does not halt ends its frame, so it lowers the measure. -/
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
  obtain ⟨code, -, h⟩ := Base.bind_ok_iff.mp h
  -- Code that is no indicator halts, and so does the zero delegate.
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  -- The pop and the charges hold no more gas, and the frame stops.
  have paid := ((popWord_pays h1).trans (chargeGas_pays h2)).trans (chargeGas_pays h3)
  exact measure_lt_of_stop (by have := paid.gasHeld; dsimp only; omega) rfl running

end EthLib.Execution.Evm
