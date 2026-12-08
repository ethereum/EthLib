module

public import EthLib.Execution.Evm.Delegation
public import EthLib.Execution.Evm.Delegation
public import EthLib.Execution.Evm.Instructions.AccountData
public import EthLib.Execution.Evm.Measure
public import EthLib.Execution.SystemContracts

/-!
# `Evm.Instructions.SetCodeFrom`

SETCODEFROM: record the code hash of a source account for the current account, from Hegotá.

The hash is pending: the end of the top-level frame writes it, or the end of the creation.

Until then, every frame and every call runs the code that the account held before.

Only a frame that runs the own code of its account may record a hash for it.

That is [EIP-8298][eip8298], in the version that bogota-devnet-3 adopts.

[eip8298]: https://github.com/ethereum/EIPs/blob/06f4e92ed06a8a123e39df4e437119583b621e86/EIPS/eip-8298.md#setcodefrom
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256 toAddressMasked)
open EthLib.Execution.State (EMPTY_CODE_HASH)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- Whether an account is a valid source for SETCODEFROM, in the state of the frame.

It must exist, hold code, not start that code with `0xef`, and not be created in the transaction.

An account counts as created when the state says so or the transaction environment does.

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
    --
    -- EIP-8298 defines that as the accounts that EIP-6780 would let SELFDESTRUCT delete.
    --
    -- Created here means created by a creation in the transaction (choice).
    --
    -- From Hegotá SELFDESTRUCT deletes nothing, so the EIP-6780 wording alone would name none.
    --
    -- From Hegotá, a system call also counts what the earlier calls at its position created.
    return code[0]? ≠ some 0xef && source ∉ evm.state.createdAccounts &&
      source ∉ evm.message.txEnv.createdEarlier

/-- Whether the frame runs the own code of its current account, which SETCODEFROM requires.

An account with no code owns its init code, which only its creation frame runs.

An account with a delegation indicator owns the code of the account that the indicator names.

Any other account owns the code it holds.

Code is compared by hash, so the frame may have loaded it from any account.

The check reads the code of the current account, so it fails when the state lacks it.

It gives the frame with the read of a delegate, which the block access list records. -/
def runsOwnCode (evm : Evm fork Meter) : Except EvmError (Bool × Evm fork Meter) := do
  let account := evm.state.getAccount evm.message.currentTarget
  -- An account with no code adopts only in its creation frame, the one frame with no code address.
  if account.codeHash = EMPTY_CODE_HASH then return (evm.message.codeAddress.isNone, evm)
  let code ← (evm.state.getCode account.codeHash).mapError .state
  -- The hash of the code that the frame loaded.
  let digest : Base.Hash32 := Cryptography.Hash.Keccak.keccak256 evm.code
  match delegatedAddress code with
  | some delegate =>
    -- EIP-7928: the check reads the delegate.
    --
    -- The call that resolved the delegation has already recorded that read, by EIP-8298.
    let evm := recordAccountRead evm delegate
    -- The own code of a delegated account is the code of its delegate.
    return (decide (digest = (evm.state.getAccount delegate).codeHash), evm)
  -- The own code of any other account is the code it holds.
  | none => return (decide (digest = account.codeHash), evm)

/-- Whether the frame runs the own code of its current account, which SETCODEFROM requires.

An account with no code owns its init code, which only its creation frame runs.

An account with a delegation indicator owns the code of the account that the indicator names.

Any other account owns the code it holds.

Code is compared by hash, so the frame may have loaded it from any account.

The check reads the code of the current account, so it fails when the state lacks it. -/
def runsOwnCode (evm : Evm fork Meter) : Except EvmError Bool := do
  let account := evm.state.getAccount evm.message.currentTarget
  -- An account with no code adopts only in its creation frame, the one frame with no code address.
  if account.codeHash = EMPTY_CODE_HASH then return evm.message.codeAddress.isNone
  let code ← (evm.state.getCode account.codeHash).mapError .state
  -- The own code of a delegated account is the code of its delegate, by hash.
  let ownHash := match delegatedAddress code with
    | some delegate => (evm.state.getAccount delegate).codeHash
    | none => account.codeHash
  -- The code that the frame loaded must have that hash.
  return Cryptography.Hash.Keccak.keccak256 evm.code = ownHash

/-- SETCODEFROM: pop a source, then record its code hash for the current account if it is valid.

It pushes 1 for a valid source and 0 for any other.

The recorded hash replaces any earlier one, and a revert of the frame undoes it.

It fails before the pop in a static frame, in the frame of a system contract, and in a frame that
does not run the own code of its account. -/
def setcodefromStep (fork : Fork) (evm : Evm fork Meter) : Except EvmError (Evm fork Meter) := do
  -- A static frame halts, before the pop.
  if evm.message.isStatic then throw .writeInStaticContext
  -- The frame of a system contract halts too, before the pop.
  if Blocks.isSystemContract fork evm.message.currentTarget then
    throw .codeChangeInSystemContract
  -- So does a frame that runs other code than the own code of its account.
  unless (← runsOwnCode evm) do throw .codeChangeInDelegatedContext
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
    -- `SETCODEFROM_WRITE_GAS`, by EIP-8038, when the hash changes what the write would set.
    --
    -- That is the pending code hash of the account if it has one, and else its code hash.
    let replaced := evm.state.pendingCode.getD current (evm.state.getAccount current).codeHash
    let evm ← if replaced ≠ codeHash then chargeGas evm ACCOUNT_WRITE else pure evm
    -- The hash becomes the pending code hash of the account, even when it changes nothing.
    let evm := { evm with state := evm.state.setPendingCode current codeHash }
    let evm ← pushWord evm 1
    return advance evm

/-- The instruction of SETCODEFROM at fork `fork`, and none for any other opcode. -/
def setcodefromOpStep (fork : Fork) :
    Op → Option (Evm fork Meter → Except EvmError (Evm fork Meter))
  | .setcodefrom => some (setcodefromStep fork)
  | _ => none

omit [GasMeter Meter] in
/-- The check of the own code gives the frame, or the frame with the read of one account. -/
theorem runsOwnCode_frame {evm after : Evm fork Meter} {own : Bool}
    (h : runsOwnCode evm = .ok (own, after)) :
    after = evm ∨ ∃ delegate, after = recordAccountRead evm delegate := by
  unfold runsOwnCode at h
  dsimp only at h
  split at h
  · cases h
    exact .inl rfl
  obtain ⟨code, -, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · cases h
    exact .inr ⟨_, rfl⟩
  · cases h
    exact .inl rfl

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
  -- A frame that does not run the own code of its account halts.
  obtain ⟨⟨own, e1'⟩, ho, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  -- A halt from here on leaves no gas.
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  rotate_left
  · simp only [id, measure_exceptionalHalt]
    simp [measure, running]
  -- The refusal throws, which the halt above covers.
  split at h
  rotate_left
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  -- The check of the own code keeps the gas and the running flag.
  have p1 : Pays 0 e1 e1' := by
    rcases runsOwnCode_frame ho with rfl | ⟨d, rfl⟩
    · exact Pays.of_eq rfl rfl
    · exact recordAccountRead_pays _ d
  obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
  -- The pop, the access and the charge for the source pay at least 1 gas.
  have paid : Pays 1 evm (recordAccountRead e2 (Base.toAddressMasked word)) :=
    (((((popWord_pays h1).trans p1).trans (accessAddress_pays _ _)).trans (chargeGas_pays h2)).trans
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
      -- The write charge, if any, pays more.
      --
      -- The record of the pending code hash keeps the gas and the running flag.
      split at h
      · obtain ⟨e7, h7, h⟩ := Base.bind_ok_iff.mp h
        obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
        cases h
        have q := pushWord_pays h6
        have p6 := (p4.trans (chargeGas_pays h7)).trans ((Pays.of_eq (by rfl) (by rfl)).trans q)
        exact ((p6.mono (m := 1) (by omega)).congr rfl rfl).measure_lt running
      · obtain ⟨e7, h7, h⟩ := Base.bind_ok_iff.mp h
        cases h7
        obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
        cases h
        have q := pushWord_pays h6
        have p6 := p4.trans ((Pays.of_eq (by rfl) (by rfl)).trans q)
        exact ((p6.mono (m := 1) (by omega)).congr rfl rfl).measure_lt running
  · simp only [id, measure_exceptionalHalt]
    simp [measure, running]

end EthLib.Execution.Evm
