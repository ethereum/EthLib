module

public import EthLib.Execution.Evm.Interpreter
public import EthLib.Execution.Evm.Machine.JumpDest
public import EthLib.Execution.Evm.Precompiles.Table
public import EthLib.Execution.Evm.TransferLog

/-!
# `Evm.Call.MessageCall`

The execution of a message: move its value, then run its code or a precompile.

The section Message Call of the Yellow Paper, Shanghai version, defines the execution of a message.

Its section Contract Creation defines the creation.

Source: [`Paper.tex` at `efc5f9a`][yp] of the Yellow Paper.

[EIP-2][eip2], [EIP-161][eip161], [EIP-170][eip170] and [EIP-3541][eip3541] change the creation.

[EIP-7708][eip7708] adds the transfer log of a move of value.

[EIP-8151][eip8151] makes ECRECOVER read the code of the account that signed, from Hegotá.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[eip2]: https://eips.ethereum.org/EIPS/eip-2#specification
[eip161]: https://eips.ethereum.org/EIPS/eip-161#specification
[eip170]: https://eips.ethereum.org/EIPS/eip-170#specification
[eip3541]: https://eips.ethereum.org/EIPS/eip-3541#specification
[eip7708]: https://eips.ethereum.org/EIPS/eip-7708#specification
[eip8151]: https://github.com/ethereum/EIPs/blob/e2fad38cfe2d441614fbb3c7eaedce2f661b1886/EIPS/eip-8151.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (TransactionState)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The substate that a message starts from: no log and no refund.

It keeps the accesses so far, and the accounts that its callers will delete.

Before London, SELFDESTRUCT gives a refund only for an account outside that set. -/
def Substate.child (substate : Substate) : Substate :=
  { Substate.empty with
    accountsToDelete := substate.accountsToDelete
    accessedAddresses := substate.accessedAddresses
    accessedStorageKeys := substate.accessedStorageKeys
    -- EIP-8141: the approval context and the records of a frame transaction pass to the child.
    frame := substate.frame }

/-- The frame of a message at its start, with the state, the substate and the meter it starts from.

A message starts with a new meter, but the first frame of a transaction may have paid already. -/
def startFrame (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : Meter) : Evm fork Meter where
  pc := 0
  stack := .empty
  memory := .empty
  code := message.code
  validJumpDestinations := validJumpDestinations message.code
  -- A message starts with the reservoir that its caller passes on.
  gas := meter
  running := true
  message := message
  output := .empty
  returnData := .empty
  state := state
  substate := substate
  error := none

/-- The frame of ECRECOVER after it checks the code of the account that signed, from Hegotá.

The frame pays for the access to the account and for its code, then reads the code.

It keeps the address as its output only when that code is empty or a delegation indicator.

[EIP-8151][eip8151] adds the check.

[eip8151]: https://github.com/ethereum/EIPs/blob/e2fad38cfe2d441614fbb3c7eaedce2f661b1886/EIPS/eip-8151.md#modified-ecrecover-behavior
-/
def checkSignerCode (signer : Address) (evm : Evm fork Meter) : Except EvmError (Evm fork Meter) :=
  -- Step 3: cold or warm comes from the accessed addresses, before the account is read.
  let access := accessAddress evm signer
  -- Steps 3 and 4: a cold or warm access, then a warm access for the code.
  --
  -- Without that gas the frame halts, with no access and no read.
  match chargeGas access.2 (externalBaseCost fork access.1) with
  | .error e => .ok (exceptionalHalt evm e)
  | .ok paid => do
    -- Step 5: the read of the account, which the block access list records once paid.
    let paid := recordAccountRead paid signer
    -- Step 5: the raw code of the account, with no delegation followed.
    let code ← accountCode paid signer
    -- Steps 6 and 7: the address stays only for empty code or a delegation indicator.
    if code.isEmpty || isValidDelegation code then return paid
    else return { paid with output := .empty }

/-- The frame after the precompile at `address` runs on the call data, or none for no precompile.

A precompile that succeeds charges its price and gives its output.

From Hegotá, ECRECOVER then checks the code of the account that signed.

That check may cost more and empty the output.

A precompile that fails halts the frame exceptionally.

The run fails only with an error that aborts the whole execution. -/
def runPrecompile (fork : Fork) (address : Nat) (evm : Evm fork Meter) :
    Except EvmError (Option (Evm fork Meter)) :=
  -- The precompile at the code address runs on the call data.
  --
  -- The price is charged after the run; either failure halts the frame exceptionally.
  match Precompiles.run fork address evm.message.data (GasMeter.gasLeft evm.gas) with
  | none => .ok none
  | some (.error _) => .ok (some (exceptionalHalt evm (.precompile address)))
  | some (.ok output) =>
    match GasMeter.charge evm.gas ((Precompiles.price fork address evm.message.data).getD 0) with
    | .error e => .ok (some (exceptionalHalt evm e))
    | .ok gas =>
      let evm := { evm with gas := gas, output := output, running := false }
      -- EIP-8151, from Hegotá: ECRECOVER then checks the code of the account that signed.
      --
      -- A failed recovery gives no address, and its frame is done.
      if fork ≥ .hegota ∧ address = 0x01 then
        match Precompiles.Ecrecover.outputSigner output with
        | some signer => some <$> checkSignerCode signer evm
        | none => .ok (some evm)
      else .ok (some evm)

/-- A check of the code of the account that signed halts, or pays and records the read. -/
theorem checkSignerCode_eq_ok {signer : Address} {evm after : Evm fork Meter}
    (h : checkSignerCode signer evm = .ok after) :
    (∃ e, GasMeter.charge evm.gas (externalBaseCost fork (accessAddress evm signer).1) =
      .error e ∧ after = exceptionalHalt evm e) ∨ ∃ gas accessed output,
      GasMeter.charge evm.gas (externalBaseCost fork (accessAddress evm signer).1) = .ok gas ∧
      after =
        { evm with
          gas := gas, output := output, state := evm.state.recordAccountRead signer
          substate := { evm.substate with accessedAddresses := accessed } } := by
  have hcost : (accessAddress evm signer).2.gas = evm.gas := by
    unfold accessAddress
    split <;> rfl
  unfold checkSignerCode at h
  dsimp only at h
  split at h
  · rename_i e he
    cases h
    refine .inl ⟨e, ?_, rfl⟩
    unfold chargeGas at he
    rw [hcost] at he
    revert he
    cases GasMeter.charge evm.gas (externalBaseCost fork (accessAddress evm signer).1) <;>
      simp [bind, Except.bind, pure, Except.pure]
  · rename_i paid hc
    obtain ⟨code, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨gas, hg, hp⟩ := Base.bind_ok_iff.mp hc
    cases hp
    rw [hcost] at hg
    refine .inr ⟨gas, (accessAddress evm signer).2.substate.accessedAddresses, ?_, hg, ?_⟩
    · exact if code.isEmpty || isValidDelegation code then evm.output else .empty
    · have hs : (accessAddress evm signer).2 = { evm with substate := { evm.substate with
          accessedAddresses := (accessAddress evm signer).2.substate.accessedAddresses } } := by
        unfold accessAddress
        split <;> rfl
      split at h <;> rename_i hd <;> cases h <;> rw [hs] <;> simp [hd, recordAccountRead]

/-- The check of the code of the account that signed ends with no more gas than its frame. -/
theorem gasHeld_checkSignerCode_le [LawfulGasMeter Meter] {signer : Address}
    {evm after : Evm fork Meter} (h : checkSignerCode signer evm = .ok after) :
    GasMeter.gasHeld after.gas ≤ GasMeter.gasHeld evm.gas := by
  rcases checkSignerCode_eq_ok h with ⟨e, -, rfl⟩ | ⟨gas, _, _, hc, rfl⟩
  · simp only [exceptionalHalt, LawfulGasMeter.gasHeld_exhaust]
    exact Nat.zero_le _
  · exact Nat.le_trans (Nat.le_add_right _ _) (LawfulGasMeter.gasHeld_charge hc)

/-- A precompile that runs halts, or pays its price and gives its output.

From Hegotá, ECRECOVER then checks the code of the account that signed. -/
theorem runPrecompile_eq_ok {address : Nat} {evm after : Evm fork Meter}
    (h : runPrecompile fork address evm = .ok (some after)) :
    (∃ e, after = exceptionalHalt evm e) ∨ ∃ gas output,
      GasMeter.charge evm.gas ((Precompiles.price fork address evm.message.data).getD 0) =
        .ok gas ∧
      (after = { evm with gas := gas, output := output, running := false } ∨
        ∃ signer, fork ≥ .hegota ∧ address = 0x01 ∧
          Precompiles.Ecrecover.outputSigner output = some signer ∧
          checkSignerCode signer { evm with gas := gas, output := output, running := false } =
            .ok after) := by
  unfold runPrecompile at h
  split at h
  · cases h
  · cases h
    exact .inl ⟨_, rfl⟩
  · rename_i output _
    split at h
    · cases h
      exact .inl ⟨_, rfl⟩
    · rename_i gas hc
      refine .inr ⟨gas, output, hc, ?_⟩
      split at h
      · rename_i hcond
        split at h
        · rename_i signer hsig
          simp only [Functor.map, Except.map] at h
          split at h
          · cases h
          · rename_i v hk
            cases h
            exact .inr ⟨signer, hcond.1, hcond.2, hsig, hk⟩
        · cases h
          exact .inl rfl
      · cases h
        exact .inl rfl

/-- The check of the code of the account that signed fails only when the state lacks that code. -/
theorem checkSignerCode_eq_error {signer : Address} {evm : Evm fork Meter} {e : EvmError}
    (h : checkSignerCode signer evm = .error e) : ∃ error,
      evm.state.getCode (evm.state.getAccount signer).codeHash = .error error ∧
        e = .state error := by
  unfold checkSignerCode at h
  dsimp only at h
  split at h
  · cases h
  · rename_i paid hpaid
    -- The access and the charge keep the state.
    have hstate : paid.state = evm.state := by
      unfold chargeGas at hpaid
      revert hpaid
      cases GasMeter.charge (accessAddress evm signer).2.gas
          (externalBaseCost fork (accessAddress evm signer).1) with
      | error _ => intro h; cases h
      | ok _ =>
        intro h
        cases h
        unfold accessAddress
        split <;> rfl
    have hcode : (recordAccountRead paid signer).state.getCode
        ((recordAccountRead paid signer).state.getAccount signer).codeHash =
        evm.state.getCode (evm.state.getAccount signer).codeHash := by
      rw [← hstate]
      rfl
    revert h
    unfold accountCode
    rw [hcode]
    cases evm.state.getCode (evm.state.getAccount signer).codeHash with
    | error se =>
      intro h
      cases h
      exact ⟨se, rfl, rfl⟩
    | ok code =>
      simp only [Except.mapError, bind, Except.bind]
      split <;> intro h <;> cases h

/-- A precompile fails only when the state lacks the code of an account. -/
theorem runPrecompile_eq_error_code {address : Nat} {evm : Evm fork Meter} {e : EvmError}
    (h : runPrecompile fork address evm = .error e) : ∃ signer error,
      evm.state.getCode (evm.state.getAccount signer).codeHash = .error error ∧
        e = .state error := by
  unfold runPrecompile at h
  split at h
  · cases h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · rename_i signer _
          simp only [Functor.map, Except.map] at h
          split at h
          · rename_i e' hk
            cases h
            obtain ⟨error, hse, rfl⟩ := checkSignerCode_eq_error hk
            exact ⟨signer, error, hse, rfl⟩
          · cases h
        · cases h
      · cases h

/-- A precompile fails only with an error that aborts the whole execution. -/
theorem runPrecompile_eq_error {address : Nat} {evm : Evm fork Meter} {e : EvmError}
    (h : runPrecompile fork address evm = .error e) : e.aborts = true := by
  unfold runPrecompile at h
  split at h
  · cases h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · simp only [Functor.map, Except.map] at h
          split at h
          · rename_i e' hk
            cases h
            obtain ⟨error, -, rfl⟩ := checkSignerCode_eq_error hk
            rfl
          · cases h
        · cases h
      · cases h

/-- A precompile ends with no more gas than its frame. -/
theorem gasHeld_runPrecompile_le [LawfulGasMeter Meter] {address : Nat}
    {evm after : Evm fork Meter} (h : runPrecompile fork address evm = .ok (some after)) :
    GasMeter.gasHeld after.gas ≤ GasMeter.gasHeld evm.gas := by
  rcases runPrecompile_eq_ok h with ⟨e, rfl⟩ | ⟨gas, output, hc, rfl | ⟨signer, -, -, -, hk⟩⟩
  · simp only [exceptionalHalt, LawfulGasMeter.gasHeld_exhaust]
    exact Nat.zero_le _
  · exact Nat.le_trans (Nat.le_add_right _ _) (LawfulGasMeter.gasHeld_charge hc)
  · exact Nat.le_trans (gasHeld_checkSignerCode_le hk)
      (Nat.le_trans (Nat.le_add_right _ _) (LawfulGasMeter.gasHeld_charge hc))

/-- The address of the precompile that a message calls at fork `fork`, or none.

The transaction can map the code address to another precompile, as in a simulation. -/
def precompileAddress (fork : Fork) (message : Message fork) : Option Nat :=
  match message.codeAddress.bind message.txEnv.precompiles with
  | some address =>
    let number := address.toU256.toNat
    if Precompiles.isPrecompile fork number then some number else none
  | none => none

/-- The frame that ends a message, with the writes of `snapshot` back when the message failed.

From Glamsterdam, a revert also rolls back the state gas of the frame, by [EIP-8037][eip8037].

An exceptional halt has already rolled it back.

[eip8037]: https://eips.ethereum.org/EIPS/eip-8037#gas-accounting-for-halts-and-reverts
-/
def rollbackOnError (snapshot : TransactionState) (evm : Evm fork Meter) : Evm fork Meter :=
  -- A frame that fails puts back the state from before the message.
  --
  -- Only the record of the accounts that the transaction created stays.
  --
  -- An exceptional halt has already lost its gas, while a revert keeps it.
  --
  -- From Glamsterdam, a revert refills the state gas of the frame, by EIP-8037.
  if evm.error.isSome then
    { evm with
      state := evm.state.restoreTxState snapshot
      gas := if evm.error = some .revert then GasMeter.rollback evm.gas else evm.gas }
  else evm

/-- The state at the start of the creation of the account at `address`, at fork `fork`.

Its storage is wiped, and it is recorded as created.

From Spurious Dragon, its nonce grows from 0 to 1. -/
def prepareCreation (fork : Fork) (state : TransactionState) (address : Address) :
    Except EvmError TransactionState :=
  -- The storage of the new account is wiped, and the account is recorded as created.
  --
  -- A new account has empty storage, by the Yellow Paper (§7), even where the address held some.
  let state := (state.destroyStorage address).markAccountCreated address
  -- From Spurious Dragon, by EIP-161, its nonce grows by one.
  if fork ≥ .spuriousDragon then (state.incrementNonce fork address).mapError .state
  else .ok state

/-- The meter after the code of `size` bytes pays its deposit at fork `fork`, or the error.

Up to BPO5, it pays 200 gas a byte.

From Glamsterdam, it pays 6 gas a word to hash the code, then 1530 state gas a byte.

That price is from [EIP-8037][eip8037-code], in Last Call.

[eip8037-code]: https://eips.ethereum.org/EIPS/eip-8037#parameter-changes
-/
def chargeCodeDeposit (fork : Fork) (meter : Meter) (size : Nat) : Except EvmError Meter :=
  if fork ≥ .glamsterdam then do
    -- First the hash cost, 6 gas per 32-byte word of code, by EIP-8037.
    let meter ← GasMeter.charge meter (OPCODE_KECCAK256_PER_WORD * wordCount size)
    -- Then `CPSB` state gas per byte, by EIP-8037.
    GasMeter.chargeState meter (size * CPSB)
  -- `c = G_codedeposit * ||o||`, and `g** < c` is in `F`.
  else GasMeter.charge meter (size * CODE_DEPOSIT_PER_BYTE)

/-- The deposit of the code leaves no more gas than the meter held. -/
theorem gasHeld_chargeCodeDeposit_le [LawfulGasMeter Meter] {meter after : Meter} {size : Nat}
    (h : chargeCodeDeposit fork meter size = .ok after) :
    GasMeter.gasHeld after ≤ GasMeter.gasHeld meter := by
  unfold chargeCodeDeposit at h
  split at h
  · obtain ⟨_, h1, h2⟩ := Base.bind_ok_iff.mp h
    exact Nat.le_trans (LawfulGasMeter.gasHeld_chargeState h2)
      (Nat.le_trans (Nat.le_add_right _ _) (LawfulGasMeter.gasHeld_charge h1))
  · exact Nat.le_trans (Nat.le_add_right _ _) (LawfulGasMeter.gasHeld_charge h)

/-- The frame that ends a creation, from the frame `evm` that ends its init code.

A creation that fails puts back the state `snapshot` from before it.

A creation whose init code succeeds pays for the output and deploys it as code.

From Hegotá, a creation whose init code adopted code by SETCODEFROM keeps it, and deploys nothing.

Its output is then the adopted code, which the creation reports as the code it deploys.

When it cannot, it fails with no gas left, and from Byzantium with no output. -/
def depositCode (fork : Fork) (snapshot : TransactionState) (evm : Evm fork Meter) :
    Except EvmError (Evm fork Meter) :=
  -- An init code that failed puts back the state from before the creation.
  if evm.error.isSome then .ok { evm with state := evm.state.restoreTxState snapshot }
  -- EIP-8298, from Hegotá: an account whose init code adopted code keeps that code.
  --
  -- The return data of the init code is treated as empty: neither checked nor charged nor deployed.
  else if fork ≥ .hegota ∧
      (evm.state.getAccount evm.message.currentTarget).codeHash ≠ State.EMPTY_CODE_HASH then do
    -- The creation reports the code behind the adopted code hash as the code it deploys.
    let code ← (evm.state.getCode
      (evm.state.getAccount evm.message.currentTarget).codeHash).mapError .state
    return { evm with output := code }
  else
    -- The code is the output of the init code.
    let code := evm.output
    -- A failed deposit puts back the state from before the creation, and leaves no gas.
    --
    -- From Byzantium the output becomes empty; before, it stays.
    let fail (error : EvmError) : Evm fork Meter :=
      { evm with
        state := evm.state.restoreTxState snapshot
        gas := GasMeter.exhaust evm.gas
        output := if fork ≥ .byzantium then .empty else evm.output
        error := some error }
    -- From London, `F` holds when `o[0] = 0xef`, by EIP-3541.
    if fork ≥ .london ∧ code[0]? = some 0xef then .ok (fail .invalidContractPrefix)
    -- From Glamsterdam, code of more than `MAX_CODE_SIZE` bytes fails as out of gas.
    --
    -- It comes before the charges.
    else if fork ≥ .glamsterdam ∧ (maxCodeSize fork).any (· < code.size) then .ok (fail .outOfGas)
    else
      match chargeCodeDeposit fork evm.gas code.size with
      -- From Homestead, the failed charge is an exceptional halt, by EIP-2.
      --
      -- Before, a creation that cannot pay leaves an empty contract, by item 3 of EIP-2.
      | .error e => .ok (if fork ≥ .homestead then fail e else { evm with output := .empty })
      | .ok gas =>
        -- From Spurious Dragon, by EIP-170, code of more than `MAX_CODE_SIZE` bytes fails.
        --
        -- It fails with an out of gas error.
        --
        -- Up to BPO5 the check comes after the charge.
        --
        -- From Glamsterdam, the check above already rejected such code.
        if (maxCodeSize fork).any (· < code.size) then .ok (fail .outOfGas)
        else do
          -- The code becomes the code of the new account, once the init code succeeds.
          let state ← (evm.state.setCode fork evm.message.currentTarget code).mapError .state
          return { evm with gas, state }

/-- The deposit of the code leaves no more gas than the init code left. -/
theorem gasHeld_depositCode_le [LawfulGasMeter Meter] {snapshot : TransactionState}
    {evm after : Evm fork Meter} (h : depositCode fork snapshot evm = .ok after) :
    GasMeter.gasHeld after.gas ≤ GasMeter.gasHeld evm.gas := by
  have exhausted := LawfulGasMeter.gasHeld_exhaust evm.gas
  unfold depositCode at h
  dsimp only at h
  split at h
  · cases h
    exact Nat.le_refl _
  -- From Hegotá, an account that adopted code keeps the frame of its init code.
  split at h
  · obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact Nat.le_refl _
  split at h
  · cases h
    dsimp only
    omega
  split at h
  · cases h
    dsimp only
    omega
  split at h
  · cases h
    split
    · dsimp only
      omega
    · exact Nat.le_refl _
  rename_i hc
  split at h
  · cases h
    dsimp only
    omega
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact gasHeld_chargeCodeDeposit_le hc

/-- The state that a message starts its frame from: before Paris, its target is touched. -/
def startState (fork : Fork) (message : Message fork) (state : TransactionState) :
    TransactionState :=
  -- Before Paris, a message gives its target an empty account when it has none.
  --
  -- From Spurious Dragon, the transaction deletes such an account at its end if it is still empty.
  --
  -- That is the rule of EIP-161.
  --
  -- From Paris, EIP-7523 forbids empty accounts, so the message creates none.
  if fork < .paris then state.touchAccount message.currentTarget else state

mutual

/-- Run a message at fork `fork` in the monad `M`, from the state and the substate it starts from.

The observer sees each step of its frame and of the frames of its messages.

It sees the frame that ends each message of a step, before the step goes on from it.

Its frame starts with a new meter, or with `meter`, which holds at most the gas of the message.

The frame that ends the message has at most the gas of the message.

If the observer never fails, the run fails only with an error that aborts the whole execution. -/
@[specialize]
def processMessageWith [LawfulGasMeter Meter] {M : Type → Type} [Monad M]
    [MonadExceptOf EvmError M] (fork : Fork) (observe : RunObserver M fork Meter)
    (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : Meter := GasMeter.start message.gas message.reservoir)
    (held : GasMeter.gasHeld meter ≤ message.gas := by
      exact Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) :
    M { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } :=
  let rollback (ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }) :
      { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } :=
    ⟨rollbackOnError state ended.val, by
      unfold rollbackOnError
      split
      · dsimp only
        split
        · exact Nat.le_trans (LawfulGasMeter.gasHeld_rollback _) ended.property
        · exact ended.property
      · exact ended.property⟩
  rollback <$> do
    let state := startState fork message state
    -- A message that transfers a nonzero value moves it from the caller to the target.
    --
    -- The caller checks the depth of the message and the balance it sends before the message runs.
    let transfers := message.shouldTransferValue ∧ message.value ≠ 0
    let state ←
      if transfers then
        liftExcept
          ((state.moveEther fork message.caller message.currentTarget message.value).mapError
            EvmError.state)
      else pure state
    -- From Glamsterdam, the move emits a transfer log from the caller to the target, by EIP-7708.
    --
    -- That is the first log of the frame, by EIP-7708.
    --
    -- EIP-7708 logs only a move to a different account, which the push checks.
    --
    -- A simulation also logs the move before Glamsterdam, from `0xee…ee`.
    let substate :=
      if transfers then
        { substate with
          logs := pushTransferLog fork substate.logs message.caller message.currentTarget
            message.value
          simulatedLogs := pushSimulatedTransferLog fork substate.simulatedLogs message.caller
            message.currentTarget message.value message.isCallCode }
      else substate
    let evm : Evm fork Meter := startFrame message state substate meter
    -- A code address that is a precompile runs that precompile.
    --
    -- The transaction can map the code address to another precompile, as in a simulation.
    match precompileAddress fork message with
    | some address =>
      -- A message that disables precompiles runs nothing.
      if message.disablePrecompiles then
        pure ⟨{ evm with running := false }, held⟩
      else
        match h : runPrecompile fork address evm with
        | .ok (some after) => pure ⟨after, Nat.le_trans (gasHeld_runPrecompile_le h) held⟩
        | .ok none => pure ⟨{ evm with running := false }, held⟩
        | .error e => throw e
    -- Otherwise the frame steps through its code until it halts or its program counter leaves it.
    | none =>
      -- A message runs each message of its code in the same way, with less gas than it has.
      --
      -- So the recursion of messages ends, by the gas of the message.
      runFrameWith observe (step fork) (step_decreases fork) message.gas
        (fun caller child _ =>
          match child.target with
          | some _ =>
            processMessageWith fork observe child caller.state caller.substate.child
          | none =>
            processCreateMessageWith fork observe child caller.state caller.substate.child)
        evm held
termination_by (message.gas, 0)

/-- Run the creation `message` at fork `fork` in the monad `M`, from its state and substate.

The observer sees each step of its frame and of the frames of its messages.

It sees the frame that ends each message of a step, before the step goes on from it.

Its frame starts with a new meter, or with `meter`, which holds at most the gas of the message.

The frame that ends the creation has at most the gas of the message. -/
@[specialize]
def processCreateMessageWith [LawfulGasMeter Meter] {M : Type → Type} [Monad M]
    [MonadExceptOf EvmError M] (fork : Fork) (observe : RunObserver M fork Meter)
    (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : Meter := GasMeter.start message.gas message.reservoir)
    (held : GasMeter.gasHeld meter ≤ message.gas := by
      exact Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) :
    M { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } := do
  -- The storage of the target is wiped and its nonce grows; the state before stays the snapshot.
  let prepared ← liftExcept (prepareCreation fork state message.currentTarget)
  -- The init code runs as a message.
  let ⟨evm, used⟩ ← processMessageWith fork observe message prepared substate meter held
  match h : depositCode fork state evm with
  | .error e => throw e
  | .ok after => pure ⟨after, Nat.le_trans (gasHeld_depositCode_le h) used⟩
termination_by (message.gas, 1)

end

/-- Run a message at fork `fork`, from the state and the substate it starts from.

It is the run with no observer, in the monad of errors.

Its frame starts with a new meter, or with `meter`, which holds at most the gas of the message.

The frame that ends the message has at most the gas of the message.

The run fails only with an error that aborts the whole execution. -/
def processMessage [LawfulGasMeter Meter] (fork : Fork) (message : Message fork)
    (state : TransactionState) (substate : Substate)
    (meter : Meter := GasMeter.start message.gas message.reservoir)
    (held : GasMeter.gasHeld meter ≤ message.gas := by
      exact Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) :
    Except EvmError { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } :=
  processMessageWith fork (fun _ => pure ()) message state substate meter held

/-- Run the creation `message` at fork `fork`, from the state and the substate it starts from.

It is the run with no observer, in the monad of errors.

Its frame starts with a new meter, or with `meter`, which holds at most the gas of the message.

The frame that ends the creation has at most the gas of the message. -/
def processCreateMessage [LawfulGasMeter Meter] (fork : Fork) (message : Message fork)
    (state : TransactionState) (substate : Substate)
    (meter : Meter := GasMeter.start message.gas message.reservoir)
    (held : GasMeter.gasHeld meter ≤ message.gas := by
      exact Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) :
    Except EvmError { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } :=
  processCreateMessageWith fork (fun _ => pure ()) message state substate meter held

end EthLib.Execution.Evm
