module

public import EthLib.Execution.Evm.Interpreter
public import EthLib.Execution.Evm.Machine.JumpDest
public import EthLib.Execution.Evm.Precompiles.Table
public import EthLib.Execution.Evm.ProtocolVerifiers
public import EthLib.Execution.Evm.TransferLog

/-!
# `Evm.Call.MessageCall`

The message call `Theta` of §8 and the contract creation `Lambda` of §7 of the [Yellow Paper][yp].

Each comment cites its EIP, and the transfer logs of a simulation cite [`eth_simulateV1`][simulate].

In Last Call: [EIP-7523][eip7523], [EIP-7708][eip7708], [EIP-7954][eip7954], [EIP-8037][eip8037].

The comments write the paper's symbols in ASCII: `sigma` is the state, `A` the substate.

[EIP-8151][eip8151] makes ECRECOVER read the code of the account that signed, from Hegotá.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[eip7523]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7523.md#specification
[eip7708]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7708.md#specification
[eip7954]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7954.md#specification
[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#specification
[eip8151]: https://github.com/ethereum/EIPs/blob/70b153fe0fa9a472de8debaaa8e1b0cf83fc1c12/EIPS/eip-8151.md#specification
[simulate]: https://github.com/ethereum/execution-apis/blob/1ca0818569467cff85b7f41372f22e728d5daa14/src/schemas/execute.yaml
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (TransactionState)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The substate `A` that a message starts from: its accesses and deletions so far (§6.1). -/
def Substate.child (substate : Substate) : Substate :=
  -- No log, no simulated log, no touched account and no refund of its own (§6.1).
  { Substate.empty with
    -- The accounts to delete `A_s` (§6.1).
    accountsToDelete := substate.accountsToDelete
    -- The accessed addresses `A_a`, so a later access is warm (EIP-2929).
    accessedAddresses := substate.accessedAddresses
    -- The accessed storage keys `A_K`, so a later access is warm (EIP-2929).
    accessedStorageKeys := substate.accessedStorageKeys
    -- EIP-8141: the approval context and the records of a frame transaction pass to the child.
    frame := substate.frame }

/-- The frame of `message` at its start, with the state, the substate and the meter given (§9.4). -/
def startFrame (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : Meter) : Evm fork Meter where
  -- The program counter starts at 0 (§9.4).
  pc := 0
  -- `mu_s = ()` (§9.4).
  stack := .empty
  -- `mu_m = (0, 0, ...)` (§9.4).
  memory := .empty
  -- The code `I_b` (§9.3).
  code := message.code
  -- The valid jump destinations `D(I_b)` (§9.4.3).
  validJumpDestinations := validJumpDestinations message.code
  -- `mu_g`: a new meter, or that of a first frame that has paid, with the reservoir (EIP-8037).
  gas := meter
  -- The frame runs until it halts (§9.4).
  running := true
  -- The environment `I` of the message (§9.3).
  message := message
  -- No output `o` yet.
  output := .empty
  -- `mu_o = ()` (EIP-211).
  returnData := .empty
  -- The state `sigma` that the message starts from.
  state := state
  -- The substate `A` that the message starts from.
  substate := substate
  -- No error yet.
  error := none

/-- The frame of ECRECOVER after it checks the code of the account that signed, from Hegotá.

The frame pays for the access to the account and for its code, then reads the code.

It keeps the address as its output when that code is empty or a delegation indicator.

It keeps it too when the account vouches for the call in its own vouch storage.

[EIP-8151][eip8151] adds the code check.

[EIP-8565][eip8565] lets the signer vouch when its code fails the check.

[eip8565]: https://github.com/ethereum/EIPs/blob/70b153fe0fa9a472de8debaaa8e1b0cf83fc1c12/EIPS/eip-8565.md#ecrecover

[eip8151]: https://github.com/ethereum/EIPs/blob/70b153fe0fa9a472de8debaaa8e1b0cf83fc1c12/EIPS/eip-8151.md#modified-ecrecover-behavior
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
    let code ← (paid.state.getAccountCode signer).mapError .state
    -- Step 6: the address stays for empty code or a delegation indicator.
    --
    -- That indicator is `0xef0100 || address` exactly, so one of EIP-7851 fails this check.
    if code.isEmpty || isValidDelegation code then return paid
    -- EIP-8565 extends step 7 with a lookup in the recovered account's vouch storage.
    --
    -- The read adds no gas, no accessed address and no record to the block access list.
    else if paid.state.getVouchStorage signer
        (Precompiles.Ecrecover.vouchSlot evm.message.calldata) ≠ 0 then return paid
    -- Otherwise the output is empty: step 7 of EIP-8151, with the vouch of EIP-8565.
    else return { paid with output := .empty }

/-- The frame after the precompile `Xi_PRE` at `address` runs, or none (Appendix E).

From Hegotá, ECRECOVER then checks the code of the account that signed.

That check may cost more and empty the output.

The run fails only with an error that aborts the whole execution. -/
def runPrecompile (fork : Fork) (address : Nat) (evm : Evm fork Meter) :
    Except EvmError (Option (Evm fork Meter)) :=
  -- The precompile at the code address runs on the data `I_d` (Appendix E).
  match Precompiles.run fork address evm.message.calldata (GasMeter.gasLeft evm.gas) with
  -- No precompile at that address.
  | none => .ok none
  -- A precompile that fails halts the frame exceptionally (Appendix E).
  | some (.error _) => .ok (some (exceptionalHalt evm (.precompile address)))
  -- A precompile that succeeds returns its output `o` (Appendix E, `Xi_PRE`).
  | some (.ok output) =>
    -- The charge of its requirement `g_r` (Appendix E, `Xi_PRE`).
    match GasMeter.charge evm.gas
        ((Precompiles.price fork address evm.message.calldata).getD 0) with
    -- `g < g_r` halts the frame exceptionally (Appendix E, `Xi_PRE`).
    | .error e => .ok (some (exceptionalHalt evm e))
    -- Otherwise the frame stops with `g - g_r` and the output `o` (Appendix E, `Xi_PRE`).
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
    · exact if code.isEmpty || isValidDelegation code then evm.output
        else if (evm.state.recordAccountRead signer).getVouchStorage signer
          (Precompiles.Ecrecover.vouchSlot evm.message.calldata) ≠ 0 then evm.output else .empty
    · have hs : (accessAddress evm signer).2 = { evm with substate := { evm.substate with
          accessedAddresses := (accessAddress evm signer).2.substate.accessedAddresses } } := by
        unfold accessAddress
        split <;> rfl
      rw [hs] at h ⊢
      split at h
      · rename_i hd
        cases h
        simp [hd, recordAccountRead]
      · rename_i hd
        split at h <;> rename_i hv <;> cases h <;> simp [hd, recordAccountRead] at hv ⊢ <;>
          simp [hv]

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
    -- The precompile at `address` runs and gives the frame `after`.
    (h : runPrecompile fork address evm = .ok (some after)) :
    -- Either it halts, or it gives some output `output` with the gas `gas` left.
    (∃ e, after = exceptionalHalt evm e) ∨ ∃ gas output,
      -- The price of the precompile, or 0 when it has none, is charged and leaves `gas`.
      GasMeter.charge evm.gas ((Precompiles.price fork address evm.message.calldata).getD 0) =
        .ok gas ∧
      -- The frame stops with that gas and output.
      (after = { evm with gas := gas, output := output, running := false } ∨
        -- Or, from Hegotá, ECRECOVER gives the account `signer` that signed.
        ∃ signer, fork ≥ .hegota ∧ address = 0x01 ∧
          Precompiles.Ecrecover.outputSigner output = some signer ∧
          -- The check of the code of that account then gives `after`.
          checkSignerCode signer { evm with gas := gas, output := output, running := false } =
            .ok after) := by
  unfold runPrecompile at h
  split at h
  · cases h
  · cases h
    exact .inl ⟨_, rfl⟩
  · rename_i output _
    split at h
    -- No precompile gives no frame.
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

/-- A precompile ends with no more gas than its frame. -/
theorem gasHeld_runPrecompile_le [LawfulGasMeter Meter] {address : Nat}
    {evm after : Evm fork Meter} (h : runPrecompile fork address evm = .ok (some after)) :
    GasMeter.gasHeld after.gas ≤ GasMeter.gasHeld evm.gas := by
  rcases runPrecompile_eq_ok h with ⟨e, rfl⟩ | ⟨gas, output, hc, rfl | ⟨signer, -, -, -, hk⟩⟩
  · simp only [exceptionalHalt, LawfulGasMeter.gasHeld_exhaust]
    exact Nat.zero_le _
  -- A charge lowers the gas held.
  · exact Nat.le_trans (Nat.le_add_right _ _) (LawfulGasMeter.gasHeld_charge hc)
  · exact Nat.le_trans (gasHeld_checkSignerCode_le hk)
      (Nat.le_trans (Nat.le_add_right _ _) (LawfulGasMeter.gasHeld_charge hc))

/-- The number of the precompile that `message` calls at fork `fork`, or none (§8, `Xi`). -/
def precompileAddress (fork : Fork) (message : Message fork) : Option Nat :=
  -- The code address `c`, or where `movePrecompileToAddress` moved one (`eth_simulateV1`).
  match message.codeAddress.bind message.txEnv.precompiles with
  -- An address: its number, if a precompile sits there at this fork (Appendix E).
  | some address =>
    -- The number of the address.
    let number := address.toU256.toNat
    -- That number, if it is a precompile at this fork.
    if Precompiles.isPrecompile fork number then some number else none
  -- A creation, or an address that the transaction maps to none, calls no precompile.
  | none => none

/-- The frame that ends a message, with the state `snapshot` back if it failed (§8, `sigma'`). -/
def rollbackOnError (snapshot : TransactionState) (evm : Evm fork Meter) : Evm fork Meter :=
  -- `sigma' = sigma` if `sigma** = {}` (§8): a revert or an exceptional halt.
  if evm.error.isSome then
    { evm with
      -- The state before the message, which still records the accounts the transaction created.
      state := evm.state.restoreTxState snapshot
      -- From Glamsterdam a revert restores the state gas baseline (EIP-8037); a halt already has.
      gas := if evm.error = some .revert then GasMeter.rollback evm.gas else evm.gas }
  -- `sigma' = sigma**` otherwise (§8).
  else evm

/-- The rollback of a frame on error never raises the gas that the frame holds. -/
theorem gasHeld_rollbackOnError_le [LawfulGasMeter Meter] {snapshot : TransactionState}
    {evm : Evm fork Meter} :
    GasMeter.gasHeld (rollbackOnError snapshot evm).gas ≤ GasMeter.gasHeld evm.gas := by
  -- The two cases of the rollback.
  unfold rollbackOnError
  split
  -- A failed frame: a revert rolls back the meter, which lowers the gas held; a halt keeps it.
  · dsimp only
    split
    · exact LawfulGasMeter.gasHeld_rollback _
    · exact Nat.le_refl _
  -- A frame that succeeds keeps its gas.
  · exact Nat.le_refl _

/-- The state at the start of the creation at `address`: `sigma*` of §7 before the value moves. -/
def prepareCreation (fork : Fork) (state : TransactionState) (address : Address) :
    Except EvmError TransactionState :=
  -- `sigma*[a]` has the storage `TRIE({})` (§7), and the account is recorded as created.
  let state := (state.destroyStorage address).markAccountCreated address
  -- From Spurious Dragon, the nonce of `a` grows by one before the init code runs (EIP-161, a).
  if fork ≥ .spuriousDragon then (state.incrementNonce fork address).mapError .state
  -- Before, the nonce stays.
  else .ok state

/-- The meter after code of `size` bytes pays its deposit `c` at fork `fork` (§7, EIP-8037). -/
def chargeCodeDeposit (fork : Fork) (meter : Meter) (size : Nat) : Except EvmError Meter :=
  -- From Glamsterdam, `GAS_CODE_DEPOSIT` is a hash cost plus state gas (EIP-8037).
  if fork ≥ .glamsterdam then do
    -- First the hash cost, `6 * ceil(len / 32)` execution gas.
    let meter ← GasMeter.charge meter (OPCODE_KECCAK256_PER_WORD * wordCount size)
    -- Then `CPSB` state gas per byte.
    GasMeter.chargeState meter (size * CPSB)
  -- Before, `c = G_codedeposit * ||o||` (§7).
  else GasMeter.charge meter (size * CODE_DEPOSIT_PER_BYTE)

/-- The deposit of the code leaves no more gas than the meter held. -/
private theorem gasHeld_chargeCodeDeposit_le [LawfulGasMeter Meter] {meter after : Meter}
    {size : Nat} (h : chargeCodeDeposit fork meter size = .ok after) :
    GasMeter.gasHeld after ≤ GasMeter.gasHeld meter := by
  -- The two forms of the deposit.
  unfold chargeCodeDeposit at h
  split at h
  -- From Glamsterdam, each of the two charges lowers the gas held.
  · obtain ⟨_, h1, h2⟩ := Base.bind_ok_iff.mp h
    exact Nat.le_trans (LawfulGasMeter.gasHeld_chargeState h2)
      (Nat.le_trans (Nat.le_add_right _ _) (LawfulGasMeter.gasHeld_charge h1))
  -- Before, the one charge lowers it.
  · exact Nat.le_trans (Nat.le_add_right _ _) (LawfulGasMeter.gasHeld_charge h)

/-- The code hash that SETSELFDELEGATE left pending for the account of a creation, from Hegotá.

[EIP-7851][eip7851] has the creation deposit it in place of the output of the init code.

[eip7851]: https://github.com/ethereum/EIPs/blob/870c91f28b184b0d2202b796a16a3b32ec56d355/EIPS/eip-7851.md#setselfdelegate
-/
def pendingIndicator (fork : Fork) (evm : Evm fork Meter) : Option Base.Hash32 :=
  -- Before Hegotá, no code hash is pending.
  if fork ≥ .hegota then evm.state.pendingCode[evm.message.currentTarget]? else none

/-- The frame that ends a creation whose init code succeeded with an indicator pending, by hash.

It deploys the indicator, which SETSELFDELEGATE stored, or fails as a deposit fails.

[EIP-7851][eip7851] defines that deposit.

[eip7851]: https://github.com/ethereum/EIPs/blob/870c91f28b184b0d2202b796a16a3b32ec56d355/EIPS/eip-7851.md#setselfdelegate
-/
def depositIndicator (fork : Fork) (snapshot : TransactionState) (evm : Evm fork Meter)
    (codeHash : Base.Hash32) : Evm fork Meter :=
  -- A failed deposit puts back the state from before the creation, and leaves no gas.
  --
  -- From Byzantium the output becomes empty; Hegotá is later, so it is empty.
  let fail (error : EvmError) : Evm fork Meter :=
    { evm with
      state := evm.state.restoreTxState snapshot
      gas := GasMeter.exhaust evm.gas
      output := .empty
      error := some error }
  -- Init code that returns data fails, as when its code is invalid.
  if !evm.output.isEmpty then fail .selfDelegateWithOutput
  else
    -- The deposit of the 23 bytes of the indicator, which starts with `0xef`.
    match chargeCodeDeposit fork evm.gas DELEGATION_SIZE with
    | .error e => fail e
    | .ok gas =>
      -- The account points to the indicator, as the end of a top-level frame would point it.
      --
      -- The indicator is then no longer pending.
      let target := evm.message.currentTarget
      { evm with gas, state := (evm.state.adoptCode target codeHash).clearPendingCode target }

/-- The deposit of an indicator leaves no more gas than the init code left. -/
theorem gasHeld_depositIndicator_le [LawfulGasMeter Meter] (snapshot : TransactionState)
    (evm : Evm fork Meter) (codeHash : Base.Hash32) :
    GasMeter.gasHeld (depositIndicator fork snapshot evm codeHash).gas ≤
      GasMeter.gasHeld evm.gas := by
  have exhausted := LawfulGasMeter.gasHeld_exhaust evm.gas
  unfold depositIndicator
  dsimp only
  split
  · dsimp only
    omega
  · split
    · dsimp only
      omega
    · rename_i hc
      exact gasHeld_chargeCodeDeposit_le hc

/-- The frame that ends a creation, from the frame `evm` that ends its init code (§7, `F`).

From Hegotá, a pending indicator is deployed instead, and the output must be empty. -/
def depositCode (fork : Fork) (snapshot : TransactionState) (evm : Evm fork Meter) :
    Except EvmError (Evm fork Meter) :=
  -- `sigma' = sigma` if `sigma** = {}` (§7): an init code that failed puts back the state before.
  if evm.error.isSome then .ok { evm with state := evm.state.restoreTxState snapshot }
  -- An init code that succeeded deposits its output.
  else
    -- From Hegotá, an indicator pending for the account replaces the output, by EIP-7851.
    match pendingIndicator fork evm with
    | some codeHash => .ok (depositIndicator fork snapshot evm codeHash)
    | none =>
    -- The code `o` is the output of the init code (§7).
    let code := evm.output
    -- When `F` holds, `sigma' = sigma` and `g' = 0` (§7); from Byzantium the output is empty.
    let fail (error : EvmError) : Evm fork Meter :=
      { evm with
        -- `sigma' = sigma`.
        state := evm.state.restoreTxState snapshot
        -- `g' = 0`.
        gas := GasMeter.exhaust evm.gas
        -- From Byzantium the output is empty; no primary source states it, it follows from three.
        --
        -- A failed creation returns its failure data in the return data buffer (EIP-211).
        --
        -- EIP-211 refers to EIP-140 for failure data: the error message of a REVERT.
        --
        -- A failed deposit is an exception, not a REVERT (§7, EIP-170, EIP-3541), so it has none.
        --
        -- Read literally, the paper's CREATE instead keeps `mu'_o = o` when `z = 0`.
        output := if fork ≥ .byzantium then .empty else evm.output
        -- The error that makes `F` hold.
        error := some error }
    -- From London, `F` holds when `o[0] = 0xef` (EIP-3541).
    if fork ≥ .london ∧ code[0]? = some 0xef then .ok (fail .invalidContractPrefix)
    -- From Glamsterdam code over `MAX_CODE_SIZE` (EIP-7954) is out of gas; EthLib checks it first.
    else if fork ≥ .glamsterdam ∧ (maxCodeSize fork).any (· < code.size) then .ok (fail .outOfGas)
    -- Otherwise the deposit `c` is charged.
    else
      -- The deposit `c`.
      match chargeCodeDeposit fork evm.gas code.size with
      -- `g** < c` is in `F` from Homestead; before, the contract is left empty (EIP-2, item 3).
      | .error e => .ok (if fork ≥ .homestead then fail e else { evm with output := .empty })
      -- The deposit is paid.
      | .ok gas =>
        -- From Spurious Dragon, `||o|| > MAX_CODE_SIZE` is in `F`, as out of gas (EIP-170).
        if (maxCodeSize fork).any (· < code.size) then .ok (fail .outOfGas)
        -- Otherwise the code is deployed.
        else do
          -- `sigma'[a]_c = KEC(o)` (§7): the code becomes the code of the new account.
          let state ← (evm.state.setCode fork evm.message.currentTarget code).mapError .state
          -- `g' = g** - c` (§7), with the state of the init code.
          return { evm with gas, state }

/-- The deposit of the code leaves no more gas than the init code left. -/
theorem gasHeld_depositCode_le [LawfulGasMeter Meter] {snapshot : TransactionState}
    {evm after : Evm fork Meter} (h : depositCode fork snapshot evm = .ok after) :
    GasMeter.gasHeld after.gas ≤ GasMeter.gasHeld evm.gas := by
  -- A failed deposit exhausts the gas.
  have exhausted := LawfulGasMeter.gasHeld_exhaust evm.gas
  -- The cases of the deposit, in order.
  unfold depositCode at h
  dsimp only at h
  split at h
  -- An init code that failed keeps its gas.
  · cases h
    exact Nat.le_refl _
  split at h
  -- A code that starts with `0xef` exhausts the gas.
  · cases h
    exact gasHeld_depositIndicator_le snapshot evm _
  split at h
  · cases h
    dsimp only
    omega
  split at h
  -- From Glamsterdam, a code over the limit exhausts the gas.
  · cases h
    dsimp only
    omega
  split at h
  -- A deposit that cannot pay exhausts the gas, or before Homestead keeps it.
  · cases h
    split
    · dsimp only
      omega
    · exact Nat.le_refl _
  rename_i hc
  split at h
  -- A code over the limit after the charge exhausts the gas.
  · cases h
    dsimp only
    omega
  -- A deposit that succeeds holds the gas after the charge.
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact gasHeld_chargeCodeDeposit_le hc

/-- The state that `message` starts from: before Paris, its target is touched (EIP-161). -/
def startState (fork : Fork) (message : Message fork) (state : TransactionState) :
    TransactionState :=
  -- Before Paris an absent target gets an empty account (EIP-161); from Paris none (EIP-7523).
  if fork < .paris then state.touchAccount message.currentTarget else state

mutual

/-- The message call `Theta` of §8 on `message` at fork `fork`, with frames seen by `observe`. -/
@[specialize]
def processMessageWith [LawfulGasMeter Meter] {M : Type → Type} [Monad M]
    [MonadExceptOf EvmError M] (fork : Fork) (observe : RunObserver M fork Meter)
    (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : Meter := GasMeter.start message.gas message.reservoir)
    (held : GasMeter.gasHeld meter ≤ message.gas := by
      exact Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) :
    M { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } :=
  -- A failed frame leaves the state from before the message (§8, `sigma'`).
  let rollback (ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }) :
      { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } :=
    ⟨rollbackOnError state ended.val,
      Nat.le_trans gasHeld_rollbackOnError_le ended.property⟩
  -- The rollback applies to the frame that ends the message.
  rollback <$> do
    -- Before Paris the target is touched (EIP-161); from Paris no account is empty (EIP-7523).
    let state := startState fork message state
    -- The value moves only when the message transfers it and it is nonzero (§8, `sigma_1`).
    let transfers := message.shouldTransferValue ∧ message.value ≠ 0
    -- `sigma_1`: `s` pays `v` and `r` receives it (§8); the caller checked depth and balance.
    let state ←
      if transfers then
        liftExcept
          ((state.moveEther fork message.caller message.currentTarget message.value).mapError
            EvmError.state)
      -- With no move, the state stays.
      else pure state
    -- From Glamsterdam the move logs a transfer between distinct accounts (EIP-7708).
    let substate :=
      if transfers then
        { substate with
          -- The log of EIP-7708, when the value moves, before any log of the frame.
          logs := pushTransferLog fork substate.logs message.caller message.currentTarget
            message.value
          -- A simulation also logs it before Glamsterdam, from `0xee...ee` (`eth_simulateV1`).
          simulatedLogs := pushSimulatedTransferLog fork substate.simulatedLogs message.caller
            message.currentTarget message.value message.isCallCode }
      -- With no move, no log.
      else substate
    -- The frame starts on the code of the message with the meter `meter` (§9.3, §9.4).
    let evm : Evm fork Meter := startFrame message state substate meter
    -- EIP-8141, from Hegotá: a message to a protocol verifier halts in the verifier.
    --
    -- With precompiles disabled, as for a delegate, it runs nothing.
    match message.codeAddress.filter (isProtocolVerifier fork) with
    | some address =>
      if message.disablePrecompiles then pure ⟨{ evm with running := false }, held⟩
      else
        pure ⟨exceptionalHalt evm (.protocolVerifierCall address), by
          simp only [exceptionalHalt, LawfulGasMeter.gasHeld_exhaust]
          exact Nat.zero_le _⟩
    | none =>
    -- A precompile address runs that precompile (§8, `Xi`; Appendix E), unless disabled.
    match precompileAddress fork message with
    -- The code address is a precompile.
    | some address =>
      -- The code of a delegate at a precompile address runs as no code (EIP-7702, Precompiles).
      if message.disablePrecompiles then
        -- Nothing runs, and the frame stops with its gas.
        pure ⟨{ evm with running := false }, held⟩
      -- Otherwise the precompile runs.
      else
        match h : runPrecompile fork address evm with
        -- The precompile ends with no more gas than the frame held.
        | .ok (some after) => pure ⟨after, Nat.le_trans (gasHeld_runPrecompile_le h) held⟩
        -- No precompile runs, and the frame stops.
        | .ok none => pure ⟨{ evm with running := false }, held⟩
        -- An error that aborts the whole execution.
        | .error e => throw e
    -- Otherwise the frame runs its code (§9); each child has less gas, so the recursion ends.
    | none =>
      runFrameWith observe (step fork) (step_decreases fork) message.gas
        (fun caller child _ =>
          -- The kind of the child message.
          match child.target with
          -- A child with a recipient is a message call `Theta` (§8).
          | some _ =>
            processMessageWith fork observe child caller.state caller.substate.child
          -- A child with none is a creation `Lambda` (§7).
          | none =>
            processCreateMessageWith fork observe child caller.state caller.substate.child)
        evm held
termination_by (message.gas, 0)

/-- The creation `Lambda` of §7 on `message` at fork `fork`, with frames seen by `observe`. -/
@[specialize]
def processCreateMessageWith [LawfulGasMeter Meter] {M : Type → Type} [Monad M]
    [MonadExceptOf EvmError M] (fork : Fork) (observe : RunObserver M fork Meter)
    (message : Message fork) (state : TransactionState) (substate : Substate)
    (meter : Meter := GasMeter.start message.gas message.reservoir)
    (held : GasMeter.gasHeld meter ≤ message.gas := by
      exact Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) :
    M { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } := do
  -- The new account `sigma*[a]`: empty storage (§7), nonce up by one from EIP-161.
  let prepared ← liftExcept (prepareCreation fork state message.currentTarget)
  -- The init code `i` runs on the new account: `Xi(sigma*, g, A*, I)` (§7).
  let ⟨evm, used⟩ ← processMessageWith fork observe message prepared substate meter held
  -- Its output is deposited as the code, or `F` holds (§7, `F` and `c`; EIP-170, EIP-3541).
  match h : depositCode fork state evm with
  -- An error that aborts the whole execution.
  | .error e => throw e
  -- The deposit holds no more gas than the init code left.
  | .ok after => pure ⟨after, Nat.le_trans (gasHeld_depositCode_le h) used⟩
termination_by (message.gas, 1)

end

/-- The message call `Theta` of §8 on `message` at fork `fork`, with no observer. -/
def processMessage [LawfulGasMeter Meter] (fork : Fork) (message : Message fork)
    (state : TransactionState) (substate : Substate)
    (meter : Meter := GasMeter.start message.gas message.reservoir)
    (held : GasMeter.gasHeld meter ≤ message.gas := by
      exact Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) :
    Except EvmError { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } :=
  -- The observer does nothing, in the monad of errors.
  processMessageWith fork (fun _ => pure ()) message state substate meter held

/-- The contract creation `Lambda` of §7 on `message` at fork `fork`, with no observer. -/
def processCreateMessage [LawfulGasMeter Meter] (fork : Fork) (message : Message fork)
    (state : TransactionState) (substate : Substate)
    (meter : Meter := GasMeter.start message.gas message.reservoir)
    (held : GasMeter.gasHeld meter ≤ message.gas := by
      exact Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _)) :
    Except EvmError { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas } :=
  -- The observer does nothing, in the monad of errors.
  processCreateMessageWith fork (fun _ => pure ()) message state substate meter held

end EthLib.Execution.Evm
