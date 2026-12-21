module

public import EthLib.Execution.Evm.Machine.Frame

/-!
# `Evm.Call.Child`

The caller after its message, by §7, §8 and Appendix H.2 of the [Yellow Paper][yp].

The logs that a simulation reports follow [`eth_simulateV1`][simulate]; no fork defines them.

In Last Call: [EIP-7523][eip7523], [EIP-8037][eip8037].

The comments write the paper's symbols in ASCII: `A` is the substate, `mu_g` the gas left.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[eip7523]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7523.md#specification
[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#specification
[simulate]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/execute.yaml
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256 toAddressMasked)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The depth limit 1024: a CALL or CREATE at depth `I_e = 1024` runs no message (Appendix H.2). -/
def STACK_DEPTH_LIMIT : Nat := 1024

/-! ## The caller after its callee -/

/-- The address 0x03 of the RIPEMD-160 precompile (§8, `c = 3`; Appendix E). -/
def RIPEMD160_ADDRESS : Address := Address.ofNat 0x03

/-- The touched accounts `A_t` after a failed message, which may keep 0x03 (Appendix K). -/
def touchedOnError (fork : Fork) (caller child : Evm fork Meter) : Std.ExtTreeSet Address :=
  -- A failed message gives back the caller's substate `A` (§8, `A'`).
  let touched := caller.substate.touchedAccounts
  -- From EIP-161 to Paris (EIP-7523), 0x03 stays touched, as at block 2675119 (Appendix K).
  if fork ≥ .spuriousDragon ∧ fork < .paris ∧
      -- The child touched 0x03.
      (RIPEMD160_ADDRESS ∈ child.substate.touchedAccounts ∨
        -- Or the child called 0x03, and that account exists and is empty (EIP-161).
        (child.message.currentTarget = RIPEMD160_ADDRESS ∧
          child.state.accountExistsAndIsEmpty RIPEMD160_ADDRESS)) then
    -- 0x03 joins the touched accounts (Appendix K).
    touched.insert RIPEMD160_ADDRESS
  -- Otherwise the caller's touched accounts stay as they were (§8, `A'`).
  else touched

/-- The touched accounts `A_t` after a message that succeeded (EIP-161). -/
def touchedOnSuccess (fork : Fork) (caller child : Evm fork Meter) : Std.ExtTreeSet Address :=
  -- The touched accounts of the caller.
  let touched := caller.substate.touchedAccounts
  -- From EIP-161 to Paris, where no empty account remains (EIP-7523).
  if fork ≥ .spuriousDragon ∧ fork < .paris then
    -- The touched accounts of the child join those of the caller (EIP-161).
    let touched := touched.insertMany child.substate.touchedAccounts.toList
    -- The target of the child is touched when its account exists and is empty (EIP-161).
    if child.state.accountExistsAndIsEmpty child.message.currentTarget then
      -- The target joins the touched accounts (EIP-161).
      touched.insert child.message.currentTarget
    -- A target that is absent or not empty adds nothing.
    else touched
  -- Before EIP-161 and from Paris, the caller's touched accounts stay as they were.
  else touched

/-- The caller after the message that ended with the frame `child` (§8; Appendix H.2). -/
def incorporateChild (fork : Fork) (caller child : Evm fork Meter) : Evm fork Meter :=
  -- `mu'_g`: the caller's gas plus the child's `g'` (Appendix H.2), and its reservoir (EIP-8037).
  let gas := GasMeter.absorb caller.gas child.gas child.error.isNone
  -- The child succeeded: `A' = A**` (§8).
  if child.error.isNone then
    { caller with
      -- The gas of the caller, with the gas `g'` that the child returns (Appendix H.2, `mu'_g`).
      gas
      -- The state `sigma'` that the child leaves (§8).
      state := child.state
      -- `A' = A**` (§8): each part of the child's substate joins the caller's, as below.
      substate := {
        -- The self-destruct set `A_s`: the child's deletions join the caller's (§8, `A**`).
        accountsToDelete :=
          caller.substate.accountsToDelete.insertMany child.substate.accountsToDelete.toList
        -- The log series `A_l`: the child's logs follow the caller's (§8, `A**`).
        logs := caller.substate.logs ++ child.substate.logs
        -- The logs that a simulation reports: the child's follow the caller's.
        simulatedLogs := caller.substate.simulatedLogs ++ child.substate.simulatedLogs
        -- The touched accounts `A_t` after a success (EIP-161).
        touchedAccounts := touchedOnSuccess fork caller child
        -- The refund balance `A_r`: the child's refund adds to the caller's (§8, `A**`).
        refundCounter := caller.substate.refundCounter + child.substate.refundCounter
        -- The accessed addresses `A_a` of the child, which hold the caller's (EIP-2929).
        accessedAddresses := child.substate.accessedAddresses
        -- The accessed storage keys `A_K` of the child, which hold the caller's (EIP-2929).
        accessedStorageKeys := child.substate.accessedStorageKeys
        -- EIP-8141: the approval context and the records of the child stand once it succeeds.
        frame := child.substate.frame } }
  -- The child failed: `A' = A` (§8), or `A*` for a creation (§7).
  else
    { caller with
      -- The gas `g'` that the child returns: what is left after a revert, 0 after a halt (§7, §8).
      gas
      -- The state that the child leaves, already rolled back (§8, `sigma'`).
      state := child.state
      -- The caller's substate `A`, with 0x03 kept touched from EIP-161 to Paris (Appendix K).
      substate := { caller.substate with touchedAccounts := touchedOnError fork caller child } }

/-- The caller after its child, with the substate that it gets on each side of the error. -/
theorem incorporateChild_eq (caller child : Evm fork Meter) :
    -- The caller after its child is the caller with its gas, state and substate replaced.
    incorporateChild fork caller child =
      { caller with
        -- The meter of the caller absorbs that of the child, with whether the child succeeded.
        gas := GasMeter.absorb caller.gas child.gas child.error.isNone
        -- The state is the one that the child leaves.
        state := child.state
        substate :=
          -- A child that succeeds merges its substate with the caller's, field by field.
          if child.error.isNone then
            -- The accounts to delete of the child join those of the caller.
            { accountsToDelete :=
                caller.substate.accountsToDelete.insertMany child.substate.accountsToDelete.toList
              -- The logs of the child follow those of the caller.
              logs := caller.substate.logs ++ child.substate.logs
              -- The simulated logs of the child follow those of the caller.
              simulatedLogs := caller.substate.simulatedLogs ++ child.substate.simulatedLogs
              -- The touched accounts are those of a child that succeeds.
              touchedAccounts := touchedOnSuccess fork caller child
              -- The refund counter of the child adds to that of the caller.
              refundCounter := caller.substate.refundCounter + child.substate.refundCounter
              -- The accessed addresses are those of the child.
              accessedAddresses := child.substate.accessedAddresses
              -- The accessed storage keys are those of the child.
              accessedStorageKeys := child.substate.accessedStorageKeys
              frame := child.substate.frame }
          -- A child that fails changes only the touched accounts of the caller's substate.
          else { caller.substate with touchedAccounts := touchedOnError fork caller child } } := by
  -- Unfold the definition.
  unfold incorporateChild
  -- Each side of the error gives the same structure.
  split <;> simp_all

/-- The caller gets back exactly the gas that the child holds. -/
theorem gasHeld_incorporateChild [LawfulGasMeter Meter] (caller child : Evm fork Meter) :
    GasMeter.gasHeld (incorporateChild fork caller child).gas =
      GasMeter.gasHeld caller.gas + GasMeter.gasHeld child.gas := by
  -- The gas of the caller after its child is the absorbed meter.
  rw [incorporateChild_eq]
  -- A lawful meter that absorbs another holds the sum of both.
  exact LawfulGasMeter.gasHeld_absorb _ _ _

/-- The caller runs after its callee exactly when it ran before. -/
theorem running_incorporateChild (caller child : Evm fork Meter) :
    (incorporateChild fork caller child).running = caller.running := by
  -- The caller after its child keeps the caller's running flag.
  rw [incorporateChild_eq]

end EthLib.Execution.Evm
