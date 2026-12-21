module

public import EthLib.Execution.Evm.Interpreter
public import EthLib.Execution.Evm.OpTables

/-!
# Opcode gas coverage

The observer identifies gas rules from CALL-family charge evidence, operands and frame changes.

It records completed charges, including the memory charge of a normal REVERT.
-/

namespace EthLib.Coverage

open EthLib.Base (Fork U256 toAddressMasked)
open EthLib.Execution.Evm

private inductive GasRule where
  | fixedPrice (gas : Nat)
  | memory (grew : Bool)
  | copy (nonempty : Bool)
  | hash (nonempty : Bool)
  | exponent (nonzero : Bool)
  | logTopics
  | logData (nonempty : Bool)
  | accountRead (cold : Bool)
  | externalCodeRead
  | sloadFixedPrice
  | sload (cold : Bool)
  | sstore (cold : Bool)
  | sstoreSentry
  | sstoreSet
  | sstoreReset
  | sstoreCleanWrite
  | sstoreUnchanged
  | sstoreDirty
  | sstoreClearRefund
  | sstoreRemoveClearRefund
  | sstoreRestoreRefund
  | sstoreStateCharge
  | sstoreStateRefill
  | callAccess (cold : Bool)
  | callDelegateAccess (cold : Bool)
  | callValue
  | callNewAccount
  | callNewAccountState
  | callStipend
  | callGrant (capped : Bool)
  | callSkipped
  | createHash
  | createInitCode
  | createGrant
  | createNewAccountState
  | createCollision
  | createSkipped
  | selfdestructBeneficiary (cold : Bool)
  | selfdestructNewAccount
  | selfdestructNewAccountState
  | selfdestructRefund

private def GasRule.label : GasRule → String
  | .fixedPrice gas => s!"opcode.fixed-price.{gas}"
  | .memory false => "opcode.memory.within-size"
  | .memory true => "opcode.memory.expand"
  | .copy false => "opcode.copy.zero-length"
  | .copy true => "opcode.copy.per-word"
  | .hash false => "opcode.keccak256.zero-length"
  | .hash true => "opcode.keccak256.per-word"
  | .exponent false => "opcode.exp.zero-exponent"
  | .exponent true => "opcode.exp.per-exponent-byte"
  | .logTopics => "opcode.log.per-topic"
  | .logData false => "opcode.log.zero-data"
  | .logData true => "opcode.log.per-data-byte"
  | .accountRead false => "opcode.account-read.warm"
  | .accountRead true => "opcode.account-read.cold"
  | .externalCodeRead => "opcode.external-code.read-charge"
  | .sloadFixedPrice => "opcode.sload.fixed-price"
  | .sload false => "opcode.sload.warm"
  | .sload true => "opcode.sload.cold"
  | .sstore false => "opcode.sstore.warm"
  | .sstore true => "opcode.sstore.cold"
  | .sstoreSentry => "opcode.sstore.sentry-passed"
  | .sstoreSet => "opcode.sstore.set-execution-charge"
  | .sstoreReset => "opcode.sstore.reset-execution-charge"
  | .sstoreCleanWrite => "opcode.sstore.clean-write-execution-charge"
  | .sstoreUnchanged => "opcode.sstore.unchanged"
  | .sstoreDirty => "opcode.sstore.dirty-write"
  | .sstoreClearRefund => "opcode.sstore.clear-refund-credit"
  | .sstoreRemoveClearRefund => "opcode.sstore.clear-refund-debit"
  | .sstoreRestoreRefund => "opcode.sstore.restore-original-refund"
  | .sstoreStateCharge => "opcode.sstore.new-slot-state-charge"
  | .sstoreStateRefill => "opcode.sstore.clear-new-slot-state-refill"
  | .callAccess false => "opcode.call.warm-target"
  | .callAccess true => "opcode.call.cold-target"
  | .callDelegateAccess false => "opcode.call.warm-delegate"
  | .callDelegateAccess true => "opcode.call.cold-delegate"
  | .callValue => "opcode.call.value-charge"
  | .callNewAccount => "opcode.call.new-account-execution-charge"
  | .callNewAccountState => "opcode.call.new-account-state-charge"
  | .callStipend => "opcode.call.value-stipend"
  | .callGrant false => "opcode.call.requested-gas-grant"
  | .callGrant true => "opcode.call.capped-gas-grant"
  | .callSkipped => "opcode.call.grant-returned-without-child"
  | .createHash => "opcode.create2.init-code-hash-per-word"
  | .createInitCode => "opcode.create.init-code-per-word"
  | .createGrant => "opcode.create.gas-grant"
  | .createNewAccountState => "opcode.create.new-account-state-charge"
  | .createCollision => "opcode.create.grant-spent-on-collision"
  | .createSkipped => "opcode.create.skipped-before-grant"
  | .selfdestructBeneficiary false => "opcode.selfdestruct.warm-beneficiary"
  | .selfdestructBeneficiary true => "opcode.selfdestruct.cold-beneficiary-surcharge"
  | .selfdestructNewAccount => "opcode.selfdestruct.new-account-execution-charge"
  | .selfdestructNewAccountState => "opcode.selfdestruct.new-account-state-charge"
  | .selfdestructRefund => "opcode.selfdestruct.refund-credit"

private def whenRule (condition : Bool) (rule : GasRule) : Array GasRule :=
  if condition then #[rule] else #[]

private def usesMemory : Op → Bool
  | .keccak256 | .calldatacopy | .codecopy | .extcodecopy | .returndatacopy
  | .mload | .mstore | .mstore8 | .mcopy | .log _ | .«return» | .revert
  | .call | .callcode | .delegatecall | .staticcall | .create | .create2 => true
  | _ => false

private inductive FixedCharge where
  /-- The whole charge of the step, as measured. -/
  | whole
  /-- The base charge from the table, since the step also pays for memory. -/
  | base

/-- The charge that the report counts as a fixed price for an active opcode. -/
private def fixedCharge (fork : Fork) (op : Op) : Option FixedCharge :=
  match op with
  -- Before Berlin, the base charge of EXTCODECOPY does not depend on access, by EIP-2929.
  | .extcodecopy => if fork < .berlin then some .base else none
  | .balance | .extcodehash | .extcodesize => if fork < .berlin then some .whole else none
  -- These charges have their own rules; that of SLOAD applies even before Berlin.
  | .exp | .sload | .sstore | .selfdestruct => none
  | _ => if usesMemory op then none else some .whole

private def fixedPrices (fork : Fork) : Array Nat :=
  let prices := (List.range 256).filterMap fun byte => do
    let op ← Op.ofByte fork (UInt8.ofNat byte)
    let _ ← fixedCharge fork op
    return Op.constantGas fork op
  prices.eraseDups.mergeSort.toArray

/-- The gas rules this observer can distinguish at `fork`. -/
public def gasRuleInventory (fork : Fork) : Array String := Id.run do
  let mut rules : Array GasRule := ((fixedPrices fork).map .fixedPrice) ++ #[
    .memory false, .memory true, .copy false, .copy true, .hash false, .hash true,
    .exponent false, .exponent true, .logTopics, .logData false, .logData true, .sstoreClearRefund,
    .callValue, .callStipend, .callGrant false, .callSkipped, .createGrant, .createCollision,
    .createSkipped]
  if fork < .glamsterdam then
    rules := rules ++ #[.sstoreSet, .sstoreReset, .callNewAccount]
  else
    rules := rules ++ #[.sstoreCleanWrite, .sstoreStateCharge, .sstoreStateRefill,
      .callNewAccountState, .createNewAccountState, .selfdestructNewAccountState, .externalCodeRead]
  if fork ≥ .tangerineWhistle then
    rules := rules ++ #[.callGrant true, .selfdestructNewAccount]
  if fork ≥ .constantinople then
    rules := rules.push .createHash
  if fork ≥ .istanbul then
    rules := rules ++ #[.sstoreSentry, .sstoreUnchanged, .sstoreDirty, .sstoreRemoveClearRefund,
      .sstoreRestoreRefund]
  if fork ≥ .berlin then
    rules := rules ++ #[.accountRead false, .accountRead true, .sload false, .sload true,
      .sstore false, .sstore true, .callAccess false, .callAccess true,
      .selfdestructBeneficiary false, .selfdestructBeneficiary true]
  else
    rules := rules.push .sloadFixedPrice
  if fork < .london then
    rules := rules.push .selfdestructRefund
  if fork ≥ .shapella then
    rules := rules.push .createInitCode
  if fork ≥ .pectra then
    rules := rules ++ #[.callDelegateAccess false, .callDelegateAccess true]
  return rules.map GasRule.label

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

private def storageWriteRules (original current new : U256) : Array GasRule :=
  let branch := sstoreCase fork original current new
  let write : GasRule := match branch.write with
    | .unchanged => .sstoreUnchanged
    | .dirty => .sstoreDirty
    | .set => .sstoreSet
    | .reset => .sstoreReset
    | .clean => .sstoreCleanWrite
  whenRule (fork ≥ .istanbul) .sstoreSentry ++ #[write] ++
    whenRule branch.clears .sstoreClearRefund ++
    whenRule branch.unclears .sstoreRemoveClearRefund ++
    whenRule branch.restores .sstoreRestoreRefund ++
    whenRule branch.fills .sstoreStateCharge ++
    whenRule branch.refills .sstoreStateRefill

private def storageRules (evm : Evm fork Meter) (write : Bool) : Array GasRule := Id.run do
  let some word := evm.stack.val[0]? | return #[]
  let key := U256.toBeBytes word
  let address := evm.message.currentTarget
  -- EIP-2929, Storage read changes: the price depends on prior access to this account and key.
  let cold := (accessStorageKey evm address key).1
  if !write then return #[if fork ≥ .berlin then .sload cold else .sloadFixedPrice]
  let access := whenRule (fork ≥ .berlin) (.sstore cold)
  let some new := evm.stack.val[1]? | return access
  let original := evm.state.getStorageOriginal address key
  let current := evm.state.getStorage address key
  return access ++ storageWriteRules (fork := fork) original current new

private def callRules (fork : Fork) (charge : CallCharge) : Array GasRule := Id.run do
  let mut rules := whenRule (fork ≥ .berlin) (.callAccess charge.targetAccess.cold)
  if let some access := charge.delegateAccess then
    rules := rules.push (.callDelegateAccess access.cold)
  rules := rules ++ whenRule (charge.valueCost > 0) .callValue
  rules := rules ++ whenRule (charge.newAccountExecutionGas > 0) .callNewAccount
  rules := rules ++ whenRule (charge.newAccountStateGas > 0) .callNewAccountState
  rules := rules ++ whenRule (charge.stipend > 0) .callStipend
  rules := rules ++ whenRule charge.returnedReservoir.isSome .callSkipped
  return rules.push (.callGrant (charge.grantedGas < charge.requestedGas))

private def creationRules (evm after : Evm fork Meter) (kind : CreateKind)
    (child : Option (Message fork)) : Array GasRule := Id.run do
  let some start := evm.stack.val[1]? | return #[]
  let some size := evm.stack.val[2]? | return #[]
  let mut rules := whenRule (kind.hashCost size.toNat > 0) .createHash ++
    whenRule (fork ≥ .shapella && size ≠ 0) .createInitCode
  let current := evm.message.currentTarget
  let nonce := (evm.state.getAccount current).nonce
  if (after.state.getAccount current).nonce = nonce then return rules.push .createSkipped
  -- The creation increments the nonce once it pays for its child, even on an address collision.
  rules := rules.push .createGrant
  if child.isNone then rules := rules.push .createCollision
  if fork < .glamsterdam then return rules
  let address := match child with
    | some message => some message.currentTarget
    | none =>
      let scheme := match kind with
        | .create => some CreateScheme.create
        | .create2 => evm.stack.val[3]?.map .create2
      let initCode := memoryReadBytes after.memory start.toNat size.toNat
      scheme.bind fun scheme => (scheme.address current nonce.toNat initCode).toOption
  return rules ++ whenRule (address.any fun target =>
    createNewAccountStateGas fork evm.state target > 0) .createNewAccountState

private def selfdestructRules (evm after : Evm fork Meter) : Array GasRule := Id.run do
  let some word := evm.stack.val[0]? | return #[]
  let beneficiary := toAddressMasked word
  let cold := (accessAddress evm beneficiary).1
  let creates := selfdestructCreatesAccount fork evm.state evm.message.currentTarget beneficiary
  return whenRule (fork ≥ .berlin) (.selfdestructBeneficiary cold) ++
    whenRule (creates && selfdestructCost fork cold true > selfdestructCost fork cold false)
      .selfdestructNewAccount ++
    whenRule (selfdestructStateGas fork creates > 0) .selfdestructNewAccountState ++
    whenRule (after.substate.refundCounter > evm.substate.refundCounter) .selfdestructRefund

private def variableRules (op : Op) (evm after : Evm fork Meter)
    (child : Option (Message fork)) : Array GasRule :=
  let nonzero (n : Nat) := evm.stack.val[n]?.any (· != 0)
  match op with
  | .exp => #[.exponent (nonzero 1)]
  | .keccak256 => #[.hash (nonzero 1)]
  | .calldatacopy | .codecopy | .returndatacopy | .mcopy => #[.copy (nonzero 2)]
  | .extcodecopy => #[.copy (nonzero 3)] ++ externalCodeRules
  | .extcodesize => externalCodeRules
  | .balance | .extcodehash => accountRules
  | .log n => #[.logData (nonzero 1)] ++ whenRule (n.val > 0) .logTopics
  | .sload => storageRules evm false
  | .sstore => storageRules evm true
  | .create => creationRules evm after .create child
  | .create2 => creationRules evm after .create2 child
  | .selfdestruct => selfdestructRules evm after
  | _ => #[]
where
  accountRules := match evm.stack.val[0]? with
    | some word =>
      whenRule (fork ≥ .berlin) (.accountRead (accessAddress evm (toAddressMasked word)).1)
    | none => #[]
  externalCodeRules := accountRules ++ whenRule (fork ≥ .glamsterdam) .externalCodeRead

/-- The gas-rule evidence from a charged opcode step, including a step that reverts normally. -/
public def stepGasRules (evm : Evm fork Meter) (step : StepResult fork Meter) :
    Array String := Id.run do
  let (after, child) := match step with
    | .next after => (after, none)
    | .child caller message _ => (caller, some message)
  -- A step can return a frame that halted with an exceptional error.
  --
  -- Its gas change is not the price of a rule, so the step records nothing.
  if after.error.any (· != .revert) then return #[]
  let op := if h : evm.pc < evm.code.size then Op.ofByte fork evm.code[evm.pc] else some .stop
  let some op := op | return #[]
  let memory := whenRule (usesMemory op) (.memory (after.memory.size > evm.memory.size))
  -- A CALL-family step takes its charges from the charged step of this frame.
  --
  -- Its result is that of the step, so a call that halts gives no charges and no rules.
  let dynamic := if (callInstructionWithCharges (Meter := Meter) fork op).isSome then
      match (stepWithCharges fork evm).2 with
      | some (.call charge) => callRules fork charge
      | _ => #[]
    else variableRules op evm after child
  let rules := memory ++ dynamic
  let rules : Array GasRule := match fixedCharge fork op with
    | some .whole =>
      let price := GasMeter.gasHeld evm.gas - GasMeter.gasHeld after.gas
      #[.fixedPrice price] ++ rules
    | some .base => rules.push (.fixedPrice (Op.constantGas fork op))
    | none => rules
  return rules.map GasRule.label

end EthLib.Coverage
