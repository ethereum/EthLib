module

public import EthLib.Execution.Evm.Call.MessageCall
public import EthLib.Execution.Evm.OpTables
public import EthLib.Execution.Rpc.Config

/-!
# Gas coverage observer

The observer identifies gas rules from CALL-family charge evidence, operands and frame changes.

It records completed charges, including the memory charge of a normal REVERT.

It also names the rules of precompile prices, code deposits, child returns and frame halts.

A halt counts as partial when the failing operation paid a positive charge first.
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
  | accountRead (access : AccessKind)
  | externalCodeRead
  | sloadFixedPrice
  | sload (access : AccessKind)
  | sstore (access : AccessKind)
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
  | callAccess (access : AccessKind)
  | callDelegateAccess (access : AccessKind)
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
  | selfdestructBeneficiary (access : AccessKind)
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
  | .accountRead .warm => "opcode.account-read.warm"
  | .accountRead .cold => "opcode.account-read.cold"
  | .externalCodeRead => "opcode.external-code.read-charge"
  | .sloadFixedPrice => "opcode.sload.fixed-price"
  | .sload .warm => "opcode.sload.warm"
  | .sload .cold => "opcode.sload.cold"
  | .sstore .warm => "opcode.sstore.warm"
  | .sstore .cold => "opcode.sstore.cold"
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
  | .callAccess .warm => "opcode.call.warm-target"
  | .callAccess .cold => "opcode.call.cold-target"
  | .callDelegateAccess .warm => "opcode.call.warm-delegate"
  | .callDelegateAccess .cold => "opcode.call.cold-delegate"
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
  | .selfdestructBeneficiary .warm => "opcode.selfdestruct.warm-beneficiary"
  | .selfdestructBeneficiary .cold => "opcode.selfdestruct.cold-beneficiary-surcharge"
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

open EthLib.Execution.Evm.Precompiles

/-- The rule label of a precompile, from its name in EIP-7910. -/
private def precompileLabel (address : Nat) : String :=
  s!"precompile.{EthLib.Execution.Rpc.precompileName address}"

/-- The MODEXP pricing rules of `input`, or all of them at `fork` when it is absent. -/
private def modexpPrices (fork : Fork) (input : Option ByteArray) : Array String := Id.run do
  let some data := input | do
    let complexity := if fork ≥ .fusaka then #["complexity.flat", "complexity.double-square"]
      else if fork ≥ .berlin then #["complexity.word-square"]
      else #["complexity.up-to-64", "complexity.65-to-1024", "complexity.over-1024"]
    let price := if fork ≥ .berlin then #["floor", "above-floor"]
      else #["zero-price", "positive-price"]
    return complexity ++ price ++ #["iterations.short", "iterations.long", "iterations.zero-head",
      "iterations.nonzero-head", "iterations.minimum"]
  let lengths := Modexp.parseLengths data
  let size := max lengths.base lengths.modulus
  let complexity := if fork ≥ .fusaka then
      if size > Modexp.SMALL_LENGTH_BYTES then "complexity.double-square" else "complexity.flat"
    else if fork ≥ .berlin then "complexity.word-square"
    else if size ≤ 64 then "complexity.up-to-64"
    else if size ≤ 1024 then "complexity.65-to-1024"
    else "complexity.over-1024"
  let head := Modexp.exponentHead data lengths
  let short := decide (lengths.exponent ≤ Modexp.EXPONENT_HEAD_BYTES)
  let mut rules := #[complexity, if short then "iterations.short" else "iterations.long",
    if head = 0 then "iterations.zero-head" else "iterations.nonzero-head"]
  if short ∧ head.log2 = 0 then rules := rules.push "iterations.minimum"
  let cost := Modexp.requiredGas fork data lengths
  if fork < .berlin then return rules.push (if cost = 0 then "zero-price" else "positive-price")
  let minimum := if fork ≥ .fusaka then Modexp.MIN_GAS else 200
  return rules.push (if cost = minimum then "floor" else "above-floor")

/-- The discount rule of a multi-scalar multiplication, or all of them when `input` is absent. -/
private def msmPrices (input : Option ByteArray) (pairSize limit : Nat) : Array String :=
  match input with
  | none => ((List.range limit).map fun i => s!"discount.{i + 1}").toArray.push "max-discount"
  | some data =>
    let k := data.size / pairSize
    #[if k ≤ limit then s!"discount.{k}" else "max-discount"]

/-- The pricing rules of a precompile call, or all of them when `input` is absent. -/
private def precompilePrices (fork : Fork) (address : Nat) (input : Option ByteArray) :
    Array String :=
  let bySize (empty nonempty : String) := match input with
    | none => #[empty, nonempty]
    | some data => #[if data.isEmpty then empty else nonempty]
  match address with
  | 0x02 | 0x03 | 0x04 => #["base"] ++ bySize "zero-length" "per-word"
  | 0x05 => modexpPrices fork input
  | 0x06 => #[s!"fixed-price.{AltBn128.ecaddGas fork}"]
  | 0x07 => #[s!"fixed-price.{AltBn128.ecmulGas fork}"]
  | 0x08 =>
    let base := AltBn128.ecpairingGas fork 0
    let perPair := AltBn128.ecpairingGas fork 192 - base
    #[s!"base.{base}"] ++ bySize "zero-pairs" s!"per-pair.{perPair}"
  | 0x09 =>
    match input with
    | none => #["zero-rounds", "per-round"]
    | some data => #[if Blake2f.gasCost data = 0 then "zero-rounds" else "per-round"]
  | 0x0c => msmPrices input Bls12381.LENGTH_PER_PAIR_G1 Bls12381.G1_K_DISCOUNT.size
  | 0x0e => msmPrices input Bls12381.LENGTH_PER_PAIR_G2 Bls12381.G2_K_DISCOUNT.size
  | 0x0f => #["base", "per-pair"]
  | _ => #["fixed-price"]

/-- The precompile rules at `fork`. -/
private def precompileInventory (fork : Fork) : Array String := Id.run do
  let mut rules : Array String := #[]
  for address in Precompiles.ADDRESSES do
    if Precompiles.isPrecompile fork address then
      let mut labels := (precompilePrices fork address none).push "out-of-gas"
      if address = 0x05 ∧ fork ≥ .fusaka then
        labels := labels ++ #["oversize-base", "oversize-exponent", "oversize-modulus"]
      if 0x09 ≤ address ∧ address ≤ 0x11 then labels := labels.push "invalid-length"
      rules := rules ++ labels.map (fun name => s!"{precompileLabel address}.{name}")
  return rules

/-- The rule of a failed precompile call: a length error, out of gas, or none for other errors. -/
private def precompileFailure (fork : Fork) (address : Nat) (data : ByteArray) (gas : Nat) :
    Array String :=
  match Precompiles.run fork address data 0 with
  | some (.error (.modexp (.lengthTooLarge field _))) =>
    #[match field with
      | .base => "oversize-base"
      | .exponent => "oversize-exponent"
      | .modulus => "oversize-modulus"]
  | some (.error (.blake2f (.invalidInputLength _)))
  | some (.error (.pointEvaluation (.invalidInputLength _)))
  | some (.error (.bls12381 (.invalidInputLength _))) => #["invalid-length"]
  | _ => if (Precompiles.price fork address data).any (gas < ·) then #["out-of-gas"] else #[]

/-- The price rules of a precompile that succeeds, or the failure rule of one that fails.

The gas is the execution gas left after frame preparation.

A message that runs no precompile has no rule. -/
public def precompileGasRules {fork : Fork} (message : Message fork)
    (executionGasAtPrecompileStart : Nat) (error : Option EvmError) : Array String := Id.run do
  if message.disablePrecompiles then return #[]
  let some address := precompileAddress fork message | return #[]
  let labels := if error.isSome then
      precompileFailure fork address message.calldata executionGasAtPrecompileStart
    else precompilePrices fork address (some message.calldata)
  return labels.map fun name => s!"{precompileLabel address}.{name}"

/-- The code deposit, child return, refund and halt rules at `fork`. -/
private def frameInventory (fork : Fork) : Array String := Id.run do
  let mut rules := #["create.code-deposit.empty", "frame.return.after-success",
    "frame.return.zero-after-success", "frame.return.after-exceptional-halt",
    "frame.refund.kept", "frame.refund.dropped", "frame.refund.zero",
    "halt.stack-underflow", "halt.stack-overflow", "halt.out-of-gas", "halt.invalid-opcode",
    "halt.invalid-jump-dest", "halt.address-collision", "halt.precompile",
    "halt.after-partial-charge"]
  if fork < .glamsterdam then
    rules := rules.push "create.code-deposit.per-byte"
  else
    rules := rules ++ #["create.code-deposit.hash-per-word", "create.code-deposit.state-per-byte",
      "create.code-deposit.hash-out-of-gas", "create.code-deposit.state-out-of-gas",
      "frame.return.reservoir", "halt.invalid-parameter"]
  if fork < .homestead then rules := rules.push "create.code-deposit.frontier-out-of-gas"
  else rules := rules.push "create.code-deposit.out-of-gas"
  if (maxCodeSize fork).isSome then rules := rules.push "create.code-deposit.over-size-limit"
  if fork ≥ .byzantium then
    rules := rules ++ #["frame.return.after-revert", "frame.return.zero-after-revert",
      "halt.revert", "halt.write-in-static-context", "halt.out-of-bounds-read"]
  if fork ≥ .london then
    rules := rules ++ #["create.code-deposit.invalid-prefix", "halt.invalid-contract-prefix"]
  return rules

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
    rules := rules ++ #[.accountRead .warm, .accountRead .cold, .sload .warm, .sload .cold,
      .sstore .warm, .sstore .cold, .callAccess .warm, .callAccess .cold,
      .selfdestructBeneficiary .warm, .selfdestructBeneficiary .cold]
  else
    rules := rules.push .sloadFixedPrice
  if fork < .london then
    rules := rules.push .selfdestructRefund
  if fork ≥ .shapella then
    rules := rules.push .createInitCode
  if fork ≥ .pectra then
    rules := rules ++ #[.callDelegateAccess .warm, .callDelegateAccess .cold]
  return rules.map GasRule.label ++ precompileInventory fork ++ frameInventory fork

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The halt label, if any, for the error that stopped the frame. -/
public def haltRules : Option EvmError → Array String
  | some .stackUnderflow => #["halt.stack-underflow"]
  | some .stackOverflow => #["halt.stack-overflow"]
  | some .outOfGas => #["halt.out-of-gas"]
  | some (.invalidOpcode _) => #["halt.invalid-opcode"]
  | some (.invalidJumpDest _) => #["halt.invalid-jump-dest"]
  | some .writeInStaticContext => #["halt.write-in-static-context"]
  | some (.outOfBoundsRead ..) => #["halt.out-of-bounds-read"]
  | some (.invalidParameter _) => #["halt.invalid-parameter"]
  | some .invalidContractPrefix => #["halt.invalid-contract-prefix"]
  | some (.addressCollision _) => #["halt.address-collision"]
  | some (.precompile _) => #["halt.precompile"]
  | some .revert => #["halt.revert"]
  -- No error, or an error that aborts the whole run, halts no frame.
  | none | some (.state _) | some (.unspecifiedOpcode _) | some (.encoding _)
  | some (.wordOverflow _) | some (.unknownBlockHash _) | some (.forkNotYetSpecified _) => #[]
  -- The halts of frame transactions and of EIP-7851 have no gas rule of their own.
  | some .unavailable | some .selfDelegateWithoutDelegation | some .selfDelegateToZero
  | some (.impureInstruction _) | some (.protocolVerifierCall _) | some .selfDelegateWithOutput =>
    #[]

/-- The gas return, refund, reservoir, halt and precompile rules of a completed child frame. -/
public def childGasRules (child : Evm fork Meter) : Array String := Id.run do
  let unused := GasMeter.gasLeft child.gas
  let returned := match child.error with
    | none => if unused = 0 then "frame.return.zero-after-success" else "frame.return.after-success"
    | some .revert =>
      if unused = 0 then "frame.return.zero-after-revert" else "frame.return.after-revert"
    | some _ => "frame.return.after-exceptional-halt"
  let refund := if child.substate.refundCounter = 0 then "frame.refund.zero"
    else if child.error.isNone then "frame.refund.kept" else "frame.refund.dropped"
  let mut rules := #[returned, refund] ++ haltRules child.error
  if GasMeter.reservoir child.gas > 0 then rules := rules.push "frame.return.reservoir"
  return rules ++ precompileGasRules child.message child.message.gas child.error

/-- The partial-charge rule, if `run` fails after a positive charge succeeds.

The probe raises the error of an invalid code prefix after such a charge.

Elsewhere only the prefix check of a code deposit raises that error, and no probe runs it. -/
public def partialChargeRules {M : Type} (meter : GasMeter M)
    (run : GasMeter M → Option EvmError) : Array String :=
  let paid := EvmError.invalidContractPrefix
  let stop (pay : M → Nat → Except EvmError M) (gas : M) (amount : Nat) :
      Except EvmError M := do
    let after ← pay gas amount
    if amount > 0 then throw paid
    return after
  let probe := { meter with
    charge := stop (@GasMeter.charge M meter)
    chargeState := stop (@GasMeter.chargeState M meter) }
  if run probe = some paid then #["halt.after-partial-charge"] else #[]

/-- The partial-charge rule of a step that fails, unless its error is a revert or aborts the run.

A step that keeps its state reads returns its error in a halted frame. -/
public def failedStepRules (evm : Evm fork Meter) (error : EvmError) : Array String :=
  if error.aborts || error == .revert then #[] else
  partialChargeRules (inferInstance : GasMeter Meter) fun probe =>
    letI := probe
    match step fork evm with
    | .error e => some e
    | .ok (.next after) => after.error
    | .ok (.child _ _ _) => none

/-- The code deposit and partial-charge rules of a creation frame that stops without error. -/
private def depositRules (after : Evm fork Meter) : Array String := Id.run do
  if after.message.target.isSome then return #[]
  let code := after.output
  if code.isEmpty then return #["create.code-deposit.empty"]
  if fork ≥ .london ∧ code[0]? = some 0xef then return #["create.code-deposit.invalid-prefix"]
  let tooLarge := (maxCodeSize fork).any (· < code.size)
  if fork ≥ .glamsterdam ∧ tooLarge then return #["create.code-deposit.over-size-limit"]
  match chargeCodeDeposit fork after.gas code.size with
  | .error _ =>
    if fork < .homestead then return #["create.code-deposit.frontier-out-of-gas"]
    let failed := #["create.code-deposit.out-of-gas"]
    if fork < .glamsterdam then return failed
    -- From Glamsterdam, the deposit charges the hash cost, then the state gas.
    let paidHash := partialChargeRules (inferInstance : GasMeter Meter) fun probe =>
      letI := probe
      match chargeCodeDeposit fork after.gas code.size with
      | .error e => some e
      | .ok _ => none
    if paidHash.isEmpty then return failed.push "create.code-deposit.hash-out-of-gas"
    return failed ++ #["create.code-deposit.hash-per-word", "create.code-deposit.state-out-of-gas"]
      ++ paidHash
  | .ok _ =>
    if tooLarge then
      return #["create.code-deposit.per-byte", "create.code-deposit.over-size-limit",
        "halt.after-partial-charge"]
    if fork ≥ .glamsterdam then
      return #["create.code-deposit.hash-per-word", "create.code-deposit.state-per-byte"]
    return #["create.code-deposit.per-byte"]

/-- The partial charge or code deposit rules for a step that stops the frame. -/
public def terminalStepRules (before after : Evm fork Meter) : Array String :=
  if after.running then #[] else
  match after.error with
  | some e => failedStepRules before e
  | none => depositRules after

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
  let access := (accessStorageKey evm address key).1
  if !write then return #[if fork ≥ .berlin then .sload access else .sloadFixedPrice]
  let accessRules := whenRule (fork ≥ .berlin) (.sstore access)
  let some new := evm.stack.val[1]? | return accessRules
  let original := evm.state.getStorageOriginal address key
  let current := evm.state.getStorage address key
  return accessRules ++ storageWriteRules (fork := fork) original current new

private def callRules (fork : Fork) (charge : CallCharge) : Array GasRule := Id.run do
  let mut rules := whenRule (fork ≥ .berlin) (.callAccess charge.targetAccess.kind)
  if let some delegateAccess := charge.delegateAccess then
    rules := rules.push (.callDelegateAccess delegateAccess.kind)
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
  let access := (accessAddress evm beneficiary).1
  let creates := selfdestructCreatesAccount fork evm.state evm.message.currentTarget beneficiary
  return whenRule (fork ≥ .berlin) (.selfdestructBeneficiary access) ++
    whenRule (creates && selfdestructCost fork access true > selfdestructCost fork access false)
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
