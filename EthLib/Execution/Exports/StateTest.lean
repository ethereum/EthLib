module

public import EthLib.Base.Json.Document
public import EthLib.Cryptography.Secp256k1.Sign
public import EthLib.Execution.Blocks.GenesisFile
public import EthLib.Execution.Exports.Transactions

/-!
# `Exports.StateTest`

The C-ABI export of a state test runner: each entry of a state test file, run and checked.

A state test gives a state, a block and a transaction, and the root that the state must reach.

The readers of a genesis file read its numbers, bytes and state, and the run export runs it.

Source: the [state test format][format] of execution-spec-tests, at commit `10eaa63`.

[format]: https://github.com/ethereum/execution-spec-tests/blob/10eaa63d5da2f50b63d4359968f36542212f9f50/docs/running_tests/test_formats/state_test.md
-/

@[expose] public section

namespace EthLib.Execution.Transactions.Exports

open Lean (Json)
open EthLib.Exports (Result PyValue pyExport toResult rejectArgument)
open EthLib.Base
open EthLib.Serialization.Rlp
open EthLib.Execution.Blocks.GenesisFile (Error readNat readBounded readWord readBytes readFixed
  readPadded readAlloc optional required)

/-- The fork of a network as the test fixtures name it, or none for a network that EthLib lacks. -/
def forkOfNetwork : String → Option Fork
  | "Frontier" => some .frontier
  | "Homestead" => some .homestead
  | "EIP150" | "TangerineWhistle" => some .tangerineWhistle
  | "EIP158" | "SpuriousDragon" => some .spuriousDragon
  | "Byzantium" => some .byzantium
  | "Constantinople" => some .constantinople
  | "ConstantinopleFix" | "Petersburg" => some .petersburg
  | "Istanbul" => some .istanbul
  | "Berlin" => some .berlin
  | "London" => some .london
  | "Merge" | "Paris" => some .paris
  | "Shanghai" => some .shapella
  | "Cancun" => some .dencun
  | "Prague" => some .pectra
  | "Osaka" => some .fusaka
  | "BPO1" => some .bpo1
  | "BPO2" => some .bpo2
  | "BPO3" => some .bpo3
  | "BPO4" => some .bpo4
  | "BPO5" => some .bpo5
  | "Amsterdam" => some .glamsterdam
  | _ => none

/-- The items of a JSON array, each read by `f`. -/
def readList {α : Type} (field : String) (f : Json → Except Error α) :
    Json → Except Error (List α)
  | .arr items => items.toList.mapM f
  | _ => throw (.invalid field "not a JSON array")

/-- The value of the first of `names` that `j` has, for a field with two spellings. -/
def firstOf (j : Json) (names : List String) : Except Error Json :=
  (names.findSome? (optional j)).elim (throw (.missing (names.headD ""))) pure

/-- An entry of an access list: its address and its storage keys. -/
def readAccess (j : Json) : Except Error Access := do
  return { account := ← readFixed "accessList.address" 20 (← required j "address")
           slots := ← readList "accessList.storageKeys" (readFixed "accessList.storageKeys" 32)
             (← required j "storageKeys") }

/-- An authorization of EIP-7702, with its parity in `v` or `yParity`. -/
def readAuthorization (j : Json) : Except Error Authorization := do
  return { chainId := ← readWord "authorization.chainId" (← required j "chainId")
           address := ← readFixed "authorization.address" 20 (← required j "address")
           nonce := (← readBounded "authorization.nonce" 64 (← required j "nonce")).toUInt64
           yParity := (← readBounded "authorization.v" 8 (← firstOf j ["v", "yParity"])).toUInt8
           r := ← readWord "authorization.r" (← required j "r")
           s := ← readWord "authorization.s" (← required j "s") }

/-- A signed transaction of a t8n input, of the type that its fields imply.

A gas price makes it legacy, or of type 1 with an access list.

Blob hashes make it type 3, an authorization list type 4, and otherwise it is type 2. -/
def readT8nTransaction (j : Json) : Except Error Transaction := do
  let word (field : String) : Except Error U256 := do readWord field (← required j field)
  let (nonce, value) := (← word "nonce", ← word "value")
  let (r, s, v) := (← word "r", ← word "s", ← word "v")
  -- Each of these fields has two names, and either is read.
  let gas ← readWord "gasLimit" (← firstOf j ["gasLimit", "gas"])
  let data ← readBytes "data" (← firstOf j ["data", "input"])
  -- An empty or null recipient creates a contract.
  let to ← match optional j "to" with
    | none | some (.str "") => pure none
    | some a => some <$> readFixed "to" 20 a
  let chainId := (← (optional j "chainId").elim (pure 1) (readBounded "chainId" 64)).toUInt64
  let accessList ← (optional j "accessList").elim (pure []) (readList "accessList" readAccess)
  let tx ← match optional j "gasPrice" with
    | some price =>
      -- A transaction may not give both a gas price and the fees of EIP-1559.
      if (optional j "maxFeePerGas").isSome || (optional j "maxPriorityFeePerGas").isSome then
        throw (.invalid "gasPrice" "given with the fees of EIP-1559")
      -- Nor may it name the type of a blob or set-code transaction, which have no gas price.
      if ["blobVersionedHashes", "authorizationList", "maxFeePerBlobGas"].any
          (optional j · |>.isSome) then
        throw (.invalid "gasPrice" "given with the fields of a blob or set-code transaction")
      let gasPrice ← readWord "gasPrice" price
      if (optional j "accessList").isNone then
        pure (.legacy { nonce, gasPrice, gas, to, value, data, v, r, s })
      else pure (.accessList { chainId, nonce, gasPrice, gas, to, value, data, accessList
                               yParity := v, r, s })
    | none => do
      -- A field of one typed transaction may not come with the fields of another.
      if (optional j "blobVersionedHashes").isSome && (optional j "authorizationList").isSome then
        throw (.invalid "authorizationList" "given with the blob hashes of a blob transaction")
      if (optional j "maxFeePerBlobGas").isSome && (optional j "blobVersionedHashes").isNone then
        throw (.invalid "maxFeePerBlobGas" "given without the blob hashes of a blob transaction")
      let maxPriorityFeePerGas ← word "maxPriorityFeePerGas"
      let maxFeePerGas ← word "maxFeePerGas"
      match optional j "blobVersionedHashes", optional j "authorizationList", to with
      | some hashes, _, some to =>
        pure (.blob { chainId, nonce, maxPriorityFeePerGas, maxFeePerGas, gas, to, value, data
                      accessList, yParity := v, r, s
                      maxFeePerBlobGas := ← word "maxFeePerBlobGas"
                      blobVersionedHashes := ← readList "blobVersionedHashes"
                        (fun h => Cryptography.Kzg.VersionedHash.mk <$>
                          readFixed "blobVersionedHashes" 32 h) hashes })
      | none, some auths, some to =>
        pure (.setCode { chainId, maxPriorityFeePerGas, maxFeePerGas, gas, to, value, data
                         accessList, yParity := v, r, s
                         nonce := (← readBounded "nonce" 64 (← required j "nonce")).toUInt64
                         authorizations := ← readList "authorizationList" readAuthorization auths })
      | none, none, _ =>
        pure (.feeMarket { chainId, nonce, maxPriorityFeePerGas, maxFeePerGas, gas, to, value,
                           data, accessList, yParity := v, r, s })
      | _, _, none => throw (.missing "to")
  -- A given type must be the one that the fields imply.
  if let some type := optional j "type" then
    unless (← readNat "type" type) = tx.type.toByte.toNat do
      throw (.invalid "type" s!"not the type {tx.type.toByte} of the fields")
  return tx

/-- The hash of block `n` in a test without a chain: the Keccak-256 of the decimal text of `n`.

A test gives it to a block whose hash it does not list. -/
def testBlockHash (n : Nat) : Hash32 :=
  Cryptography.Hash.Keccak.keccak256 (toString n).toUTF8

/-- The hashes of the blocks before block `number`, at most 256, oldest first, for a state test.
-/
def stateTestBlockHashes (number : Nat) : List Hash32 :=
  (List.range (min number 256)).map fun i => testBlockHash (number - min number 256 + i)

/-- The block of a state test as the ten items that the run export reads.

A field of a later fork that the test leaves out is 0. -/
def stateTestEnvironmentItem (env : Json) : Except Blocks.GenesisFile.Error Item := do
  -- A number that the block must give, or that may be missing and is then 0.
  let number (field : String) : Except Blocks.GenesisFile.Error Nat := do
    readNat s!"env.{field}" (← required env field)
  let numberOr0 (field : String) : Except Blocks.GenesisFile.Error Nat :=
    (optional env field).elim (pure 0) (readNat s!"env.{field}")
  let coinbase ← readFixed "env.currentCoinbase" 20 (← required env "currentCoinbase")
  let random ← (optional env "currentRandom").elim (pure (Vector.replicate 32 0))
    (readPadded "env.currentRandom" 32)
  let blockNumber ← number "currentNumber"
  -- The fields in the order of the run export.
  return .list [Codec.toItem coinbase, Codec.toItem (← number "currentGasLimit"),
    Codec.toItem blockNumber, Codec.toItem (← number "currentTimestamp"),
    Codec.toItem (← number "currentDifficulty"), Codec.toItem (← numberOr0 "currentBaseFee"),
    Codec.toItem random, Codec.toItem (← numberOr0 "currentExcessBlobGas"),
    Codec.toItem (stateTestBlockHashes blockNumber), Codec.toItem (← numberOr0 "slotNumber")]

/-- The message of an error of a reader of a state test. -/
def readMessage {α : Type} (result : Except Blocks.GenesisFile.Error α) : Except String α :=
  result.mapError Blocks.GenesisFile.Error.message

/-- The message of an error of a step of an export. -/
def exportMessage {α : Type} (result : Result α) : Except String α :=
  result.mapError (·.2)

/-- A transaction with the signature `(r, s)` and the recovery parity `odd`.

An unsigned legacy transaction holds the `v` of parity 0, as EIP-155 or the Yellow Paper sets it. -/
def withSignature (tx : Transaction) (r s : U256) (odd : Bool) : Transaction :=
  let parity : U256 := if odd then 1 else 0
  match tx with
  | .legacy t => .legacy { t with v := t.v + parity, r, s }
  | .accessList t => .accessList { t with yParity := parity, r, s }
  | .feeMarket t => .feeMarket { t with yParity := parity, r, s }
  | .blob t => .blob { t with yParity := parity, r, s }
  | .setCode t => .setCode { t with yParity := parity, r, s }
  -- A frame transaction of EIP-8141 has no ECDSA signature, so it stays as it is.
  | .frame t => .frame t

/-- The transaction of a post entry in the indexed form, signed with the test's `secretKey`.

`indexes` picks the data and its access list, the gas limit and the value from `transaction`.

Its own `chainId`, else that of the test, is its chain.

From Spurious Dragon, a legacy one that gives `chainId` signs it by EIP-155. -/
def indexedTransaction (fork : Fork) (chainId : UInt64) (tx indexes : Json) :
    Except String Transaction := do
  let .obj fields := tx | throw "transaction: not a JSON object"
  -- The item of a list of `transaction` at the index of `indexes` that it goes by.
  let pick (field index : String) : Except String (List (String × Json)) := do
    match optional tx field with
    | none => pure []
    | some (.arr items) =>
      let i ← readMessage (readNat s!"indexes.{index}" (← readMessage (required indexes index)))
      let some item := items[i]? | throw s!"indexes.{index}: transaction.{field} has no item {i}"
      pure [(if field = "accessLists" then "accessList" else field, item)]
    | some _ => throw s!"transaction.{field}: not a JSON array"
  let listed := ["data", "gasLimit", "value", "accessLists", "secretKey", "sender", "chainId"]
  let given := optional tx "chainId"
  let chain ← given.elim (pure chainId.toNat) (readMessage ∘ readBounded "transaction.chainId" 64)
  -- The unsigned form has the `v` or the parity of a signature with parity 0.
  --
  -- A legacy transaction signs its chain by EIP-155 from Spurious Dragon, when the test gives one.
  let access ← pick "accessLists" "data"
  let legacy := (optional tx "gasPrice").isSome && access.all (·.2 == Json.null)
  let v := if !legacy then 0 else if given.isSome && .spuriousDragon ≤ fork then 35 + 2 * chain
    else 27
  -- The signature is zero until the key signs the transaction below.
  let zero := Json.str "0x0"
  let unsigned ← readMessage (readT8nTransaction (Json.mkObj
    ((fields.toList.filter fun (k, _) => k ∉ listed) ++ (← pick "data" "data") ++
      (← pick "gasLimit" "gas") ++ (← pick "value" "value") ++ access ++
      [("chainId", .num chain), ("v", .num v), ("r", zero), ("s", zero)])))
  let some keyJson := optional tx "secretKey" | throw "transaction.secretKey: missing"
  let key ← readMessage (readFixed "transaction.secretKey" 32 keyJson)
  let some secret := Cryptography.Secp256k1.Fn.ofBytes? key.toList
    | throw "transaction.secretKey: not below the order of the group"
  let (hash, _) ← (signingInput fork unsigned).mapError message
  let (r, s, odd) ← (Cryptography.Secp256k1.Ecdsa.sign secret hash).mapError
    fun e => s!"transaction.secretKey: {repr e}"
  return withSignature unsigned (BitVec.ofNat 256 r.val) (BitVec.ofNat 256 s.val) odd

/-- Whether a refusal is one that an exception name of a state test stands for.

`type` is the type byte of the transaction, where its bytes or a typed creation give one.

The names come from the fixtures; a name that no case lists never matches.

EthLib has one error for the intrinsic gas and the floor, so their two names are not told apart.
-/
def namesRefusal (type : Option UInt8) : String → InclusionError → Bool
  | "GAS_ALLOWANCE_EXCEEDED", .gasAllowanceExceeded .. => true
  | "INSUFFICIENT_ACCOUNT_FUNDS", .insufficientBalance .. => true
  | "NONCE_MISMATCH_TOO_HIGH", .nonceTooHigh .. => true
  | "NONCE_MISMATCH_TOO_LOW", .nonceTooLow .. => true
  | "NONCE_IS_MAX", .transaction (.nonceOverflow _) => true
  | "SENDER_NOT_EOA", .senderNotEoa _ => true
  | "INSUFFICIENT_MAX_FEE_PER_GAS", .insufficientMaxFeePerGas .. => true
  | "INSUFFICIENT_MAX_FEE_PER_BLOB_GAS", .insufficientMaxFeePerBlobGas .. => true
  | "TYPE_3_TX_MAX_BLOB_GAS_ALLOWANCE_EXCEEDED", .blobGasLimitExceeded .. => true
  | "TYPE_3_TX_BLOB_COUNT_EXCEEDED", .transaction (.blobCountExceeded _) => true
  | "TYPE_3_TX_INVALID_BLOB_VERSIONED_HASH", .transaction (.invalidBlobVersionedHash ..) => true
  | "TYPE_3_TX_ZERO_BLOBS", .transaction .noBlobData => true
  | "INTRINSIC_GAS_TOO_LOW", .transaction (.insufficientGas ..) => true
  -- From Amsterdam, the fixtures give this name to an intrinsic gas above the cap of EIP-7825.
  | "INTRINSIC_GAS_TOO_LOW", .transaction (.intrinsicGasAboveLimit _) => true
  | "INTRINSIC_GAS_BELOW_FLOOR_GAS_COST", .transaction (.insufficientGas ..) => true
  | "GAS_LIMIT_EXCEEDS_MAXIMUM", .transaction (.gasLimitExceeded _) => true
  | "PRIORITY_GREATER_THAN_MAX_FEE_PER_GAS", .transaction (.priorityFeeGreaterThanMaxFee ..) => true
  | "INITCODE_SIZE_EXCEEDED", .transaction (.initCodeTooLarge _) => true
  -- A typed transaction before the fork of its type does not decode.
  | "TYPE_1_TX_PRE_FORK", .transaction (.unsupportedType 1) => true
  | "TYPE_2_TX_PRE_FORK", .transaction (.unsupportedType 2) => true
  | "TYPE_3_TX_PRE_FORK", .transaction (.unsupportedType 3) => true
  | "TYPE_4_TX_PRE_FORK", .transaction (.unsupportedType 4) => true
  | "INVALID_SIGNATURE_VRS", .transaction .invalidSignature => true
  | "INVALID_CHAINID", .transaction (.wrongChainId ..) => true
  | "TYPE_4_EMPTY_AUTHORIZATION_LIST", .transaction .emptyAuthorizationList => true
  -- A type 3 or type 4 transaction that creates a contract has an empty target, field 5 from 0.
  | "TYPE_3_TX_CONTRACT_CREATION", .transaction (.decoding (.inField 5 (.wrongLength 20 0))) =>
    type == some 3
  | "TYPE_4_TX_CONTRACT_CREATION", .transaction (.decoding (.inField 5 (.wrongLength 20 0))) =>
    type == some 4
  | _, _ => false

/-- Whether a refusal names one of the exceptions `names`, separated by `|`. -/
def exceptionMatches (names : String) (refusal : InclusionError) (type : Option UInt8) : Bool :=
  (names.splitOn "|").any fun name =>
    match (String.ofList (name.toList.filter (!·.isWhitespace))).dropPrefix?
        "TransactionException." with
    | some key => namesRefusal type key.toString refusal
    | none => false

/-- How the transaction of a post entry went: refused before it ran, or run. -/
inductive StateTestRun where
  /-- It does not decode, or it may not enter the block, for the reason given. -/
  | refused (reason : InclusionError)
  /-- It ran, with its output, its logger and the state root after it. -/
  | ran (out : TransactionOutput) (tracer : Rpc.Tracer) (root : Hash32)

/-- The result of one post entry: its root, whether it passed, its trace lines and its error.

The root is that of the state after the transaction, or of the state before when it is refused.
-/
structure StateTestEntry where
  /-- The state root that the run reached. -/
  root : Hash32
  /-- Whether the run reached the root, the logs and the receipt, or was refused as expected. -/
  pass : Bool
  /-- The trace lines when the runner traces: those of EIP-3155 of a run, or the root alone. -/
  lines : List String
  /-- Why the entry did not pass, if it did not. -/
  error : Option String

/-- Run one post entry of the state test `test` at `fork`, on the state `pre` and block `envItem`.

An entry that expects an exception passes when a refusal names one and the state is unchanged.
-/
def runStateTestEntry (fork : Fork) (chainId : UInt64) (pre : State.State) (envItem : Item)
    (trace : Bool) (test entry : Json) : Except String StateTestEntry := do
  let expected ← readMessage (readFixed "post.hash" 32 (← readMessage (required entry "hash")))
  let logs ← readMessage (readFixed "post.logs" 32 (← readMessage (required entry "logs")))
  let env ← (ofEnvironmentItem fork chainId envItem).mapError
    fun e => s!"block environment rejected: {rlpMessage e}"
  let preRoot ← exportMessage (State.Exports.rootOf pre)
  let some preRoot := Base.exactBytes? 32 preRoot | throw "a state root is not 32 bytes"
  let block : State.BlockState :=
    { preState := pre, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅
      storageClears := ∅ }
  -- The bytes of the transaction, or else its indexed form; bytes that do not decode are refused.
  --
  -- The type byte of the bytes, where they give one, tells which exceptions a decoding names.
  let (decoded, type) ← match optional entry "txbytes" with
    | some bytes => do
      let bytes ← readMessage (readBytes "post.txbytes" bytes)
      let type := bytes.data[0]?.filter (· < 0x80)
      pure (decodeTransaction fork bytes, type)
    | none => do
      let tx ← readMessage (required test "transaction")
      let indexes ← readMessage (required entry "indexes")
      let created := match optional tx "to" with
        | none | some (.str "") => true
        | _ => false
      let typed := (optional tx "blobVersionedHashes").isSome ||
        (optional tx "authorizationList").isSome
      if created && typed then do
        -- A blob or set-code transaction has no form without a target, so it is read with one.
        let .obj fields := tx | throw "transaction: not a JSON object"
        let placed := Json.mkObj ((fields.toList.filter (·.1 != "to")) ++
          [("to", .str ("0x" ++ String.ofList (List.replicate 40 '0')))])
        let signed ← indexedTransaction fork chainId placed indexes
        -- Its bytes with the target emptied are refused as the bytes of a test are.
        --
        -- A fork without its type refuses the type; otherwise the empty target, field 5, fails.
        let refusal : TransactionError := if signed.type.since ≤ fork
          then .decoding (.inField 5 (.wrongLength 20 0)) else .unsupportedType signed.type.toByte
        pure (.error refusal, some signed.type.toByte)
      else
        pure (.ok (← indexedTransaction fork chainId tx indexes), none)
  -- A refusal names a rule of the transaction; an error of the run itself is an error.
  let run ← match decoded with
    | .error e => pure (StateTestRun.refused (.transaction e))
    | .ok tx =>
      match checkInclusion env.chainId env .zero (.ofBlock block) tx with
      | .error e => pure (.refused e)
      | .ok _ => do
        let (out, tracer, root) ← exportMessage (traceOn env pre tx)
        pure (.ran out tracer root)
  let mismatch (what : String) (got want : Hash32) :=
    s!"post {what} mismatch: got {hexString got.toList}, want {hexString want.toList}"
  let entryResult (root : Hash32) (lines : List String) (error : Option String) : StateTestEntry :=
    { root, pass := error.isNone, lines, error }
  -- A refused transaction runs no step, so its trace is the line of its root alone.
  let refusedLines := if trace then [objectLine [("stateRoot", .str (hexString preRoot.toList))]]
    else []
  match optional entry "expectException", run with
  -- The transaction must be refused for an exception it names, and the state stays as it was.
  | some names, .refused refusal =>
    let .str names := names | throw "post.expectException: not a string"
    let emptyLogs := Cryptography.Hash.Keccak.keccak256 (ByteArray.mk #[0xc0])
    return entryResult preRoot refusedLines <|
      if !exceptionMatches names refusal type then
        some s!"expected {names}, got {inclusionMessage refusal}"
      else if preRoot != expected then some (mismatch "state root" preRoot expected)
      else if emptyLogs != logs then some (mismatch "logs hash" emptyLogs logs)
      else none
  | none, .refused refusal =>
    return entryResult preRoot refusedLines (some (inclusionMessage refusal))
  | expectation, .ran out tracer root =>
    let got ← exportMessage (logsHashOf out)
    let lines := if trace then (Rpc.eip3155Lines fork (.ofRun out tracer) root).map objectLine
      else []
    -- The receipt of the entry may pin the gas used and the success.
    let receipt ← match optional entry "receipt" with
      | none => pure (Json.mkObj [])
      | some (.obj fields) => pure (.obj fields)
      | some _ => throw "post.receipt: not a JSON object"
    let gas ← (optional receipt "cumulativeGasUsed").mapM (readMessage ∘ readNat "receipt.gas")
    -- A status is `true` or `false`, or the 1 or 0 of a receipt.
    let status ← (optional receipt "status").mapM fun
      | .bool b => pure b
      | j => do
        match ← readMessage (readNat "receipt.status" j) with
        | 0 => pure false
        | 1 => pure true
        | n => throw s!"post.receipt.status: {n} is not 0 or 1"
    return entryResult root lines <|
      if let some names := expectation then
        some s!"expected {names.compress}, but the transaction ran"
      else if root != expected then some (mismatch "state root" root expected)
      else if got != logs then some (mismatch "logs hash" got logs)
      else if gas.any (· ≠ out.gasUsed) then some s!"receipt gas used mismatch: got {out.gasUsed}"
      else if status.any (· ≠ out.error.isNone) then some "receipt status mismatch"
      else none

/-- An entry that could not run, with the reason, and the zero root. -/
def failedStateTestEntry (reason : String) : StateTestEntry :=
  { root := Vector.replicate 32 0, pass := false, lines := [], error := some reason }

/-- Check that the blob schedule that a state test gives for `network` is the one of `fork`.

EthLib runs each fork with its own blob schedule, so it declines a test that sets another.

A schedule that a test gives must be an object, and from Cancun it needs an entry for the fork. -/
def checkBlobSchedule (fork : Fork) (network : String) (test : Json) : Except String Unit := do
  -- A test without blob schedules runs with that of the fork; a null one is not an object.
  let config := (optional test "config").getD (Json.mkObj [])
  let .ok schedules := config.getObjVal? "blobSchedule" | pure ()
  let .obj _ := schedules | throw "config.blobSchedule: not a JSON object"
  if h : .dencun ≤ fork then
    -- Blob schedules that leave out the fork of the run give it none, which EthLib cannot run.
    let some j := optional schedules network
      | throw s!"unsupported blob schedule: config.blobSchedule has no entry for {network}"
    let .obj _ := j | throw s!"config.blobSchedule.{network}: not a JSON object"
    let ours := Fees.BlobBaseFee.blobSchedule fork h
    let field (name : String) : Except String Nat := do
      readMessage (readNat s!"config.blobSchedule.{network}.{name}"
        (← readMessage (required j name)))
    unless (← field "target", ← field "max", ← field "baseFeeUpdateFraction") ==
        (ours.target.toNat, ours.max.toNat, ours.baseFeeUpdateFraction) do
      throw s!"unsupported blob schedule: config.blobSchedule.{network} is not that of the fork"

/-- The line of the result of one post entry, in the fields that state test runners write. -/
def stateTestResultLine (name network : String) (entry : StateTestEntry) : String :=
  objectLine ([("name", .str name), ("pass", .bool entry.pass),
    ("stateRoot", .str (hexString entry.root.toList)), ("fork", .str network)] ++
    (entry.error.map fun e => [("error", Json.str e)]).getD [])

/-- The results of every post entry of one test of a state test file, with its trace lines. -/
def runStateTestCase (trace : Bool) (name : String) (test : Json) :
    Except String (List ((List String × String) × Bool)) := do
  -- A config that is given must be an object, or its chain and schedules would read as absent.
  if let some config := optional test "config" then
    let .obj _ := config | throw "config: not a JSON object"
  let pre ← readMessage (readAlloc (← readMessage (required test "pre")))
  let envItem ← readMessage (stateTestEnvironmentItem (← readMessage (required test "env")))
  -- The chain is 1 when the test names none.
  let chainId ← match (optional test "config").bind (optional · "chainid") with
    | none => pure 1
    | some j => (·.toUInt64) <$> readMessage (readBounded "config.chainid" 64 j)
  let some (.obj posts) := optional test "post" | throw "post: not a JSON object"
  posts.toList.flatMapM fun (network, entries) => do
    let .arr entries := entries | throw s!"post.{network}: not a JSON array"
    entries.toList.mapM fun entry => do
      -- A network that EthLib lacks is a failed entry, not an error of the file.
      let result ← match forkOfNetwork network with
        | none => pure (failedStateTestEntry s!"unsupported fork {network}")
        | some fork =>
          match checkBlobSchedule fork network test *>
              runStateTestEntry fork chainId pre envItem trace test entry with
          | .ok result => pure result
          | .error reason => pure (failedStateTestEntry reason)
      return ((result.lines, stateTestResultLine name network result), result.pass)

/-- Run each post entry of each test of a state test file, given as its text.

It returns the EIP-3155 lines when `trace` holds, the results as JSON, and whether all passed. -/
def stateTestOf (args : String × Bool) : Result (List String × String × Bool) := do
  let (text, trace) := args
  -- A file that is not JSON, or not an object of tests, is an error of the argument.
  let file ← match Base.Json.ofText text with
    | .ok (.obj tests) => pure tests
    | .ok _ => rejectArgument none "a state test file is not a JSON object"
    | .error e => rejectArgument none s!"a state test file is not JSON: {e}"
  let results ← match file.toList.flatMapM fun (name, test) => runStateTestCase trace name test with
    | .ok results => pure results
    | .error reason => rejectArgument none reason
  return (results.flatMap (·.1.1), "[" ++ ",\n".intercalate (results.map (·.1.2)) ++ "]",
    results.all (·.2))

/-- Run each post entry of each test of a state test file, given as its text.

With `trace`, it gives the EIP-3155 lines of each run, or the root line alone for a refusal.

It gives the result of each entry as a JSON array, then whether every entry passed.

Each result has the name, pass, state root and fork of its entry, and its error if any. -/
@[export eth_state_test]
def stateTestExport (args : PyValue) : Result PyValue :=
  pyExport stateTestOf args

end EthLib.Execution.Transactions.Exports
