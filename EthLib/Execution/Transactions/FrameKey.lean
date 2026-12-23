module

public import EthLib.Execution.Evm.Delegation
public import EthLib.Execution.Evm.FrameApproval
public import EthLib.Execution.Evm.Gas.Prices
public import EthLib.Execution.Evm.ProtocolVerifiers

/-!
# `Transactions.FrameKey`

A keyed account runs the [default code][default] and proves its [stored key][key].

[default]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#delegation-to-the-default-code
[key]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#account-key
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

/-- Whether a code is the keyed indicator, which selects the default code from Hegotá. -/
def isKeyedCode (fork : Fork) (code : ByteArray) : Bool :=
  -- EIP-8141, Delegation to the default code: `0xef0101 || DEFAULT_ACCOUNT`.
  decide (.hegota ≤ fork) && code == ecdsaDisabledIndicator DEFAULT_ACCOUNT

/-- Whether the target holds the indicator of a keyed account.

A missing code takes the ordinary call path, which reports the state error. -/
def isKeyedAccount (fork : Fork) (state : TransactionState) (target : Address) : Bool :=
  (state.getAccountCode target).toOption.any (isKeyedCode fork)

/-- The recipient code to resolve at the start of a transaction or one of its frames.

Only a top-level frame uses the native [default code][default] at a keyed account.

[default]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#delegation-to-the-default-code -/
def firstFrameCode (fork : Fork) (framed : Bool) (target : Address) (code : ByteArray) :
    ByteArray :=
  -- EIP-8141, Delegation to the default code: a frame that runs it does not follow the indicator.
  --
  -- Keeping the original code address lets an active precompile run before the default code.
  if framed ∧ !isProtocolVerifier fork target ∧ isKeyedCode fork code then .empty else code

/-- The result of checking a stored key, with the gas left and the slots read. -/
structure KeyCheck where
  /-- A missing result means an exceptional halt for lack of execution gas. -/
  result : Option Bool
  /-- Execution gas after the reads. -/
  gasLeft : Nat
  /-- The slots that the account paid to read, even if it then reverts or halts. -/
  slots : List Bytes32

/-- Record the reads of the key for the block access list of EIP-7928. -/
def KeyCheck.record (check : KeyCheck) (state : TransactionState) (target : Address) :
    TransactionState :=
  let read := check.slots.foldl (fun s key => s.recordStorageRead target key) state
  { state with storageReads := read.storageReads }

/-- On success the slots read for the key stay warm for the next frame. -/
def KeyCheck.warmKeys (check : KeyCheck) (warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32))
    (target : Address) : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32) :=
  -- EIP-2929, Storage read changes: add each pair to the accessed storage keys.
  check.slots.foldl (fun keys key => keys.alter target fun old =>
    some (match old with | some ks => ks.insert key | none => (∅ : Std.ExtTreeSet _).insert key))
    warm

/-- The stored verifier accepts a claim on the 32-byte or the 40-byte signature hash. -/
def provesKey (env : FrameTxEnv) (verifier : Address) (key : ByteArray) : Bool :=
  -- EIP-8141, Account key: the two lengths precede the key and the 32-byte or 40-byte hash.
  let claim := fun (msg : ByteArray) =>
    (⟨#[key.size.toUInt8, msg.size.toUInt8]⟩ : ByteArray) ++ key ++ msg
  env.provesClaim verifier.toU256 (claim (bytesOfVector env.signatureHash)) ||
    env.provesClaim verifier.toU256 (claim (bytesOfVector env.signatureHash40))

/-- The price of a slot read in the default code, as for [SLOAD][sload].

[sload]: https://eips.ethereum.org/EIPS/eip-2929#storage-read-changes -/
def keyReadCost (fork : Fork) (warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32))
    (target : Address) (slot : Bytes32) : Nat :=
  -- Each slot is distinct, so its price depends only on the warm keys at entry.
  sloadCost fork (if warm[target]?.any (·.contains slot) then .warm else .cold)

/-- Check the key of a keyed account against the resolved claims of its transaction.

The first two words hold a key of up to 43 bytes, after the verifier and the length byte. -/
def checkAccountKey (fork : Fork) (state : TransactionState) (env : FrameTxEnv) (target : Address)
    (gas : Nat) (warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) : KeyCheck :=
  -- EIP-8141, Account key: read the first two words in order, charging each before the read.
  let slot0 := KEY_SLOT.toBeBytes
  let slot1 := U256.toBeBytes (KEY_SLOT + 1)
  let slot2 := U256.toBeBytes (KEY_SLOT + 2)
  let oneWordCost := keyReadCost fork warm target slot0
  if gas < oneWordCost then { result := none, gasLeft := 0, slots := [] } else
  let twoWordsCost := oneWordCost + keyReadCost fork warm target slot1
  if gas < twoWordsCost then { result := none, gasLeft := 0, slots := [slot0] } else
  let word := (state.getStorage target slot0).toBeBytes
  -- The first 20 bytes name the verifier.
  let verifier : Address := Vector.ofFn fun i => word[i.val]
  -- The next byte gives the key length k, with 32 <= k <= 64.
  let k := word[20].toNat
  if k < 32 ∨ 64 < k then
    { result := some false, gasLeft := gas - twoWordsCost, slots := [slot0, slot1] } else
  let data := bytesOfVector word ++ bytesOfVector (state.getStorage target slot1).toBeBytes
  -- Only a longer key needs a third read.
  if 43 < k then
    let threeWordsCost := twoWordsCost + keyReadCost fork warm target slot2
    if gas < threeWordsCost then { result := none, gasLeft := 0, slots := [slot0, slot1] } else
    let data := data ++ bytesOfVector (state.getStorage target slot2).toBeBytes
    -- The key starts at byte 21 and excludes right padding.
    { result := some (provesKey env verifier (data.extract 21 (21 + k))),
      gasLeft := gas - threeWordsCost, slots := [slot0, slot1, slot2] }
  else
    { result := some (provesKey env verifier (data.extract 21 (21 + k))),
      gasLeft := gas - twoWordsCost, slots := [slot0, slot1] }

/-- Check the sender's [current key][key] at the start of an operation of the default code.

The caller has checked that the sender runs the default code: no code, or a keyed account.

[key]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#account-key -/
def senderKeyCheck (fork : Fork) (state : TransactionState) (env : FrameTxEnv)
    (target : Address) (gas : Nat) (warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) :
    KeyCheck :=
  if (state.getAccount target).codeHash = EMPTY_CODE_HASH then
    -- For an account without code, the secp256k1 verifier accepts only the 32-byte digest.
    let proved := env.provesWordClaim SECP256K1_VERIFIER.toU256 target.toU256
      (U256.fromBeBytes env.signatureHash)
    { result := some proved, gasLeft := gas, slots := [] }
  else
    -- A wallet could have changed the key since approval, so read it again.
    checkAccountKey fork state env target gas warm

end EthLib.Execution.Transactions
