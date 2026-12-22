module

public import EthLib.Execution.Evm.Delegation
public import EthLib.Execution.Evm.FrameApproval
public import EthLib.Execution.Evm.Gas.Prices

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

/-- The first storage slot of the key, from [EIP-8141][constants].

[constants]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#constants -/
def KEY_SLOT : U256 := 0x4cf110af0614b7abfdf5bfd60516d2af6541bc1d8bea938b4179b8d8c495c500

/-- Only the indicator with ECDSA disabled selects the default code, from Hegotá. -/
def isKeyedCode (fork : Fork) (code : ByteArray) : Bool :=
  -- EIP-8141, Delegation to the default code: `0xef0101 || DEFAULT_ACCOUNT`.
  decide (.hegota ≤ fork) && code == ecdsaDisabledIndicator DEFAULT_ACCOUNT

/-- Whether the target holds the indicator of a keyed account.

A missing code takes the ordinary call path, which reports the state error. -/
def isKeyedAccount (fork : Fork) (state : TransactionState) (target : Address) : Bool :=
  (state.getAccountCode target).toOption.any (isKeyedCode fork)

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
  sloadCost fork (!warm[target]?.any (·.contains slot))

/-- Check the key of a keyed account against the resolved claims of its transaction.

The first two words hold a key of up to 43 bytes, after the verifier and the length byte. -/
def checkAccountKey (fork : Fork) (state : TransactionState) (env : FrameTxEnv) (target : Address)
    (gas : Nat) (warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) : KeyCheck :=
  -- EIP-8141, Account key: read the first two words in order, charging each before the read.
  let a := KEY_SLOT.toBeBytes
  let b := U256.toBeBytes (KEY_SLOT + 1)
  let c := U256.toBeBytes (KEY_SLOT + 2)
  let first := keyReadCost fork warm target a
  if gas < first then { result := none, gasLeft := 0, slots := [] } else
  let both := first + keyReadCost fork warm target b
  if gas < both then { result := none, gasLeft := 0, slots := [a] } else
  let word := (state.getStorage target a).toBeBytes
  -- The first 20 bytes name the verifier.
  let verifier : Address := Vector.ofFn fun i => word[i.val]
  -- The next byte gives the key length k, with 32 <= k <= 64.
  let k := word[20].toNat
  if k < 32 ∨ 64 < k then { result := some false, gasLeft := gas - both, slots := [a, b] } else
  let data := bytesOfVector word ++ bytesOfVector (state.getStorage target b).toBeBytes
  -- Only a longer key needs a third read.
  if 43 < k then
    let all := both + keyReadCost fork warm target c
    if gas < all then { result := none, gasLeft := 0, slots := [a, b] } else
    let data := data ++ bytesOfVector (state.getStorage target c).toBeBytes
    -- The key starts at byte 21 and excludes right padding.
    { result := some (provesKey env verifier (data.extract 21 (21 + k))),
      gasLeft := gas - all, slots := [a, b, c] }
  else
    { result := some (provesKey env verifier (data.extract 21 (21 + k))),
      gasLeft := gas - both, slots := [a, b] }

end EthLib.Execution.Transactions
