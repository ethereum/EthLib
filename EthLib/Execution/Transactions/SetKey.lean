module

public import EthLib.Execution.Evm.Instructions.Storage
public import EthLib.Execution.Transactions.FrameKey

/-!
# `Transactions.SetKey`

The [set-key operation][set] checks both keys before it pays for the indicator and storage.

Each word uses a distinct slot, so all prices use the state at entry.

A failed operation retains the reads it reached.

[set]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#set-key-operation
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.GasCosts
open EthLib.Execution.FrameTransactions EthLib.Execution.State

/-- The verifier in bytes 1 to 20 of a set-key frame. -/
def setKeyVerifier (data : ByteArray) (h : 53 ≤ data.size) : Address :=
  Vector.ofFn fun i => data[i.val + 1]'(by omega)

/-- A big-endian word of the stored key, with zero padding on the right. -/
def keyWord (data : ByteArray) (offset : Nat) : U256 :=
  U256.fromBeBytes (Vector.ofFn fun i =>
    if h : offset + i.val < data.size then data[offset + i.val]'h else 0)

/-- The words of the [account key][key], in the order in which the sender writes them.

[key]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#account-key -/
def keyWords (verifier : Address) (key : ByteArray) : List (Bytes32 × U256) :=
  let data := bytesOfVector verifier ++ (⟨#[key.size.toUInt8]⟩ : ByteArray) ++ key
  -- The first two words have room for 64 - 21 bytes of the key.
  (KEY_SLOT.toBeBytes, keyWord data 0) :: ((KEY_SLOT + 1).toBeBytes, keyWord data 32) ::
    if 43 < key.size then [((KEY_SLOT + 2).toBeBytes, keyWord data 64)] else []

/-- The two gas pools, the execution refund and the record of outstanding slot charges. -/
structure KeyPayment where
  /-- Execution gas left. -/
  gasLeft : Nat
  /-- State gas left. -/
  pool : Nat
  /-- Change in the refund counter. -/
  refund : Int
  /-- Each charge belongs to the frame that paid it. -/
  st : FrameTxState

/-- The gas and ownership changes for one word, or a halt when a pool cannot pay. -/
def payKeyWord (fork : Fork) (sender : Address) (index : Nat) (slot : Bytes32)
    (original current new : U256) (cold : Bool) (p : KeyPayment) : Option KeyPayment :=
  -- EIP-8141, State-gas attribution and refills.
  --
  -- A refill for an earlier frame reduces its receipt.
  --
  -- Only a refill for this frame goes back into its pool.
  let refill := sstoreStateRefill fork original current new
  let owner := match p.st.owner? sender slot with
    | some earlier => earlier
    | none => index
  let pool := if owner = index then p.pool + refill else p.pool
  let st := if refill = 0 then p.st else
    let st := p.st.eraseOwner sender slot
    if owner = index then st else st.addRefund owner refill
  -- EIP-8141, Set-key operation, step 5. Use the same costs and refund as SSTORE.
  let cost := sstoreCost fork original current new cold
  let charge := sstoreStateGas fork original current new
  if p.gasLeft < cost ∨ pool < charge then none else
  let st := if charge = 0 then st else st.setOwner sender slot index
  some {
    gasLeft := p.gasLeft - cost, pool := pool - charge,
    refund := p.refund + sstoreRefund fork original current new, st }

/-- The slots accessed before success or a halt, with the payment on success. -/
structure KeyBill where
  /-- The SSTORE reads that EIP-7928 records, even on a halt. -/
  slots : List Bytes32
  /-- A missing payment means a halt. -/
  paid : Option KeyPayment

/-- Price the writes in order, stopping at the first failed charge. -/
def priceKeyWords (fork : Fork) (state : TransactionState) (sender : Address) (index : Nat)
    (warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32))
    (p : KeyPayment) (words : List (Bytes32 × U256)) : KeyBill :=
  match words with
  | [] => { slots := [], paid := some p }
  | (slot, new) :: rest =>
    -- EIP-2200. The stipend check comes before the read, which precedes the charge.
    if p.gasLeft ≤ CALL_STIPEND then { slots := [], paid := none } else
    let cold := !warm[sender]?.any (·.contains slot)
    match payKeyWord fork sender index slot (state.getStorageOriginal sender slot)
        (state.getStorage sender slot) new cold p with
    | none => { slots := [slot], paid := none }
    | some next =>
      let tail := priceKeyWords fork state sender index warm next rest
      { slots := slot :: tail.slots, paid := tail.paid }

/-- A set-key attempt, including the reads and gas left if the frame fails. -/
structure SetKeyPlan where
  /-- All slots accessed by the key check and SSTORE. -/
  slots : List Bytes32
  /-- Unused execution gas. A halt consumes the entire budget. -/
  gasLeft : Nat
  /-- A successful payment and the words that it covers. -/
  writes : Option (KeyPayment × List (Bytes32 × U256))

/-- Price the indicator for a first installation and then the words of the new key. -/
def priceSetKey (fork : Fork) (state : TransactionState) (env : FrameTxEnv) (index pool : Nat)
    (st : FrameTxState) (warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32))
    (check : KeyCheck) (words : List (Bytes32 × U256)) : SetKeyPlan :=
  -- Step 4. A rotation leaves the indicator in place.
  let sender := env.tx.sender
  let install := (state.getAccount sender).codeHash = EMPTY_CODE_HASH
  let cost := if install then SETSELFDELEGATE_WRITE_GAS else 0
  let charge := if install then nonceStateGas state env.tx + AUTH_BASE_STATE_GAS else 0
  if check.gasLeft < cost ∨ pool < charge then
    { slots := check.slots, gasLeft := 0, writes := none } else
  -- Step 5. The current key check has already warmed the slots it read.
  let p : KeyPayment :=
    { gasLeft := check.gasLeft - cost, pool := pool - charge, refund := 0, st }
  let bill := priceKeyWords fork state sender index (check.warmKeys warm sender) p words
  let slots := check.slots ++ bill.slots
  match bill.paid with
  | none => { slots := slots, gasLeft := 0, writes := none }
  | some paid => { slots := slots, gasLeft := paid.gasLeft, writes := some (paid, words) }

/-- Check the data and both proofs before pricing any write. -/
def prepareSetKey (fork : Fork) (state : TransactionState) (env : FrameTxEnv)
    (index : Nat) (data : ByteArray) (gas pool : Nat) (st : FrameTxState)
    (warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) : SetKeyPlan :=
  -- Step 1. One selector byte, a verifier address and a key of 32 to 64 bytes.
  if h : 53 ≤ data.size ∧ data.size ≤ 85 then
    -- Steps 2 and 3. A missing proof reverts. A read that runs out of gas halts.
    let check := senderKeyCheck fork state env env.tx.sender gas warm
    let verifier := setKeyVerifier data h.1
    let key := data.extract 21 data.size
    if check.result = some true ∧ provesKey env verifier key then
      priceSetKey fork state env index pool st warm check (keyWords verifier key)
    else { slots := check.slots, gasLeft := check.gasLeft, writes := none }
  else { slots := [], gasLeft := gas, writes := none }

/-- Write the paid words, recording each read before the corresponding write. -/
def writeKeyWords (sender : Address) (state : TransactionState) (words : List (Bytes32 × U256)) :
    Except StateError TransactionState :=
  match words with
  | [] => .ok state
  | (slot, new) :: rest =>
    match (state.recordStorageRead sender slot).setStorage sender slot new with
    | .error e => .error e
    | .ok next => writeKeyWords sender next rest

/-- Install the indicator if needed and commit the paid writes. -/
def storeKey (fork : Fork) (state : TransactionState) (sender : Address)
    (words : List (Bytes32 × U256)) : Except StateError TransactionState :=
  if (state.getAccount sender).codeHash = EMPTY_CODE_HASH then
    match state.setCode fork sender (ecdsaDisabledIndicator DEFAULT_ACCOUNT) with
    | .error e => .error e
    | .ok next => writeKeyWords sender next words
  else writeKeyWords sender state words

end EthLib.Execution.Transactions
