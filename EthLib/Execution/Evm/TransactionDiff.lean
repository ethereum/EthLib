module

public import EthLib.Execution.Evm.FrameContext
public import EthLib.Execution.State.Tracker

/-!
# `Evm.TransactionDiff`

The net change that a frame transaction made so far, as `TXTRACE` and `EVENTDATACOPY` read it.

[EIP-7906][eip-7906] defines the tables: balances, slots, codes and nonces, then the events.

An entry compares the value before the transaction with the value now.

A value put back is no entry.

[eip-7906]: https://github.com/ethereum/EIPs/blob/25ac2920ea3a958911e380498bb7c8fbca201542/EIPS/eip-7906.md#state-difference-semantics
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base
open EthLib.Execution.Blocks (Log)
open EthLib.Execution.State

/-- The net change of a frame transaction, in the order in which `TXTRACE` reads it. -/
structure TransactionDiff where
  /-- Each address whose balance changed, with the balance before and now. -/
  balances : List (Address × U256 × U256)
  /-- Each slot whose value changed: its address, the value before and now, then its key. -/
  slots : List (Address × U256 × U256 × Bytes32)
  /-- Each address whose code hash changed, with the code hash before and now. -/
  codes : List (Address × Hash32 × Hash32)
  /-- Each address whose nonce changed, with the nonce before and now. -/
  nonces : List (Address × Nat × Nat)
  /-- The logs of the frames that completed, in order. -/
  events : List Log

/-- The word at a key before the transaction, also at an address that the transaction created. -/
def preStateStorage (state : TransactionState) (address : Address) (key : Bytes32) : U256 :=
  -- EIP-7906: the value at the start of the transaction, before any of its writes.
  match state.parent.storageWrites.slot address key with
  | some value => value
  | none =>
    if address ∈ state.parent.storageClears then 0
    else state.parent.preState.getStorage address key

/-- The net change of the transaction whose state is `state`, with the receipts `receipts`. -/
def transactionDiff (state : TransactionState) (receipts : List FrameReceipt) : TransactionDiff :=
  -- The accounts that the transaction wrote, by increasing address.
  --
  -- A deleted account reads as the empty account, and an absent one before as the empty one too.
  let accounts := state.accountWrites.toList.map fun (address, account) =>
    (address, state.getPreStateAccount address, account.getD EMPTY_ACCOUNT)
  -- The slots that the transaction wrote, by increasing address, then by increasing key.
  let slots := state.storageWrites.toList.flatMap fun (address, written) =>
    written.toList.filterMap fun (key, after) =>
      let before := preStateStorage state address key
      if before = after then none else some (address, before, after, key)
  { balances := accounts.filterMap fun (a, before, after) =>
      if before.balance = after.balance then none else some (a, before.balance, after.balance)
    slots
    codes := accounts.filterMap fun (a, before, after) =>
      if before.codeHash = after.codeHash then none else some (a, before.codeHash, after.codeHash)
    nonces := accounts.filterMap fun (a, before, after) =>
      if before.nonce = after.nonce then none else some (a, before.nonce, after.nonce)
    events := (receipts.map (·.logs)).flatten }

/-- The value of `TXTRACE` for the parameter `param` and the index `index`, or none to halt.

The count and payment parameters ask for the index 0. -/
def TransactionDiff.trace (diff : TransactionDiff) (maxCost : Nat) (payer : Option Address)
    (param index : U256) : Option U256 := do
  let word := fun (n : Nat) => BitVec.ofNat 256 n
  let i := index.toNat
  -- The count parameters, and the payment parameters, take no index.
  let zero := fun (value : U256) => if index = 0 then some value else none
  let topic := fun (n : Nat) => do
    let event ← diff.events[i]?
    let t ← event.topics[n]?
    return U256.fromBeBytes t
  -- EIP-7906, Transaction Trace Opcode: the parameters `0x00` to `0x1A`.
  match param.toNat with
  | 0x00 => zero (word diff.balances.length)
  | 0x01 => zero (word diff.slots.length)
  | 0x02 => zero (word diff.codes.length)
  | 0x03 => zero (word diff.nonces.length)
  | 0x04 => return (← diff.balances[i]?).1.toU256
  | 0x05 => return (← diff.balances[i]?).2.1
  | 0x06 => return (← diff.balances[i]?).2.2
  | 0x07 => return (← diff.slots[i]?).1.toU256
  | 0x08 => return (← diff.slots[i]?).2.1
  | 0x09 => return (← diff.slots[i]?).2.2.1
  | 0x0A => return U256.fromBeBytes (← diff.slots[i]?).2.2.2
  | 0x0B => return (← diff.codes[i]?).1.toU256
  | 0x0C => return U256.fromBeBytes (← diff.codes[i]?).2.1
  | 0x0D => return U256.fromBeBytes (← diff.codes[i]?).2.2
  | 0x0E => return (← diff.nonces[i]?).1.toU256
  | 0x0F => return word (← diff.nonces[i]?).2.1
  | 0x10 => return word (← diff.nonces[i]?).2.2
  | 0x11 => zero (word diff.events.length)
  | 0x12 => return (← diff.events[i]?).address.toU256
  | 0x13 => return word (← diff.events[i]?).topics.length
  -- A topic that the event does not carry halts.
  | 0x14 => topic 0
  | 0x15 => topic 1
  | 0x16 => topic 2
  | 0x17 => topic 3
  | 0x18 => return word (← diff.events[i]?).data.size
  -- The escrow of the payer, and the payer, or 0 before any frame approved payment.
  | 0x19 => zero (word maxCost)
  | 0x1A => zero (match payer with | some p => p.toU256 | none => 0)
  | _ => none

/-- The data bytes `start` to `start + size` of the event at `index`, or none to halt.

A range that passes the end of the data halts, even when its size is 0. -/
def TransactionDiff.eventData (diff : TransactionDiff) (index start size : U256) :
    Option ByteArray := do
  let event ← diff.events[index.toNat]?
  -- EIP-7906, Event Data Copy Opcode: no padding past the end of the data.
  if start.toNat + size.toNat ≤ event.data.size then
    some (event.data.extract start.toNat (start.toNat + size.toNat))
  else none

end EthLib.Execution.Evm
