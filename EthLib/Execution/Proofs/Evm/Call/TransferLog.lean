module

public import EthLib.Base.Proofs.Address
public import EthLib.Execution.Evm.TransferLog

/-!
# Proofs: `Evm.TransferLog`

Before Glamsterdam, a move of ether writes no log.

From Glamsterdam, it writes exactly one log when it moves a positive amount to another account.

That log comes from the system address, and its last two topics hold the sender and the recipient.

A reader of that log gets back the sender, the recipient and the amount.

The logs that a simulation reports get the same log from Glamsterdam.

Before Glamsterdam, they get it from `0xee…ee`.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address ByteOrder.ofBE ByteOrder.ofBE_toBE_of_lt Fork U256 toAddressMasked)
open EthLib.Execution.Blocks (Log)

variable {fork : Fork}

/-- By default, a move of ether writes the log of EIP-7708 from Glamsterdam. -/
theorem pushTransferLog_default (logs : Array Log) (sender recipient : Address) (amount : U256) :
    pushTransferLog fork logs sender recipient amount =
      if fork ≥ .glamsterdam ∧ amount ≠ 0 ∧ sender ≠ recipient then
        logs.push (transferLog sender recipient amount)
      else logs := rfl

/-- Before Glamsterdam, a move of ether writes no log. -/
theorem pushTransferLog_of_lt (h : fork < .glamsterdam) (logs : Array Log)
    (sender recipient : Address) (amount : U256) :
    pushTransferLog fork logs sender recipient amount = logs := by
  have : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  simp only [pushTransferLog, this, false_and, ↓reduceIte]

/-- From Glamsterdam, a move of a positive amount to another account writes its transfer log. -/
theorem pushTransferLog_of_glamsterdam (h : fork ≥ .glamsterdam) (logs : Array Log)
    {sender recipient : Address} {amount : U256} (pos : amount ≠ 0) (hne : sender ≠ recipient) :
    pushTransferLog fork logs sender recipient amount =
      logs.push (transferLog sender recipient amount) := by
  simp only [pushTransferLog, h, pos, hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte]

/-- A move of 0 wei, or from an account to itself, writes no log. -/
theorem pushTransferLog_eq_self (logs : Array Log) {sender recipient : Address} {amount : U256}
    (h : amount = 0 ∨ sender = recipient) :
    pushTransferLog fork logs sender recipient amount = logs := by
  unfold pushTransferLog
  rcases h with h | h <;> simp [h]

/-- From Glamsterdam, a simulation reports the logs of the receipts for a move of ether. -/
theorem pushSimulatedTransferLog_of_glamsterdam (h : fork ≥ .glamsterdam) (logs : Array Log)
    (sender recipient : Address) (amount : U256) (callCode : Bool) :
    pushSimulatedTransferLog fork logs sender recipient amount callCode =
      pushTransferLog fork logs sender recipient amount := by
  simp only [pushSimulatedTransferLog, h, ↓reduceIte]

/-- Before Glamsterdam, a simulation reports a positive move not by CALLCODE, even to itself.

Its log comes from `0xee…ee`. -/
theorem pushSimulatedTransferLog_of_lt (h : fork < .glamsterdam) (logs : Array Log)
    (sender recipient : Address) {amount : U256} (pos : amount ≠ 0) :
    pushSimulatedTransferLog fork logs sender recipient amount false =
      logs.push (transferLog sender recipient amount SIMULATED_TRANSFER_ADDRESS) := by
  have : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  simp only [pushSimulatedTransferLog, this, ↓reduceIte, pos, ne_eq, not_false_eq_true,
    Bool.not_false, and_self]

/-- A simulation reports no log for CALLCODE, whose value stays with its account. -/
theorem pushSimulatedTransferLog_of_callCode (logs : Array Log) (account : Address)
    (amount : U256) : pushSimulatedTransferLog fork logs account account amount true = logs := by
  unfold pushSimulatedTransferLog pushTransferLog
  split <;> simp

/-- A simulation reports no log for a move of 0 wei. -/
theorem pushSimulatedTransferLog_of_zero (logs : Array Log) (sender recipient : Address)
    (callCode : Bool) : pushSimulatedTransferLog fork logs sender recipient 0 callCode = logs := by
  unfold pushSimulatedTransferLog pushTransferLog
  split <;> simp

/-- A transfer log comes from the system address. -/
theorem transferLog_address (sender recipient : Address) (amount : U256) :
    (transferLog sender recipient amount).address = SYSTEM_ADDRESS := rfl

/-- The topics of a transfer log are the event hash, then the sender and the recipient as words. -/
theorem transferLog_topics (sender recipient : Address) (amount : U256) :
    (transferLog sender recipient amount).topics =
      [TRANSFER_TOPIC, U256.toBeBytes sender.toU256, U256.toBeBytes recipient.toU256] := rfl

/-- An address is the last 20 bytes of its word, so a topic gives back its address. -/
theorem drop_toBeBytes_toU256 (address : Address) :
    (U256.toBeBytes address.toU256).drop 12 = address :=
  EthLib.Base.toAddressMasked_toU256 address

/-! ## The moves of ether that logs record -/

/-- A move of ether that a transfer log records. -/
structure LoggedMove where
  /-- The account that the ether leaves. -/
  sender : Address
  /-- The account that the ether reaches. -/
  recipient : Address
  /-- The amount of ether, in wei. -/
  amount : Nat

/-- The move of ether that a log records, or nothing when it is no transfer log.

A transfer log of [EIP-7708][e7708] comes from the system address.

It has three topics and 32 bytes of data.

The topics are the hash of the Transfer event, the sender and the recipient.

Each address topic holds 12 zero bytes, then the address.

The data is the amount.

[e7708]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7708.md#specification -/
def loggedMove? (log : Log) : Option LoggedMove :=
  match log.topics with
  | [event, sender, recipient] =>
    if log.address = SYSTEM_ADDRESS ∧ event = TRANSFER_TOPIC ∧ log.data.size = 32 ∧
        U256.toBeBytes (Address.ofHash sender).toU256 = sender ∧
        U256.toBeBytes (Address.ofHash recipient).toU256 = recipient then
      some
        { sender := Address.ofHash sender
          recipient := Address.ofHash recipient
          amount := ByteOrder.ofBE log.data.data.toList }
    else none
  | _ => none

/-- A transfer log records the move of its amount from its sender to its recipient. -/
theorem loggedMove?_transferLog (sender recipient : Address) (amount : U256) :
    loggedMove? (transferLog sender recipient amount) =
      some { sender, recipient, amount := amount.toNat } := by
  have size : (transferLog sender recipient amount).data.size = 32 :=
    (U256.toBeBytes amount).size_toArray
  have read : ByteOrder.ofBE (transferLog sender recipient amount).data.data.toList =
      amount.toNat := by
    show ByteOrder.ofBE (U256.toBeBytes amount).toList = _
    rw [U256.toList_toBeBytes, ByteOrder.ofBE_toBE_of_lt amount.isLt]
  simp only [loggedMove?, transferLog_topics, transferLog_address, size, read, and_self,
    ↓reduceIte, Address.ofHash, drop_toBeBytes_toU256]

/-- A log that does not come from the system address records no move of ether. -/
theorem loggedMove?_of_address_ne {log : Log} (h : log.address ≠ SYSTEM_ADDRESS) :
    loggedMove? log = none := by
  unfold loggedMove?
  split
  · simp only [h, false_and, ↓reduceIte]
  · rfl

/-- The ether that the transfer logs of a list say reached an address, in wei. -/
def loggedTo (address : Address) (logs : List Log) : Nat :=
  ((logs.filterMap loggedMove?).map fun move =>
    if move.recipient = address then move.amount else 0).sum

/-- The ether that the transfer logs of a list say left an address, in wei. -/
def loggedFrom (address : Address) (logs : List Log) : Nat :=
  ((logs.filterMap loggedMove?).map fun move =>
    if move.sender = address then move.amount else 0).sum

/-- What two lists of logs in a row say reached an address is the sum of what each says. -/
theorem loggedTo_append (address : Address) (logs more : List Log) :
    loggedTo address (logs ++ more) = loggedTo address logs + loggedTo address more := by
  simp only [loggedTo, List.filterMap_append, List.map_append, List.sum_append]

/-- What two lists of logs in a row say left an address is the sum of what each says. -/
theorem loggedFrom_append (address : Address) (logs more : List Log) :
    loggedFrom address (logs ++ more) = loggedFrom address logs + loggedFrom address more := by
  simp only [loggedFrom, List.filterMap_append, List.map_append, List.sum_append]

end EthLib.Execution.Evm
