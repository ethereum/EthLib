module

public import EthLib.Base.Proofs.Address
public import EthLib.Execution.Evm.TransferLog

/-!
# Proofs: `Evm.TransferLog`

Before Glamsterdam, a move of ether writes no log.

From Glamsterdam, it writes exactly one log when it moves a positive amount to another account.

That log comes from the system address, and its last two topics hold the sender and the recipient.

The logs that a simulation reports get the same log from Glamsterdam.

Before Glamsterdam, they get it from `0xee…ee`.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256 toAddressMasked)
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

end EthLib.Execution.Evm
