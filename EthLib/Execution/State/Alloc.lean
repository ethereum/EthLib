module

public import EthLib.Execution.State.Errors
public import EthLib.Execution.State.Root

/-!
# `State.Alloc`

The state that a list of accounts holds, as a genesis allocation or a test gives it.

Each account comes with its address, nonce, balance, code and storage.
-/

@[expose] public section

namespace EthLib.Execution.State

open EthLib.Base

/-- One account of a list: its address, nonce, balance, code and storage. -/
structure AllocEntry where
  /-- The address of the account. -/
  address : Address
  /-- The nonce of the account. -/
  nonce : UInt64
  /-- The balance of the account. -/
  balance : U256
  /-- The code of the account. -/
  code : ByteArray
  /-- The storage of the account, as pairs of a key and a word. -/
  storage : List (Bytes32 × U256)

/-- Add one account to a state, or an error for an address that the state already has. -/
def addAllocEntry (state : State) (entry : AllocEntry) : Except StateInputError State := do
  if entry.address ∈ state.accounts then
    throw (.repeatedAddress entry.address)
  -- The code hash of an account is the Keccak-256 hash of its code.
  let codeHash := Cryptography.Hash.Keccak.keccak256 entry.code
  return {
    accounts := state.accounts.insert entry.address
        { nonce := entry.nonce, balance := entry.balance, codeHash }
    storage := state.storage.insert entry.address (.ofList entry.storage)
    code := state.code.insert codeHash entry.code }

/-- The state that a list of accounts holds, or an error for an address given twice. -/
def ofAllocEntries (entries : List AllocEntry) : Except StateInputError State :=
  entries.foldlM addAllocEntry { accounts := ∅, storage := ∅, code := ∅ }

end EthLib.Execution.State
