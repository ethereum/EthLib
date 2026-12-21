module

public import EthLib.Base.Hash32
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Serialization.Rlp.Fields

/-!
# `State.Account`

The state of one account, and its RLP form.

Source: section 4.1 of the Yellow Paper, Shanghai version, in [`Paper.tex` at `efc5f9a`][yp].

An account holds a nonce, a balance and the hash of its code.

Its storage is kept apart, so the RLP form takes the root of the storage as an argument.

That form is the list of the nonce, the balance, the storage root and the code hash.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
-/

@[expose] public section

namespace EthLib.Execution.State

open EthLib.Base
open EthLib.Serialization.Rlp

/-- The state of an account, without its storage. -/
structure Account where
  /-- The number of transactions that the account sent, or of contracts that it created. -/
  nonce : Nat
  /-- The ether that the account holds, in wei. -/
  balance : U256
  /-- The Keccak-256 hash of the code of the account. -/
  codeHash : Hash32
  deriving DecidableEq, Repr

/-- The greatest nonce of an account, `2^64 - 1`, by [EIP-2681][eip-2681].

[eip-2681]: https://eips.ethereum.org/EIPS/eip-2681#specification -/
def MAX_NONCE : Nat := 2 ^ 64 - 1

/-- The Keccak-256 hash of the empty byte string, the code hash of an account with no code.

It is `KEC(())` of a simple account in §4.1 of the [Yellow Paper][yp].

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex -/
def EMPTY_CODE_HASH : Hash32 := Cryptography.Hash.Keccak.keccak256 .empty

/-- The account with nonce 0, balance 0 and no code.

It meets `EMPTY(σ, a)` of §4.1 of the [Yellow Paper][yp]: code hash `KEC(())`, nonce 0, balance 0.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex -/
def EMPTY_ACCOUNT : Account := { nonce := 0, balance := 0, codeHash := EMPTY_CODE_HASH }

/-- The RLP item of an account with the root of its storage. -/
def Account.toItem (account : Account) (storageRoot : Hash32) : Item :=
  -- Yellow Paper §4.1: `(sigma[a]_n, sigma[a]_b, sigma[a]_s, sigma[a]_c)`.
  .list [Codec.toItem account.nonce, Codec.toItem account.balance, Codec.toItem storageRoot,
    Codec.toItem account.codeHash]

/-- The account and the storage root that an item holds.

The item must be a list of exactly four fields, each of which holds a value of its type.

A byte string, a list of another length or a field that its codec rejects fails.

An error of a field is the error of its codec, without the position of the field. -/
def Account.ofItem : Item → Except RlpError (Account × Hash32) :=
  -- Yellow Paper §4.1: a list of exactly `(sigma[a]_n, sigma[a]_b, sigma[a]_s, sigma[a]_c)`.
  Item.decodeFields <| FieldsDecoder.bindExcept
    ((fun (nonce : Nat) (balance : U256) (storageRootItem : Item) (codeHash : Hash32) =>
        (({ nonce, balance, codeHash } : Account), storageRootItem))
      -- `sigma[a]_n`, the nonce, a scalar.
      <$> .fieldWith Codec.ofItem
      -- `sigma[a]_b`, the balance, a scalar below `2^256`.
      <*> .fieldWith Codec.ofItem
      -- `sigma[a]_s`, the storage root, 32 bytes, kept as its item until the code hash is read.
      <*> .rawItem
      -- `sigma[a]_c`, the code hash, 32 bytes.
      <*> .fieldWith Codec.ofItem)
    -- The storage root is decoded last: an item that fails at both fails on the code hash.
    fun (account, storageRootItem) => do return (account, ← Codec.ofItem storageRootItem)

/-- The RLP encoding of an account with its storage root: its value in the state trie. -/
def encodeAccount (account : Account) (storageRoot : Hash32) : Except RlpError ByteArray :=
  encode (account.toItem storageRoot)

/-- The account and the storage root that `input` encodes.

It fails unless `input` is exactly the encoding of one item, and that item holds them. -/
def decodeAccount (input : ByteArray) : Except RlpError (Account × Hash32) := do
  Account.ofItem (← decode input)

end EthLib.Execution.State
