module

public import EthLib.Base.Address
public import EthLib.Base.Fork
public import EthLib.Base.Hash32
public import EthLib.Cryptography.Kzg.Types
public import EthLib.Execution.ErrorFormat
public import EthLib.Execution.FrameTransactions.Errors
public import EthLib.Execution.FrameTransactions.Types
public import EthLib.Serialization.Rlp.Item

/-!
# `Transactions.Types`

The six kinds of transaction, and the fork that adds each kind.

A transaction is legacy, or it is typed as [EIP-2718](https://eips.ethereum.org/EIPS/eip-2718) asks.

The frame transaction of [EIP-8141][eip8141] has no single call, so most fields are not its own.

Section 4.2 of the Yellow Paper, Shanghai version, puts the integer fields below 2^256.

That covers the gas limit, the gas price and the two fee caps, which [EIP-1559][eip1559] bounds too.

So they are 256-bit words here, and a larger value fails at decoding.

Without that bound, a larger value would still fail in a block in all but one case.

A fee of 2^256 or more fails, since no balance can pay it.

The fee is the gas limit times the gas price, or times the maximum fee per gas.

So the bound alone rejects only a gas limit of 2^256 or more with a price of 0, before Fusaka.

Such a transaction fails here, even in a block whose gas limit is at least as large.

From Fusaka, [EIP-7825][eip7825] caps the gas limit at 2^24.

From Glamsterdam, [EIP-8037][eip8037] caps it at 2^32 - 1 instead.

Source: [`Paper.tex` at `efc5f9a`][yp].

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[eip1559]: https://eips.ethereum.org/EIPS/eip-1559#specification
[eip7825]: https://eips.ethereum.org/EIPS/eip-7825#gas-cap
[eip8037]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8037.md#transaction-validation
[eip8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#frame-transaction
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Serialization.Rlp (RlpError)

/-- An entry of an access list: an account, and storage slots of that account.

[EIP-2930](https://eips.ethereum.org/EIPS/eip-2930#specification) adds access lists. -/
structure Access where
  /-- The account that the transaction accesses. -/
  account : Address
  /-- The storage slots of the account that the transaction accesses. -/
  slots : List Bytes32
  deriving DecidableEq, Repr

/-- The signed consent of an account to run the code of another address.

[EIP-7702](https://eips.ethereum.org/EIPS/eip-7702#set-code-transaction) bounds each field. -/
structure Authorization where
  /-- The chain of the authorization, or 0 for every chain. -/
  chainId : U256
  /-- The address whose code the account runs. -/
  address : Address
  /-- The nonce of the account that signs. -/
  nonce : UInt64
  /-- The parity of `y` of the signature point. -/
  yParity : UInt8
  /-- The first integer of the signature. -/
  r : U256
  /-- The second integer of the signature. -/
  s : U256
  deriving DecidableEq, Repr

/-- A legacy transaction, the only kind before Berlin.

Section 4.2 of the Yellow Paper lists its nine fields.

From Spurious Dragon, the recovery id can also carry the chain.

[EIP-155](https://eips.ethereum.org/EIPS/eip-155#specification) defines that form. -/
structure LegacyTransaction where
  /-- The number of transactions that the sender sent before. -/
  nonce : U256
  /-- The price in wei of one unit of gas. -/
  gasPrice : U256
  /-- The most gas that the transaction can use. -/
  gas : U256
  /-- The recipient, or none for a contract creation. -/
  to : Option Address
  /-- The wei that the transaction sends. -/
  value : U256
  /-- The call data, or the init code of a contract creation. -/
  data : ByteArray
  /-- The recovery id of the signature, with the chain from Spurious Dragon. -/
  v : U256
  /-- The first integer of the signature. -/
  r : U256
  /-- The second integer of the signature. -/
  s : U256
  deriving DecidableEq

/-- A transaction of type 1, with a chain and an access list.

[EIP-2930](https://eips.ethereum.org/EIPS/eip-2930#specification) adds it at Berlin. -/
structure AccessListTransaction where
  /-- The chain of the transaction, a 64-bit number. -/
  chainId : UInt64
  /-- The number of transactions that the sender sent before. -/
  nonce : U256
  /-- The price in wei of one unit of gas. -/
  gasPrice : U256
  /-- The most gas that the transaction can use. -/
  gas : U256
  /-- The recipient, or none for a contract creation. -/
  to : Option Address
  /-- The wei that the transaction sends. -/
  value : U256
  /-- The call data, or the init code of a contract creation. -/
  data : ByteArray
  /-- The accounts and storage slots that the transaction accesses first. -/
  accessList : List Access
  /-- The parity of `y` of the signature point. -/
  yParity : U256
  /-- The first integer of the signature. -/
  r : U256
  /-- The second integer of the signature. -/
  s : U256
  deriving DecidableEq

/-- A transaction of type 2, with a priority fee and a maximum fee per unit of gas.

[EIP-1559](https://eips.ethereum.org/EIPS/eip-1559#specification) adds it at London. -/
structure FeeMarketTransaction where
  /-- The chain of the transaction, a 64-bit number. -/
  chainId : UInt64
  /-- The number of transactions that the sender sent before. -/
  nonce : U256
  /-- The most wei per unit of gas that goes to the fee recipient of the block. -/
  maxPriorityFeePerGas : U256
  /-- The most wei per unit of gas that the sender pays, base fee included. -/
  maxFeePerGas : U256
  /-- The most gas that the transaction can use. -/
  gas : U256
  /-- The recipient, or none for a contract creation. -/
  to : Option Address
  /-- The wei that the transaction sends. -/
  value : U256
  /-- The call data, or the init code of a contract creation. -/
  data : ByteArray
  /-- The accounts and storage slots that the transaction accesses first. -/
  accessList : List Access
  /-- The parity of `y` of the signature point. -/
  yParity : U256
  /-- The first integer of the signature. -/
  r : U256
  /-- The second integer of the signature. -/
  s : U256
  deriving DecidableEq

/-- A transaction of type 3, which carries blobs.

[EIP-4844](https://eips.ethereum.org/EIPS/eip-4844#blob-transaction) adds it at Dencun.

It always has a recipient, so it never creates a contract. -/
structure BlobTransaction where
  /-- The chain of the transaction, a 64-bit number. -/
  chainId : UInt64
  /-- The number of transactions that the sender sent before. -/
  nonce : U256
  /-- The most wei per unit of gas that goes to the fee recipient of the block. -/
  maxPriorityFeePerGas : U256
  /-- The most wei per unit of gas that the sender pays, base fee included. -/
  maxFeePerGas : U256
  /-- The most gas that the transaction can use. -/
  gas : U256
  /-- The recipient. -/
  to : Address
  /-- The wei that the transaction sends. -/
  value : U256
  /-- The call data. -/
  data : ByteArray
  /-- The accounts and storage slots that the transaction accesses first. -/
  accessList : List Access
  /-- The most wei per unit of blob gas that the sender pays. -/
  maxFeePerBlobGas : U256
  /-- The versioned hash of each blob. -/
  blobVersionedHashes : List Cryptography.Kzg.VersionedHash
  /-- The parity of `y` of the signature point. -/
  yParity : U256
  /-- The first integer of the signature. -/
  r : U256
  /-- The second integer of the signature. -/
  s : U256
  deriving DecidableEq

/-- A transaction of type 4, which sets the code of accounts.

[EIP-7702](https://eips.ethereum.org/EIPS/eip-7702#set-code-transaction) adds it at Pectra.

It always has a recipient, so it never creates a contract. -/
structure SetCodeTransaction where
  /-- The chain of the transaction, a 64-bit number. -/
  chainId : UInt64
  /-- The number of transactions that the sender sent before, a 64-bit number.

  So a nonce of 2^64 or more fails at decoding.

  The other kinds of transaction hold their nonce in 256 bits.

  No EIP fixes this width. -/
  nonce : UInt64
  /-- The most wei per unit of gas that goes to the fee recipient of the block. -/
  maxPriorityFeePerGas : U256
  /-- The most wei per unit of gas that the sender pays, base fee included. -/
  maxFeePerGas : U256
  /-- The most gas that the transaction can use. -/
  gas : U256
  /-- The recipient. -/
  to : Address
  /-- The wei that the transaction sends. -/
  value : U256
  /-- The call data. -/
  data : ByteArray
  /-- The accounts and storage slots that the transaction accesses first. -/
  accessList : List Access
  /-- The authorizations, in the order in which they apply. -/
  authorizations : List Authorization
  /-- The parity of `y` of the signature point. -/
  yParity : U256
  /-- The first integer of the signature. -/
  r : U256
  /-- The second integer of the signature. -/
  s : U256
  deriving DecidableEq

/-- A transaction of one of the six kinds. -/
inductive Transaction where
  /-- A legacy transaction. -/
  | legacy (tx : LegacyTransaction)
  /-- A transaction of type 1. -/
  | accessList (tx : AccessListTransaction)
  /-- A transaction of type 2. -/
  | feeMarket (tx : FeeMarketTransaction)
  /-- A transaction of type 3. -/
  | blob (tx : BlobTransaction)
  /-- A transaction of type 4. -/
  | setCode (tx : SetCodeTransaction)
  /-- A frame transaction, of type 6. -/
  | frame (tx : FrameTransactions.FrameTransaction)
  deriving DecidableEq

/-- The type of a transaction, legacy or one of the EIP-2718 types. -/
inductive TxType where
  /-- A legacy transaction, which has no type byte. -/
  | legacy
  /-- The type 1 of EIP-2930. -/
  | accessList
  /-- The type 2 of EIP-1559. -/
  | feeMarket
  /-- The type 3 of EIP-4844. -/
  | blob
  /-- The type 4 of EIP-7702. -/
  | setCode
  /-- The type 6 of EIP-8141, the frame transaction. -/
  | frame
  deriving DecidableEq, Repr

namespace TxType

/-- The byte of a type, its EIP-2718 `TransactionType`, and 0 for the legacy type.

The [Yellow Paper][yp], §4.2, gives 0 to a legacy transaction.

Types 1 and 2 come from [EIP-2930][eip-2930] and [EIP-1559][eip-1559].

Types 3 and 4 come from [EIP-4844][eip-4844] and [EIP-7702][eip-7702].

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[eip-2930]: https://eips.ethereum.org/EIPS/eip-2930#definitions
[eip-1559]: https://eips.ethereum.org/EIPS/eip-1559#specification
[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#parameters
[eip-7702]: https://eips.ethereum.org/EIPS/eip-7702#parameters -/
def toByte : TxType → UInt8
  -- Yellow Paper §4.2: `T_x = 0` for a legacy transaction.
  | .legacy => 0
  -- EIP-2930, Definitions: the `TransactionType` 1.
  | .accessList => 1
  -- EIP-1559, Specification: the `TransactionType` 2.
  | .feeMarket => 2
  -- EIP-4844, Parameters: `BLOB_TX_TYPE`, the type `0x03`.
  | .blob => 3
  -- EIP-7702, Parameters: `SET_CODE_TX_TYPE`, the type `0x04`.
  | .setCode => 4
  -- EIP-8141: `FRAME_TX_TYPE`, the type `0x06`.
  | .frame => FrameTransactions.FRAME_TX_TYPE

/-- The type whose byte is a given byte, or none for a byte of no type. -/
def ofByte? (byte : UInt8) : Option TxType :=
  -- The first of the six types whose byte matches, so the inverse of the byte of a type.
  [.legacy, .accessList, .feeMarket, .blob, .setCode, .frame].find? (·.toByte = byte)

/-- The fork that adds a type, Frontier for the legacy type. -/
def since : TxType → Fork
  -- The legacy transaction, type 0 by Yellow Paper §4.2, exists from Frontier on.
  | .legacy => .frontier
  -- EIP-2930 adds type 1 at Berlin.
  | .accessList => .berlin
  -- EIP-1559 adds type 2 at London.
  | .feeMarket => .london
  -- EIP-4844 adds type 3, at Dencun by EIP-7569.
  | .blob => .dencun
  -- EIP-7702 adds type 4, at Pectra by EIP-7600.
  | .setCode => .pectra
  -- EIP-8141 adds type 6, at Hegotá.
  | .frame => .hegota

end TxType

namespace Transaction

/-- The type of a transaction. -/
def type : Transaction → TxType
  | .legacy _ => .legacy
  | .accessList _ => .accessList
  | .feeMarket _ => .feeMarket
  | .blob _ => .blob
  | .setCode _ => .setCode
  | .frame _ => .frame

/-- The fork that adds the kind of a transaction: the fork of its type.

A frame transaction exists from Hegotá. -/
def typeAddedAt (t : Transaction) : Fork :=
  t.type.since

/-- The versioned hashes of the blobs of a transaction, empty unless it carries blobs. -/
def blobHashes : Transaction → List Cryptography.Kzg.VersionedHash
  | .blob tx => tx.blobVersionedHashes
  | .frame tx => tx.blobVersionedHashes
  | _ => []

/-- The transaction with a signature of 0, as a simulation runs a call. -/
def unsigned : Transaction → Transaction
  -- `T_r = T_s = 0`, with `T_w = 0` for a legacy transaction and `T_y = 0` for a typed one.
  --
  -- No source defines this form: a simulation gives its own sender instead of recovering it.
  | .legacy tx => .legacy { tx with v := 0, r := 0, s := 0 }
  | .accessList tx => .accessList { tx with yParity := 0, r := 0, s := 0 }
  | .feeMarket tx => .feeMarket { tx with yParity := 0, r := 0, s := 0 }
  | .blob tx => .blob { tx with yParity := 0, r := 0, s := 0 }
  | .setCode tx => .setCode { tx with yParity := 0, r := 0, s := 0 }
  -- A frame transaction names its sender, and it has no signature to clear.
  | .frame tx => .frame tx

/-- Whether a transaction is a frame transaction, which the rules of one call never read. -/
def isFrame : Transaction → Bool
  | .frame _ => true
  | _ => false

end Transaction

/-- Why a transaction is not valid. -/
inductive TransactionError where
  /-- The input is empty, so it holds no transaction. -/
  | emptyTransaction
  /-- The type of the transaction, the first byte of its bytes, does not exist at the fork. -/
  | unsupportedType (type : UInt8)
  /-- The RLP of the transaction holds no value of its kind. -/
  | decoding (error : RlpError)
  /-- The fields that a signature covers have no RLP encoding, since a payload is too long. -/
  | encoding (error : RlpError)
  /-- The signature names no sender: a value is out of range, or no public key comes back. -/
  | invalidSignature
  /-- The gas limit `gas` is below `needed`, the intrinsic gas or the call data floor. -/
  | insufficientGas (needed gas : Nat)
  /-- A contract creation carries `size` bytes of init code, more than the limit. -/
  | initCodeTooLarge (size : Nat)
  /-- The gas limit `gas` is above the limit of a transaction. -/
  | gasLimitExceeded (gas : Nat)
  /-- The nonce `nonce`, of the transaction or of its sender, is `2^64 - 1` or more. -/
  | nonceOverflow (nonce : Nat)
  /-- The priority fee per gas `priorityFee` is above the maximum fee per gas `maxFee`. -/
  | priorityFeeGreaterThanMaxFee (priorityFee maxFee : Nat)
  /-- The transaction signs the chain `actual`, not the chain `expected` of the network. -/
  | wrongChainId (expected actual : Nat)
  /-- A blob transaction carries no blob. -/
  | noBlobData
  /-- A blob transaction carries `count` blobs, more than the limit. -/
  | blobCountExceeded (count : Nat)
  /-- The versioned hash `hash` at `index`, counted from 0, has the wrong version. -/
  | invalidBlobVersionedHash (index : Nat) (hash : Cryptography.Kzg.VersionedHash)
  /-- A set code transaction carries no authorization. -/
  | emptyAuthorizationList
  /-- The intrinsic gas or the floor, `gas`, is above the limit of the gas of a transaction. -/
  | intrinsicGasAboveLimit (gas : Nat)
  /-- The payload of type 6 holds no frame transaction. -/
  | frameDecoding (error : FrameTransactions.FrameDecodeError)
  /-- A frame transaction fails a static rule of EIP-8141. -/
  | frame (error : FrameTransactions.FrameError)
  /-- A frame transaction fails the nonce check of EIP-8141. -/
  | frameNonce (error : FrameTransactions.NonceError)
  /-- The maximum fee of a frame transaction is below its least fee at the base fees of the block.
  -/
  | frameFee (error : FrameTransactions.InsufficientMaxFee)
  /-- A frame transaction is invalid once its frames run. -/
  | frameExecution (error : FrameTransactions.FrameInvalidity)
  /-- A frame transaction reached a rule of a transaction with one call, which does not cover it.
  -/
  | frameTransaction
  deriving DecidableEq

/-- A transaction error constructor, named in full, applied to its arguments. -/
def transactionErrorFormat (name : String) (args : List Std.Format) (prec : Nat) : Std.Format :=
  constructorFormat ("EthLib.Execution.Transactions.TransactionError." ++ name) args prec

/-- The form of a transaction error in Lean syntax, with its arguments.

Each value has its name, and each hash is in hex. -/
def TransactionError.reprPrec : TransactionError → Nat → Std.Format
  | .emptyTransaction, p => transactionErrorFormat "emptyTransaction" [] p
  | .unsupportedType type, p => transactionErrorFormat "unsupportedType" [namedArg "type" type] p
  | .decoding error, p => transactionErrorFormat "decoding" [reprArg error] p
  | .encoding error, p => transactionErrorFormat "encoding" [reprArg error] p
  | .invalidSignature, p => transactionErrorFormat "invalidSignature" [] p
  | .insufficientGas needed gas, p =>
    transactionErrorFormat "insufficientGas" [namedArg "needed" needed, namedArg "gas" gas] p
  | .initCodeTooLarge size, p => transactionErrorFormat "initCodeTooLarge" [namedArg "size" size] p
  | .gasLimitExceeded gas, p => transactionErrorFormat "gasLimitExceeded" [namedArg "gas" gas] p
  | .nonceOverflow nonce, p => transactionErrorFormat "nonceOverflow" [namedArg "nonce" nonce] p
  | .priorityFeeGreaterThanMaxFee priorityFee maxFee, p =>
    transactionErrorFormat "priorityFeeGreaterThanMaxFee"
      [namedArg "priorityFee" priorityFee, namedArg "maxFee" maxFee] p
  | .wrongChainId expected actual, p =>
    transactionErrorFormat "wrongChainId" [namedArg "expected" expected, namedArg "actual" actual] p
  | .noBlobData, p => transactionErrorFormat "noBlobData" [] p
  | .blobCountExceeded count, p =>
    transactionErrorFormat "blobCountExceeded" [namedArg "count" count] p
  | .invalidBlobVersionedHash index hash, p =>
    transactionErrorFormat "invalidBlobVersionedHash"
      [namedArg "index" index, namedArg "hash" hash.bytes] p
  | .emptyAuthorizationList, p => transactionErrorFormat "emptyAuthorizationList" [] p
  | .intrinsicGasAboveLimit gas, p =>
    transactionErrorFormat "intrinsicGasAboveLimit" [namedArg "gas" gas] p
  | .frameDecoding error, p => transactionErrorFormat "frameDecoding" [reprArg error] p
  | .frame error, p => transactionErrorFormat "frame" [reprArg error] p
  | .frameNonce error, p => transactionErrorFormat "frameNonce" [reprArg error] p
  | .frameFee error, p => transactionErrorFormat "frameFee" [reprArg error] p
  | .frameExecution error, p => transactionErrorFormat "frameExecution" [reprArg error] p
  | .frameTransaction, p => transactionErrorFormat "frameTransaction" [] p

instance : Repr TransactionError := ⟨TransactionError.reprPrec⟩

/-- The stable code of an error, one per constructor, for the C exports.

The code ignores the arguments of the constructor, which the message carries.

A new constructor takes a new code, so that each code keeps its meaning. -/
def TransactionError.code : TransactionError → UInt32
  | .emptyTransaction => 1
  | .unsupportedType _ => 2
  | .decoding _ => 3
  | .encoding _ => 4
  | .invalidSignature => 5
  | .insufficientGas .. => 6
  | .initCodeTooLarge _ => 7
  | .gasLimitExceeded _ => 8
  | .nonceOverflow _ => 9
  | .priorityFeeGreaterThanMaxFee .. => 10
  | .wrongChainId .. => 11
  | .noBlobData => 12
  | .blobCountExceeded _ => 13
  | .invalidBlobVersionedHash .. => 14
  | .emptyAuthorizationList => 15
  | .intrinsicGasAboveLimit _ => 16
  | .frameDecoding _ => 17
  | .frame _ => 18
  | .frameNonce _ => 19
  | .frameFee _ => 20
  | .frameExecution _ => 21
  | .frameTransaction => 22

end EthLib.Execution.Transactions
