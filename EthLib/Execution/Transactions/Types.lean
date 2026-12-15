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
[eip7825]: https://eips.ethereum.org/EIPS/eip-7825#specification
[eip8037]: https://eips.ethereum.org/EIPS/eip-8037#transaction-validation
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

/-- The fork that adds the typed transactions of type `type`, or none for a type that no fork has.

The type is the first byte of a typed transaction. -/
def typeFork (type : UInt8) : Option Fork :=
  -- EIP-2930 adds type 1 at Berlin.
  if type = 1 then some .berlin
  -- EIP-1559 adds type 2 at London.
  else if type = 2 then some .london
  -- EIP-4844 adds type 3, at Dencun by EIP-7569.
  else if type = 3 then some .dencun
  -- EIP-7702 adds type 4, at Pectra by EIP-7600.
  else if type = 4 then some .pectra
  -- EIP-8141 adds type 6, at Hegotá.
  else if type = FrameTransactions.FRAME_TX_TYPE then some .hegota
  else none

namespace Transaction

/-- The type of a transaction: 0 for a legacy transaction, else its EIP-2718 type. -/
def type : Transaction → UInt8
  -- Yellow Paper §4.2: `T_x = 0` for a legacy transaction.
  | .legacy _ => 0
  | .accessList _ => 1
  | .feeMarket _ => 2
  | .blob _ => 3
  | .setCode _ => 4
  | .frame _ => FrameTransactions.FRAME_TX_TYPE

/-- The fork that adds the kind of a transaction.

A legacy transaction exists from Frontier.

A frame transaction exists from Hegotá.

Its `ASSERT` frames exist from the provisional fork.

Its nonce keys decode from Hegotá, and its static rules reject them before the provisional fork. -/
def typeAddedAt : Transaction → Fork
  -- EIP-7906 adds the `ASSERT` mode at the provisional fork.
  | .frame tx => tx.fork
  -- No EIP adds a typed transaction 0, the type of a legacy transaction, so its fork is Frontier.
  | t => (typeFork t.type).getD .frontier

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
  /-- A frame transaction fails the nonce check of EIP-8250. -/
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
