module

public import EthLib.Execution.Network.Transactions
public import EthLib.Execution.Transactions.Inclusion

/-!
# `Execution.Network.Pool`

The rules for admitting a transaction from a peer to the local pool.

[Transaction Encoding and Validity][eth] in devp2p lists the checks on a transaction from a peer.

From Hegotá, [EIP-7851, Validation][eip7851] rejects a transaction signed by a disabled ECDSA key.

[eth]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#transaction-encoding-and-validity
[eip7851]: https://github.com/ethereum/EIPs/blob/870c91f28b184b0d2202b796a16a3b32ec56d355/EIPS/eip-7851.md#validation
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Transactions

/-- Check that a node may keep a transaction from a peer, at `fork` on the chain `chainId`.

The pool allows any nonce gap and returns the sender on success.

From Hegotá, the pool also reads the sender's code and refuses a disabled ECDSA key.

The errors come from the transaction alone, a low nonce, a low balance, or the sender's code. -/
def admitToPool (fork : Fork) (chainId : UInt64) (state : TransactionState)
    (tx : Transaction) : Except InclusionError Address := do
  -- The type is known, the signature is valid, and the gas limit covers the intrinsic gas.
  --
  -- The type must be active at the fork, a stricter check that devp2p allows.
  --
  -- The chain ID and the other rules of a transaction alone must hold too.
  --
  -- A transaction that fails them cannot enter a block.
  let (sender, _) ← (checkTransaction fork chainId tx).mapError .transaction
  let account := state.getAccount sender
  -- The nonce is at least the nonce of the sender.
  --
  -- A nonce above that of the sender passes, unlike in a block.
  --
  -- The devp2p rules leave nonce gaps to the node.
  --
  -- The devp2p rules list the balance first, but the order only selects the error.
  failIf (tx.nonce.toNat < account.nonce.toNat) (.nonceTooLow account.nonce.toNat tx.nonce.toNat)
  -- For a legacy transaction the balance covers `gas-limit * gas-price + value`.
  --
  -- For later types the price is the most fee per gas, and the most fee of the blobs adds to it.
  let cost := tx.maxGasFee + tx.value.toNat
  failIf (account.balance.toNat < cost) (.insufficientBalance account.balance.toNat cost)
  if fork ≥ .hegota then
    -- Read the raw code of the recovered sender without following a delegation.
    --
    -- A state without that code gives an error of its own.
    let code ← (state.getCode account.codeHash).mapError fun _ => .missingCode account.codeHash
    -- EIP-7851: the pool rejects code of exactly 23 bytes that starts with `0xef0101`.
    failIf (Evm.isEcdsaDisabledDelegation code) (.senderNotEoa sender)
  return sender

/-- What a node does with a peer that sent a transaction its pool refuses. -/
inductive PeerAction where
  /-- The node drops the transaction and keeps the peer. -/
  | discard
  /-- The node drops the transaction and should disconnect the peer. -/
  | disconnect
  deriving DecidableEq, Repr

/-- What a node does with a peer that sent a transaction that its pool refuses with an error.

A node should disconnect a peer that sends a transaction of a type that no fork defines.

It must keep a peer that sends any other invalid transaction, which may follow other rules.

A decoded transaction has a type that some fork defines, so only its decoding can disconnect. -/
def peerAction : InclusionError → PeerAction
  -- A type that no fork defines: the peer should be disconnected.
  --
  -- A type that a later fork defines keeps the peer, as any other invalid transaction does.
  | .transaction (.unsupportedType type) =>
    match TxType.ofByte? type with
    -- A legacy transaction has no type byte, so no fork defines the type 0.
    | some .legacy | none => .disconnect
    | some _ => .discard
  -- Any other invalid transaction: the node keeps the peer.
  | _ => .discard

/-- Whether a node may send a transaction whole to its peers in a Transactions message.

No blob transaction is sent whole and, from EIP-8141, no frame transaction with blobs. -/
def mayBroadcastWhole (tx : Transaction) : Bool :=
  match tx with
  | .frame frame => frame.blobVersionedHashes.isEmpty
  | _ => mayBroadcastType tx.type

end EthLib.Execution.Network
