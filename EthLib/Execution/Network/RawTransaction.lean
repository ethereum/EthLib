module

public import EthLib.Execution.Network.Transactions
public import EthLib.Execution.Transactions.Network

/-!
# Raw transactions for RPC submission and pooled delivery

Both use the plain or wrapped form from [EIP-8141, Networking][frame].

[frame]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#networking
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Transactions

/-- A transaction in its raw form: a transaction, or the network form of a blob transaction.

The raw form of a blob transaction is its network form, with its blobs, commitments and proofs. -/
inductive RawTransaction where
  /-- A transaction that is not a blob transaction, in the form of a block. -/
  | plain (tx : Transaction)
  /-- A blob transaction with its blobs, commitments and proofs. -/
  | network (w : NetworkBlobTransaction)

/-- The transaction of a raw form, without blobs, commitments or proofs. -/
def RawTransaction.tx : RawTransaction → Transaction
  | .plain tx => tx
  | .network w => w.tx.toTransaction

/-- The transaction that the raw form `bytes` holds at `fork`.

From Dencun, a blob transaction must come in its network form at that fork.

From Hegotá, a frame transaction with versioned hashes must too.

A network form of one without them is read here, and its check rejects it. -/
def decodeRawTransaction (fork : Fork) (bytes : ByteArray) : Except NetworkError RawTransaction :=
  if bytes.data[0]? = some 3 ∧ .dencun ≤ fork then .network <$> decodeNetwork fork bytes
  -- EIP-8141: a frame transaction with blobs travels as a blob transaction does.
  --
  -- Its network form starts with the payload body, a list, and its plain form with the chain ID.
  else if bytes.data[0]? = some FrameTransactions.FRAME_TX_TYPE ∧ .hegota ≤ fork ∧
      Network.startsWithList ⟨(bytes.data.toList.drop 1).toArray⟩ then
    .network <$> decodeNetwork fork bytes
  else do
    let tx ← (decodeTransaction fork bytes).mapError .transaction
    -- EIP-8141: a frame transaction with versioned hashes comes with its blobs.
    if let .frame frame := tx then
      unless frame.blobVersionedHashes.isEmpty do
        throw (.frameWithoutSidecar frame.blobVersionedHashes.length)
    return .plain tx

end EthLib.Execution.Rpc
