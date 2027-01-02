module

public import EthLib.Execution.Network.Bodies
public import EthLib.Execution.Network.RawTransaction
public import EthLib.Execution.Network.Session

/-!
# Checked delivery of pooled transactions on eth/69

Match [the reply][eth] to the pending request and check [each frame][frame] with its [blobs][blobs].

[eth]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#pooledtransactions-0x0a
[frame]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#networking
[blobs]: https://eips.ethereum.org/EIPS/eip-7594#networking
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Serialization.Rlp (Encoded)
open EthLib.Execution.Transactions

/-- A failed delivery gives no verdict on the validity of the transaction payload. -/
inductive PooledDeliveryError where
  | version
  | message (error : EthError)
  | session (error : EthSessionError)
  | pool (error : PoolError)
  | encoding (error : BodyError)
  | form (error : NetworkError)
  | blobCount (count : Nat)
  | sidecar (error : NetworkError)

/-- The delivery errors follow the pool errors and keep the message and session codes. -/
def PooledDeliveryError.code : PooledDeliveryError → UInt32
  | .message e => e.code
  | .session e => e.code
  | .pool e => e.code
  | .version => 304
  | .encoding _ => 305
  | .form _ => 306
  | .blobCount _ => 307
  | .sidecar _ => 308

/-- Read one pooled item and check its full sidecar when the transaction requires one. -/
def checkPooledItem (setup : TrustedSetup) (fork : Fork) (item : Encoded) :
    Except PooledDeliveryError Unit := do
  -- EIP-2976 uses a list for a legacy transaction and a byte string for a typed one.
  let bytes ← (transactionBytes item).mapError .encoding
  -- EIP-8141 requires a wrapper exactly when the frame transaction has versioned hashes.
  match ← (Rpc.decodeRawTransaction fork bytes).mapError .form with
  | .plain _ => pure ()
  | .network w =>
    -- EIP-4844 requires a blob and EIP-7594, Specification, limits a transaction to six.
    let n := w.tx.blobVersionedHashes.length
    ensure (0 < n ∧ (fork < .fusaka ∨ n ≤ MAX_BLOBS_PER_TRANSACTION)) (.blobCount n)
    -- EIP-7594 checks counts, versioned hashes and proofs for every cell of each extended blob.
    (validateNetwork setup fork w).mapError .sidecar

/-- The payload hashes delivered by an eth/69 reply, in order, from the session before receipt.

The caller checks transaction validity and handles transport acknowledgement separately. -/
def EthSession.checkPooledDelivery (session : EthSession) (setup : TrustedSetup) (fork : Fork)
    (data : ByteArray) : Except PooledDeliveryError (List Hash32) := do
  ensure (session.version = .eth69) .version
  -- Read the PooledTransactions message from its decompressed data.
  let response ← (Message.decode session.version POOLED_TRANSACTIONS_ID data).mapError .message
  ensure session.remoteStatus.isSome (.session (.beforeStatus POOLED_TRANSACTIONS_ID))
  let .pooledTransactions i items := response | throw (.pool .notAnswer)
  -- Match the oldest outstanding request of this type and ID, as the session does.
  let some (.getPooledTransactions _ requested) :=
    session.pendingRequests.find? (Message.answers · response) | throw (.session (.unsolicited i))
  -- Check the order before verifying proofs, allowing the peer to omit transactions.
  let hashes := items.map (wireHash fork)
  (checkPooledHashes requested hashes).mapError .pool
  -- A matching payload hash alone cannot complete delivery.
  items.forM (checkPooledItem setup fork)
  return hashes

end EthLib.Execution.Network
