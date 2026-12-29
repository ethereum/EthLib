module

public import EthLib.Execution.Network.CellProofs
public import EthLib.Execution.Network.Message
public import EthLib.Execution.Transactions.Network

/-!
# Cells of pooled transactions

Match each group in [Cells (0x15)][cells] to its [elided transaction][pool] by hash.

The wrapper carries the commitments and [cell proofs of EIP-7594][proofs].

[cells]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#cells-0x15
[pool]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8070.md#specification
[proofs]: https://eips.ethereum.org/EIPS/eip-7594#networking
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Serialization.Rlp (Encoded)
open EthLib.Execution.Transactions (NetworkBlobTransaction decodeNetwork validateElided)

/-- Unavailable transaction data or a failed cell check. -/
inductive PooledCellsError where
  /-- The pooled transactions lack a transaction that the Cells reply names. -/
  | missing (hash : Hash32)
  /-- The matching item is not a valid elided blob wrapper. -/
  | invalid (hash : Hash32)
  /-- The Cells reply fails its shape check or the batch check rejects an input. -/
  | cells (error : CellProofError)

/-- The cell checks keep their codes, and the other codes follow the last one, 409. -/
def PooledCellsError.code : PooledCellsError → UInt32
  | .missing _ => 410
  | .invalid _ => 411
  | .cells e => e.code

/-- Read the first matching pooled item for each response hash as an elided blob transaction. -/
def elidedForms (txs : List Encoded) (hashes : List Hash32) :
    Except PooledCellsError (List NetworkBlobTransaction) :=
  -- Compute the keys once for all lookups.
  let items := txs.map fun tx => (wireHash tx, tx)
  hashes.mapM fun hash => do
    let some (_, item) := items.find? (fun entry => entry.1 == hash) | throw (.missing hash)
    -- EIP-2976: a typed transaction crosses the wire as an RLP byte string.
    let .bytes bytes := item.item | throw (.invalid hash)
    -- eth/72 uses the version 1 wrapper introduced at Fusaka.
    let form ← (decodeNetwork .fusaka bytes).mapError fun _ => .invalid hash
    -- The blobs are absent, but each commitment and its 128 proofs remain.
    (validateElided form).mapError fun _ => .invalid hash
    return form

/-- Check the shape and cell proofs of an eth/72 reply against pooled transactions.

`pooled` holds the transactions in their eth/72 PooledTransactions form, from any peer.

The caller handles transaction admission and any action on the peer. -/
def Message.verifyPooledCells (setup : TrustedSetup) (pooled : List Encoded)
    (request response : Message) : Except PooledCellsError Bool := do
  match request, response with
  | .getCells i requested requestMask, .cells j hashes groups mask =>
    -- Reject an unrelated reply before consulting local data.
    if i ≠ j then throw (.cells (.shape .notAnswer))
    (checkCellsHeader requested requestMask hashes groups mask).mapError (.cells ∘ .shape)
    -- The reply can omit transactions, so follow its hashes, in its order.
    let forms ← elidedForms pooled hashes
    -- Count the versioned hashes in the signed body, since the wrapper has no blobs.
    let counts := forms.map fun w => w.tx.blobVersionedHashes.length
    (checkCellGroups counts groups mask).mapError (.cells ∘ .shape)
    -- The reply can also clear indices, so select proofs with its bitmap.
    --
    -- The signed body binds the commitments, not the proofs, so `false` may be the pool's fault.
    (verifyCells setup mask groups (forms.map fun w =>
      (w.commitments.map (·.bytes), w.proofs.map (·.bytes)))).mapError .cells
  | _, _ => throw (.cells (.shape .notAnswer))

end EthLib.Execution.Network
