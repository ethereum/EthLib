module

public import EthLib.Consensus.ReqResp.Validity
import EthLib.Consensus.Proofs.ReqResp.Validity

/-!
# Proofs: what a response check reads from a block, a sidecar or an envelope

A response check reads the slot, the parent and the root of each block.

The blocks of a response by head go down the chain, each the parent of the one before it.

It reads the slot, the block root and the index of each sidecar.

From Gloas a column sidecar names its block; before, the root of its header does.

It reads the slot, the block root and the two hashes of each payload envelope.

A version of the status protocol carries the status of one fork.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- What a check reads from a signed block is computed exactly when the root of its message is.

It is then the slot, the parent root and that root. -/
theorem ResponseBlock.ofSigned_eq_ok_iff {block : SignedBeaconBlock preset fork}
    {response : ResponseBlock} :
    ResponseBlock.ofSigned block = .ok response ↔
      ∃ root, SszType.hashTreeRoot block.message = .ok root ∧
        response =
          { slot := block.message.slot, parentRoot := block.message.parentRoot, root } := by
  simp only [ResponseBlock.ofSigned, bind_ok_iff]
  simp [pure, Except.pure, eq_comm]

/-- Each block of a list goes down the chain from the one before it exactly when the check passes.

The next block has a lower slot, and it is the parent of the block before it. -/
theorem ResponseBlock.ancestryLinked_iff (blocks : List ResponseBlock) :
    ResponseBlock.ancestryLinked blocks = true ↔
      ∀ i (inside : i + 1 < blocks.length), blocks[i + 1].slot < blocks[i].slot ∧
        blocks[i].parentRoot = blocks[i + 1].root := by
  simp [ResponseBlock.ancestryLinked, isChain_eq_true_iff_getElem]

/-- What a check reads from a blob sidecar is computed exactly when the root of its header is.

It is then the slot of the header, that root and the index of the blob. -/
theorem ResponseSidecar.ofBlob_eq_ok_iff {sidecar : BlobSidecar preset}
    {response : ResponseSidecar} :
    ResponseSidecar.ofBlob sidecar = .ok response ↔
      ∃ blockRoot, SszType.hashTreeRoot sidecar.signedBlockHeader.message = .ok blockRoot ∧
        response = { slot := sidecar.signedBlockHeader.message.slot, blockRoot,
                     index := sidecar.index } := by
  simp only [ResponseSidecar.ofBlob, bind_ok_iff]
  simp [pure, Except.pure, eq_comm]

/-- What a check reads from a column sidecar. -/
theorem ResponseSidecar.ofColumn_eq_ok_iff {sidecar : DataColumnSidecar preset fork}
    {response : ResponseSidecar} :
    -- The check reads `response` from the sidecar exactly when the cases below hold.
    ResponseSidecar.ofColumn sidecar = .ok response ↔
      -- From Gloas, `response` is the slot and the root that the sidecar carries, with its index.
      if gloas : .glamsterdam ≤ fork then
        response = { slot := sidecar.slot gloas
                     blockRoot := sidecar.beaconBlockRoot gloas
                     index := sidecar.index }
      -- Before Gloas, there is a root `blockRoot` with the two facts below.
      else ∃ blockRoot,
        -- The root of the header of the sidecar is `blockRoot`.
        SszType.hashTreeRoot (sidecar.signedBlockHeader (Nat.lt_of_not_le gloas)).message =
          .ok blockRoot ∧
        -- Then `response` is the slot of the header, that root and the index.
        response = { slot := (sidecar.signedBlockHeader (Nat.lt_of_not_le gloas)).message.slot,
                     blockRoot, index := sidecar.index } := by
  unfold ResponseSidecar.ofColumn
  by_cases gloas : .glamsterdam ≤ fork
  · simp only [gloas, ↓reduceDIte]
    simp [pure, Except.pure, eq_comm]
  · simp only [gloas, ↓reduceDIte, bind_ok_iff]
    simp [pure, Except.pure, eq_comm]

/-- What a check reads from a signed payload envelope.

It is the slot of the payload, the root of the block, and the parent hash and hash of the payload.
-/
theorem ResponseEnvelope.ofSigned_eq (gloas : .glamsterdam ≤ fork)
    (envelope : SignedExecutionPayloadEnvelope preset fork) :
    ResponseEnvelope.ofSigned gloas envelope =
      { slot := envelope.message.payload.slotNumber gloas
        beaconBlockRoot := envelope.message.beaconBlockRoot
        parentHash := envelope.message.payload.parentHash
        blockHash := envelope.message.payload.blockHash } := rfl

/-- What a block fixes for a response check is computed exactly when the root of the block is.

It is then the slot of the block, that root and the two hashes of its bid. -/
theorem ResponseEnvelope.ofBlock_eq_ok_iff {block : BeaconBlock preset fork}
    {response : ResponseEnvelope}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} :
    -- The block fixes `response`.
    ResponseEnvelope.ofBlock gloas block = .ok response ↔
      -- The block has some root `root`.
      ∃ root, SszType.hashTreeRoot block = .ok root ∧
        -- And `response` has the slot of the block, that root and the two hashes of the bid.
        response =
          { slot := block.slot
            beaconBlockRoot := root
            parentHash := (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash
            blockHash := (block.body.signedExecutionPayloadBid gloas).message.blockHash } := by
  simp only [ResponseEnvelope.ofBlock, bind_ok_iff]
  simp [pure, Except.pure, eq_comm]

/-- Version 1 of the status protocol carries the status of Phase 0, and version 2 that of Fulu.

No other version carries one.

The Phase 0 and Fulu networking specifications define them, §Status v1 and §Status v2. -/
theorem statusForkOfVersion_eq_some_iff {version : Nat} {statusOf : Fork} :
    statusForkOfVersion version = some statusOf ↔
      (version = 1 ∧ statusOf = .phase0) ∨ (version = 2 ∧ statusOf = .fusaka) := by
  match version with
  | 0 => simp [statusForkOfVersion]
  | 1 => simp [statusForkOfVersion, eq_comm]
  | 2 => simp [statusForkOfVersion, eq_comm]
  | n + 3 => simp [statusForkOfVersion]

end EthLib.Consensus
