module

public import EthLib.Base.ChainConfig.Basic
public import EthLib.Execution.History.E2hs
public import EthLib.Execution.History.Ere
public import EthLib.Serialization.Ssz.Merkle.Branch

/-!
# `Execution.History.HeaderProof`

The proofs that tie a header of a history file to the canonical chain, and their checks.

The [Portal history network][portal-e2hs] defines the objects that e2hs files hold.

Its [later text][portal-ere] defines the five objects that ere files number 0 to 4.

[EIP-7643][eip-7643] fixes the accumulator of the blocks before the Merge.

[portal-e2hs]: https://github.com/ethereum/portal-network-specs/blob/650b65f5893930bbf4b0f08edd53fae19f0938ba/history/history-network.md#block-header
[portal-ere]: https://github.com/ethereum/portal-network-specs/blob/b9197f2c467ce243dae2bec2bbc7dbcf51064879/legacy/history/history-network.md#block-header
[eip-7643]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7643.md#specification
-/

@[expose] public section

namespace EthLib.Execution.History

open EthLib.Base
open EthLib.Serialization

/-! ## The accumulator of the blocks before the Merge -/

/-- The most epochs that the accumulator holds.

It is `MAX_HISTORICAL_EPOCHS` of the historical hashes accumulator of [EIP-7643][eip-7643].

[eip-7643]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7643.md#historical-hashes-accumulator -/
def MAX_HISTORICAL_EPOCHS : Nat := 2048

/-- The accumulator of the blocks before the Merge, by epochs of 8192 blocks. -/
structure HistoricalHashesAccumulator where
  /-- The root of the header records of each closed epoch. -/
  historicalEpochs : Ssz.SszList Bytes32 MAX_HISTORICAL_EPOCHS
  /-- The header records of the open epoch. -/
  currentEpoch : Ssz.SszList HeaderRecord MAX_ERA1_BLOCKS

instance : Ssz.SszType HistoricalHashesAccumulator :=
  .container ["historical_epochs", "current_epoch"]
    (fun a => (a.historicalEpochs, a.currentEpoch))
    (fun (historicalEpochs, currentEpoch) => { historicalEpochs, currentEpoch })

/-- The root of the mainnet accumulator, frozen at the last block before the Merge.

[EIP-7643][eip-7643] gives it in its section Pre-PoS Root.

[eip-7643]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7643.md#pre-pos-root -/
def MAINNET_ACCUMULATOR_ROOT : Bytes32 :=
  #v[0xec, 0x8e, 0x04, 0x0f, 0xd6, 0xc5, 0x57, 0xb4, 0x1c, 0xa8, 0xdd, 0xd3, 0x8f, 0x7e, 0x9d,
    0x58, 0xa9, 0x28, 0x19, 0x18, 0xdc, 0x92, 0xbd, 0xb7, 0x23, 0x42, 0xa3, 0x8f, 0xb0, 0x85,
    0xe7, 0x01]

/-- The root of the frozen accumulator whose closed epochs have the roots `epochs`.

At most 2048 roots fit. -/
def frozenAccumulatorRoot (epochs : Array Bytes32) : Except Ssz.Err Bytes32 :=
  -- Frozen at the Merge, the root of the last epoch joins the others, so the open epoch is empty.
  if bound : epochs.size ≤ MAX_HISTORICAL_EPOCHS then
    Ssz.SszType.hashTreeRoot
        ({ historicalEpochs := ⟨epochs, bound⟩
           currentEpoch := ⟨#[], by simp⟩ } : HistoricalHashesAccumulator)
  else
    throw (.overLimit MAX_HISTORICAL_EPOCHS epochs.size)

/-! ## Where each proof climbs -/

/-- The slots of one period of historical roots and summaries: 8192.

The [Portal history network][portal] states that the historical summaries change every 8192 slots.

[portal]: https://github.com/ethereum/portal-network-specs/blob/b9197f2c467ce243dae2bec2bbc7dbcf51064879/legacy/history/history-network.md#blockproofhistoricalsummaries -/
def SLOTS_PER_HISTORICAL_ROOT : Nat := 8192

/-- The blocks of one epoch of the accumulator: 8192, as in an era1 file.

It is `EPOCH_SIZE` of the historical hashes accumulator of [EIP-7643][eip-7643].

[eip-7643]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7643.md#historical-hashes-accumulator -/
def EPOCH_SIZE : Nat := MAX_ERA1_BLOCKS

/-- The depth of the hash of a header in the tree of its epoch record.

It is the length of `BlockProofHistoricalHashesAccumulator` in the [Portal history network][portal].

[portal]: https://github.com/ethereum/portal-network-specs/blob/b9197f2c467ce243dae2bec2bbc7dbcf51064879/legacy/history/history-network.md#block-header -/
def ACCUMULATOR_PROOF_DEPTH : Nat := 15

/-- The index of the hash of the header at the place `i` of its epoch, at depth 15.

The record list has its data at node 2 and 8192 records below, each a container of two fields.

That list is the `EpochRecord` of `HeaderRecord` of [EIP-7643][eip-7643], hash first.

[eip-7643]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7643.md#historical-hashes-accumulator -/
def accumulatorProofIndex (i : Nat) : Nat :=
  -- Generalized index `2 (2^14 + i) = 2^15 + 2 i`: the hash, first field of record `i`.
  2 * i

/-- The depth of a beacon block root under its historical root, through the block roots.

It is the length of `BeaconBlockProofHistoricalRoots` in the [Portal history network][portal].

[portal]: https://github.com/ethereum/portal-network-specs/blob/b9197f2c467ce243dae2bec2bbc7dbcf51064879/legacy/history/history-network.md#block-header -/
def HISTORICAL_ROOTS_PROOF_DEPTH : Nat := 14

/-- The depth of a beacon block root under its block summary root.

It is the length of `BeaconBlockProofHistoricalSummaries` in the [Portal history network][portal].

[portal]: https://github.com/ethereum/portal-network-specs/blob/b9197f2c467ce243dae2bec2bbc7dbcf51064879/legacy/history/history-network.md#block-header -/
def HISTORICAL_SUMMARIES_PROOF_DEPTH : Nat := 13

/-- The generalized index of the block hash in a beacon block, from the Merge until Deneb.

The body is node 12 of a block of five fields.

The payload is field 9 of the 16 leaves of the body.

The block hash is field 12 of the 16 leaves of the payload: `(12 * 16 + 9) * 16 + 12`.

The [Portal history network][portal] proves this path in 11 hashes, `ExecutionBlockProofBellatrix`.

[portal]: https://github.com/ethereum/portal-network-specs/blob/b9197f2c467ce243dae2bec2bbc7dbcf51064879/legacy/history/history-network.md#block-header -/
def EXECUTION_PROOF_GINDEX : Nat := 3228

/-- The generalized index of the block hash in a beacon block, from Deneb until Gloas.

The payload of Deneb has 17 fields, so 32 leaves: `(12 * 16 + 9) * 32 + 12`.

The [Portal history network][portal] proves this path in 12 hashes, `ExecutionBlockProofDeneb`.

[portal]: https://github.com/ethereum/portal-network-specs/blob/b9197f2c467ce243dae2bec2bbc7dbcf51064879/legacy/history/history-network.md#block-header -/
def EXECUTION_PROOF_GINDEX_DENEB : Nat := 6444

/-- The generalized index of the parent block hash of the bid, in a beacon block from Gloas.

The body and the bid message are progressive containers (EIP-7688); the body puts the bid at 357.

Its message is node 714, and the parent block hash, first field of the message, node 2856.

That node is at depth 11 of the body, below node 12: `12 * 2^11 + (2856 - 2^11)`.

The [Portal history network][portal] proves this path in 14 hashes, `ExecutionBlockProofGloas`.

[portal]: https://github.com/ethereum/portal-network-specs/blob/b9197f2c467ce243dae2bec2bbc7dbcf51064879/legacy/history/history-network.md#block-header -/
def EXECUTION_PROOF_GINDEX_GLOAS : Nat := 25384

/-! ## The proof objects -/

/-- The proof of a header before the Merge: its hash under the root of its epoch. -/
abbrev BlockProofHistoricalHashesAccumulator := Vector Bytes32 ACCUMULATOR_PROOF_DEPTH

/-- The proof of a header from the Merge until Capella, through a beacon block. -/
structure BlockProofHistoricalRoots where
  /-- The branch from the root of the beacon block to its historical root. -/
  beaconBlockProof : Vector Bytes32 HISTORICAL_ROOTS_PROOF_DEPTH
  /-- The root of the beacon block. -/
  beaconBlockRoot : Bytes32
  /-- The branch from the hash of the header to the root of the beacon block. -/
  executionBlockProof : Vector Bytes32 (Nat.log2 EXECUTION_PROOF_GINDEX)
  /-- The slot of the beacon block. -/
  slot : UInt64

instance : Ssz.SszType BlockProofHistoricalRoots :=
  .container ["beaconBlockProof", "beaconBlockRoot", "executionBlockProof", "slot"]
    (fun p => (p.beaconBlockProof, p.beaconBlockRoot, p.executionBlockProof, p.slot))
    (fun (beaconBlockProof, beaconBlockRoot, executionBlockProof, slot) =>
      { beaconBlockProof, beaconBlockRoot, executionBlockProof, slot })

/-- The proof of a header from Capella, through a beacon block.

The branch in the beacon block has `depth` nodes: 11 for Capella, 12 for Deneb, 14 for Gloas. -/
structure BlockProofHistoricalSummaries (depth : Nat) where
  /-- The branch from the root of the beacon block to its block summary root. -/
  beaconBlockProof : Vector Bytes32 HISTORICAL_SUMMARIES_PROOF_DEPTH
  /-- The root of the beacon block. -/
  beaconBlockRoot : Bytes32
  /-- The branch from the hash of the header to the root of the beacon block. -/
  executionBlockProof : Vector Bytes32 depth
  /-- The slot of the beacon block. -/
  slot : UInt64

instance {depth : Nat} : Ssz.SszType (BlockProofHistoricalSummaries depth) :=
  .container ["beaconBlockProof", "beaconBlockRoot", "executionBlockProof", "slot"]
    (fun p => (p.beaconBlockProof, p.beaconBlockRoot, p.executionBlockProof, p.slot))
    (fun (beaconBlockProof, beaconBlockRoot, executionBlockProof, slot) =>
      { beaconBlockProof, beaconBlockRoot, executionBlockProof, slot })

/-- The proof of a header from Capella, as the Portal text of e2hs files writes it.

Its branch in the beacon block is a list of at most 12 nodes. -/
structure E2hsBlockProofHistoricalSummaries where
  /-- The branch from the root of the beacon block to its block summary root. -/
  beaconBlockProof : Vector Bytes32 HISTORICAL_SUMMARIES_PROOF_DEPTH
  /-- The root of the beacon block. -/
  beaconBlockRoot : Bytes32
  /-- The branch from the hash of the header to the root of the beacon block. -/
  executionBlockProof : Ssz.SszList Bytes32 12
  /-- The slot of the beacon block. -/
  slot : UInt64

instance : Ssz.SszType E2hsBlockProofHistoricalSummaries :=
  .container ["beaconBlockProof", "beaconBlockRoot", "executionBlockProof", "slot"]
    (fun p => (p.beaconBlockProof, p.beaconBlockRoot, p.executionBlockProof, p.slot))
    (fun (beaconBlockProof, beaconBlockRoot, executionBlockProof, slot) =>
      { beaconBlockProof, beaconBlockRoot, executionBlockProof, slot })

/-! ## The trusted roots and the errors -/

/-- The roots that a proof ends at, which the verifier trusts. -/
structure HistoryRoots where
  /-- The root of each epoch of the accumulator before the Merge. -/
  epochRoots : Array Bytes32
  /-- The historical roots of the beacon state, one per period before Capella.

  The list must hold every root, since the summaries are numbered from the period after the last.
  -/
  historicalRoots : Array Bytes32
  /-- The block summary root of each historical summary of the beacon state, from Capella. -/
  blockSummaryRoots : Array Bytes32

/-- Why a header or a file of history is not tied to the canonical chain. -/
inductive HeaderProofError where
  /-- The header is not an RLP list with a number and a timestamp. -/
  | rlp (e : Rlp.RlpError)
  /-- No fork of the configuration is active at the header. -/
  | noFork (number timestamp : Nat)
  /-- The proof is of the type `actual`, while the fork of the header asks for `expected`. -/
  | proofType (expected actual : ProofType)
  /-- The file format has no form of the proof that the fork of the header asks for.

  An example is the proof of a Gloas header in an e2hs file. -/
  | unsupported (expected : ProofType)
  /-- The block holds no proof. -/
  | noProof
  /-- Block 0 of a network that starts with proof of stake has no proof.

  So the genesis block of the network must be checked instead. -/
  | genesis
  /-- The SSZ of the proof does not read as its object. -/
  | ssz (e : Ssz.Err)
  /-- The branch in the beacon block holds `actual` nodes, not `expected`. -/
  | branchLength (expected actual : Nat)
  /-- The trusted roots hold no root at the index `index`.

  The index is an epoch, a period, or a place among the summaries. -/
  | noRoot (index : Nat)
  /-- The hash of the header does not climb to the trusted root of its epoch. -/
  | accumulatorBranch
  /-- The hash of the header does not climb to the root of the beacon block. -/
  | executionBranch
  /-- The root of the beacon block does not climb to its trusted root. -/
  | beaconBranch
  /-- The first block number of a file is not a multiple of 8192. -/
  | startingNumber (number : Nat)
  /-- The accumulator `actual` of a file is not `expected`, the trusted root of its epoch. -/
  | accumulator (expected actual : Bytes32)
  /-- The proof record of block 0 does not read as a typed proof. -/
  | proofRecord (e : EreError)
  /-- The epoch roots give the accumulator root `actual`, not `expected`, the one of EIP-7643. -/
  | accumulatorRoot (expected actual : Bytes32)
  deriving ErrorRepr

/-- The stable code of an error, one per constructor.

A new constructor takes a new code, so that each code keeps its meaning. -/
def HeaderProofError.code : HeaderProofError → UInt32
  | .rlp _ => 1
  | .noFork .. => 2
  | .proofType .. => 3
  | .unsupported _ => 4
  | .noProof => 5
  | .genesis => 6
  | .ssz _ => 7
  | .branchLength .. => 8
  | .noRoot _ => 9
  | .accumulatorBranch => 10
  | .executionBranch => 11
  | .beaconBranch => 12
  | .startingNumber _ => 13
  | .accumulator .. => 14
  | .proofRecord _ => 15
  | .accumulatorRoot .. => 16

/-! ## The checks -/

/-- The proof type that a header of a fork must carry. -/
def proofTypeOf (fork : Fork) : ProofType :=
  -- Before the Merge: the accumulator.
  if fork < .paris then .historicalHashesAccumulator
  -- From the Merge to Capella: the historical roots.
  else if fork < .shapella then .historicalRoots
  -- From Capella, the historical summaries, in the form of each fork's beacon block.
  else if fork < .dencun then .historicalSummariesCapella
  else if fork < .glamsterdam then .historicalSummariesDeneb
  else .historicalSummariesGloas

/-- Whether the hash of the header numbered `number` climbs to the root of its epoch. -/
def verifyAccumulatorProof (roots : HistoryRoots) (blockHash : Hash32) (number : Nat)
    (proof : BlockProofHistoricalHashesAccumulator) : Except HeaderProofError Unit := do
  -- The epoch of the block is its number / 8192, and its place in the epoch the rest.
  let epoch := number / EPOCH_SIZE
  let some root := roots.epochRoots[epoch]? | throw (.noRoot epoch)
  -- The hash is the leaf, and the root of the epoch record the root.
  let index := accumulatorProofIndex (number % EPOCH_SIZE)
  unless Ssz.isValidMerkleBranch blockHash proof.toList ACCUMULATOR_PROOF_DEPTH index root do
    throw .accumulatorBranch

/-- Whether the hash climbs to the root of a beacon block, and that root to a trusted root.

The arguments follow the climb: the node `gindex` of the block, the hash and its branch, the root.

Then the branch of the root, its slot, the depth of that branch, and the trusted root. -/
def verifyBeaconProof (gindex : Nat) (blockHash : Hash32) (executionBlockProof : List Bytes32)
    (beaconBlockRoot : Bytes32) (beaconBlockProof : List Bytes32) (slot beaconDepth : Nat)
    (trusted : Bytes32) : Except HeaderProofError Unit := do
  -- The hash is the leaf at the generalized index, and the root of the beacon block the root.
  let depth := Nat.log2 gindex
  unless Ssz.isValidMerkleBranch blockHash executionBlockProof depth (gindex % 2 ^ depth)
      beaconBlockRoot do
    throw .executionBranch
  -- The root of the beacon block is the leaf, at its slot within the period.
  let index := slot % SLOTS_PER_HISTORICAL_ROOT
  unless Ssz.isValidMerkleBranch beaconBlockRoot beaconBlockProof beaconDepth index trusted do
    throw .beaconBranch

/-- The historical root of the period of a slot. -/
def historicalRootAt (roots : HistoryRoots) (slot : Nat) : Except HeaderProofError Bytes32 := do
  -- The index is the period of the slot.
  let period := slot / SLOTS_PER_HISTORICAL_ROOT
  let some root := roots.historicalRoots[period]? | throw (.noRoot period)
  return root

/-- The block summary root of the period of a slot, from Capella.

The trusted roots must hold every historical root, or each summary is read at a wrong place.

EthLib's reading: the historical roots froze at Capella, one per period before it.

So the summary of a period is at the period less their count, even if Capella starts mid-period. -/
def blockSummaryRootAt (roots : HistoryRoots) (slot : Nat) : Except HeaderProofError Bytes32 := do
  let period := slot / SLOTS_PER_HISTORICAL_ROOT
  -- A period before Capella has no summary.
  if period < roots.historicalRoots.size then throw (.noRoot period)
  let index := period - roots.historicalRoots.size
  let some root := roots.blockSummaryRoots[index]? | throw (.noRoot index)
  return root

/-- Whether a proof through a beacon block ties the hash to the block summary root of its period.

The branch in the beacon block proves the node at the generalized index `gindex`.

So it has the depth of that node. -/
def verifySummariesProof (roots : HistoryRoots) (gindex : Nat) (blockHash : Hash32)
    (p : BlockProofHistoricalSummaries (Nat.log2 gindex)) : Except HeaderProofError Unit := do
  verifyBeaconProof gindex blockHash p.executionBlockProof.toList p.beaconBlockRoot
    p.beaconBlockProof.toList p.slot.toNat HISTORICAL_SUMMARIES_PROOF_DEPTH
    (← blockSummaryRootAt roots p.slot.toNat)

/-- Whether the proof of the type `proofType`, as ere writes it, ties the hash to the chain. -/
def verifyProofObject (roots : HistoryRoots) (blockHash : Hash32) (number : Nat)
    (proofType : ProofType) (object : ByteArray) : Except HeaderProofError Unit := do
  let decode (α : Type) [Ssz.SszType α] := (Ssz.SszType.decode (α := α) object).mapError .ssz
  match proofType with
  -- Type 0: a branch of 15 nodes under the root of the epoch.
  | .historicalHashesAccumulator =>
    verifyAccumulatorProof roots blockHash number (← decode BlockProofHistoricalHashesAccumulator)
  -- Type 1: through a beacon block, to the historical root of its period.
  | .historicalRoots =>
    let p ← decode BlockProofHistoricalRoots
    verifyBeaconProof EXECUTION_PROOF_GINDEX blockHash p.executionBlockProof.toList
      p.beaconBlockRoot p.beaconBlockProof.toList p.slot.toNat HISTORICAL_ROOTS_PROOF_DEPTH
      (← historicalRootAt roots p.slot.toNat)
  -- Types 2 to 4: through a beacon block, to the block summary root of its period.
  | .historicalSummariesCapella =>
    verifySummariesProof roots EXECUTION_PROOF_GINDEX blockHash (← decode _)
  | .historicalSummariesDeneb =>
    verifySummariesProof roots EXECUTION_PROOF_GINDEX_DENEB blockHash (← decode _)
  | .historicalSummariesGloas =>
    verifySummariesProof roots EXECUTION_PROOF_GINDEX_GLOAS blockHash (← decode _)

/-- What a header gives to check its proof: its hash, its number and the type of its proof. -/
structure HeaderFacts where
  /-- The hash of the header, `KEC(RLP(H))`. -/
  blockHash : Hash32
  /-- The number of the block. -/
  number : Nat
  /-- The proof type that the fork of the header asks for. -/
  proofType : ProofType
  deriving DecidableEq, Repr

/-- The hash, number and expected proof type of a header, on a chain. -/
def headerFacts (config : ChainConfig) (header : ByteArray) :
    Except HeaderProofError HeaderFacts := do
  let item ← (Rlp.decode header).mapError .rlp
  let number ← (Execution.Network.headerNumber item).mapError .rlp
  let timestamp ← (Execution.Network.headerTimestamp item).mapError .rlp
  -- The number and the timestamp of the header select its fork, and the fork the proof type.
  let some fork := config.activeFork number timestamp | throw (.noFork number timestamp)
  return {
    blockHash := Cryptography.Hash.Keccak.keccak256 header
    number := number
    proofType := proofTypeOf fork }

/-- Whether a proof of the type `proofType`, as ere writes it, ties a header to the chain.

The type must be the one of the fork of the header: EthLib's reading of a SHOULD of the source. -/
def verifyHeaderProof (config : ChainConfig) (roots : HistoryRoots) (header : ByteArray)
    (proofType : ProofType) (object : ByteArray) : Except HeaderProofError Unit := do
  let facts ← headerFacts config header
  -- Portal history network, Block Header: clients SHOULD only accept the proof type of the fork.
  unless proofType = facts.proofType do throw (.proofType facts.proofType proofType)
  verifyProofObject roots facts.blockHash facts.number proofType object

/-- Whether the proof of a block of an ere file ties the header to the chain.

The proof is the one that the reader gives, if any. -/
def verifyEreProof (config : ChainConfig) (roots : HistoryRoots) (header : ByteArray)
    (proof : Option EreProof) : Except HeaderProofError Unit :=
  match proof with
  -- A file of the noproofs profile proves nothing.
  | none => throw .noProof
  | some (.typed proofType object) => verifyHeaderProof config roots header proofType object
  -- The reader keeps the proof record of block 0 unread, since a file does not name its network.
  | some (.genesis data) => do
    let expected := (← headerFacts config header).proofType
    -- On a network that starts with proof of stake, block 0 cannot be proven.
    --
    -- Its genesis block must be checked instead.
    unless expected = .historicalHashesAccumulator do throw .genesis
    -- Before the Merge, block 0 is in the accumulator, and its record holds a typed proof.
    match ← (readProof 0 { type := PROOF, data }).mapError .proofRecord with
    | .typed proofType object => verifyHeaderProof config roots header proofType object
    -- The reader of a proof record gives only a typed proof, so this case does not arise.
    | .genesis _ => throw .genesis

/-- Whether a summaries proof, as e2hs writes it, ties the hash to the chain.

Its list must hold the branch to the node at `gindex`, so as many nodes as its depth. -/
def verifyE2hsSummaries (roots : HistoryRoots) (gindex : Nat) (blockHash : Hash32)
    (proof : ByteArray) : Except HeaderProofError Unit := do
  let p ← (Ssz.SszType.decode (α := E2hsBlockProofHistoricalSummaries) proof).mapError .ssz
  -- The list holds the branch of the depth of the node: 11 for Capella, 12 for Deneb.
  --
  -- The climb rejects another length too; this check only names the length in its error.
  let branch := p.executionBlockProof.data.toList
  unless branch.length = Nat.log2 gindex do
    throw (.branchLength (Nat.log2 gindex) branch.length)
  verifyBeaconProof gindex blockHash branch p.beaconBlockRoot p.beaconBlockProof.toList p.slot.toNat
    HISTORICAL_SUMMARIES_PROOF_DEPTH (← blockSummaryRootAt roots p.slot.toNat)

/-- Whether the proof of a header of an e2hs file ties it to the chain.

The proof is the object of the fork of the header, in the Portal text that e2hs pins. -/
def verifyE2hsProof (config : ChainConfig) (roots : HistoryRoots) (header proof : ByteArray) :
    Except HeaderProofError Unit := do
  let ⟨blockHash, number, expected⟩ ← headerFacts config header
  -- Block 0 of a network that starts with proof of stake has no proof.
  if number = 0 ∧ expected ≠ .historicalHashesAccumulator then throw .genesis
  match expected with
  -- Types 0 and 1 read as in ere.
  | .historicalHashesAccumulator | .historicalRoots =>
    verifyProofObject roots blockHash number expected proof
  -- Capella and Deneb: one object, whose list holds the branch in the beacon block.
  | .historicalSummariesCapella => verifyE2hsSummaries roots EXECUTION_PROOF_GINDEX blockHash proof
  | .historicalSummariesDeneb =>
    verifyE2hsSummaries roots EXECUTION_PROOF_GINDEX_DENEB blockHash proof
  -- That text has no proof of a block from Gloas.
  | .historicalSummariesGloas => throw (.unsupported expected)

/-- Whether the accumulator root of a file is the trusted root of its epoch.

The file starts at the block `startingNumber`, as era1 files and ere files before the Merge do.

The epoch of the Merge holds only the blocks before it, as the accumulator does. -/
def checkEpochRoot (roots : HistoryRoots) (startingNumber : Nat) (accumulator : Bytes32) :
    Except HeaderProofError Unit := do
  -- The epochs of the accumulator start at the multiples of 8192.
  unless startingNumber % EPOCH_SIZE = 0 do throw (.startingNumber startingNumber)
  let epoch := startingNumber / EPOCH_SIZE
  let some root := roots.epochRoots[epoch]? | throw (.noRoot epoch)
  -- The root of the header records of the file is the root of its epoch.
  unless accumulator = root do throw (.accumulator root accumulator)

/-- Whether the roots of the closed epochs give the root of the mainnet accumulator.

EIP-7643 fixes that root, so these epoch roots can be trusted on mainnet. -/
def checkMainnetEpochRoots (epochs : Array Bytes32) : Except HeaderProofError Unit := do
  let root ← (frozenAccumulatorRoot epochs).mapError .ssz
  unless root = MAINNET_ACCUMULATOR_ROOT do throw (.accumulatorRoot MAINNET_ACCUMULATOR_ROOT root)

end EthLib.Execution.History
