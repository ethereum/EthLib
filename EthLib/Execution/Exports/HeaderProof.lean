module

public import EthLib.Base.Exports
public import EthLib.Base.Exports.ChainConfig
public import EthLib.Base.Exports.PyValue
public import EthLib.Execution.History.HeaderProof

/-!
# `Exports.HeaderProof`

C-ABI exports for the header proofs of history files, callable from the Python C extension.

A rejected proof comes back as the code of its error, and a message that names the fault.
-/

public section

namespace EthLib.Execution.History.Exports

open EthLib.Exports (ExportError Result PyValue oneLine pyExport rejectArgument toResult)
open EthLib.Base (Bytes32)
open EthLib.Base.ChainConfig.Exports (namedConfigOf)

/-- A rejected proof reaches Python with its code, and its message prints the error on one line. -/
instance : ExportError HeaderProofError where
  code := HeaderProofError.code
  message := oneLine

/-- The trusted roots that three lists give: epoch, historical and block summary roots. -/
def rootsOf (epochRoots historicalRoots blockSummaryRoots : List Bytes32) : HistoryRoots :=
  { epochRoots := epochRoots.toArray
    historicalRoots := historicalRoots.toArray
    blockSummaryRoots := blockSummaryRoots.toArray }

/-- The root of the frozen accumulator whose closed epochs have the given roots.

A list over 2048 roots fails as the SSZ error of a header proof. -/
def frozenAccumulatorRootOf (epochs : List Bytes32) : Result Bytes32 :=
  toResult "too many epochs" ((frozenAccumulatorRoot epochs.toArray).mapError HeaderProofError.ssz)

/-- The root of the frozen accumulator whose closed epochs have the given roots.

An argument of the wrong shape has code 0. -/
@[export eth_history_frozen_accumulator_root]
def frozenAccumulatorRootExport (args : PyValue) : Result PyValue :=
  pyExport frozenAccumulatorRootOf args

/-- Check that the roots of the closed epochs give the root of the mainnet accumulator. -/
def checkMainnetEpochRootsOf (epochs : List Bytes32) : Result Unit :=
  toResult "epoch roots rejected" (checkMainnetEpochRoots epochs.toArray)

/-- Check that the roots of the closed epochs give the root of the mainnet accumulator.

An argument of the wrong shape has code 0. -/
@[export eth_history_check_mainnet_epoch_roots]
def checkMainnetEpochRootsExport (args : PyValue) : Result PyValue :=
  pyExport checkMainnetEpochRootsOf args

/-- Check a typed proof, as ere writes it, of a header of a named network. -/
def verifyHeaderProofOf
    (args : String × List Bytes32 × List Bytes32 × List Bytes32 × ByteArray × Nat × ByteArray) :
    Result Unit := do
  let (network, epochs, historical, summaries, header, proofType, object) := args
  let roots := rootsOf epochs historical summaries
  let config ← namedConfigOf network
  -- A number outside the table of proof types names no proof.
  let some proofType := ProofType.ofNat? proofType
    | rejectArgument none s!"no proof type {proofType}"
  toResult "header proof rejected" (verifyHeaderProof config roots header proofType object)

/-- Check a typed proof, as ere writes it, of a header of a named network.

The arguments are the network, the three lists of trusted roots, the header, the type and the proof.

An argument of the wrong shape has code 0. -/
@[export eth_history_verify_header_proof]
def verifyHeaderProofExport (args : PyValue) : Result PyValue :=
  pyExport verifyHeaderProofOf args

/-- Check the proof of a block of an ere file, as the reader gives it, on a named network. -/
def verifyEreProofOf
    (args : String × List Bytes32 × List Bytes32 × List Bytes32 × ByteArray ×
      Option (Option Nat × ByteArray)) : Result Unit := do
  let (network, epochs, historical, summaries, header, proof) := args
  let roots := rootsOf epochs historical summaries
  let config ← namedConfigOf network
  -- A proof is its type and object, or no type and the unread record of block 0.
  let proof : Option EreProof ← match proof with
    | none => pure none
    | some (none, data) => pure (some (.genesis data))
    | some (some proofType, object) =>
      match ProofType.ofNat? proofType with
      | some proofType => pure (some (.typed proofType object))
      | none => rejectArgument none s!"no proof type {proofType}"
  toResult "header proof rejected" (verifyEreProof config roots header proof)

/-- Check the proof of a block of an ere file, as the reader gives it, on a named network.

The arguments are the network, the three lists of trusted roots, the header and the proof.

A proof is its type and object, or no type and the record data of block 0, or none.

An argument of the wrong shape has code 0. -/
@[export eth_history_verify_ere_proof]
def verifyEreProofExport (args : PyValue) : Result PyValue :=
  pyExport verifyEreProofOf args

/-- Check the proof of a header of an e2hs file, on a named network. -/
def verifyE2hsProofOf
    (args : String × List Bytes32 × List Bytes32 × List Bytes32 × ByteArray × ByteArray) :
    Result Unit := do
  let (network, epochs, historical, summaries, header, proof) := args
  let roots := rootsOf epochs historical summaries
  let config ← namedConfigOf network
  toResult "header proof rejected" (verifyE2hsProof config roots header proof)

/-- Check the proof of a header of an e2hs file, on a named network.

The arguments are the network, the three lists of trusted roots, the header and the proof.

An argument of the wrong shape has code 0. -/
@[export eth_history_verify_e2hs_proof]
def verifyE2hsProofExport (args : PyValue) : Result PyValue :=
  pyExport verifyE2hsProofOf args

/-- Check the accumulator root of a file that starts at a block against the trusted epoch roots. -/
def checkEpochRootOf (args : List Bytes32 × Nat × Bytes32) : Result Unit := do
  let (epochRoots, startingNumber, accumulator) := args
  toResult "accumulator rejected"
    (checkEpochRoot
      { epochRoots := epochRoots.toArray, historicalRoots := #[], blockSummaryRoots := #[] }
      startingNumber accumulator)

/-- Check the accumulator root of a file that starts at a block against the trusted epoch roots.

An argument of the wrong shape has code 0. -/
@[export eth_history_check_epoch_root]
def checkEpochRootExport (args : PyValue) : Result PyValue :=
  pyExport checkEpochRootOf args

end EthLib.Execution.History.Exports
