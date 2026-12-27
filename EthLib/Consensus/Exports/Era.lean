module

public import EthLib.Base.Exports
public import EthLib.Base.Exports.PyValue
public import EthLib.Consensus.Exports.Parameters
public import EthLib.Consensus.History.Era

/-!
# `Exports.Era`

C-ABI exports for era files, callable from the Python C extension.

A preset and a configuration are named together, by `mainnet`, `minimal`, `sepolia` or `hoodi`.

The configuration takes the replacements that a `dict` gives, such as the epochs of the forks.

A rejected file comes back as the code of its error, and a message that names the fault.
-/

public section

namespace EthLib.Consensus.History.Exports

open EthLib.Exports (ExportError Result PyValue UnreadArgument pyExport rejectArgument toResult)
open EthLib.Consensus.Exports (configWithValue presetOf)
open Serialization.Ssz

/-- A rejected era file reaches Python with its code and its printed error. -/
instance : ExportError EraError where
  code := EraError.code
  message e := s!"{repr e}"

/-- The SSZ bytes of a value of an accepted file, which encode again as they decoded. -/
def sszBytes {α : Type} [SszType α] (value : α) : Result ByteArray :=
  toResult none ((SszType.serialize value).mapError fun e =>
    UnreadArgument.mk s!"value rejected: {reprStr e}")

/-- One block of a group, as plain values: its slot, its fork, its SSZ bytes and its root. -/
def blockOf {preset : Preset} (block : EraBlock preset) :
    Result (Nat × String × ByteArray × ByteArray) := do
  return (block.slot.toNat, block.fork.name, ← sszBytes block.block, ⟨block.root.toArray⟩)

/-- One group, as plain values.

They are the era, the blocks, the fork and SSZ bytes of the state, and the other records. -/
def groupOf {preset : Preset} (group : EraGroup preset) :
    Result (Nat × List (Nat × String × ByteArray × ByteArray) × String × ByteArray ×
      List (Nat × ByteArray)) := do
  return (group.era, ← group.blocks.mapM blockOf, group.fork.name, ← sszBytes group.state,
    group.others.map fun r => (r.type.toNat, r.data))

/-- The name of the file and its groups, as plain values.

A file whose name cannot be computed has none, as when the state of its highest era has no root.

A value that does not encode again has code 0. -/
def decodeEraOf (args : String × Option PyValue × ByteArray) :
    Result (Option String ×
      List (Nat × List (Nat × String × ByteArray × ByteArray) × String × ByteArray ×
        List (Nat × ByteArray))) := do
  let (name, replacements, bytes) := args
  let preset ← presetOf name
  let config ← configWithValue name replacements
  let groups ← toResult "era file rejected" (decodeEra preset config bytes)
  let fileName := match groups with
    | first :: rest => (eraFileName config first rest).toOption
    | [] => none
  return (fileName, ← groups.mapM groupOf)

/-- The name and the groups of an era file.

The arguments are the name of the preset and the configuration, the replacements, and the bytes.

Each group is its era, its blocks, the fork and SSZ bytes of its state, and its other records.

Each block is its slot, its fork, its SSZ bytes and its root.

Each other record is its type and its data.

The name is `None` when it cannot be computed, as when the state of the highest era has no root.

An argument of the wrong shape, or an unknown name, has code 0.

A file that is not a valid era file has the code of its fault. -/
@[export eth_era_decode]
def decodeEraExport (args : PyValue) : Result PyValue :=
  pyExport decodeEraOf args

/-- Whether a group of each file, by position, passes the check at the first slot of the later era.

The check does not establish that the two groups belong to one chain.

An absent group has code 0. -/
def checkEraBoundaryOf (args : String × Option PyValue × ByteArray × ByteArray × Nat × Nat) :
    Result Bool := do
  let (name, replacements, previous, current, previousIndex, currentIndex) := args
  let preset ← presetOf name
  let config ← configWithValue name replacements
  -- A file can hold several groups in any order.
  let previousGroups ← toResult "era file rejected" (decodeEra preset config previous)
  let some earlier := previousGroups[previousIndex]?
    | rejectArgument none "previous group index out of range"
  let currentGroups ← toResult "era file rejected" (decodeEra preset config current)
  let some later := currentGroups[currentIndex]?
    | rejectArgument none "current group index out of range"
  return checkEraBoundary earlier later

/-- Check two groups by their zero-based positions in their files.

An argument of the wrong shape, an unknown name, or an absent group has code 0.

A rejected file has the code of its fault. -/
@[export eth_era_check_boundary]
def checkEraBoundaryExport (args : PyValue) : Result PyValue :=
  pyExport checkEraBoundaryOf args

end EthLib.Consensus.History.Exports
