module

public import EthLib.Consensus.Containers.State

/-!
# `Consensus.Containers.Forked`

A value together with its fork, such as a block, a state or a payload envelope.

A value of any fork fits one type, so a map can hold values of several forks.

The fields that every fork shares read without the fork.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- A value of a type that depends on the fork, together with its fork. -/
-- The dependent pair of the fork and the value, with named fields.
structure Forked (α : Fork → Type) where
  /-- The fork of the value. -/
  fork : Fork
  /-- The value. -/
  value : α fork

namespace Forked

variable {α : Fork → Type} (forked : Forked α)

/-- The value at a fork, when it is of that fork. -/
def get? (fork : Fork) : Option (α fork) :=
  -- The value of the same fork, cast to it.
  --
  -- At any other fork there is none.
  if same : forked.fork = fork then some (same ▸ forked.value) else none

end Forked

/-- A beacon block together with its fork. -/
abbrev ForkedBeaconBlock (preset : Preset) : Type := Forked (BeaconBlock preset)

namespace ForkedBeaconBlock

variable {preset : Preset} (forked : ForkedBeaconBlock preset)

/-- The slot of the block. -/
def slot : Slot := forked.value.slot

/-- The validator that proposed the block. -/
def proposerIndex : ValidatorIndex := forked.value.proposerIndex

/-- The root of the parent block. -/
def parentRoot : Root := forked.value.parentRoot

/-- The root of the state after the block. -/
def stateRoot : Root := forked.value.stateRoot

/-- From Gloas: the hash of the execution block that the bid of the block builds on. -/
def bidParentBlockHash : Option Hash32 :=
  -- From Gloas, the parent block hash of the bid in the body.
  --
  -- Before Gloas there is no bid, so none.
  if gloas : .glamsterdam ≤ forked.fork then
    some (forked.value.body.signedExecutionPayloadBid gloas).message.parentBlockHash
  else none

/-- From Gloas: the hash of the execution block that the bid of the block commits to. -/
def bidBlockHash : Option Hash32 :=
  -- From Gloas, the block hash of the bid in the body.
  --
  -- Before Gloas there is no bid, so none.
  if gloas : .glamsterdam ≤ forked.fork then
    some (forked.value.body.signedExecutionPayloadBid gloas).message.blockHash
  else none

end ForkedBeaconBlock

/-- A beacon state together with its fork. -/
-- A structure of its own rather than an instance of `Forked`: its field `state` keeps its readers.
structure ForkedBeaconState (preset : Preset) where
  /-- The fork of the state. -/
  fork : Fork
  /-- The state. -/
  state : BeaconState preset fork

namespace ForkedBeaconState

variable {preset : Preset} (forked : ForkedBeaconState preset)

/-- The state as a value with its fork. -/
def toForked : Forked (BeaconState preset) := ⟨forked.fork, forked.state⟩

/-- The state at a fork, when it is of that fork. -/
def get? (fork : Fork) : Option (BeaconState preset fork) := forked.toForked.get? fork

end ForkedBeaconState

/-- A payload envelope together with its fork.

The specification has payload envelopes from Gloas.

The type does not bound the fork. -/
abbrev ForkedExecutionPayloadEnvelope (preset : Preset) : Type :=
  Forked (ExecutionPayloadEnvelope preset)

namespace ForkedExecutionPayloadEnvelope

variable {preset : Preset} (forked : ForkedExecutionPayloadEnvelope preset)

/-- The root of the beacon block whose bid the payload fulfils. -/
def beaconBlockRoot : Root := forked.value.beaconBlockRoot

/-- The root of the parent of that beacon block. -/
def parentBeaconBlockRoot : Root := forked.value.parentBeaconBlockRoot

/-- The builder of the payload. -/
def builderIndex : BuilderIndex := forked.value.builderIndex

/-- The gas limit of the payload. -/
def gasLimit : UInt64 := forked.value.payload.gasLimit

/-- From Gloas: the requests of the payload at a fork from Gloas, converted from its own fork.

The lists of both forks are copied, and a list that only the given fork has is empty.

A list that only the fork of the payload has is dropped. -/
def executionRequestsAt (to : Fork) (gloasTo : .glamsterdam ≤ to) : ExecutionRequests preset to :=
  if gloas : .glamsterdam ≤ forked.fork then
    forked.value.executionRequests.convert gloas to gloasTo
  -- EthLib's choice: an envelope before Gloas has no requests to convert, so they are empty.
  --
  -- The specification has no envelope before Gloas.
  else .empty preset to

end ForkedExecutionPayloadEnvelope

end EthLib.Consensus
