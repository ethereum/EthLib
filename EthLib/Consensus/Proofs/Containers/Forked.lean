module

public import EthLib.Consensus.Containers.Forked

/-!
# Proofs: a value with its fork

A value reads back at its own fork, and at no other.

Each projection of a block or an envelope of a known fork reads the field of that value.

The hashes of the bid of a block exist exactly from Gloas.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

namespace Forked

variable {α : Fork → Type} (forked : Forked α)

/-- A value reads back at its own fork. -/
@[simp]
theorem get?_self {fork : Fork} (value : α fork) :
    (⟨fork, value⟩ : Forked α).get? fork = some value := by
  simp [get?]

/-- A paired value reads back at the fork it carries. -/
@[simp]
theorem get?_fork : forked.get? forked.fork = some forked.value := by
  simp [get?]

/-- A value reads as none at any other fork. -/
@[simp]
theorem get?_eq_none {fork : Fork} (other : forked.fork ≠ fork) : forked.get? fork = none := by
  simp [get?, other]

/-- A value reads as none exactly at the forks other than its own. -/
theorem get?_eq_none_iff {fork : Fork} : forked.get? fork = none ↔ forked.fork ≠ fork := by
  by_cases same : forked.fork = fork <;> simp [get?, same]

/-- A value reads as some value exactly at its own fork. -/
theorem isSome_get?_iff {fork : Fork} : (forked.get? fork).isSome ↔ forked.fork = fork := by
  by_cases same : forked.fork = fork <;> simp [get?, same]

/-- A value reads as a given value exactly when it is that value paired with the fork. -/
theorem get?_eq_some_iff {fork : Fork} {other : Forked α} {value : α fork} :
    other.get? fork = some value ↔ other = ⟨fork, value⟩ := by
  obtain ⟨other, v⟩ := other
  by_cases same : other = fork
  · subst same
    simp [get?]
  · simp [get?, same]

end Forked

namespace ForkedBeaconBlock

variable {preset : Preset} (forked : ForkedBeaconBlock preset)

/-- A block has a bid parent block hash exactly from Gloas. -/
theorem isSome_bidParentBlockHash_iff :
    forked.bidParentBlockHash.isSome ↔ .glamsterdam ≤ forked.fork := by
  unfold bidParentBlockHash
  split <;> simp_all

/-- A block has a bid block hash exactly from Gloas. -/
theorem isSome_bidBlockHash_iff : forked.bidBlockHash.isSome ↔ .glamsterdam ≤ forked.fork := by
  unfold bidBlockHash
  split <;> simp_all

variable {fork : Fork} (block : BeaconBlock preset fork)

/-- The slot of a paired block is the slot of the block. -/
@[simp]
theorem slot_mk : ForkedBeaconBlock.slot ⟨fork, block⟩ = block.slot := rfl

/-- The proposer of a paired block is the proposer of the block. -/
@[simp]
theorem proposerIndex_mk :
    ForkedBeaconBlock.proposerIndex ⟨fork, block⟩ = block.proposerIndex := rfl

/-- The parent root of a paired block is the parent root of the block. -/
@[simp]
theorem parentRoot_mk :
    ForkedBeaconBlock.parentRoot ⟨fork, block⟩ = block.parentRoot := rfl

/-- The state root of a paired block is the state root of the block. -/
@[simp]
theorem stateRoot_mk : ForkedBeaconBlock.stateRoot ⟨fork, block⟩ = block.stateRoot :=
  rfl

/-- From Gloas the bid parent block hash of a paired block is the one in its bid. -/
theorem bidParentBlockHash_mk (gloas : .glamsterdam ≤ fork) :
    ForkedBeaconBlock.bidParentBlockHash ⟨fork, block⟩ =
      some (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash := by
  simp [bidParentBlockHash, gloas]

/-- Before Gloas a paired block has no bid parent block hash. -/
theorem bidParentBlockHash_mk_of_lt (before : fork < .glamsterdam) :
    ForkedBeaconBlock.bidParentBlockHash ⟨fork, block⟩ = none := by
  simp [bidParentBlockHash, show ¬.glamsterdam ≤ fork from Nat.not_le_of_lt before]

/-- From Gloas the bid block hash of a paired block is the one in its bid. -/
theorem bidBlockHash_mk (gloas : .glamsterdam ≤ fork) :
    ForkedBeaconBlock.bidBlockHash ⟨fork, block⟩ =
      some (block.body.signedExecutionPayloadBid gloas).message.blockHash := by
  simp [bidBlockHash, gloas]

/-- Before Gloas a paired block has no bid block hash. -/
theorem bidBlockHash_mk_of_lt (before : fork < .glamsterdam) :
    ForkedBeaconBlock.bidBlockHash ⟨fork, block⟩ = none := by
  simp [bidBlockHash, show ¬.glamsterdam ≤ fork from Nat.not_le_of_lt before]

end ForkedBeaconBlock

namespace ForkedBeaconState

variable {preset : Preset} {fork : Fork}

/-- A state reads back at its own fork. -/
@[simp]
theorem get?_self (state : BeaconState preset fork) :
    (⟨fork, state⟩ : ForkedBeaconState preset).get? fork = some state := by
  simp [get?, toForked]

/-- A state reads as none at any other fork. -/
@[simp]
theorem get?_eq_none (forked : ForkedBeaconState preset) (other : forked.fork ≠ fork) :
    forked.get? fork = none := by
  exact Forked.get?_eq_none forked.toForked other

/-- A state reads as a given state exactly when it is that state paired with the fork. -/
theorem get?_eq_some_iff {forked : ForkedBeaconState preset} {state : BeaconState preset fork} :
    forked.get? fork = some state ↔ forked = ⟨fork, state⟩ := by
  obtain ⟨other, value⟩ := forked
  simp only [get?, toForked, Forked.get?_eq_some_iff, Forked.mk.injEq, mk.injEq]

end ForkedBeaconState

namespace ExecutionRequests

/-- From Gloas the requests converted to their own fork are the requests. -/
@[simp]
theorem convert_self {preset : Preset} {fork : Fork} (requests : ExecutionRequests preset fork)
    (gloas gloas' : .glamsterdam ≤ fork) : requests.convert gloas fork gloas' = requests := by
  rcases requests with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _, _, _, _, _, _⟩
  simp only [convert]
  congr 1 <;> funext h <;> simp [h]

end ExecutionRequests

namespace ForkedExecutionPayloadEnvelope

variable {preset : Preset} {fork : Fork} (envelope : ExecutionPayloadEnvelope preset fork)

/-- The block root of a paired envelope is the block root of the envelope. -/
@[simp]
theorem beaconBlockRoot_mk :
    ForkedExecutionPayloadEnvelope.beaconBlockRoot ⟨fork, envelope⟩ =
      envelope.beaconBlockRoot := rfl

/-- The parent block root of a paired envelope is the one of the envelope. -/
@[simp]
theorem parentBeaconBlockRoot_mk :
    ForkedExecutionPayloadEnvelope.parentBeaconBlockRoot ⟨fork, envelope⟩ =
      envelope.parentBeaconBlockRoot := rfl

/-- The builder of a paired envelope is the builder of the envelope. -/
@[simp]
theorem builderIndex_mk :
    ForkedExecutionPayloadEnvelope.builderIndex ⟨fork, envelope⟩ =
      envelope.builderIndex := rfl

/-- The gas limit of a paired envelope is the gas limit of its payload. -/
@[simp]
theorem gasLimit_mk :
    ForkedExecutionPayloadEnvelope.gasLimit ⟨fork, envelope⟩ = envelope.payload.gasLimit := rfl

/-- From Gloas the requests of a paired envelope at its own fork are its requests. -/
@[simp]
theorem executionRequestsAt_mk (gloas : .glamsterdam ≤ fork) :
    ForkedExecutionPayloadEnvelope.executionRequestsAt ⟨fork, envelope⟩ fork gloas =
      envelope.executionRequests := by
  simp [executionRequestsAt, gloas]

/-- From Gloas the converted requests of an envelope have the exits of builders of the envelope. -/
@[simp]
theorem builderExits_executionRequestsAt {to : Fork}
    (forked : ForkedExecutionPayloadEnvelope preset)
    (gloas : .glamsterdam ≤ forked.fork) (gloasTo : .glamsterdam ≤ to) :
    (forked.executionRequestsAt to gloasTo).builderExits gloasTo =
      forked.value.executionRequests.builderExits gloas := by
  simp [executionRequestsAt, gloas, ExecutionRequests.convert]

end ForkedExecutionPayloadEnvelope

end EthLib.Consensus
