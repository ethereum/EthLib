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

@[simp]
theorem get?_self {fork : Fork} (value : α fork) :
    (⟨fork, value⟩ : Forked α).get? fork = some value := by
  simp [get?]

@[simp]
theorem get?_fork : forked.get? forked.fork = some forked.value := by
  simp [get?]

@[simp]
theorem get?_eq_none {fork : Fork} (other : forked.fork ≠ fork) : forked.get? fork = none := by
  simp [get?, other]

theorem get?_eq_none_iff {fork : Fork} : forked.get? fork = none ↔ forked.fork ≠ fork := by
  by_cases same : forked.fork = fork <;> simp [get?, same]

theorem isSome_get?_iff {fork : Fork} : (forked.get? fork).isSome ↔ forked.fork = fork := by
  by_cases same : forked.fork = fork <;> simp [get?, same]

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

theorem isSome_bidParentBlockHash_iff :
    forked.bidParentBlockHash.isSome ↔ .glamsterdam ≤ forked.fork := by
  unfold bidParentBlockHash
  split <;> simp_all

theorem isSome_bidBlockHash_iff : forked.bidBlockHash.isSome ↔ .glamsterdam ≤ forked.fork := by
  unfold bidBlockHash
  split <;> simp_all

variable {fork : Fork} (block : BeaconBlock preset fork)

@[simp]
theorem slot_mk : ForkedBeaconBlock.slot ⟨fork, block⟩ = block.slot := rfl

@[simp]
theorem proposerIndex_mk :
    ForkedBeaconBlock.proposerIndex ⟨fork, block⟩ = block.proposerIndex := rfl

@[simp]
theorem parentRoot_mk :
    ForkedBeaconBlock.parentRoot ⟨fork, block⟩ = block.parentRoot := rfl

@[simp]
theorem stateRoot_mk : ForkedBeaconBlock.stateRoot ⟨fork, block⟩ = block.stateRoot :=
  rfl

theorem bidParentBlockHash_mk (gloas : .glamsterdam ≤ fork) :
    ForkedBeaconBlock.bidParentBlockHash ⟨fork, block⟩ =
      some (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash := by
  simp [bidParentBlockHash, gloas]

theorem bidParentBlockHash_mk_of_lt (before : fork < .glamsterdam) :
    ForkedBeaconBlock.bidParentBlockHash ⟨fork, block⟩ = none := by
  simp [bidParentBlockHash, show ¬.glamsterdam ≤ fork from Nat.not_le_of_lt before]

theorem bidBlockHash_mk (gloas : .glamsterdam ≤ fork) :
    ForkedBeaconBlock.bidBlockHash ⟨fork, block⟩ =
      some (block.body.signedExecutionPayloadBid gloas).message.blockHash := by
  simp [bidBlockHash, gloas]

theorem bidBlockHash_mk_of_lt (before : fork < .glamsterdam) :
    ForkedBeaconBlock.bidBlockHash ⟨fork, block⟩ = none := by
  simp [bidBlockHash, show ¬.glamsterdam ≤ fork from Nat.not_le_of_lt before]

end ForkedBeaconBlock

namespace ForkedExecutionPayloadEnvelope

variable {preset : Preset} {fork : Fork} (envelope : ExecutionPayloadEnvelope preset fork)

@[simp]
theorem beaconBlockRoot_mk :
    ForkedExecutionPayloadEnvelope.beaconBlockRoot ⟨fork, envelope⟩ =
      envelope.beaconBlockRoot := rfl

@[simp]
theorem parentBeaconBlockRoot_mk :
    ForkedExecutionPayloadEnvelope.parentBeaconBlockRoot ⟨fork, envelope⟩ =
      envelope.parentBeaconBlockRoot := rfl

@[simp]
theorem builderIndex_mk :
    ForkedExecutionPayloadEnvelope.builderIndex ⟨fork, envelope⟩ =
      envelope.builderIndex := rfl

end ForkedExecutionPayloadEnvelope

end EthLib.Consensus
